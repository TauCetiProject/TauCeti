/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Branch
public import TauCeti.Algebra.MvPolynomial.Laurent.Specialization
public import TauCeti.Algebra.MvPolynomial.Laurent.TorusMultiplicity
public import TauCeti.FieldTheory.FunctionField.AffineModel.Family
public import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.MonoidAlgebra.Single
import TauCeti.Algebra.MvPolynomial.Laurent.KrullDimension
import TauCeti.FieldTheory.FunctionField.Place.Center
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.Ideal.CodimensionOne
import TauCeti.RingTheory.Valuation.Center.Comparison

/-!
# Root counts in one-parameter families of Laurent systems

Let `k` be an algebraically closed field and let `h : ι → LaurentRing k[X] K` be a system of Laurent
polynomials in the variables `K` whose coefficients are polynomials in a parameter. Setting the
parameter to `ε ∈ k` (`TauCeti.LaurentRing.specialize ε`) gives a system `h_ε` over `k`. This file
compares the numbers of isolated common zeros on the torus of the systems `h_ε`, counted with
multiplicity, for systems of at most as many members as variables.

The number of isolated zeros is the same `N` for all but finitely many `ε`, and it is at most `N`
for every `ε`: zeros can only be lost under specialization. A zero is lost at `ε` when it runs off
to infinity in the torus, or into a positive-dimensional component of the zero set of `h_ε`. If all
zeros of `h_0` are isolated, the second cannot happen at `ε = 0`, and the first is detected by the
branches at infinity (`TauCeti.LaurentRing.branchWeight`). This gives the two results of the file:
if no branch of the family over `0` escapes to infinity, then `h_0` has at least as many zeros as
every `h_ε` has isolated ones, where a zero of `h_0` that is not isolated has multiplicity `⊤`; if
the family has a rational section `ψ` that escapes to infinity over `0` and passes through an
isolated zero of some `h_{ε₁}`, then `h_0` has strictly fewer isolated zeros than some `h_ε`.
The section passes through such a zero if its coordinates have nonzero values at `ε₁` and the zero
set of `h_{ε₁}` is finite; a section inside a positive-dimensional family of zeros can escape
without any isolated zero being lost.

The common zeros of `h` form a scheme over the affine line, to whose fibres the conservation of
number of `TauCeti/FieldTheory/FunctionField/AffineModel/Family.lean` applies.

## Main definitions

* `TauCeti.LaurentRing.familyPoint ε x`: the point `x` of the torus in the fibre over `ε`, as a
  prime of the Laurent ring over `k[X]`.

## Main results

* `TauCeti.LaurentRing.finrank_quotient_familyPoint`: the points `familyPoint ε x` are rational.
* `AlgHom.exists_familyPoint_eq_ker`: over any field, the rational points of the fibre over `ε`,
  given as algebra maps to `k`, are the points `familyPoint ε x`.
* `TauCeti.LaurentRing.exists_familyPoint_eq_of_isMaximal`: over an algebraically closed
  field, the closed points of the fibre over `ε` are the points `familyPoint ε x`.
* `TauCeti.LaurentRing.torusMultiplicity_specialize` and
  `TauCeti.LaurentRing.isolatedTorusRootCount_specialize_eq_isolatedFiberLength`: the multiplicity
  of `h_ε` at `x` and its isolated root count are the local multiplicity and the isolated length of
  the fibre over `ε` of the scheme of zeros of `h`.
* `TauCeti.LaurentRing.isRegularAtIsolatedPoints_span_range`: for at most as many equations as
  variables, `X - ε` is regular at the isolated points of the fibre over `ε`.
* `TauCeti.LaurentRing.exists_isCenteredAt_familyPoint`: a rational place over `ε` at which the
  coordinates have order zero is centred at a point of the torus.
* `AlgHom.exists_ker_le_familyPoint`: over any field, a rational section whose coordinates have
  nonzero values at `ε` passes through a point `familyPoint ε x`.
* `TauCeti.LaurentRing.exists_isolatedTorusRootCount_specialize_le_and_finite`: the isolated root
  count of `h_ε` is bounded by its value for general `ε`, which it takes outside a finite set.
* `TauCeti.LaurentRing.isolatedTorusRootCount_le_of_branchWeight_eq_zero`: if every branch killing
  `h` over `0` has weight `0`, no `h_ε` has more isolated zeros than `h_0` has zeros, counted with
  multiplicity.
* `TauCeti.LaurentRing.exists_isolatedTorusRootCount_lt_of_ker_le_familyPoint`: a rational section
  of the family that escapes to infinity over `0`, and that passes through a zero of finite
  multiplicity of some `h_{ε₁}`, forces some `h_ε` to have more isolated zeros than `h_0`.
* `TauCeti.LaurentRing.exists_isolatedTorusRootCount_lt_of_ratFunc`: this applies if the coordinates
  of the section have nonzero values at some `ε₁` for which `h_{ε₁}` has finitely many zeros.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition C.9 (3), (4), and for the global form Theorem IV.32 (4), (5) of arXiv version 5.
-/

public section

open AddMonoidAlgebra Polynomial

namespace TauCeti.LaurentRing

variable {k K ι : Type*} [Field k]

/-- The point `x` of the torus in the fibre over `ε`, as a prime of the Laurent ring over `k[X]`. -/
noncomputable def familyPoint (ε : k) (x : K → kˣ) : PrimeSpectrum (LaurentRing k[X] K) :=
  PrimeSpectrum.comap (specialize (K := K) ε).toRingHom
    ⟨torusIdeal x, inferInstance⟩

/-- The point `x` over `ε` is the preimage of the maximal ideal of `x` under specialization. -/
theorem familyPoint_asIdeal (ε : k) (x : K → kˣ) :
    (familyPoint ε x).asIdeal = (torusIdeal x).comap (specialize (K := K) ε).toRingHom := by
  rw [familyPoint, PrimeSpectrum.comap_asIdeal]

/-- The point `x` over `ε` consists of the families whose specialization at `ε` vanishes at `x`. -/
@[simp]
theorem mem_familyPoint {ε : k} {x : K → kˣ} {f : LaurentRing k[X] K} :
    f ∈ (familyPoint ε x).asIdeal ↔ aeval x (specialize ε f) = 0 := by
  rw [familyPoint_asIdeal, Ideal.mem_comap, mem_torusIdeal, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- Distinct points of the torus give distinct points of the fibre over `ε`. -/
theorem familyPoint_injective (ε : k) :
    Function.Injective (familyPoint (K := K) ε) := fun _ _ h ↦
  torusIdeal_injective <| Ideal.comap_injective_of_surjective _ (specialize_surjective ε) <| by
    rw [← familyPoint_asIdeal, ← familyPoint_asIdeal, h]

@[simp]
theorem familyPoint_inj {ε : k} {x y : K → kˣ} : familyPoint ε x = familyPoint ε y ↔ x = y :=
  (familyPoint_injective ε).eq_iff

/-- The point `x` over `ε` lies on the scheme of common zeros of `h` if and only if `x` is a common
zero of `h_ε`. -/
@[simp]
theorem span_range_le_familyPoint_iff {h : ι → LaurentRing k[X] K} {ε : k} {x : K → kˣ} :
    Ideal.span (Set.range h) ≤ (familyPoint ε x).asIdeal ↔
      ∀ j, aeval x (specialize ε (h j)) = 0 := by
  simp [Ideal.span_le, Set.range_subset_iff]

/-- The points of the torus in the fibre over `ε` are closed. -/
theorem isMaximal_familyPoint (ε : k) (x : K → kˣ) :
    (familyPoint ε x).asIdeal.IsMaximal := by
  rw [familyPoint_asIdeal]
  exact Ideal.comap_isMaximal_of_surjective _ (specialize_surjective ε)

/-- The points of the torus in the fibre over `ε` are rational: their residue field is `k`. -/
@[simp]
theorem finrank_quotient_familyPoint (ε : k) (x : K → kˣ) :
    Module.finrank k (LaurentRing k[X] K ⧸ (familyPoint ε x).asIdeal) = 1 := by
  have hker : (familyPoint ε x).asIdeal =
      RingHom.ker (((aeval x).comp (specialize ε) : LaurentRing k[X] K →ₐ[k] k) :
        LaurentRing k[X] K →+* k) := by
    ext f
    rw [mem_familyPoint, RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply]
  rw [hker, AlgHom.finrank_quotient_ker]

/-- The multiplicity of `h_ε` at `x` is that of the fibre over `ε` of the scheme of zeros of `h`. -/
theorem torusMultiplicity_specialize (h : ι → LaurentRing k[X] K) (ε : k) (x : K → kˣ) :
    torusMultiplicity (fun j ↦ specialize ε (h j)) x =
      (Ideal.span (Set.range h) ⊔
        Ideal.span {single 0 Polynomial.X - algebraMap k _ ε}).localMultiplicity
          (familyPoint ε x) := by
  rw [← ker_specialize]
  have h' := Ideal.localMultiplicity_map_of_surjective (f := (specialize (K := K) ε).toRingHom)
    (specialize_surjective ε)
    (Ideal.span (Set.range h)) ⟨torusIdeal x, inferInstance⟩
  rw [familyPoint, ← h', torusMultiplicity_eq_localMultiplicity, Ideal.map_span, ← Set.range_comp]
  simp [Function.comp_def]

/-- A place at which the parameter is finite and the coordinates have order zero is finite on the
whole Laurent ring. -/
private theorem mem_integers {F : Type*} [Field F] [Algebra k F]
    [Algebra (LaurentRing k[X] K) F] [IsScalarTower k (LaurentRing k[X] K) F] (P : Place k F)
    (hT : algebraMap (LaurentRing k[X] K) F (single 0 Polynomial.X) ∈ P.integers)
    (hx : ∀ i, P.ord (algebraMap (LaurentRing k[X] K) F (X i)) = 0) (g : LaurentRing k[X] K) :
    algebraMap (LaurentRing k[X] K) F g ∈ P.integers := by
  -- the coefficients act on `F` through the Laurent ring
  let := ((algebraMap (LaurentRing k[X] K) F).comp (algebraMap k[X] (LaurentRing k[X] K))).toAlgebra
  have hcoe (r : k[X]) : algebraMap k[X] F r = algebraMap (LaurentRing k[X] K) F (single 0 r) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    simp
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply k k[X] (LaurentRing k[X] K),
      ← IsScalarTower.algebraMap_apply k (LaurentRing k[X] K) F]
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single m r =>
    rw [single_eq_single_zero_mul_single_one, map_mul]
    refine mul_mem ?_ ?_
    · rw [← hcoe]
      exact P.algebraMap_polynomial_mem_integers hT (hcoe _).symm r
    · rw [apply_single_one_eq_prod (algebraMap (LaurentRing k[X] K) F) m]
      refine prod_mem fun i _ ↦ ?_
      rw [P.mem_integers_iff_ord_nonneg, P.ord_zpow, hx, mul_zero]

/-- **Rational points of the fibre over `ε`.** The kernel of an algebra map `χ` to `k` that takes
the parameter to `ε` is a point of the torus in the fibre over `ε`, namely the one with coordinates
`χ xᵢ`. -/
theorem _root_.AlgHom.exists_familyPoint_eq_ker (χ : LaurentRing k[X] K →ₐ[k] k) {ε : k}
    (hε : χ (single 0 Polynomial.X - algebraMap k _ ε) = 0) :
    ∃ x, (familyPoint ε x).asIdeal = RingHom.ker (χ : LaurentRing k[X] K →+* k) := by
  let x : K → kˣ := fun i ↦ Units.map (χ : LaurentRing k[X] K →* k) (unitX i)
  let c : LaurentRing k K →ₐ[k] LaurentRing k[X] K :=
    mapAlgHom (K →₀ ℤ) (Algebra.ofId k k[X])
  have hχc : χ.comp c = aeval x := aeval_unique _ _ fun i ↦ by simp [c, x, X_def]
  refine ⟨x, Ideal.ext fun f ↦ ?_⟩
  -- `f` differs from the constant family `c (f_ε)` by a multiple of `X - ε`, which `χ` kills
  have hle : RingHom.ker (specialize (K := K) ε).toRingHom ≤
      RingHom.ker (χ : LaurentRing k[X] K →+* k) := by
    rw [ker_specialize, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.coe_coe, hε]
  have hf : χ (f - c (specialize ε f)) = 0 :=
    RingHom.mem_ker.mp (hle (by simp [RingHom.mem_ker, c]))
  rw [map_sub, sub_eq_zero] at hf
  rw [mem_familyPoint, RingHom.mem_ker, RingHom.coe_coe, hf, ← hχc, AlgHom.comp_apply]

/-- A rational place over `ε`, that is, one at which `X - ε` vanishes, possibly identically, and at
which the coordinates have order zero, is centred at a point of the torus in the fibre over `ε`. -/
theorem exists_isCenteredAt_familyPoint {F : Type*} [Field F] [Algebra k F]
    [Algebra (LaurentRing k[X] K) F] [IsScalarTower k (LaurentRing k[X] K) F] (P : Place k F)
    (hP : P.degree = 1) {ε : k}
    (hT : P.valuation (algebraMap (LaurentRing k[X] K) F
      (single 0 Polynomial.X - algebraMap k (LaurentRing k[X] K) ε)) < 1)
    (hx : ∀ i, P.ord (algebraMap (LaurentRing k[X] K) F (X i)) = 0) :
    ∃ x : K → kˣ, P.integers.IsCenteredAt (familyPoint ε x).asIdeal := by
  have hT' : algebraMap (LaurentRing k[X] K) F (single 0 Polynomial.X) ∈ P.integers := by
    have h1 := add_mem (P.mem_integers_iff.mpr hT.le) (P.algebraMap_mem_integers ε)
    rwa [map_sub, ← IsScalarTower.algebraMap_apply, sub_add_cancel] at h1
  obtain ⟨χ, hχ⟩ := P.exists_algHom_isCenteredAt_ker hP (mem_integers P hT' hx)
  have hε : χ (single 0 Polynomial.X - algebraMap k _ ε) = 0 := by
    rw [P.integers_def] at hχ
    simpa using hχ.apply_algebraMap_lt_one_iff.mp hT
  obtain ⟨x, hx⟩ := χ.exists_familyPoint_eq_ker hε
  exact ⟨x, by rwa [hx]⟩

/-- **Specialization of a rational section.** Let `ψ` be a `k`-algebra map to `k(X)` that sends the
parameter to `X`, that is, a rational section of the torus over the affine line. If all coordinates
of `ψ` have nonzero values at `ε`, the closure of the section passes through a point of the torus in
the fibre over `ε`. -/
theorem _root_.AlgHom.exists_ker_le_familyPoint (ψ : LaurentRing k[X] K →ₐ[k] RatFunc k)
    (hX : ψ (single 0 Polynomial.X) = RatFunc.X) {ε : k}
    (hε : ∀ i, RatFunc.eval (RingHom.id k) ε (ψ (X i)) ≠ 0) :
    ∃ x, RingHom.ker (ψ : LaurentRing k[X] K →+* RatFunc k) ≤ (familyPoint ε x).asIdeal := by
  -- the place `X = ε` of `k(X)` is centred at a point of the torus
  let := (ψ : LaurentRing k[X] K →+* RatFunc k).toAlgebra
  have hψmap (a : LaurentRing k[X] K) : algebraMap (LaurentRing k[X] K) (RatFunc k) a = ψ a := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.coe_coe]
  have : IsScalarTower k (LaurentRing k[X] K) (RatFunc k) :=
    .of_algebraMap_eq fun c ↦ by rw [hψmap, ψ.commutes]
  let P := Place.adicOfIrreducible (irreducible_X_sub_C ε)
  have hT : P.valuation (algebraMap (LaurentRing k[X] K) (RatFunc k)
      (single 0 Polynomial.X - algebraMap k _ ε)) < 1 := by
    have hsub : ψ (single 0 Polynomial.X - algebraMap k _ ε) = RatFunc.X - RatFunc.C ε := by
      rw [map_sub, hX, ψ.commutes, RatFunc.algebraMap_eq_C]
    rw [hψmap, hsub, P.valuation_lt_one_iff_ord_pos (TauCeti.RatFunc.X_sub_C_ne_zero ε),
      Place.ord_adicOfIrreducible_X_sub_C_self]
    exact one_pos
  obtain ⟨x, hx⟩ := exists_isCenteredAt_familyPoint P
    (Place.degree_adicOfIrreducible_X_sub_C ε) hT fun i ↦ by
      rw [hψmap]
      exact RationalSpecialization.ord_adicOfIrreducible_eq_zero_of_eval_ne_zero (hε i)
  have hle := hx.ker_algebraMap_le
  rw [RingHom.algebraMap_toAlgebra] at hle
  exact ⟨x, hle⟩

/-- On the scheme of common zeros of at most as many Laurent polynomials as variables, the function
`X - ε` is regular at the isolated points of the fibre over `ε`. -/
theorem isRegularAtIsolatedPoints_span_range [Finite ι] (hι : Nat.card ι ≤ Nat.card K)
    (h : ι → LaurentRing k[X] K) (ε : k) :
    (Ideal.span (Set.range h)).IsRegularAtIsolatedPoints (single 0 Polynomial.X) ε := by
  obtain _ | _ := finite_or_infinite K
  swap
  · -- here `Nat.card K = 0`, so there are no equations, and `X - ε ≠ 0` is regular on a domain
    have : IsEmpty ι := Finite.card_eq_zero_iff.mp (by simpa using hι)
    rw [Ideal.isRegularAtIsolatedPoints_iff, Set.range_eq_empty, Ideal.span_empty]
    intro p _ _
    have hne : algebraMap (LaurentRing k[X] K) (Localization.AtPrime p.asIdeal)
        (single 0 Polynomial.X - algebraMap k _ ε) ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff, single_zero_X_sub_algebraMap]
      exact single_ne_zero.mpr (Polynomial.X_sub_C_ne_zero ε)
    rw [Ideal.map_bot, isSMulRegular_quotient_iff_mem_of_smul_mem]
    exact fun x hx ↦ (mul_eq_zero.mp hx).resolve_left hne
  have : IsRegularRing (LaurentRing k[X] K) := isRegularRing
  refine Ideal.isRegularAtIsolatedPoints_span_range h ?_
  refine le_trans ?_ (ringKrullDim_succ_le_of_surjective (specialize (K := K) ε).toRingHom
    (specialize_surjective ε) (r := single 0 (Polynomial.X - Polynomial.C ε))
    (mem_nonZeroDivisors_of_ne_zero (single_ne_zero.mpr (Polynomial.X_sub_C_ne_zero ε)))
    (by simp))
  rw [ringKrullDim_eq_natCard]
  exact_mod_cast Nat.add_le_add_right hι 1

section FiniteVariables
variable [Finite K]

/-- The closed points of the fibre over `ε` are the points of the torus. -/
theorem exists_familyPoint_eq_of_isMaximal [IsAlgClosed k] {ε : k}
    {p : PrimeSpectrum (LaurentRing k[X] K)} (hp : p.asIdeal.IsMaximal)
    (hε : single 0 Polynomial.X - algebraMap k _ ε ∈ p.asIdeal) : ∃ x, familyPoint ε x = p := by
  have hker : RingHom.ker (specialize (K := K) ε).toRingHom ≤
      p.asIdeal := by
    rwa [ker_specialize, Ideal.span_singleton_le_iff_mem]
  have := Ideal.IsMaximal.map_of_surjective_of_ker_le (specialize_surjective ε) hker
  obtain ⟨x, hx⟩ := exists_eq_torusIdeal_of_isMaximal (p.asIdeal.map
    (specialize (K := K) ε).toRingHom)
  refine ⟨x, PrimeSpectrum.ext ?_⟩
  rw [familyPoint_asIdeal, ← hx, Ideal.comap_map_of_surjective _ (specialize_surjective ε),
    ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

/-- The isolated root count of `h_ε` is the isolated length of the fibre over `ε`. -/
theorem isolatedTorusRootCount_specialize_eq_isolatedFiberLength [IsAlgClosed k]
    (h : ι → LaurentRing k[X] K) (ε : k) :
    isolatedTorusRootCount (fun j ↦ specialize ε (h j)) =
      (Ideal.span (Set.range h)).isolatedFiberLength k (single 0 Polynomial.X) ε := by
  classical
  have : IsNoetherianRing (LaurentRing k[X] K) := Algebra.FiniteType.isNoetherianRing k _
  rw [isolatedTorusRootCount_eq_tsum, Ideal.isolatedFiberLength_eq_sum]
  set J := Ideal.span (Set.range h) ⊔ Ideal.span {single 0 Polynomial.X - algebraMap k _ ε}
  set hS := Ideal.finite_setOf_isMaximal_and_mem_minimalPrimes_sup (Ideal.span (Set.range h))
    (single 0 Polynomial.X) ε
  simp only [torusMultiplicity_specialize]
  rw [tsum_eq_sum (s := hS.toFinset.preimage (familyPoint ε) (familyPoint_injective ε).injOn),
    Finset.sum_preimage (familyPoint ε) hS.toFinset (familyPoint_injective ε).injOn
      (fun p ↦ if J.localMultiplicity p = ⊤ then 0 else J.localMultiplicity p), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hmax, hpJ⟩ := hS.mem_toFinset.mp hp
    have hne := Ideal.localMultiplicity_ne_top_of_mem_minimalPrimes hpJ
    -- the closed points of the fibre are rational, so the residue degrees are `1`
    obtain ⟨x, rfl⟩ := exists_familyPoint_eq_of_isMaximal hmax
      (hpJ.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rw [ite_eq_right hne, finrank_quotient_familyPoint, one_mul, ENat.natCast_toNat hne]
  · intro p hp hpr
    obtain ⟨hmax, hpJ⟩ := hS.mem_toFinset.mp hp
    exact absurd (exists_familyPoint_eq_of_isMaximal hmax
      (hpJ.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))) hpr
  · intro x hx
    rw [Finset.mem_preimage, hS.mem_toFinset] at hx
    split_ifs with htop
    · rfl
    · refine Ideal.localMultiplicity_eq_zero_iff.mpr fun hle ↦ hx ⟨isMaximal_familyPoint ε x, ?_⟩
      exact Ideal.mem_minimalPrimes_of_localMultiplicity_ne_top hle htop

end FiniteVariables

variable {h : ι → LaurentRing k[X] K}

/-- A common zero of `h_ε` of finite multiplicity is an isolated point of the fibre over `ε`. -/
theorem familyPoint_mem_minimalPrimes_of_torusMultiplicity_ne_top {ε : k} {x : K → kˣ}
    (hx : ∀ j, aeval x (specialize ε (h j)) = 0)
    (htop : torusMultiplicity (fun j ↦ specialize ε (h j)) x ≠ ⊤) :
    (familyPoint ε x).asIdeal ∈ (Ideal.span (Set.range h) ⊔
      Ideal.span {single 0 Polynomial.X - algebraMap k _ ε}).minimalPrimes := by
  refine Ideal.mem_minimalPrimes_of_localMultiplicity_ne_top
    (sup_le (span_range_le_familyPoint_iff.mpr hx) ?_) ?_
  · rw [Ideal.span_singleton_le_iff_mem, mem_familyPoint, single_zero_X_sub_algebraMap]
    simp
  · rwa [← torusMultiplicity_specialize]

/-- If `h_ε` has finitely many zeros, each of them is an isolated point of the fibre over `ε`. -/
theorem familyPoint_mem_minimalPrimes_of_finite [IsAlgClosed k] [Finite K] {ε : k}
    (hfin : {x : K → kˣ | ∀ j, aeval x (specialize ε (h j)) = 0}.Finite) {x : K → kˣ}
    (hx : ∀ j, aeval x (specialize ε (h j)) = 0) :
    (familyPoint ε x).asIdeal ∈ (Ideal.span (Set.range h) ⊔
      Ideal.span {single 0 Polynomial.X - algebraMap k _ ε}).minimalPrimes :=
  familyPoint_mem_minimalPrimes_of_torusMultiplicity_ne_top hx
    (torusMultiplicity_ne_top_of_finite hfin x)

/-- For a system of at most as many equations as variables, a point of finite multiplicity can only
exist in finitely many variables: otherwise there are no equations, and every point of the torus has
infinite multiplicity. -/
private theorem finite_of_torusMultiplicity_ne_top [Finite ι] (hι : Nat.card ι ≤ Nat.card K)
    {f : ι → LaurentRing k K} {x : K → kˣ} (hx : torusMultiplicity f x ≠ ⊤) : Finite K := by
  by_contra hK
  rw [not_finite_iff_infinite] at hK
  have : IsEmpty ι := Finite.card_eq_zero_iff.mp (by simpa using hι)
  exact hx (torusMultiplicity_eq_top_of_isEmpty f x)

variable [IsAlgClosed k] [Finite ι]

/-- **The isolated root count in a one-parameter family is generically constant, and drops on the
exceptional fibres.** For a system `h` of at most as many Laurent polynomials as variables with
coefficients in `k[X]`, there is a number `N` such that every specialization `h_ε` has at most `N`
isolated common zeros on the torus, counted with multiplicity, and all but finitely many of them
have exactly `N`. -/
theorem exists_isolatedTorusRootCount_specialize_le_and_finite (hι : Nat.card ι ≤ Nat.card K)
    (h : ι → LaurentRing k[X] K) :
    ∃ N : ℕ, (∀ ε, isolatedTorusRootCount (fun j ↦ specialize ε (h j)) ≤ N) ∧
      {ε | isolatedTorusRootCount (fun j ↦ specialize ε (h j)) ≠ N}.Finite := by
  obtain _ | _ := finite_or_infinite K
  swap
  · -- there are no equations, and every point of the torus has infinite multiplicity
    have : IsEmpty ι := Finite.card_eq_zero_iff.mp (by simpa using hι)
    exact ⟨0, by simp [isolatedTorusRootCount_def, torusMultiplicity_eq_top_of_isEmpty]⟩
  refine ⟨(Ideal.span (Set.range h)).horizontalDegree k (single 0 Polynomial.X), fun ε ↦ ?_, ?_⟩
  · rw [isolatedTorusRootCount_specialize_eq_isolatedFiberLength]
    exact_mod_cast Ideal.isolatedFiberLength_le_horizontalDegree
      (isRegularAtIsolatedPoints_span_range hι h ε)
  · simpa only [isolatedTorusRootCount_specialize_eq_isolatedFiberLength, Ne, Nat.cast_inj] using
      Ideal.finite_setOf_isolatedFiberLength_ne (Ideal.span (Set.range h)) (single 0 Polynomial.X)

/-- **No zeros are gained if none escape.** Let `h` be a system of at most as many Laurent
polynomials as variables with coefficients in `k[X]`. Suppose that every branch killing `h`, on
which the parameter has positive order, has weight `0`, that is, converges in the torus. Then no
specialization `h_ε` has more isolated common zeros than `h_0` has common zeros, counted with
multiplicity. If `h_0` has a common zero that is not isolated, the count for `h_0` is `⊤`.
(Mondal, Proposition C.9 (3), for `h_0` with finitely many common zeros.) -/
theorem isolatedTorusRootCount_le_of_branchWeight_eq_zero (hι : Nat.card ι ≤ Nat.card K)
    (hbranch : ∀ φ : LaurentRing k[X] K →ₐ[k] LaurentSeries k, (∀ j, φ (h j) = 0) →
      0 < (φ (single 0 Polynomial.X)).order → branchWeight φ = 0) (ε : k) :
    isolatedTorusRootCount (fun j ↦ specialize ε (h j)) ≤
      torusRootCount fun j ↦ specialize 0 (h j) := by
  -- if `h_0` has a zero of infinite multiplicity, there is nothing to prove
  by_cases htop : ∃ x, torusMultiplicity (fun j ↦ specialize 0 (h j)) x = ⊤
  · obtain ⟨x, hx⟩ := htop
    exact le_top.trans_eq (torusRootCount_eq_top_of_torusMultiplicity_eq_top hx).symm
  push Not at htop
  have : Finite K := finite_of_torusMultiplicity_ne_top hι (htop 1)
  rw [← isolatedTorusRootCount_eq_torusRootCount htop,
    isolatedTorusRootCount_specialize_eq_isolatedFiberLength,
    isolatedTorusRootCount_specialize_eq_isolatedFiberLength,
    (Ideal.isolatedFiberLength_eq_horizontalDegree_iff
      (isRegularAtIsolatedPoints_span_range hι h 0)).mpr fun q hq P hP ↦ ?_]
  · exact_mod_cast Ideal.isolatedFiberLength_le_horizontalDegree
      (isRegularAtIsolatedPoints_span_range hι h ε)
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hq.isFunctionField
  obtain ⟨s, hs⟩ := P.ord_surjective 1
  have hT := hP.ord_pos
  -- the Laurent expansion at `P` is a branch killing the family, so it has weight zero
  have hw := hbranch ((P.laurentSeriesExpansion hdeg hs).comp (IsScalarTower.toAlgHom k _ _))
    (fun j ↦ by
      have hj : h j ∈ q.asIdeal := hq.mem_minimalPrimes.1.2 (Ideal.subset_span ⟨j, rfl⟩)
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
        IsScalarTower.algebraMap_apply _ (LaurentRing k[X] K ⧸ q.asIdeal),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero, map_zero])
    (by
      rw [AlgHom.comp_apply, Place.order_laurentSeriesExpansion, IsScalarTower.toAlgHom_apply]
      rwa [map_zero, sub_zero] at hT)
  obtain ⟨x, hx⟩ := exists_isCenteredAt_familyPoint P hdeg
    ((P.valuation_lt_one_iff_ord_pos (hq.transcendental_algebraMap_sub 0).ne_zero).mpr hT)
    fun i ↦ by simpa using congrFun hw i
  exact hP.not_isCenteredAt _ (isMaximal_familyPoint 0 x)
    (familyPoint_mem_minimalPrimes_of_torusMultiplicity_ne_top (span_range_le_familyPoint_iff.mp
      (hq.mem_minimalPrimes.1.2.trans hx.le_of_isScalarTower_quotient)) (htop x)) hx

/-- **Zeros escaping to infinity are lost.** Let `h` be a system of at most as many Laurent
polynomials as variables with coefficients in `k[X]`, and let `ψ` be a rational section of its
common zeros: a `k`-algebra map to `k(X)` that sends the parameter to `X` and kills every `h j`.
Suppose that some coordinate `ψ xᵢ` has a zero or a pole at `0`, and that the closure of the section
passes through a point `x` of the torus over some `ε₁` at which `h_{ε₁}` has finite multiplicity.
Then some specialization `h_ε` has strictly more isolated common zeros than `h_0`, counted with
multiplicity. -/
theorem exists_isolatedTorusRootCount_lt_of_ker_le_familyPoint (hι : Nat.card ι ≤ Nat.card K)
    (ψ : LaurentRing k[X] K →ₐ[k] RatFunc k) (hX : ψ (single 0 Polynomial.X) = RatFunc.X)
    (hψ : ∀ j, ψ (h j) = 0) (hord : ∃ i, ((ψ (X i) : RatFunc k) : LaurentSeries k).order ≠ 0)
    {ε₁ : k} {x : K → kˣ}
    (hx : RingHom.ker (ψ : LaurentRing k[X] K →+* RatFunc k) ≤ (familyPoint ε₁ x).asIdeal)
    (htop : torusMultiplicity (fun j ↦ specialize ε₁ (h j)) x ≠ ⊤) :
    ∃ ε, isolatedTorusRootCount (fun j ↦ specialize 0 (h j)) <
      isolatedTorusRootCount fun j ↦ specialize ε (h j) := by
  have : Finite K := finite_of_torusMultiplicity_ne_top hι htop
  have hI : Ideal.span (Set.range h) ≤ RingHom.ker (ψ : LaurentRing k[X] K →+* RatFunc k) :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ RingHom.mem_ker.mpr (hψ j))
  -- a coordinate or its inverse has a pole at `0` along the section
  obtain ⟨u, hu⟩ : ∃ u, ((ψ u : RatFunc k) : LaurentSeries k).order < 0 := by
    obtain ⟨i, hi⟩ := hord
    obtain hi | hi := hi.lt_or_gt
    · exact ⟨X i, hi⟩
    · refine ⟨((unitX i)⁻¹ : (LaurentRing k[X] K)ˣ), ?_⟩
      rw [map_units_inv, val_unitX, map_inv₀, HahnSeries.order_inv]
      exact neg_neg_of_pos hi
  have : IsNoetherianRing (LaurentRing k[X] K) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨q, hq, P, hP⟩ := (Ideal.span (Set.range h)).exists_isLostZero_of_ratFunc ψ hI hX
    (familyPoint_mem_minimalPrimes_of_torusMultiplicity_ne_top
      (span_range_le_familyPoint_iff.mp (hI.trans hx)) htop) hx hu
  have hlt : (Ideal.span (Set.range h)).isolatedFiberLength k (single 0 Polynomial.X) 0 <
      (Ideal.span (Set.range h)).horizontalDegree k (single 0 Polynomial.X) :=
    have hreg := isRegularAtIsolatedPoints_span_range hι h 0
    lt_of_le_of_ne (Ideal.isolatedFiberLength_le_horizontalDegree hreg) fun heq ↦
      (Ideal.isolatedFiberLength_eq_horizontalDegree_iff hreg).mp heq q hq P hP
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨ε, hε⟩ := (Ideal.finite_setOf_isolatedFiberLength_ne (k := k)
    (Ideal.span (Set.range h)) (single 0 Polynomial.X)).exists_notMem
  refine ⟨ε, ?_⟩
  rw [isolatedTorusRootCount_specialize_eq_isolatedFiberLength,
    isolatedTorusRootCount_specialize_eq_isolatedFiberLength, not_not.mp hε]
  exact_mod_cast hlt

/-- **Zeros escaping to infinity are lost**, for a section through a fibre with finitely many zeros.
Let `h` be a system of at most as many Laurent polynomials as variables with coefficients in `k[X]`,
and let `ψ` be a rational section of its common zeros: a `k`-algebra map to `k(X)` that sends the
parameter to `X` and kills every `h j`. Suppose that some coordinate `ψ xᵢ` has a zero or a pole at
`0`, and that at some `ε₁` all coordinates of `ψ` have nonzero values while `h_{ε₁}` has finitely
many common zeros. Then some specialization `h_ε` has strictly more isolated common zeros than
`h_0`, counted with multiplicity. (Mondal, Proposition C.9 (4).) -/
theorem exists_isolatedTorusRootCount_lt_of_ratFunc (hι : Nat.card ι ≤ Nat.card K)
    (ψ : LaurentRing k[X] K →ₐ[k] RatFunc k) (hX : ψ (single 0 Polynomial.X) = RatFunc.X)
    (hψ : ∀ j, ψ (h j) = 0) (hord : ∃ i, ((ψ (X i) : RatFunc k) : LaurentSeries k).order ≠ 0)
    {ε₁ : k} (hε₁ : ∀ i, RatFunc.eval (RingHom.id k) ε₁ (ψ (X i)) ≠ 0)
    (hfin : {x : K → kˣ | ∀ j, aeval x (specialize ε₁ (h j)) = 0}.Finite) :
    ∃ ε, isolatedTorusRootCount (fun j ↦ specialize 0 (h j)) <
      isolatedTorusRootCount fun j ↦ specialize ε (h j) := by
  have : Finite K := by
    -- otherwise there are no equations, so every point of the infinite torus is a zero of `h_{ε₁}`
    by_contra hK
    rw [not_finite_iff_infinite] at hK
    have : IsEmpty ι := Finite.card_eq_zero_iff.mp (by simpa using hι)
    have : Infinite k := IsAlgClosed.instInfinite
    exact Set.infinite_univ (α := K → kˣ) (by simpa using hfin)
  obtain ⟨x, hx⟩ := ψ.exists_ker_le_familyPoint hX hε₁
  exact exists_isolatedTorusRootCount_lt_of_ker_le_familyPoint hι ψ hX hψ hord hx
    (torusMultiplicity_ne_top_of_finite hfin x)

end TauCeti.LaurentRing
