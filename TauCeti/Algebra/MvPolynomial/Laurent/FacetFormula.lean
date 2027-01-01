/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.MvPolynomial.Laurent.PlaceWeight
public import TauCeti.Algebra.MvPolynomial.Laurent.TorusMultiplicity
import TauCeti.Algebra.MvPolynomial.Laurent.KrullDimension
import TauCeti.Algebra.MvPolynomial.Laurent.Zeros
import TauCeti.Algebra.Regular.SMul
import TauCeti.FieldTheory.FunctionField.AffineModel.OrderOfVanishing
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.Intersection.Proper
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Root counts of Laurent systems and the ends of a curve

Let `k` be algebraically closed and let `f` be a system of at most as many Laurent polynomials as
variables that satisfies Bernstein's non-degeneracy condition. The equations other than `f i` cut
out a subscheme of the torus whose components through the common zeros of `f` are curves. The
common zeros of `f`, counted with multiplicity, are the zeros of `f i` on these curves, and since a
rational function on a complete curve has as many zeros as poles, they can be counted at the points
at infinity of the curves instead. The non-degeneracy condition determines the order of `f i` there
from the exponents of `f i` alone: at a point at infinity of weight `ν` it is
`minWeight ν (supp (f i))`.

The result is `TauCeti.LaurentRing.toNat_torusRootCount_eq_neg_finsum_curveEndDegree`:

`∑_x [f]_x = -∑_{ν primitive} minWeight ν (supp (f i)) · N_ν`,

where `N_ν = TauCeti.LaurentRing.curveEndDegree I ν`, for `I` the ideal of the other equations,
counts the points at infinity of the curves in the direction `ν`, with multiplicity.

For example, for `f = (x - 2, y - 3)` and `f i = x - 2` the curve is the line `y = 3`, with one end
in each of the directions `(1, 0)` and `(-1, 0)`; the least weights of the exponents of `x - 2` are
`0` and `-1`, and the formula gives the single common zero.

## Main definitions

* `TauCeti.LaurentRing.curveEndDegree I ν`: the number of ends in the direction `ν` of the
  one-dimensional components of the zero scheme of `I`, counted with multiplicity.

## Main results

* `TauCeti.LaurentRing.finite_setOf_isPrimitive_and_curveEndDegree_ne_zero`: there are ends in only
  finitely many primitive directions.
* `TauCeti.LaurentRing.toNat_torusRootCount_eq_neg_finsum_curveEndDegree`: the displayed formula.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition 3.20 and Corollary 3.21, with Theorem C.5 and Corollary C.6 for multiplicities as sums
  of orders.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {k K : Type*} [Field k]

/-- The **degree of the ends of a curve** in the direction of an integer vector `ν`: for an ideal
`I` of the Laurent ring, the sum over the one-dimensional components `V(q)` of `V(I)` of the
multiplicity of the component, the length of the local ring of `V(I)` at its generic point, times
the number `TauCeti.LaurentRing.endDegree` of places of its function field with weight in the
direction `ν`. Components of other dimensions are left out. -/
noncomputable def curveEndDegree (I : Ideal (LaurentRing k K)) (ν : K → ℤ) : ℕ :=
  ∑ᶠ (q : PrimeSpectrum (LaurentRing k K))
    (_ : q.asIdeal ∈ I.minimalPrimes ∧ ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1),
    (Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
      I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat *
    endDegree (IsScalarTower.toAlgHom k (LaurentRing k K)
      (FractionRing (LaurentRing k K ⧸ q.asIdeal))) ν

theorem curveEndDegree_def (I : Ideal (LaurentRing k K)) (ν : K → ℤ) :
    curveEndDegree I ν = ∑ᶠ (q : PrimeSpectrum (LaurentRing k K))
      (_ : q.asIdeal ∈ I.minimalPrimes ∧ ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1),
      (Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
        I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat *
      endDegree (IsScalarTower.toAlgHom k (LaurentRing k K)
        (FractionRing (LaurentRing k K ⧸ q.asIdeal))) ν :=
  (rfl)

/-- A Laurent polynomial in `q` restricts to the zero function on `V(q)`. -/
private theorem toAlgHom_fractionRing_eq_zero {q : Ideal (LaurentRing k K)} {g : LaurentRing k K}
    (hg : g ∈ q) :
    IsScalarTower.toAlgHom k (LaurentRing k K) (FractionRing (LaurentRing k K ⧸ q)) g = 0 := by
  rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_apply _ (LaurentRing k K ⧸ q),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hg, map_zero]

/-- `V(I)` has finitely many one-dimensional components. -/
private theorem finite_setOf_mem_minimalPrimes [Finite K] (I : Ideal (LaurentRing k K)) :
    {q : PrimeSpectrum (LaurentRing k K) | q.asIdeal ∈ I.minimalPrimes ∧
      ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1}.Finite := by
  have : IsNoetherianRing (LaurentRing k K) := Algebra.FiniteType.isNoetherianRing k _
  exact (I.finite_minimalPrimes_of_isNoetherianRing.preimage
    fun _ _ _ _ ↦ PrimeSpectrum.ext).subset fun _ h ↦ h.1

/-- The function field of a one-dimensional component is an algebraic function field. -/
private theorem isFunctionField_fractionRing [Finite K] {q : Ideal (LaurentRing k K)} [q.IsPrime]
    (hq : ringKrullDim (LaurentRing k K ⧸ q) = 1) :
    IsFunctionField k (FractionRing (LaurentRing k K ⧸ q)) := by
  have : Algebra.EssFiniteType (LaurentRing k K ⧸ q) (FractionRing (LaurentRing k K ⧸ q)) :=
    .of_isLocalization _ (nonZeroDivisors _)
  have : Algebra.EssFiniteType k (FractionRing (LaurentRing k K ⧸ q)) :=
    .comp k (LaurentRing k K ⧸ q) _
  rw [isFunctionField_iff_trdeg_eq_one, ← Cardinal.toNat_eq_one]
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing k _
    (FractionRing (LaurentRing k K ⧸ q))] at hq
  exact_mod_cast hq

section Centre

variable {F : Type*} [Field F] [Algebra k F] {φ : LaurentRing k K →ₐ[k] F} {P : Place k F}

/-- A place is centred at a point `x` of the torus, in the sense that the value of `φ f` there is
`f(x)` for all `f`, if and only if its valuation is at most `1` on the Laurent ring and less than
`1` on the ideal of `x`. -/
private theorem forall_valuation_apply_sub_lt_one_iff {x : K → kˣ} :
    (∀ f, P.valuation (φ f - algebraMap k F (aeval x f)) < 1) ↔
      ∀ f, P.valuation (φ f) ≤ 1 ∧ (f ∈ torusIdeal x → P.valuation (φ f) < 1) := by
  refine ⟨fun h f ↦ ⟨?_, fun hf ↦ ?_⟩, fun h f ↦ ?_⟩
  · rw [← P.mem_integers_iff, ← sub_add_cancel (φ f) (algebraMap k F (aeval x f))]
    exact add_mem (P.mem_integers_iff.2 (h f).le) (P.algebraMap_mem_integers _)
  · simpa [mem_torusIdeal.1 hf] using h f
  · rw [← φ.commutes, ← map_sub]
    exact (h _).2 (by simp)

/-- The zeros of `φ g` at the places centred at the members of a finite set `Z` of points of the
torus are all its zeros and poles at places of weight `0`, if `Z` contains the zeros of `g` among
the points of the curve of `φ`. -/
private theorem sum_finsum_ord_eq [IsAlgClosed k] (hF : IsFunctionField k F)
    {g : LaurentRing k K} {Z : Finset (K → kˣ)}
    (hZ : ∀ x, (∀ f, φ f = 0 → aeval x f = 0) → aeval x g = 0 → x ∈ Z) :
    ∑ x ∈ Z, ∑ᶠ (P : Place k F) (_ : ∀ f, P.valuation (φ f) ≤ 1 ∧
        (f ∈ torusIdeal x → P.valuation (φ f) < 1)), P.ord (φ g) =
      ∑ᶠ (P : Place k F) (_ : placeWeight φ P = 0), (P.degree : ℤ) * P.ord (φ g) := by
  classical
  simp only [← forall_valuation_apply_sub_lt_one_iff, finsum_eq_if]
  rw [← finsum_sum_comm]
  swap
  · exact fun x _ ↦ (Place.finite_setOf_ord_ne_zero hF (φ g)).subset fun P hP ↦
      (ite_ne_right_iff.1 hP).2
  refine finsum_congr fun P ↦ ?_
  rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, one_mul]
  split_ifs with hw
  · -- `P` is centred at a single point `x`, which is a zero of `g` if `P` is
    obtain ⟨x, hx, huniq⟩ := existsUnique_forall_valuation_apply_sub_lt_one φ
      (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hw
    rw [Finset.sum_eq_single x (fun y _ hy ↦ ite_eq_right fun h ↦ hy (huniq y h)) fun hxZ ↦ ?_,
      ite_eq_left hx]
    rw [ite_eq_left hx]
    by_contra hord
    refine hxZ (hZ x (fun f hf ↦ ?_) (by_contra fun hg ↦ hord ?_))
    · exact P.eq_of_valuation_sub_lt_one (hx f) (by simp [hf])
    · exact P.ord_eq_zero_of_valuation_sub_algebraMap_lt_one (Units.mk0 _ hg) (hx g)
  · refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦ hw ?_
    exact (placeWeight_eq_zero_iff φ P).2 fun f ↦
      P.mem_integers_iff.2 (forall_valuation_apply_sub_lt_one_iff.1 hx f).1

end Centre

section Component

variable {ι : Type*} [Finite ι] {f : ι → LaurentRing k K} {i : ι} {x : K → kˣ}

omit [Finite ι] in
/-- The ideal of the system is that of the equations other than `f i` plus `(f i)`. -/
private theorem span_range_eq_sup (f : ι → LaurentRing k K) (i : ι) :
    Ideal.span (Set.range f) = Ideal.span (f '' {i}ᶜ) ⊔ Ideal.span {f i} := by
  rw [← Ideal.span_union, ← Set.image_singleton, ← Set.image_union, Set.compl_union_self,
    Set.image_univ]

/-- If `x` is an isolated common zero of the system `f`, every component through `x` of the zero set
of the equations other than `f i` is a curve. -/
private theorem ringKrullDim_quotient_eq_one [Finite K] (hι : Nat.card ι ≤ Nat.card K)
    (hx : torusIdeal x ∈ (Ideal.span (Set.range f)).minimalPrimes) {q : Ideal (LaurentRing k K)}
    (hq : q ∈ (Ideal.span (f '' {i}ᶜ)).minimalPrimes) (hqx : q ≤ torusIdeal x) :
    ringKrullDim (LaurentRing k K ⧸ q) = 1 := by
  have : IsNoetherianRing (LaurentRing k K) := Algebra.FiniteType.isNoetherianRing k _
  have := hq.1.1
  rw [span_range_eq_sup f i] at hx
  have hmax : ((torusIdeal x).map (Ideal.Quotient.mk q)).IsMaximal :=
    .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  rw [← height_eq_ringKrullDim_of_isMaximal k ((torusIdeal x).map (Ideal.Quotient.mk q))]
  have hle : ((torusIdeal x).map (Ideal.Quotient.mk q)).height ≤ 1 :=
    Ideal.map_height_le_one_of_mem_minimalPrimes (x := f i)
      ⟨⟨hx.1.1, sup_le hqx (le_sup_right.trans hx.1.2)⟩,
        fun r hr hrx ↦ hx.2 ⟨hr.1, (sup_le_sup_right hq.1.2 _).trans hr.2⟩ hrx⟩
  have hne : ((torusIdeal x).map (Ideal.Quotient.mk q)).height ≠ 0 := by
    intro h0
    -- otherwise `x` is a component of the zero set of fewer equations than variables
    have hbot := Ideal.height_eq_zero_iff_eq_bot.1 h0
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hbot
    have h := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.toFinite _)
      (hqx.antisymm hbot ▸ hq)
    rw [height_eq_natCard_of_isMaximal] at h
    have h1 := Set.ncard_image_le (f := f) (Set.toFinite ({i}ᶜ : Set ι))
    have h2 := Set.ncard_add_ncard_compl ({i} : Set ι)
    rw [Set.ncard_singleton] at h2
    have h3 : Nat.card K ≤ (f '' {i}ᶜ).ncard := by exact_mod_cast h
    omega
  have : ((torusIdeal x).map (Ideal.Quotient.mk q)).height = 1 :=
    le_antisymm hle (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne))
  rw [this]
  rfl

/-- At a common zero of finite multiplicity, `f i` is a nonzerodivisor modulo the other
equations. -/
private theorem isSMulRegular_algebraMap [Finite K] (hι : Nat.card ι ≤ Nat.card K)
    (hx : torusMultiplicity f x ≠ ⊤) (i : ι) :
    IsSMulRegular (Localization.AtPrime (torusIdeal x) ⧸
        (Ideal.span (f '' {i}ᶜ)).map (algebraMap _ (Localization.AtPrime (torusIdeal x))))
      (algebraMap _ (Localization.AtPrime (torusIdeal x)) (f i)) := by
  set R := Localization.AtPrime (torusIdeal x)
  set r : ({i}ᶜ : Set ι) → R := fun j ↦ algebraMap _ R (f j)
  have hr : (Ideal.span (f '' {i}ᶜ)).map (algebraMap _ R) = Ideal.span (Set.range r) := by
    rw [Ideal.map_span, Set.image_image, Set.image_eq_range]
  have hdim : ((Nat.card ({i}ᶜ : Set ι) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
    have h2 := Set.ncard_add_ncard_compl ({i} : Set ι)
    rw [Set.ncard_singleton, add_comm, ← Nat.card_coe_set_eq] at h2
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (torusIdeal x),
      height_eq_natCard_of_isMaximal, h2]
    exact_mod_cast hι
  rw [torusMultiplicity_def, span_range_eq_sup f i, Ideal.map_sup, hr, Ideal.map_span,
    Set.image_singleton] at hx
  have h := (IsRegularLocalRing.isCohenMacaulay (R := R)).mk_mem_nonZeroDivisors_of_length_ne_top
    r hdim hx
  rwa [← Ideal.Quotient.algebraMap_eq, ← isSMulRegular_iff_mem_nonZeroDivisors,
    isSMulRegular_algebraMap_iff, ← hr] at h

/-- **Multiplicities as orders.** The multiplicity of an isolated common zero `x` of `f` is the sum
of the orders of `f i` at the places centred at `x` of the one-dimensional components of the zero
scheme of the other equations, weighted by the multiplicities of the components. -/
private theorem toNat_torusMultiplicity_eq_sum [IsAlgClosed k] [Finite K]
    (hι : Nat.card ι ≤ Nat.card K) (hx : torusIdeal x ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (i : ι) :
    ((torusMultiplicity f x).toNat : ℤ) =
      ∑ q ∈ (finite_setOf_mem_minimalPrimes (Ideal.span (f '' {i}ᶜ))).toFinset,
        ((Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
          (Ideal.span (f '' {i}ᶜ)).map
            (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (LaurentRing k K ⧸ q.asIdeal)))
          (_ : ∀ g : LaurentRing k K, P.valuation (IsScalarTower.toAlgHom k (LaurentRing k K)
              (FractionRing (LaurentRing k K ⧸ q.asIdeal)) g) ≤ 1 ∧
            (g ∈ torusIdeal x → P.valuation (IsScalarTower.toAlgHom k (LaurentRing k K)
              (FractionRing (LaurentRing k K ⧸ q.asIdeal)) g) < 1)),
          P.ord (IsScalarTower.toAlgHom k (LaurentRing k K)
            (FractionRing (LaurentRing k K ⧸ q.asIdeal)) (f i)) := by
  have h := (Ideal.length_quotient_eq_finsum_mul_ord (k := k) (Ideal.span (f '' {i}ᶜ))
    (torusIdeal x) (fun q hq hqx ↦ (ringKrullDim_quotient_eq_one hι hx hq hqx).le)
    (isSMulRegular_algebraMap hι (torusMultiplicity_ne_top_of_mem_minimalPrimes hx) i)).2
  rw [← span_range_eq_sup, ← torusMultiplicity_def] at h
  -- restriction to a component is the structure map of the algebra `FractionRing (_ ⧸ q)`
  simp only [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h
  simp only [IsScalarTower.coe_toAlgHom']
  rw [h]
  refine finsum_cond_eq_sum_of_cond_iff _ fun {q} hne ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun hq ↦ ⟨hq.1, ringKrullDim_quotient_eq_one hι hx hq.1 hq.2⟩, fun hq ↦ ⟨hq.1, ?_⟩⟩
  -- a component contributes only if one of its places is centred at `x`
  by_contra hqx
  refine hne (mul_eq_zero_of_right _ <| finsum_eq_zero_of_forall_eq_zero fun P ↦ ?_)
  classical
  rw [finsum_eq_if]
  refine ite_eq_right fun hP ↦ hqx fun g hg ↦ mem_torusIdeal.2 ?_
  have h := forall_valuation_apply_sub_lt_one_iff (φ := IsScalarTower.toAlgHom k (LaurentRing k K)
    (FractionRing (LaurentRing k K ⧸ q.asIdeal))).2 (by simpa using hP) g
  exact P.eq_of_valuation_sub_lt_one h (by simp [toAlgHom_fractionRing_eq_zero hg])

end Component

/-- The zero scheme of an ideal of the Laurent ring in finitely many variables has one-dimensional
components with ends in only finitely many primitive directions. -/
theorem finite_setOf_isPrimitive_and_curveEndDegree_ne_zero [Finite K]
    (I : Ideal (LaurentRing k K)) : {ν | IsPrimitive ν ∧ curveEndDegree I ν ≠ 0}.Finite := by
  have hfin := finite_setOf_mem_minimalPrimes I
  refine (hfin.biUnion fun q hq ↦ finite_setOf_isPrimitive_and_endDegree_ne_zero
    (isFunctionField_fractionRing hq.2) (IsScalarTower.toAlgHom k (LaurentRing k K)
      (FractionRing (LaurentRing k K ⧸ q.asIdeal)))).subset fun ν ⟨hν, h⟩ ↦ ?_
  rw [curveEndDegree_def] at h
  obtain ⟨q, hq, h⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := {q | _}) h
  exact Set.mem_biUnion hq ⟨hν, right_ne_zero_of_mul h⟩

/-- A sum over the primitive directions, weighted by the degrees of the ends of `V(I)`, splits into
the sums for the one-dimensional components. -/
private theorem finsum_mul_curveEndDegree [Finite K] (I : Ideal (LaurentRing k K))
    (m : (K → ℤ) → ℤ) :
    ∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), m ν * (curveEndDegree I ν : ℤ) =
      ∑ q ∈ (finite_setOf_mem_minimalPrimes I).toFinset,
        ((Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
          I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat : ℤ) *
        ∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), m ν * (endDegree (IsScalarTower.toAlgHom k
          (LaurentRing k K) (FractionRing (LaurentRing k K ⧸ q.asIdeal))) ν : ℤ) := by
  classical
  have hcomp := finite_setOf_mem_minimalPrimes I
  have hdeg (ν : K → ℤ) : curveEndDegree I ν = ∑ q ∈ hcomp.toFinset, _ :=
    (curveEndDegree_def I ν).trans <|
      finsum_cond_eq_sum_of_cond_iff _ fun _ ↦ hcomp.mem_toFinset.symm
  simp only [finsum_eq_if, mul_finsum, hdeg]
  rw [← finsum_sum_comm]
  · refine finsum_congr fun ν ↦ ?_
    split_ifs with h
    · rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
    · simp
  · intro q hq
    refine (finite_setOf_isPrimitive_and_endDegree_ne_zero
      (isFunctionField_fractionRing (hcomp.mem_toFinset.1 hq).2) (IsScalarTower.toAlgHom k
        (LaurentRing k K) (FractionRing (LaurentRing k K ⧸ q.asIdeal)))).subset fun ν h ↦ ?_
    rw [Function.mem_support, mul_ite, mul_zero, ite_ne_right_iff] at h
    exact ⟨h.1, by exact_mod_cast right_ne_zero_of_mul (right_ne_zero_of_mul h.2)⟩

/-- **Root counts from the ends of a curve.** Let `k` be algebraically closed and let `f` be a
system of at most as many Laurent polynomials as variables that satisfies Bernstein's non-degeneracy
condition. Then its number of common zeros on the torus, counted with multiplicity, is
`-∑_ν minWeight ν (supp (f i)) · N_ν`, where `ν` runs over the primitive integer vectors and `N_ν`
is the degree of the ends in the direction `ν` of the curve cut out by the equations other than
`f i`. The root count is finite by non-degeneracy, so `ENat.toNat` loses nothing. -/
theorem toNat_torusRootCount_eq_neg_finsum_curveEndDegree [IsAlgClosed k] {ι : Type*} [Finite ι]
    (hι : Nat.card ι ≤ Nat.card K) {f : ι → LaurentRing k K} (hf : IsBKKNondegenerate f) (i : ι) :
    ((torusRootCount f).toNat : ℤ) =
      -∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), minWeight ν (f i).coeff.support *
        (curveEndDegree (Ideal.span (f '' {i}ᶜ)) ν : ℤ) := by
  have : Nonempty ι := ⟨i⟩
  have : Finite K := Nat.finite_of_card_ne_zero (Nat.card_pos.trans_le hι).ne'
  have hfin := hf.finite_setOf_aeval_eq_zero
  set I := Ideal.span (f '' {i}ᶜ)
  have hcomp := finite_setOf_mem_minimalPrimes I
  let φ (q : PrimeSpectrum (LaurentRing k K)) := IsScalarTower.toAlgHom k (LaurentRing k K)
    (FractionRing (LaurentRing k K ⧸ q.asIdeal))
  -- the formula on each component of the curve cut out by the other equations
  have hcurve {q : PrimeSpectrum (LaurentRing k K)} (hq : q ∈ hcomp.toFinset) :
      ∑ x ∈ hfin.toFinset, ∑ᶠ (P : Place k (FractionRing (LaurentRing k K ⧸ q.asIdeal)))
          (_ : ∀ g, P.valuation (φ q g) ≤ 1 ∧ (g ∈ torusIdeal x → P.valuation (φ q g) < 1)),
          P.ord (φ q (f i)) =
        -∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν),
          minWeight ν (f i).coeff.support * (endDegree (φ q) ν : ℤ) := by
    rw [hcomp.mem_toFinset] at hq
    have hF := isFunctionField_fractionRing hq.2
    have hker (j : ι) (hj : j ≠ i) : φ q (f j) = 0 :=
      toAlgHom_fractionRing_eq_zero (hq.1.1.2 (Ideal.subset_span ⟨j, hj, rfl⟩))
    rw [sum_finsum_ord_eq hF fun x hx hxi ↦ ?_]
    · exact finsum_degree_mul_ord_eq_neg_finsum_endDegree hF (φ q) fun P hP ↦
        hf.ord_apply_eq_minWeight hker (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hP
    · rw [hfin.mem_toFinset]
      intro j
      by_cases hj : j = i
      · exact hj ▸ hxi
      · exact hx _ (hker j hj)
  rw [torusRootCount_eq_sum_of_finite hfin,
    ENat.toNat_sum fun x _ ↦ torusMultiplicity_ne_top_of_finite hfin x, Nat.cast_sum,
    Finset.sum_congr rfl fun x hx ↦ toNat_torusMultiplicity_eq_sum hι
      (torusIdeal_mem_minimalPrimes hfin (hfin.mem_toFinset.1 hx)) i, Finset.sum_comm,
    finsum_mul_curveEndDegree, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [← Finset.mul_sum, hcurve hq, mul_neg]

end TauCeti.LaurentRing
