/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.MvPolynomial.Laurent.PlaceWeight
public import TauCeti.Algebra.MvPolynomial.Laurent.TorusMultiplicity
import TauCeti.Algebra.MvPolynomial.Laurent.Zeros
import TauCeti.FieldTheory.FunctionField.AffineModel.OrderOfVanishing
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.ResidueField
import TauCeti.LinearAlgebra.Span.Complement
import TauCeti.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Ideal.Quotient.FractionRing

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

where `N_ν = Ideal.curveEndDegree I ν`, for `I` the ideal of the other equations, counts the points
at infinity in the direction `ν` of the one-dimensional components of `V(I)`, with multiplicity.

For example, over `ℂ`, for `f = (x - 2, y - 3)` and `f i = x - 2` the curve is the line `y = 3`,
with one end in each of the directions `(1, 0)` and `(-1, 0)`; the least weights of the exponents of
`x - 2` are `0` and `-1`, and the formula gives the single common zero.

## Main definitions

* `Ideal.curveEndDegree I ν`: the number of ends in the direction `ν` of the one-dimensional
  components of the zero scheme of `I`, counted with multiplicity.

## Main results

* `Ideal.curveEndDegree_eq_sum_of_finite`: `curveEndDegree` as a finite sum over the components.
* `Ideal.finite_setOf_isPrimitive_and_curveEndDegree_ne_zero`: in finitely many variables, there are
  ends in only finitely many primitive directions.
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
the number `AlgHom.endDegree` of places of its function field with weight in the direction `ν`.
Components of other dimensions are left out. -/
noncomputable def _root_.Ideal.curveEndDegree (I : Ideal (LaurentRing k K)) (ν : K → ℤ) : ℕ :=
  ∑ᶠ (q : PrimeSpectrum (LaurentRing k K))
    (_ : q.asIdeal ∈ I.minimalPrimes ∧ ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1),
    (Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
      I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat *
    (IsScalarTower.toAlgHom k (LaurentRing k K)
      (FractionRing (LaurentRing k K ⧸ q.asIdeal))).endDegree ν

theorem _root_.Ideal.curveEndDegree_def (I : Ideal (LaurentRing k K)) (ν : K → ℤ) :
    I.curveEndDegree ν = ∑ᶠ (q : PrimeSpectrum (LaurentRing k K))
      (_ : q.asIdeal ∈ I.minimalPrimes ∧ ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1),
      (Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
        I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat *
      (IsScalarTower.toAlgHom k (LaurentRing k K)
        (FractionRing (LaurentRing k K ⧸ q.asIdeal))).endDegree ν :=
  (rfl)

/-- The degree of the ends of a curve as a finite sum over the one-dimensional components of `V(I)`.
In finitely many variables, the finiteness of their number is a case of
`Ideal.finite_setOf_asIdeal_mem_minimalPrimes`. -/
theorem _root_.Ideal.curveEndDegree_eq_sum_of_finite {I : Ideal (LaurentRing k K)}
    (hI : {q : PrimeSpectrum (LaurentRing k K) | q.asIdeal ∈ I.minimalPrimes ∧
      ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1}.Finite) (ν : K → ℤ) :
    I.curveEndDegree ν = ∑ q ∈ hI.toFinset,
      (Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
        I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat *
      (IsScalarTower.toAlgHom k (LaurentRing k K)
        (FractionRing (LaurentRing k K ⧸ q.asIdeal))).endDegree ν :=
  (I.curveEndDegree_def ν).trans <|
    finsum_cond_eq_sum_of_cond_iff _ fun _ ↦ hI.mem_toFinset.symm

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
      ∑ᶠ (P : Place k F) (_ : φ.placeWeight P = 0), (P.degree : ℤ) * P.ord (φ g) := by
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
    obtain ⟨x, hx, huniq⟩ := φ.existsUnique_forall_valuation_apply_sub_lt_one
      (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hw
    rw [Finset.sum_eq_single x (fun y _ hy ↦ ite_eq_right fun h ↦ hy (huniq y h)) fun hxZ ↦ ?_,
      ite_eq_left hx]
    rw [ite_eq_left hx]
    by_contra hord
    refine hxZ (hZ x (fun f hf ↦ ?_) (by_contra fun hg ↦ hord ?_))
    · exact P.eq_of_valuation_sub_lt_one (hx f) (by simp [hf])
    · exact P.ord_eq_zero_of_valuation_sub_algebraMap_lt_one (Units.mk0 _ hg) (hx g)
  · refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦ hw ?_
    exact (φ.placeWeight_eq_zero_iff P).2 fun f ↦
      P.mem_integers_iff.2 (forall_valuation_apply_sub_lt_one_iff.1 hx f).1

end Centre

section Component

variable {ι : Type*} [Finite ι] {f : ι → LaurentRing k K} {i : ι} {x : K → kˣ}

/-- **Multiplicities as orders.** The multiplicity of an isolated common zero `x` of `f` is the sum
of the orders of `f i` at the places centred at `x` of the one-dimensional components of the zero
scheme of the other equations, weighted by the multiplicities of the components. -/
private theorem toNat_torusMultiplicity_eq_sum [IsAlgClosed k]
    (hι : Nat.card ι ≤ Nat.card K) (hx : torusIdeal x ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (i : ι)
    (hI : {q : PrimeSpectrum (LaurentRing k K) |
      q.asIdeal ∈ (Ideal.span (f '' {i}ᶜ)).minimalPrimes ∧
        ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1}.Finite) :
    ((torusMultiplicity f x).toNat : ℤ) =
      ∑ q ∈ hI.toFinset,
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
  have : Finite K :=
    Nat.finite_of_card_ne_zero ((Nat.card_pos_iff.2 ⟨⟨i⟩, inferInstance⟩).trans_le hι).ne'
  have h := (Ideal.length_quotient_eq_finsum_mul_ord (k := k) (Ideal.span (f '' {i}ᶜ))
    (torusIdeal x) (fun q hq hqx ↦
      (ringKrullDim_quotient_eq_one_of_le_torusIdeal hι hx hq hqx).le)
    (isSMulRegular_algebraMap_of_torusMultiplicity_ne_top hι
      (torusMultiplicity_ne_top_of_mem_minimalPrimes hx) i)).2
  have hspan : Ideal.span (Set.range f) = Ideal.span (f '' {i}ᶜ) ⊔ Ideal.span {f i} := by
    rw [sup_comm, ← Set.image_singleton]
    exact (Submodule.span_image_sup_span_image_compl f {i}).symm
  rw [← hspan, ← torusMultiplicity_def] at h
  -- restriction to a component is the structure map of the algebra `FractionRing (_ ⧸ q)`
  simp only [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h
  simp only [IsScalarTower.coe_toAlgHom']
  rw [h]
  refine finsum_cond_eq_sum_of_cond_iff _ fun {q} hne ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun hq ↦ ⟨hq.1,
    ringKrullDim_quotient_eq_one_of_le_torusIdeal hι hx hq.1 hq.2⟩, fun hq ↦ ⟨hq.1, ?_⟩⟩
  -- a component contributes only if one of its places is centred at `x`
  by_contra hqx
  refine hne (mul_eq_zero_of_right _ <| finsum_eq_zero_of_forall_eq_zero fun P ↦ ?_)
  classical
  rw [finsum_eq_if]
  refine ite_eq_right fun hP ↦ hqx fun g hg ↦ mem_torusIdeal.2 ?_
  have h := forall_valuation_apply_sub_lt_one_iff (φ := IsScalarTower.toAlgHom k (LaurentRing k K)
    (FractionRing (LaurentRing k K ⧸ q.asIdeal))).2 (by simpa using hP) g
  exact P.eq_of_valuation_sub_lt_one h (by
    simp [(Ideal.algebraMap_eq_zero_iff_of_isFractionRing_quotient _).2 hg])

end Component

/-- The zero scheme of an ideal of the Laurent ring in finitely many variables has one-dimensional
components with ends in only finitely many primitive directions. -/
theorem _root_.Ideal.finite_setOf_isPrimitive_and_curveEndDegree_ne_zero [Finite K]
    (I : Ideal (LaurentRing k K)) : {ν | IsPrimitive ν ∧ I.curveEndDegree ν ≠ 0}.Finite := by
  have : IsNoetherianRing (LaurentRing k K) := Algebra.FiniteType.isNoetherianRing k _
  have hI : {q : PrimeSpectrum (LaurentRing k K) | q.asIdeal ∈ I.minimalPrimes ∧
      ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1}.Finite :=
    I.finite_setOf_asIdeal_mem_minimalPrimes.subset fun _ hq ↦ hq.1
  refine (hI.biUnion fun q hq ↦ (IsScalarTower.toAlgHom k (LaurentRing k K)
    (FractionRing (LaurentRing k K ⧸ q.asIdeal))).finite_setOf_isPrimitive_and_endDegree_ne_zero
      ((isFunctionField_iff_ringKrullDim_eq_one (LaurentRing k K ⧸ q.asIdeal)).2 hq.2)).subset
    fun ν ⟨hν, h⟩ ↦ ?_
  rw [I.curveEndDegree_def] at h
  obtain ⟨q, hq, h⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := {q | _}) h
  exact Set.mem_biUnion hq ⟨hν, right_ne_zero_of_mul h⟩

/-- A sum over the primitive directions, weighted by the degrees of the ends of `V(I)`, splits into
the sums for the one-dimensional components. -/
private theorem finsum_mul_curveEndDegree [Finite K] {I : Ideal (LaurentRing k K)}
    (hI : {q : PrimeSpectrum (LaurentRing k K) | q.asIdeal ∈ I.minimalPrimes ∧
      ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1}.Finite) (m : (K → ℤ) → ℤ) :
    ∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), m ν * (I.curveEndDegree ν : ℤ) =
      ∑ q ∈ hI.toFinset,
        ((Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
          I.map (algebraMap _ (Localization.AtPrime q.asIdeal)))).toNat : ℤ) *
        ∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), m ν * ((IsScalarTower.toAlgHom k
          (LaurentRing k K) (FractionRing (LaurentRing k K ⧸ q.asIdeal))).endDegree ν : ℤ) := by
  classical
  simp only [finsum_eq_if, mul_finsum, Ideal.curveEndDegree_eq_sum_of_finite hI]
  rw [← finsum_sum_comm]
  · refine finsum_congr fun ν ↦ ?_
    split_ifs with h
    · rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
    · simp
  · intro q hq
    refine ((IsScalarTower.toAlgHom k (LaurentRing k K)
      (FractionRing (LaurentRing k K ⧸ q.asIdeal))).finite_setOf_isPrimitive_and_endDegree_ne_zero
        ((isFunctionField_iff_ringKrullDim_eq_one (LaurentRing k K ⧸ q.asIdeal)).2
          (hI.mem_toFinset.1 hq).2)).subset fun ν h ↦ ?_
    rw [Function.mem_support, mul_ite, mul_zero, ite_ne_right_iff] at h
    exact ⟨h.1, by exact_mod_cast right_ne_zero_of_mul (right_ne_zero_of_mul h.2)⟩

/-- **Root counts from the ends of a curve.** Let `k` be algebraically closed and let `f` be a
system of at most as many Laurent polynomials as variables that satisfies Bernstein's non-degeneracy
condition. Then its number of common zeros on the torus, counted with multiplicity, is
`-∑_ν minWeight ν (supp (f i)) · N_ν`, where `ν` runs over the primitive integer vectors and `N_ν`
is the degree of the ends in the direction `ν` of the one-dimensional components of the scheme cut
out by the equations other than `f i`, `Ideal.curveEndDegree`. The root count is finite by
non-degeneracy, so `ENat.toNat` loses nothing. -/
theorem toNat_torusRootCount_eq_neg_finsum_curveEndDegree [IsAlgClosed k] {ι : Type*} [Finite ι]
    (hι : Nat.card ι ≤ Nat.card K) {f : ι → LaurentRing k K} (hf : IsBKKNondegenerate f) (i : ι) :
    ((torusRootCount f).toNat : ℤ) =
      -∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), minWeight ν (f i).coeff.support *
        ((Ideal.span (f '' {i}ᶜ)).curveEndDegree ν : ℤ) := by
  have : Finite K :=
    Nat.finite_of_card_ne_zero ((Nat.card_pos_iff.2 ⟨⟨i⟩, inferInstance⟩).trans_le hι).ne'
  have hfin := hf.finite_setOf_aeval_eq_zero
  set I := Ideal.span (f '' {i}ᶜ)
  have : IsNoetherianRing (LaurentRing k K) := Algebra.FiniteType.isNoetherianRing k _
  have hcomp : {q : PrimeSpectrum (LaurentRing k K) | q.asIdeal ∈ I.minimalPrimes ∧
      ringKrullDim (LaurentRing k K ⧸ q.asIdeal) = 1}.Finite :=
    I.finite_setOf_asIdeal_mem_minimalPrimes.subset fun _ hq ↦ hq.1
  let φ (q : PrimeSpectrum (LaurentRing k K)) := IsScalarTower.toAlgHom k (LaurentRing k K)
    (FractionRing (LaurentRing k K ⧸ q.asIdeal))
  -- the formula on each one-dimensional component of the zero scheme of the other equations
  have hcurve {q : PrimeSpectrum (LaurentRing k K)} (hq : q ∈ hcomp.toFinset) :
      ∑ x ∈ hfin.toFinset, ∑ᶠ (P : Place k (FractionRing (LaurentRing k K ⧸ q.asIdeal)))
          (_ : ∀ g, P.valuation (φ q g) ≤ 1 ∧ (g ∈ torusIdeal x → P.valuation (φ q g) < 1)),
          P.ord (φ q (f i)) =
        -∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν),
          minWeight ν (f i).coeff.support * ((φ q).endDegree ν : ℤ) := by
    rw [hcomp.mem_toFinset] at hq
    have hF : IsFunctionField k (FractionRing (LaurentRing k K ⧸ q.asIdeal)) :=
      (isFunctionField_iff_ringKrullDim_eq_one (LaurentRing k K ⧸ q.asIdeal)).2 hq.2
    have hker (j : ι) (hj : j ≠ i) : φ q (f j) = 0 :=
      (Ideal.algebraMap_eq_zero_iff_of_isFractionRing_quotient _).2
        (hq.1.1.2 (Ideal.subset_span ⟨j, hj, rfl⟩))
    rw [sum_finsum_ord_eq hF fun x hx hxi ↦ ?_]
    · exact (φ q).finsum_degree_mul_ord_eq_neg_finsum_endDegree hF fun P hP ↦
        hf.ord_apply_eq_minWeight hker (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hP
    · rw [hfin.mem_toFinset]
      intro j
      by_cases hj : j = i
      · exact hj ▸ hxi
      · exact hx _ (hker j hj)
  rw [torusRootCount_eq_sum_of_finite hfin,
    ENat.toNat_sum fun x _ ↦ torusMultiplicity_ne_top_of_finite hfin x, Nat.cast_sum,
    Finset.sum_congr rfl fun x hx ↦ toNat_torusMultiplicity_eq_sum hι
      (torusIdeal_mem_minimalPrimes hfin (hfin.mem_toFinset.1 hx)) i hcomp, Finset.sum_comm,
    finsum_mul_curveEndDegree hcomp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [← Finset.mul_sum, hcurve hq, mul_neg]

end TauCeti.LaurentRing
