/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Topology.Algebra.Ring.Analytic

/-!
# The free Banach ring on a unit of prescribed norm

Let `A` be a seminormed commutative ring and `r > 0`. The weighted sum norm
`‖∑ₙ aₙ Tⁿ‖ = ∑ₙ ‖aₙ‖ rⁿ` on the Laurent polynomials `A[T;T⁻¹]` is a ring seminorm
(`TauCeti.laurentSumSeminorm`), because the weight `n ↦ rⁿ` is multiplicative on `ℤ`. The
completion `A((T))_r = TauCeti.WeightedLaurentCompletion A r` for this norm is a complete normed
commutative ring in which the Laurent polynomials are dense. Its structure map
`TauCeti.WeightedLaurentCompletion.C : A → A((T))_r` preserves norms, so it embeds `A`
isometrically when `A` is normed; `T` is a unit, and the monomial `a Tⁿ` has norm `‖a‖ rⁿ`.
For `r = 1/2` this is the ring `A((T))_{1/2}` that Scholze uses to make every Banach ring
analytic up to an arc-cover: for `r < 1`, `T` is a topologically nilpotent unit.

When `‖1‖ ≤ 1` in `A`, the ring `A((T))_r` is the free complete normed ring over `A` on a unit `T`
with `‖T‖ ≤ r` and `‖T⁻¹‖ ≤ r⁻¹`: a contractive ring map `g : A → B` to a complete normed
commutative ring and a unit `u` of `B` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹` extend uniquely to a
continuous ring map `TauCeti.WeightedLaurentCompletion.lift g u` sending `T` to `u`, and that map is
contractive. The two bounds on `u` are needed: every contractive ring map out of `A((T))_r` sends
`T` to such a unit when `‖1‖ ≤ 1` in `A`. Unlike the supremum of the `‖aₙ‖ rⁿ`, the sum norm is
submultiplicative over archimedean `A` as well; for `A = ℂ` and `r = 1/2`, the element `1 + 2T`
has supremum norm `1` while its square `1 + 4T + 4T²` has supremum norm `2`.

## Main definitions

* `TauCeti.laurentSumSeminorm A r`: the ring seminorm `∑ₙ aₙ Tⁿ ↦ ∑ₙ ‖aₙ‖ rⁿ` on `A[T;T⁻¹]`.
* `TauCeti.WeightedLaurentPolynomial A r`: the Laurent polynomials with this seminorm, and
  `TauCeti.WeightedLaurentPolynomial.ofLaurent` the identification with `A[T;T⁻¹]`.
* `TauCeti.WeightedLaurentCompletion A r`: the completion `A((T))_r`, and
  `TauCeti.WeightedLaurentCompletion.ofLaurentPolynomial` the dense ring map from `A[T;T⁻¹]`.
* `TauCeti.WeightedLaurentCompletion.C` and `TauCeti.WeightedLaurentCompletion.T`: the structure map
  and the unit `T`; `C` is the `algebraMap` of the `A`-algebra `A((T))_r`
  (`TauCeti.WeightedLaurentCompletion.algebraMap_eq`).
* `TauCeti.WeightedLaurentCompletion.lift`: the universal contractive ring map out of `A((T))_r`.
* `TauCeti.WeightedLaurentCompletion.map`: the functoriality in contractive maps `A → B`.

## Main results

* `TauCeti.WeightedLaurentCompletion.norm_C_mul_T_zpow`: `‖a Tⁿ‖ = ‖a‖ rⁿ`; in particular `C` is an
  isometry (`TauCeti.WeightedLaurentCompletion.norm_C`).
* `TauCeti.WeightedLaurentCompletion.norm_T` and `TauCeti.WeightedLaurentCompletion.norm_T_inv`: if
  `‖1‖ = 1` in `A`, then `‖T‖ = r` and `‖T⁻¹‖ = r⁻¹`.
* `TauCeti.WeightedLaurentCompletion.isTopologicallyNilpotent_T`: for `r < 1` the unit `T` is
  topologically nilpotent, and for `r > 1` so is `T⁻¹`
  (`TauCeti.WeightedLaurentCompletion.isTopologicallyNilpotent_T_inv`).
* `TauCeti.WeightedLaurentCompletion.isAnalyticRing`: for `r ≠ 1` the ring `A((T))_r` is analytic,
  its topologically nilpotent elements generating the unit ideal.
* `TauCeti.WeightedLaurentCompletion.ringHom_ext`: continuous ring maps out of `A((T))_r`
  agreeing on `A` and on `T` are equal.
* `TauCeti.WeightedLaurentCompletion.lift_C`, `TauCeti.WeightedLaurentCompletion.lift_T`,
  `TauCeti.WeightedLaurentCompletion.norm_lift_le` and
  `TauCeti.WeightedLaurentCompletion.eq_lift`: the universal property;
  `TauCeti.WeightedLaurentCompletion.lift_T_zpow` and
  `TauCeti.WeightedLaurentCompletion.lift_T_inv` evaluate `lift` on `Tⁿ` and `T⁻¹`.
* `TauCeti.WeightedLaurentCompletion.norm_apply_T_le`,
  `TauCeti.WeightedLaurentCompletion.norm_apply_T_inv_le` and
  `TauCeti.WeightedLaurentCompletion.norm_apply_T_zpow_le`: conversely, if `‖1‖ ≤ 1` in `A`, a
  contractive ring map sends `T` to a unit `u` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹`, and more generally
  `Tⁿ` to an element of norm at most `rⁿ`.
* `TauCeti.WeightedLaurentCompletion.map_id`, `TauCeti.WeightedLaurentCompletion.map_comp` and
  `TauCeti.WeightedLaurentCompletion.map_eq_lift`: functoriality, and its description through the
  universal property.
* `TauCeti.WeightedLaurentCompletion.isBounded_C`,
  `TauCeti.WeightedLaurentCompletion.isBounded_map`: the structure map and the functoriality maps
  are bounded ring maps.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Example 3.4,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
-/

public section

open scoped LaurentPolynomial
open Filter Topology UniformSpace

namespace TauCeti

section Seminorm

variable (A : Type*) [SeminormedCommRing A] (r : ℝ) [Fact (0 < r)]

/-- The weighted sum `∑ₙ ‖aₙ‖ rⁿ` of the norms of the coefficients of a Laurent polynomial. -/
private noncomputable def sumNorm (f : A[T;T⁻¹]) : ℝ :=
  ∑ n ∈ f.coeff.support, ‖f.coeff n‖ * r ^ n

variable {A r}

omit [Fact (0 < r)] in
private theorem sumNorm_eq_sum_of_support_subset (f : A[T;T⁻¹]) {s : Finset ℤ}
    (hs : f.coeff.support ⊆ s) : sumNorm A r f = ∑ n ∈ s, ‖f.coeff n‖ * r ^ n :=
  Finset.sum_subset hs fun n _ hn ↦ by rw [Finsupp.notMem_support_iff.1 hn, norm_zero, zero_mul]

omit [Fact (0 < r)] in
private theorem sumNorm_single (n : ℤ) (a : A) :
    sumNorm A r (AddMonoidAlgebra.single n a) = ‖a‖ * r ^ n := by
  classical
  rw [sumNorm_eq_sum_of_support_subset (AddMonoidAlgebra.single n a) (s := {n})
    (by rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset),
    Finset.sum_singleton,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private theorem sumNorm_add_le (f g : A[T;T⁻¹]) :
    sumNorm A r (f + g) ≤ sumNorm A r f + sumNorm A r g := by
  classical
  rw [sumNorm_eq_sum_of_support_subset (f + g) Finsupp.support_add,
    sumNorm_eq_sum_of_support_subset f Finset.subset_union_left,
    sumNorm_eq_sum_of_support_subset g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_pos Fact.out n).le

private theorem sumNorm_mul_le (f g : A[T;T⁻¹]) :
    sumNorm A r (f * g) ≤ sumNorm A r f * sumNorm A r g := by
  have h0 : sumNorm A r 0 ≤ 0 := by simp [sumNorm]
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum]
  conv_rhs => rw [sumNorm, sumNorm, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive _ h0 sumNorm_add_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (Finset.le_sum_of_subadditive _ h0 sumNorm_add_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
  rw [sumNorm_single, zpow_add₀ (Fact.out : 0 < r).ne', mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (mul_pos (zpow_pos Fact.out m) (zpow_pos Fact.out n)).le

variable (A r)

/-- **The weighted sum seminorm** `∑ₙ aₙ Tⁿ ↦ ∑ₙ ‖aₙ‖ rⁿ` on the Laurent polynomials over a
seminormed commutative ring, for a radius `r > 0`. It is submultiplicative because `rⁿ` is
multiplicative in `n ∈ ℤ`. -/
noncomputable def laurentSumSeminorm : RingSeminorm A[T;T⁻¹] where
  toFun := sumNorm A r
  map_zero' := by simp [sumNorm]
  add_le' := sumNorm_add_le
  neg' f := by simp [sumNorm]
  mul_le' := sumNorm_mul_le

variable {A r}

/-- The defining formula of `TauCeti.laurentSumSeminorm`. -/
theorem laurentSumSeminorm_apply (f : A[T;T⁻¹]) :
    laurentSumSeminorm A r f = ∑ n ∈ f.coeff.support, ‖f.coeff n‖ * r ^ n :=
  (rfl)

/-- The weighted sum seminorm is the weighted sum over any finite set containing the support. -/
theorem laurentSumSeminorm_eq_sum_of_support_subset (f : A[T;T⁻¹]) {s : Finset ℤ}
    (hs : f.coeff.support ⊆ s) : laurentSumSeminorm A r f = ∑ n ∈ s, ‖f.coeff n‖ * r ^ n :=
  sumNorm_eq_sum_of_support_subset f hs

/-- The monomial `a Tⁿ` has weighted sum seminorm `‖a‖ rⁿ`. -/
@[simp]
theorem laurentSumSeminorm_C_mul_T (a : A) (n : ℤ) :
    laurentSumSeminorm A r (LaurentPolynomial.C a * LaurentPolynomial.T n) = ‖a‖ * r ^ n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact sumNorm_single n a

/-- A constant has weighted sum seminorm equal to its norm. -/
@[simp]
theorem laurentSumSeminorm_C (a : A) : laurentSumSeminorm A r (LaurentPolynomial.C a) = ‖a‖ := by
  simpa using laurentSumSeminorm_C_mul_T (r := r) a 0

/-- An additive map out of `A[T;T⁻¹]` that is bounded by `‖a‖ rⁿ` on each monomial `a Tⁿ` is
bounded by the weighted sum seminorm. -/
theorem norm_le_laurentSumSeminorm {E F : Type*} [SeminormedAddCommGroup E]
    [FunLike F A[T;T⁻¹] E] [AddMonoidHomClass F A[T;T⁻¹] E] (φ : F)
    (hφ : ∀ (a : A) (n : ℤ), ‖φ (LaurentPolynomial.C a * LaurentPolynomial.T n)‖ ≤ ‖a‖ * r ^ n)
    (f : A[T;T⁻¹]) : ‖φ f‖ ≤ laurentSumSeminorm A r f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum, laurentSumSeminorm_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [LaurentPolynomial.single_eq_C_mul_T]
  exact hφ _ n

/-- **Evaluation is bounded by the weighted sum seminorm.** If `g : A → B` is contractive and `u`
is a unit of `B` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹`, evaluating a Laurent polynomial along `g` at
`u` does not increase the weighted sum seminorm. -/
theorem norm_eval₂_le_laurentSumSeminorm {B : Type*} [SeminormedCommRing B] {g : A →+* B}
    (hg : ∀ a, ‖g a‖ ≤ ‖a‖) {u : Bˣ} (hu : ‖(u : B)‖ ≤ r) (hu' : ‖((u⁻¹ : Bˣ) : B)‖ ≤ r⁻¹)
    (f : A[T;T⁻¹]) : ‖LaurentPolynomial.eval₂ g u f‖ ≤ laurentSumSeminorm A r f := by
  refine norm_le_laurentSumSeminorm _ (fun a n ↦ ?_) f
  rw [LaurentPolynomial.eval₂_C_mul_T]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hg a
  · exact (norm_mul_le _ _).trans (mul_le_mul (hg a) (Units.norm_zpow_le hu hu' hn)
      (norm_nonneg _) (norm_nonneg a))

/-- A contractive ring map `g : A → B` induces a map of Laurent polynomials that does not increase
the weighted sum seminorm. -/
theorem laurentSumSeminorm_mapRingHom_le {B : Type*} [SeminormedCommRing B] {g : A →+* B}
    (hg : ∀ a, ‖g a‖ ≤ ‖a‖) (f : A[T;T⁻¹]) :
    laurentSumSeminorm B r (AddMonoidAlgebra.mapRingHom ℤ g f) ≤ laurentSumSeminorm A r f := by
  have hs : (AddMonoidAlgebra.mapRingHom ℤ g f).coeff.support ⊆ f.coeff.support := fun n hn ↦ by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom] at hn
    exact Finsupp.mem_support_iff.2 fun h ↦ hn (by rw [h, map_zero])
  rw [laurentSumSeminorm_eq_sum_of_support_subset _ hs, laurentSumSeminorm_apply]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact mul_le_mul_of_nonneg_right (hg _) (zpow_pos Fact.out n).le

end Seminorm

section Polynomial

/-- The Laurent polynomials over `A` equipped with the weighted sum norm
`‖∑ₙ aₙ Tⁿ‖ = ∑ₙ ‖aₙ‖ rⁿ` (`TauCeti.laurentSumSeminorm`), a seminormed commutative ring for
`r > 0`. Its completion is `TauCeti.WeightedLaurentCompletion A r`. -/
@[ext]
structure WeightedLaurentPolynomial (A : Type*) [SeminormedCommRing A] (r : ℝ) where
  /-- Regard a Laurent polynomial as an element of `TauCeti.WeightedLaurentPolynomial A r`. -/
  ofLaurent ::
  /-- The underlying Laurent polynomial. -/
  toLaurent : A[T;T⁻¹]

namespace WeightedLaurentPolynomial

variable (A : Type*) [SeminormedCommRing A] (r : ℝ)

/-- The ring structure of the Laurent polynomials. -/
noncomputable instance : CommRing (WeightedLaurentPolynomial A r) :=
  Equiv.commRing { toFun := toLaurent, invFun := ofLaurent }

/-- The ring isomorphism between `TauCeti.WeightedLaurentPolynomial A r` and the Laurent
polynomials. -/
noncomputable def equiv : WeightedLaurentPolynomial A r ≃+* A[T;T⁻¹] where
  toFun := toLaurent
  invFun := ofLaurent
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The weighted sum seminorm `‖∑ₙ aₙ Tⁿ‖ = ∑ₙ ‖aₙ‖ rⁿ`, for `r > 0`. -/
noncomputable instance [Fact (0 < r)] : SeminormedCommRing (WeightedLaurentPolynomial A r) :=
  letI := (laurentSumSeminorm A r).toSeminormedRing
  { SeminormedRing.induced (WeightedLaurentPolynomial A r) A[T;T⁻¹] (equiv A r) with
    mul_comm := mul_comm }

/-- The `A`-algebra structure of the Laurent polynomials. -/
noncomputable instance : Algebra A (WeightedLaurentPolynomial A r) :=
  Equiv.algebra A { toFun := toLaurent, invFun := ofLaurent }

/-- Scalar multiplication by `a : A` is multiplication by the constant `a`, hence uniformly
continuous for the weighted sum norm. -/
instance [Fact (0 < r)] : UniformContinuousConstSMul A (WeightedLaurentPolynomial A r) :=
  ⟨fun a ↦ by
    simp only [Algebra.smul_def]
    exact uniformContinuous_const_smul (algebraMap A (WeightedLaurentPolynomial A r) a)⟩

variable {A r}

/-- `toLaurent` is a left inverse of `ofLaurent`. -/
@[simp]
theorem toLaurent_ofLaurent (f : A[T;T⁻¹]) :
    (ofLaurent f : WeightedLaurentPolynomial A r).toLaurent = f :=
  rfl

/-- `ofLaurent` is a left inverse of `toLaurent`. -/
@[simp]
theorem ofLaurent_toLaurent (x : WeightedLaurentPolynomial A r) : ofLaurent x.toLaurent = x :=
  rfl

/-- `toLaurent` preserves `0`. -/
@[simp]
theorem toLaurent_zero : (0 : WeightedLaurentPolynomial A r).toLaurent = 0 :=
  rfl

/-- `toLaurent` preserves `1`. -/
@[simp]
theorem toLaurent_one : (1 : WeightedLaurentPolynomial A r).toLaurent = 1 :=
  rfl

/-- `toLaurent` preserves addition. -/
@[simp]
theorem toLaurent_add (x y : WeightedLaurentPolynomial A r) :
    (x + y).toLaurent = x.toLaurent + y.toLaurent :=
  rfl

/-- `toLaurent` preserves multiplication. -/
@[simp]
theorem toLaurent_mul (x y : WeightedLaurentPolynomial A r) :
    (x * y).toLaurent = x.toLaurent * y.toLaurent :=
  rfl

/-- `toLaurent` preserves negation. -/
@[simp]
theorem toLaurent_neg (x : WeightedLaurentPolynomial A r) : (-x).toLaurent = -x.toLaurent :=
  rfl

/-- `toLaurent` preserves subtraction. -/
@[simp]
theorem toLaurent_sub (x y : WeightedLaurentPolynomial A r) :
    (x - y).toLaurent = x.toLaurent - y.toLaurent :=
  rfl

/-- `ofLaurent` preserves `0`. -/
@[simp]
theorem ofLaurent_zero : (ofLaurent 0 : WeightedLaurentPolynomial A r) = 0 :=
  rfl

/-- `ofLaurent` preserves `1`. -/
@[simp]
theorem ofLaurent_one : (ofLaurent 1 : WeightedLaurentPolynomial A r) = 1 :=
  rfl

/-- `ofLaurent` preserves addition. -/
@[simp]
theorem ofLaurent_add (f g : A[T;T⁻¹]) :
    (ofLaurent (f + g) : WeightedLaurentPolynomial A r) = ofLaurent f + ofLaurent g :=
  rfl

/-- `ofLaurent` preserves multiplication. -/
@[simp]
theorem ofLaurent_mul (f g : A[T;T⁻¹]) :
    (ofLaurent (f * g) : WeightedLaurentPolynomial A r) = ofLaurent f * ofLaurent g :=
  rfl

/-- `ofLaurent` preserves negation. -/
@[simp]
theorem ofLaurent_neg (f : A[T;T⁻¹]) :
    (ofLaurent (-f) : WeightedLaurentPolynomial A r) = -ofLaurent f :=
  rfl

/-- `ofLaurent` preserves subtraction. -/
@[simp]
theorem ofLaurent_sub (f g : A[T;T⁻¹]) :
    (ofLaurent (f - g) : WeightedLaurentPolynomial A r) = ofLaurent f - ofLaurent g :=
  rfl

/-- The algebra map of the Laurent polynomials is the constant polynomial map. -/
@[simp]
theorem toLaurent_algebraMap (a : A) :
    (algebraMap A (WeightedLaurentPolynomial A r) a).toLaurent = LaurentPolynomial.C a :=
  rfl

/-- `TauCeti.WeightedLaurentPolynomial.equiv` is the underlying Laurent polynomial. -/
@[simp]
theorem equiv_apply (x : WeightedLaurentPolynomial A r) : equiv A r x = x.toLaurent :=
  (rfl)

/-- The inverse of `TauCeti.WeightedLaurentPolynomial.equiv` is `ofLaurent`. -/
@[simp]
theorem equiv_symm_apply (f : A[T;T⁻¹]) :
    (equiv A r).symm f = (ofLaurent f : WeightedLaurentPolynomial A r) :=
  (rfl)

/-- The norm of `TauCeti.WeightedLaurentPolynomial A r` is the weighted sum seminorm of the
underlying Laurent polynomial. -/
theorem norm_def [Fact (0 < r)] (x : WeightedLaurentPolynomial A r) :
    ‖x‖ = laurentSumSeminorm A r x.toLaurent :=
  (rfl)

/-- The norm of `TauCeti.WeightedLaurentPolynomial A r` is the weighted sum seminorm. -/
@[simp]
theorem norm_ofLaurent [Fact (0 < r)] (f : A[T;T⁻¹]) :
    ‖(ofLaurent f : WeightedLaurentPolynomial A r)‖ = laurentSumSeminorm A r f :=
  (rfl)

end WeightedLaurentPolynomial

end Polynomial

/-- **The ring `A((T))_r`**: the completion of the Laurent polynomials over a seminormed
commutative ring `A` for the weighted sum norm `‖∑ₙ aₙ Tⁿ‖ = ∑ₙ ‖aₙ‖ rⁿ`, with `r > 0`. It is a
complete normed commutative ring; Scholze's ring `A((T))_{1/2}` is the case `r = 1/2`. -/
abbrev WeightedLaurentCompletion (A : Type*) [SeminormedCommRing A] (r : ℝ) [Fact (0 < r)] :
    Type _ :=
  Completion (WeightedLaurentPolynomial A r)

namespace WeightedLaurentCompletion

open WeightedLaurentPolynomial

variable {A : Type*} [SeminormedCommRing A] {r : ℝ} [Fact (0 < r)]

/-- The ring map from the Laurent polynomials to `A((T))_r`; its range is dense
(`TauCeti.WeightedLaurentCompletion.denseRange_ofLaurentPolynomial`). -/
noncomputable def ofLaurentPolynomial : A[T;T⁻¹] →+* WeightedLaurentCompletion A r :=
  Completion.coeRingHom.comp (equiv A r).symm.toRingHom

private theorem ofLaurentPolynomial_apply (f : A[T;T⁻¹]) :
    (ofLaurentPolynomial f : WeightedLaurentCompletion A r) =
      ((ofLaurent f : WeightedLaurentPolynomial A r) :
        Completion (WeightedLaurentPolynomial A r)) :=
  (rfl)

/-- The norm of a Laurent polynomial in `A((T))_r` is its weighted sum seminorm. -/
@[simp]
theorem norm_ofLaurentPolynomial (f : A[T;T⁻¹]) :
    ‖(ofLaurentPolynomial f : WeightedLaurentCompletion A r)‖ = laurentSumSeminorm A r f := by
  rw [ofLaurentPolynomial_apply, Completion.norm_coe, norm_ofLaurent]

/-- The Laurent polynomials are dense in `A((T))_r`. -/
theorem denseRange_ofLaurentPolynomial :
    DenseRange (ofLaurentPolynomial : A[T;T⁻¹] → WeightedLaurentCompletion A r) :=
  Completion.denseRange_coe.comp (equiv A r).symm.surjective.denseRange
    (Completion.continuous_coe _)

variable (A r)

/-- The structure map `A → A((T))_r`, sending `a` to the constant series `a`. -/
noncomputable def C : A →+* WeightedLaurentCompletion A r :=
  ofLaurentPolynomial.comp LaurentPolynomial.C

/-- The unit `T` of `A((T))_r`, the image of the Laurent variable. -/
noncomputable def T : (WeightedLaurentCompletion A r)ˣ :=
  Units.map (ofLaurentPolynomial : A[T;T⁻¹] →+* WeightedLaurentCompletion A r)
    (LaurentPolynomial.genericUnit A)

variable {A r}

/-- `TauCeti.WeightedLaurentCompletion.C` is the algebra map of the `A`-algebra `A((T))_r`. -/
@[simp]
theorem algebraMap_eq : algebraMap A (WeightedLaurentCompletion A r) = C A r :=
  (rfl)

/-- Constant Laurent polynomials map to the image of `TauCeti.WeightedLaurentCompletion.C`. -/
@[simp]
theorem ofLaurentPolynomial_C (a : A) :
    ofLaurentPolynomial (LaurentPolynomial.C a) = C A r a :=
  (rfl)

/-- The Laurent monomial `Tⁿ` maps to the `n`-th power of the unit `T` of `A((T))_r`. -/
@[simp]
theorem ofLaurentPolynomial_T (n : ℤ) :
    ofLaurentPolynomial (LaurentPolynomial.T n) =
      ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) := by
  rw [T, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass,
    LaurentPolynomial.genericUnit_zpow_val]

private theorem ofLaurentPolynomial_T_one :
    ofLaurentPolynomial (LaurentPolynomial.T 1) =
      ((T A r : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) := by
  simp

/-- **The norm of a monomial**: `‖a Tⁿ‖ = ‖a‖ rⁿ` in `A((T))_r`. -/
@[simp]
theorem norm_C_mul_T_zpow (a : A) (n : ℤ) :
    ‖C A r a * ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r)‖ =
      ‖a‖ * r ^ n := by
  rw [← ofLaurentPolynomial_C, ← ofLaurentPolynomial_T, ← map_mul, norm_ofLaurentPolynomial,
    laurentSumSeminorm_C_mul_T]

/-- The structure map `A → A((T))_r` is an isometry. -/
@[simp]
theorem norm_C (a : A) : ‖C A r a‖ = ‖a‖ := by
  simpa using norm_C_mul_T_zpow (r := r) a 0

variable (A r) in
/-- The structure map `A → A((T))_r` is bounded; it is even an isometry
(`TauCeti.WeightedLaurentCompletion.norm_C`). -/
theorem isBounded_C : (C A r).IsBounded :=
  ⟨1, one_pos, fun a ↦ by simp⟩

/-- The powers of `T` have norm `‖Tⁿ‖ = ‖1‖ rⁿ`. -/
@[simp]
theorem norm_T_zpow (n : ℤ) :
    ‖((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r)‖ =
      ‖(1 : A)‖ * r ^ n := by
  simpa using norm_C_mul_T_zpow (r := r) (1 : A) n

/-- If `‖1‖ = 1` in `A`, then `‖T‖ = r`. -/
@[simp]
theorem norm_T [NormOneClass A] : ‖((T A r : (WeightedLaurentCompletion A r)ˣ) :
    WeightedLaurentCompletion A r)‖ = r := by
  simpa using norm_T_zpow (A := A) (r := r) 1

/-- If `‖1‖ = 1` in `A`, then `‖T⁻¹‖ = r⁻¹`. -/
@[simp]
theorem norm_T_inv [NormOneClass A] : ‖(((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) :
    WeightedLaurentCompletion A r)‖ = r⁻¹ := by
  simpa using norm_T_zpow (A := A) (r := r) (-1)

/-- A power `Tᵐ` with `rᵐ < 1` is topologically nilpotent in `A((T))_r`:
`‖Tᵐⁿ‖ = ‖1‖ (rᵐ)ⁿ → 0`. -/
theorem isTopologicallyNilpotent_T_zpow {m : ℤ} (hm : r ^ m < 1) :
    IsTopologicallyNilpotent ((T A r ^ m : (WeightedLaurentCompletion A r)ˣ) :
      WeightedLaurentCompletion A r) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_pos (Fact.out : 0 < r) m).le hm).const_mul
    ‖(1 : A)‖
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  have hpow : (T A r ^ m) ^ n = T A r ^ (m * n) := by rw [zpow_mul, zpow_natCast]
  rw [← Units.val_pow_eq_pow_val, hpow, norm_T_zpow, zpow_mul, zpow_natCast]

/-- For `r < 1` the unit `T` of `A((T))_r` is topologically nilpotent: `‖Tⁿ‖ = ‖1‖ rⁿ → 0`. -/
theorem isTopologicallyNilpotent_T (hr : r < 1) :
    IsTopologicallyNilpotent ((T A r : (WeightedLaurentCompletion A r)ˣ) :
      WeightedLaurentCompletion A r) := by
  simpa using isTopologicallyNilpotent_T_zpow (A := A) (m := 1) (by simpa using hr)

/-- For `r > 1` the unit `T⁻¹` of `A((T))_r` is topologically nilpotent:
`‖T⁻ⁿ‖ = ‖1‖ r⁻ⁿ → 0`. -/
theorem isTopologicallyNilpotent_T_inv (hr : 1 < r) :
    IsTopologicallyNilpotent (((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) :
      WeightedLaurentCompletion A r) := by
  simpa using isTopologicallyNilpotent_T_zpow (A := A) (m := -1)
    (by simpa using inv_lt_one_of_one_lt₀ hr)

variable (A) in
/-- **`A((T))_r` is analytic for `r ≠ 1`**: its topologically nilpotent elements generate the unit
ideal, since `T` (for `r < 1`) or `T⁻¹` (for `r > 1`) is a topologically nilpotent unit. -/
theorem isAnalyticRing (hr : r ≠ 1) : IsAnalyticRing (WeightedLaurentCompletion A r) := by
  rcases hr.lt_or_gt with hr1 | hr1
  · exact .of_isUnit (isTopologicallyNilpotent_T hr1) (Units.isUnit _)
  · exact .of_isUnit (isTopologicallyNilpotent_T_inv hr1) (Units.isUnit _)

/-- **Uniqueness.** Two continuous ring maps out of `A((T))_r` into a Hausdorff ring that agree on
`A` and on `T` are equal, since the Laurent polynomials are dense. -/
theorem ringHom_ext {B : Type*} [Ring B] [TopologicalSpace B] [T2Space B]
    {φ ψ : WeightedLaurentCompletion A r →+* B} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hC : φ.comp (C A r) = ψ.comp (C A r)) (hT : φ (T A r) = ψ (T A r)) : φ = ψ := by
  have hTn (n : ℤ) :
      φ ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ψ ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) := by
    have hu : Units.map (φ : WeightedLaurentCompletion A r →* B) (T A r) =
        Units.map (ψ : WeightedLaurentCompletion A r →* B) (T A r) := Units.ext hT
    have h := congrArg (fun v : Bˣ ↦ ((v ^ n : Bˣ) : B)) hu
    simp only [← map_zpow, Units.coe_map] at h
    exact h
  have hpoly : φ.comp ofLaurentPolynomial = ψ.comp ofLaurentPolynomial := by
    refine AddMonoidAlgebra.ringHom_ext (fun a ↦ ?_) (fun n ↦ ?_)
    · simpa [LaurentPolynomial.single_eq_C] using RingHom.congr_fun hC a
    · simpa [LaurentPolynomial.single_eq_C_mul_T] using hTn n
  ext x
  exact congrFun (denseRange_ofLaurentPolynomial.equalizer hφ hψ
    (congrArg DFunLike.coe hpoly)) x

section Lift

variable {B : Type*} [NormedCommRing B] [CompleteSpace B] (g : A →+* B) (u : Bˣ)
  (hg : ∀ a, ‖g a‖ ≤ ‖a‖) (hu : ‖(u : B)‖ ≤ r) (hu' : ‖((u⁻¹ : Bˣ) : B)‖ ≤ r⁻¹)

/-- Evaluation of Laurent polynomials along `g` at `u`, on `TauCeti.WeightedLaurentPolynomial`. -/
private noncomputable def evalPoly : WeightedLaurentPolynomial A r →+* B :=
  (LaurentPolynomial.eval₂ g u).comp (equiv A r).toRingHom

include hg hu hu'

omit [CompleteSpace B] in
private theorem continuous_evalPoly : Continuous (evalPoly (r := r) g u) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul, norm_def]
    exact norm_eval₂_le_laurentSumSeminorm hg hu hu' _

/-- **The universal property of `A((T))_r`.** A contractive ring map `g : A → B` into a complete
normed commutative ring and a unit `u` of `B` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹` induce the ring
map `A((T))_r → B` sending `∑ₙ aₙ Tⁿ` to `∑ₙ g(aₙ) uⁿ`. -/
noncomputable def lift : WeightedLaurentCompletion A r →+* B :=
  Completion.extensionHom (evalPoly g u) (continuous_evalPoly g u hg hu hu')

/-- On Laurent polynomials, `TauCeti.WeightedLaurentCompletion.lift` is evaluation along `g`
at `u`. -/
@[simp]
theorem lift_ofLaurentPolynomial (f : A[T;T⁻¹]) :
    lift g u hg hu hu' (ofLaurentPolynomial f) = LaurentPolynomial.eval₂ g u f :=
  Completion.extensionHom_coe _ _ (ofLaurent f)

/-- `TauCeti.WeightedLaurentCompletion.lift` is continuous. -/
theorem continuous_lift : Continuous (lift g u hg hu hu') :=
  -- `lift` is `Completion.extensionHom`, whose underlying function is `Completion.extension`.
  Completion.continuous_extension

/-- `TauCeti.WeightedLaurentCompletion.lift` restricts to `g` on `A`. -/
@[simp]
theorem lift_C (a : A) : lift g u hg hu hu' (C A r a) = g a := by
  rw [← ofLaurentPolynomial_C, lift_ofLaurentPolynomial, LaurentPolynomial.eval₂_C]

/-- `TauCeti.WeightedLaurentCompletion.lift` sends `T` to `u`. -/
@[simp]
theorem lift_T : lift g u hg hu hu' (T A r) = u := by
  rw [← ofLaurentPolynomial_T_one, lift_ofLaurentPolynomial, LaurentPolynomial.eval₂_T]
  simp

/-- `TauCeti.WeightedLaurentCompletion.lift` sends `Tⁿ` to `uⁿ`. -/
@[simp]
theorem lift_T_zpow (n : ℤ) :
    lift g u hg hu hu'
        ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ((u ^ n : Bˣ) : B) := by
  rw [← ofLaurentPolynomial_T, lift_ofLaurentPolynomial, LaurentPolynomial.eval₂_T]

/-- `TauCeti.WeightedLaurentCompletion.lift` sends `T⁻¹` to `u⁻¹`. -/
@[simp]
theorem lift_T_inv :
    lift g u hg hu hu'
        (((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ((u⁻¹ : Bˣ) : B) := by
  simpa using lift_T_zpow g u hg hu hu' (-1)

/-- `TauCeti.WeightedLaurentCompletion.lift` is contractive. -/
theorem norm_lift_le (x : WeightedLaurentCompletion A r) : ‖lift g u hg hu hu' x‖ ≤ ‖x‖ := by
  refine denseRange_ofLaurentPolynomial.induction_on x
    (isClosed_le (continuous_lift g u hg hu hu').norm continuous_norm) fun f ↦ ?_
  rw [lift_ofLaurentPolynomial, norm_ofLaurentPolynomial]
  exact norm_eval₂_le_laurentSumSeminorm hg hu hu' f

/-- **Uniqueness in the universal property.** A continuous ring map `A((T))_r → B` that restricts
to `g` on `A` and sends `T` to `u` is `TauCeti.WeightedLaurentCompletion.lift g u`. -/
theorem eq_lift {φ : WeightedLaurentCompletion A r →+* B} (hφ : Continuous φ)
    (hC : ∀ a, φ (C A r a) = g a) (hT : φ (T A r) = u) : φ = lift g u hg hu hu' :=
  ringHom_ext hφ (continuous_lift g u hg hu hu') (RingHom.ext fun a ↦ by simp [hC])
    (by rw [hT, lift_T])

end Lift

/-- **Bounds on the images of the powers of `T`.** If `‖1‖ ≤ 1` in `A`, every contractive ring
map out of `A((T))_r` sends `Tⁿ` to an element of norm at most `rⁿ`. -/
theorem norm_apply_T_zpow_le {B : Type*} [SeminormedRing B]
    (φ : WeightedLaurentCompletion A r →+* B) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (h1 : ‖(1 : A)‖ ≤ 1) (n : ℤ) :
    ‖φ ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r)‖ ≤ r ^ n :=
  (hφ _).trans ((norm_T_zpow n).trans_le
    (mul_le_of_le_one_left (zpow_pos (Fact.out : 0 < r) n).le h1))

/-- **Bounds on the image of `T`.** If `‖1‖ ≤ 1` in `A`, every contractive ring map out of
`A((T))_r` sends `T` to an element of norm at most `r`. -/
theorem norm_apply_T_le {B : Type*} [SeminormedRing B] (φ : WeightedLaurentCompletion A r →+* B)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (h1 : ‖(1 : A)‖ ≤ 1) : ‖φ (T A r)‖ ≤ r := by
  simpa using norm_apply_T_zpow_le φ hφ h1 1

/-- **Bounds on the image of `T⁻¹`.** If `‖1‖ ≤ 1` in `A`, every contractive ring map out of
`A((T))_r` sends `T⁻¹` to an element of norm at most `r⁻¹`. -/
theorem norm_apply_T_inv_le {B : Type*} [SeminormedRing B] (φ : WeightedLaurentCompletion A r →+* B)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (h1 : ‖(1 : A)‖ ≤ 1) : ‖φ ↑(T A r)⁻¹‖ ≤ r⁻¹ := by
  simpa using norm_apply_T_zpow_le φ hφ h1 (-1)

section Map

variable {B : Type*} [SeminormedCommRing B] (g : A →+* B) (hg : ∀ a, ‖g a‖ ≤ ‖a‖)

/-- The map of Laurent polynomials induced by `g`. -/
private noncomputable def mapPoly :
    WeightedLaurentPolynomial A r →+* WeightedLaurentPolynomial B r :=
  (equiv B r).symm.toRingHom.comp ((AddMonoidAlgebra.mapRingHom ℤ g).comp (equiv A r).toRingHom)

include hg

private theorem continuous_mapPoly : Continuous (mapPoly (r := r) g) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul, norm_def, norm_def]
    exact laurentSumSeminorm_mapRingHom_le hg _

/-- **Functoriality of `A((T))_r`.** A contractive ring map `g : A → B` induces the ring map
`A((T))_r → B((T))_r`, `∑ₙ aₙ Tⁿ ↦ ∑ₙ g(aₙ) Tⁿ`. -/
noncomputable def map : WeightedLaurentCompletion A r →+* WeightedLaurentCompletion B r :=
  Completion.mapRingHom (mapPoly g) (continuous_mapPoly g hg)

/-- On Laurent polynomials, `TauCeti.WeightedLaurentCompletion.map` maps the coefficients. -/
@[simp]
theorem map_ofLaurentPolynomial (f : A[T;T⁻¹]) :
    map g hg (ofLaurentPolynomial f) =
      (ofLaurentPolynomial (AddMonoidAlgebra.mapRingHom ℤ g f) : WeightedLaurentCompletion B r) :=
  Completion.mapRingHom_coe _ (ofLaurent f)

/-- `TauCeti.WeightedLaurentCompletion.map` is continuous. -/
theorem continuous_map : Continuous (map (r := r) g hg) :=
  Completion.continuous_map.congr fun _ ↦ (Completion.mapRingHom_apply _ _).symm

/-- `TauCeti.WeightedLaurentCompletion.map` restricts to `g` on `A`. -/
@[simp]
theorem map_C (a : A) : map g hg (C A r a) = C B r (g a) := by
  rw [← ofLaurentPolynomial_C, map_ofLaurentPolynomial, LaurentPolynomial.mapRingHom_C,
    ofLaurentPolynomial_C]

/-- `TauCeti.WeightedLaurentCompletion.map` fixes `T`. -/
@[simp]
theorem map_T : map g hg (T A r) = (T B r : WeightedLaurentCompletion B r) := by
  rw [← ofLaurentPolynomial_T_one, map_ofLaurentPolynomial, LaurentPolynomial.mapRingHom_T,
    ofLaurentPolynomial_T_one]

/-- `TauCeti.WeightedLaurentCompletion.map` fixes the powers of `T`. -/
@[simp]
theorem map_T_zpow (n : ℤ) :
    map g hg ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      ((T B r ^ n : (WeightedLaurentCompletion B r)ˣ) : WeightedLaurentCompletion B r) := by
  rw [← ofLaurentPolynomial_T, map_ofLaurentPolynomial, LaurentPolynomial.mapRingHom_T,
    ofLaurentPolynomial_T]

/-- `TauCeti.WeightedLaurentCompletion.map` fixes `T⁻¹`. -/
@[simp]
theorem map_T_inv :
    map g hg (((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
      (((T B r)⁻¹ : (WeightedLaurentCompletion B r)ˣ) : WeightedLaurentCompletion B r) := by
  simpa using map_T_zpow g hg (-1)

/-- `TauCeti.WeightedLaurentCompletion.map` is contractive. -/
theorem norm_map_le (x : WeightedLaurentCompletion A r) : ‖map g hg x‖ ≤ ‖x‖ := by
  refine denseRange_ofLaurentPolynomial.induction_on x
    (isClosed_le (continuous_map g hg).norm continuous_norm) fun f ↦ ?_
  rw [map_ofLaurentPolynomial, norm_ofLaurentPolynomial, norm_ofLaurentPolynomial]
  exact laurentSumSeminorm_mapRingHom_le hg f

/-- The map `A((T))_r → B((T))_r` induced by a contractive ring map `A → B` is bounded; it is even
contractive (`TauCeti.WeightedLaurentCompletion.norm_map_le`). -/
theorem isBounded_map : (map (r := r) g hg).IsBounded :=
  ⟨1, one_pos, fun x ↦ by simpa using norm_map_le g hg x⟩

omit hg in
/-- The identity of `A` induces the identity of `A((T))_r`. -/
@[simp]
theorem map_id : map (RingHom.id A) (fun _ ↦ le_rfl) = RingHom.id (WeightedLaurentCompletion A r) :=
  ringHom_ext (continuous_map _ _) continuous_id (RingHom.ext fun a ↦ by simp) (by simp)

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp {B' : Type*} [SeminormedCommRing B'] (h : B →+* B') (hh : ∀ b, ‖h b‖ ≤ ‖b‖) :
    map (h.comp g) (fun a ↦ (hh _).trans (hg a)) =
      (map h hh).comp (map (r := r) g hg) :=
  ringHom_ext (continuous_map _ _) ((continuous_map h hh).comp (continuous_map g hg))
    (RingHom.ext fun a ↦ by simp) (by simp)

/-- If `‖1‖ ≤ 1` in `B`, the map induced by `g` is the map of the universal property for the
unit `T` of `B((T))_r`. -/
theorem map_eq_lift (h1 : ‖(1 : B)‖ ≤ 1) :
    map g hg = lift ((C B r).comp g) (T B r) (fun a ↦ by simpa using hg a)
      (by simpa using norm_apply_T_le (RingHom.id _) (fun _ ↦ le_rfl) h1)
      (by simpa using norm_apply_T_inv_le (RingHom.id _) (fun _ ↦ le_rfl) h1) :=
  eq_lift _ _ _ _ _ (continuous_map g hg) (fun a ↦ by simp) (by simp)

end Map

end WeightedLaurentCompletion

end TauCeti
