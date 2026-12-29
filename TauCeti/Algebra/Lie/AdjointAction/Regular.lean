/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.Matrix.Rank.Polynomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Regular elements by minimal centralizer dimension

An element `x` of a Lie algebra `L` over a field `K` is **regular** when its centralizer
`ker (ad x)` has the smallest dimension among the centralizers of all elements of `L`
(`LieAlgebra.IsCentralizerRegular`). When the Killing form is nondegenerate and the field is
infinite this minimal dimension is the rank `LieAlgebra.rank K L`
(`LieAlgebra.isCentralizerRegular_iff_finrank_ker_ad_eq_rank`), and every element regular in
Mathlib's sense is regular (`LieAlgebra.IsRegular.isCentralizerRegular`). Regular nilpotent
elements need not exist under these conditions alone: `su(2)` over `ℝ` has a nondegenerate
Killing form but no nonzero nilpotent elements. Over a field of characteristic zero, when a Cartan
subalgebra splits `L` (for instance over an algebraically closed field), the nilpositive element
of the principal `sl₂` triple is a regular nilpotent element
(`IsSl2Triple.isCentralizerRegular_e`). If `L` is the Lie algebra of an affine algebraic group `G`
over a field of characteristic zero, the centralizer `C_G(x)` is smooth with Lie algebra
`ker (ad x)`, so these are also the elements whose group centralizer has minimal dimension.

This notion differs from Mathlib's `LieAlgebra.IsRegular`, which is stated for `L` finite free
over a commutative ring `R`. There the coefficients of the characteristic polynomial of `ad x` are
polynomial functions of `x`, `LieAlgebra.rank R L` is the least index of a coefficient that is not
the zero polynomial, and `x` is regular when the coefficient of index `LieAlgebra.rank R L` of the
characteristic polynomial of `ad x` is nonzero. Over a field such an element has an Engel
subalgebra, the generalized `0`-eigenspace of `ad x`, of minimal dimension
(`LieAlgebra.isRegular_iff_finrank_engel_eq_rank` and `LieAlgebra.rank_le_finrank_engel`), and over
an infinite field the converse holds as well (`LieAlgebra.exists_isRegular`). Over a finite field
the converse can fail, since there may be no element regular in Mathlib's sense at all. So minimal
centralizer dimension, Mathlib's characteristic-polynomial condition and minimal Engel dimension
are three notions of regularity that differ in general. No nilpotent element of a nonzero
semisimple Lie algebra is regular in Mathlib's sense, while the regular nilpotent elements are
regular in the sense of this file.

Dimensions are measured by the cardinal `Module.rank`, so the notion is meaningful also when `L`
is infinite-dimensional; in finite dimension it is the minimality of `finrank K (ker (ad x))`
(`LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le`).

Regular elements exist, and two regular elements have centralizers of the same dimension, so in
finite dimension regularity is the lower bound `rank (ad x₀) ≤ rank (ad x)` for any one regular
element `x₀`. In the coordinates of a basis of a finite-dimensional `L` this bound is a
Zariski-open condition, since it asks for a nonzero minor of the matrix of `ad x`, whose entries
are linear in the coordinates of `x`. Over an infinite field the regular elements therefore form
a nonempty Zariski-open and Zariski-dense subset of `L`. The same holds inside any subspace of `L`
that contains a regular element, since the minors of `ad x` restrict to polynomial functions on
it. The elements regular in Mathlib's sense are those at which a nonzero polynomial function, the
coefficient of index `LieAlgebra.rank K L` of the characteristic polynomial of `ad x`, does not
vanish. By density this polynomial cannot vanish at all regular elements, so some element is
regular in both senses
(`LieAlgebra.exists_isRegular_and_isCentralizerRegular`). Regularity is preserved by Lie algebra
isomorphisms, hence by the adjoint action, and by nonzero scalars. In finite dimension the element
`0` is regular only when `L` is abelian. Over an infinite field, regularity of an element of a
finite-dimensional `L` is unchanged by extending the field, as the minors of `ad x` have
coefficients in the ground field.

## Main definitions

* `LieAlgebra.IsCentralizerRegular K x`: the centralizer `ker (ad x)` has minimal dimension.

## Main results

* `LieAlgebra.exists_isCentralizerRegular`: regular elements exist.
* `LieAlgebra.IsCentralizerRegular.isCentralizerRegular_iff_rank_ker_le`: an element is
  regular exactly when its centralizer is no larger than that of a given regular element.
* `LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le`: in finite dimension, regularity is
  minimality of `finrank K (ker (ad x))`.
* `LieAlgebra.isCentralizerRegular_iff_forall_finrank_range_le`: in finite dimension, an element is
  regular exactly when `ad x` has maximal rank.
* `LieEquiv.isCentralizerRegular_apply_iff`, `LieAlgebra.isCentralizerRegular_smul_iff` and
  `LieAlgebra.isCentralizerRegular_neg_iff`: invariance under Lie algebra isomorphisms, nonzero
  scalars and negation.
* `LieAlgebra.isCentralizerRegular_one_tmul_iff`: over an infinite field, regularity is invariant
  under extension of the field.
* `LieAlgebra.isCentralizerRegular_zero_iff`: in finite dimension, `0` is regular exactly when `L`
  is abelian.
* `Module.Basis.not_isCentralizerRegular_of_mem_zeroLocus_vanishingIdeal`: the nonregular
  elements form a Zariski-closed set.
* `Module.Basis.vanishingIdeal_setOfPred_isCentralizerRegular_eq_bot`: over an infinite field
  the regular elements are Zariski dense.
* `LieAlgebra.exists_isRegular_and_isCentralizerRegular`: over an infinite field some element is
  regular both in Mathlib's sense and in the sense of this file.
* `LieAlgebra.lift_eval_eq_zero_of_forall_isCentralizerRegular_of_mem`: over an infinite field the
  regular elements of a subspace containing one are Zariski dense in it, as polynomial functions on
  `L` vanishing at them vanish on the subspace.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, Chapter 4.
-/

public section

open LinearMap Module MvPolynomial

namespace LieAlgebra

universe u

variable (K : Type*) {L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

/-- An element `x` of a Lie algebra is **regular** when its centralizer `ker (ad x)` has minimal
dimension among the centralizers of all elements. The dimension is the cardinal `Module.rank`, so
that an infinite-dimensional centralizer is never smaller than a finite-dimensional one. Over a
field of characteristic zero this is the dimension of the group centralizer `C_G(x)` when the Lie
algebra is that of an affine algebraic group `G`. This differs from Mathlib's
`LieAlgebra.IsRegular`, which asks that the coefficient of index `LieAlgebra.rank` of the
characteristic polynomial of `ad x` be nonzero, and from minimality of the dimension of the Engel
subalgebra, the generalized `0`-eigenspace of `ad x`. -/
def IsCentralizerRegular (x : L) : Prop :=
  ∀ y : L, Module.rank K (ker (ad K L x)) ≤ Module.rank K (ker (ad K L y))

variable {K}

/-- Unfold `LieAlgebra.IsCentralizerRegular`. -/
theorem isCentralizerRegular_iff {x : L} :
    IsCentralizerRegular K x ↔
      ∀ y : L, Module.rank K (ker (ad K L x)) ≤ Module.rank K (ker (ad K L y)) :=
  Iff.rfl

/-- In finite dimension, an element is regular exactly when `finrank K (ker (ad x))` is minimal. -/
theorem isCentralizerRegular_iff_forall_finrank_ker_le [FiniteDimensional K L] {x : L} :
    IsCentralizerRegular K x ↔ ∀ y : L, finrank K (ker (ad K L x)) ≤ finrank K (ker (ad K L y)) :=
  forall_congr' fun _ ↦ by rw [← finrank_eq_rank, ← finrank_eq_rank, Nat.cast_le]

variable (K L) in
/-- Every Lie algebra has a regular element. -/
theorem exists_isCentralizerRegular : ∃ x : L, IsCentralizerRegular K x :=
  ⟨_, fun y ↦ Function.argmin_le (fun x : L ↦ Module.rank K (ker (ad K L x))) y⟩

/-- Two regular elements have centralizers of the same dimension. -/
theorem IsCentralizerRegular.rank_ker_eq {x y : L} (hx : IsCentralizerRegular K x)
    (hy : IsCentralizerRegular K y) :
    Module.rank K (ker (ad K L x)) = Module.rank K (ker (ad K L y)) :=
  (hx y).antisymm (hy x)

/-- Two regular elements have centralizers with the same `Module.finrank`. -/
theorem IsCentralizerRegular.finrank_ker_eq {x y : L} (hx : IsCentralizerRegular K x)
    (hy : IsCentralizerRegular K y) :
    finrank K (ker (ad K L x)) = finrank K (ker (ad K L y)) :=
  congrArg Cardinal.toNat (hx.rank_ker_eq hy)

/-- Given one regular element `x₀`, an element is regular exactly when its centralizer is no
larger than that of `x₀`. -/
theorem IsCentralizerRegular.isCentralizerRegular_iff_rank_ker_le {x₀ : L}
    (hx₀ : IsCentralizerRegular K x₀) {x : L} :
    IsCentralizerRegular K x ↔ Module.rank K (ker (ad K L x)) ≤ Module.rank K (ker (ad K L x₀)) :=
  ⟨fun hx ↦ hx x₀, fun h y ↦ h.trans (hx₀ y)⟩

/-- In finite dimension, an element `x` is regular exactly when `ad x` has maximal rank. -/
theorem isCentralizerRegular_iff_forall_finrank_range_le [FiniteDimensional K L] {x : L} :
    IsCentralizerRegular K x ↔
      ∀ y : L, finrank K (range (ad K L y)) ≤ finrank K (range (ad K L x)) := by
  rw [isCentralizerRegular_iff_forall_finrank_ker_le]
  refine forall_congr' fun y ↦ ?_
  have hx := (ad K L x).finrank_range_add_finrank_ker
  have hy := (ad K L y).finrank_range_add_finrank_ker
  omega

/-- Given one regular element `x₀` of a finite-dimensional Lie algebra, an element `x` is regular
exactly when `ad x` has rank at least that of `ad x₀`. -/
theorem IsCentralizerRegular.isCentralizerRegular_iff_finrank_range_le [FiniteDimensional K L]
    {x₀ : L} (hx₀ : IsCentralizerRegular K x₀) {x : L} :
    IsCentralizerRegular K x ↔ finrank K (range (ad K L x₀)) ≤ finrank K (range (ad K L x)) := by
  rw [isCentralizerRegular_iff_forall_finrank_range_le] at hx₀ ⊢
  exact ⟨fun h ↦ h x₀, fun h y ↦ (hx₀ y).trans h⟩

/-- Regularity is invariant under multiplication by a nonzero scalar. -/
@[simp]
theorem isCentralizerRegular_smul_iff {c : K} (hc : c ≠ 0) {x : L} :
    IsCentralizerRegular K (c • x) ↔ IsCentralizerRegular K x := by
  simp only [isCentralizerRegular_iff]
  rw [_root_.map_smul, ker_smul _ _ hc]

/-- Regularity is invariant under negation. -/
@[simp]
theorem isCentralizerRegular_neg_iff {x : L} :
    IsCentralizerRegular K (-x) ↔ IsCentralizerRegular K x := by
  simpa only [neg_one_smul] using isCentralizerRegular_smul_iff (K := K) (x := x)
    (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))

/-- **In finite dimension, `0` is regular exactly in an abelian Lie algebra.** In a
finite-dimensional Lie algebra the centralizer of `0` is everything, so `0` is regular exactly
when every centralizer is everything. -/
@[simp]
theorem isCentralizerRegular_zero_iff [FiniteDimensional K L] :
    IsCentralizerRegular K (0 : L) ↔ IsLieAbelian L := by
  rw [isCentralizerRegular_iff_forall_finrank_ker_le, _root_.map_zero, ker_zero, finrank_top]
  refine ⟨fun h ↦ ⟨fun y z ↦ ?_⟩, fun _ y ↦ ?_⟩
  · have hy : ker (ad K L y) = ⊤ := Submodule.eq_top_of_finrank_eq ((h y).antisymm' <|
      Submodule.finrank_le _)
    rw [← ad_apply (R := K), ← mem_ker, hy]
    exact Submodule.mem_top
  · rw [ad_eq_zero_of_isLieAbelian, ker_zero, finrank_top]

/-- In an abelian Lie algebra every element is regular. -/
@[simp]
theorem isCentralizerRegular_of_isLieAbelian [IsLieAbelian L] (x : L) :
    IsCentralizerRegular K x := fun y ↦ by
  rw [ad_eq_zero_of_isLieAbelian, ad_eq_zero_of_isLieAbelian]

end LieAlgebra

/-! ### Zariski openness and density -/

namespace Module.Basis

open LieAlgebra

variable {K : Type*} {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {ι : Type*} [Finite ι] (b : Basis ι K L)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The nonregular elements form a Zariski-closed set.** If no element of a set `S` is regular,
then no `x` whose coordinates lie in the common zero locus of the polynomials vanishing on the
coordinates of `S` is regular. -/
theorem not_isCentralizerRegular_of_mem_zeroLocus_vanishingIdeal {S : Set L}
    (hS : ∀ y ∈ S, ¬IsCentralizerRegular K y) {x : L}
    (hx : b.equivFun x ∈ zeroLocus K (vanishingIdeal K (b.equivFun '' S))) :
    ¬IsCentralizerRegular K x := by
  have := Module.Finite.of_basis b
  obtain ⟨x₀, hx₀⟩ := exists_isCentralizerRegular K L
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp [vanishingIdeal_empty] at hx
  -- With `p` the rank of `ad x₀`, nonregularity is the closed condition `rank (ad y) ≤ p - 1`.
  have hlt : ∀ y ∈ S, finrank K (range (ad K L y)) < finrank K (range (ad K L x₀)) := fun y hy ↦
    not_le.1 fun h ↦ hS y hy (hx₀.isCentralizerRegular_iff_finrank_range_le.2 h)
  have hle := (ad K L).toLinearMap.finrank_range_le_of_mem_zeroLocus_vanishingIdeal b
    (p := finrank K (range (ad K L x₀)) - 1) (fun y hy ↦ by
      have := hlt y hy
      simp only [LieHom.coe_toLinearMap]
      omega) hx
  have := hlt y₀ hy₀
  simp only [LieHom.coe_toLinearMap] at hle
  rw [hx₀.isCentralizerRegular_iff_finrank_range_le]
  omega

/-- **The regular elements are Zariski dense.** Over an infinite field, the only polynomial
vanishing on the coordinates of every regular element is zero. -/
theorem vanishingIdeal_setOfPred_isCentralizerRegular_eq_bot [Infinite K] :
    vanishingIdeal K (b.equivFun '' {x : L | IsCentralizerRegular K x}) = ⊥ := by
  have := Module.Finite.of_basis b
  obtain ⟨x₀, hx₀⟩ := exists_isCentralizerRegular K L
  simp_rw [hx₀.isCentralizerRegular_iff_finrank_range_le]
  exact (ad K L).toLinearMap.vanishingIdeal_setOfPred_le_finrank_range_eq_bot b le_rfl

end Module.Basis

namespace LieAlgebra

variable (K : Type*) (L : Type*) [Field K] [Infinite K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- **Some element is regular in both senses.** Over an infinite field, some element of `L` is
both `LieAlgebra.IsRegular` and `LieAlgebra.IsCentralizerRegular`. -/
theorem exists_isRegular_and_isCentralizerRegular :
    ∃ x : L, IsRegular K x ∧ IsCentralizerRegular K x := by
  classical
  let b := Module.finBasis K L
  have hq := polyCharpoly_coeff_rank_ne_zero K L b
  by_contra! h
  refine hq (Ideal.mem_bot.mp ?_)
  rw [← b.vanishingIdeal_setOfPred_isCentralizerRegular_eq_bot, mem_vanishingIdeal_iff]
  rintro _ ⟨x, hx, rfl⟩
  have hreg := mt (h x) (not_not.mpr hx)
  rw [isRegular_iff_coeff_polyCharpoly_rank_ne_zero (b := b), not_not] at hreg
  simpa [Module.Basis.equivFun_apply] using hreg

variable {K L} in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The regular elements of a subspace are Zariski dense in it.** Over an infinite field, let
`V` be a subspace of a finite-dimensional Lie algebra `L` containing a regular element of `L`. A
polynomial function on `L` vanishing at every regular element of `V` vanishes on all of `V`. -/
theorem lift_eval_eq_zero_of_forall_isCentralizerRegular_of_mem {V : Submodule K L}
    (hV : ∃ x₀ ∈ V, IsCentralizerRegular K x₀) {p : SymmetricAlgebra K (Dual K L)}
    (hp : ∀ y ∈ V, IsCentralizerRegular K y → SymmetricAlgebra.lift (Dual.eval K L y) p = 0)
    {x : L} (hx : x ∈ V) : SymmetricAlgebra.lift (Dual.eval K L x) p = 0 := by
  classical
  obtain ⟨x₀, hx₀V, hx₀⟩ := hV
  let b := Module.finBasis K V
  -- the restriction of `p` to `V`, as a polynomial in the coordinates of `b`
  set P := SymmetricAlgebra.equivMvPolynomial b.dualBasis
    (SymmetricAlgebra.map K V.subtype.dualMap p)
  have hP (v : V) :
      eval (b.equivFun v) P = SymmetricAlgebra.lift (Dual.eval K L v) p := by
    rw [← b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis,
      SymmetricAlgebra.lift_eval_map_dualMap, Submodule.subtype_apply]
  -- the regular elements of `V` are those where `ad` has rank at least that of `ad x₀`
  have hdense :=
    ((ad K L).toLinearMap ∘ₗ V.subtype).vanishingIdeal_setOfPred_le_finrank_range_eq_bot b
      (x₀ := ⟨x₀, hx₀V⟩) le_rfl
  have hP0 : P = 0 := by
    rw [← Ideal.mem_bot, ← hdense, mem_vanishingIdeal_iff]
    rintro _ ⟨v, hv, rfl⟩
    rw [aeval_eq_eval, hP]
    exact hp v v.property (hx₀.isCentralizerRegular_iff_finrank_range_le.mpr hv)
  simpa [hP0] using (hP ⟨x, hx⟩).symm

end LieAlgebra

/-! ### Extension of the ground field -/

namespace LieAlgebra

open TensorProduct

/-- **Regularity of an element is unchanged by extending the field.** For a finite-dimensional Lie
algebra `L` over an infinite field `K` and an extension `A` of `K`, the centralizer of `1 ⊗ x` in
`A ⊗[K] L` has minimal dimension exactly when the centralizer of `x` in `L` has. -/
@[simp]
theorem isCentralizerRegular_one_tmul_iff {K L : Type*} (A : Type*) [Field K] [Infinite K]
    [Field A] [Algebra K A] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {x : L} :
    IsCentralizerRegular A ((1 : A) ⊗ₜ[K] x) ↔ IsCentralizerRegular K x := by
  classical
  have hrank (y : L) : finrank A (range (ad A (A ⊗[K] L) (1 ⊗ₜ[K] y))) =
      finrank K (range (ad K L y)) := by
    rw [ad_eq_toEnd, LieModule.toEnd_baseChange, LinearMap.range_baseChange, ad_eq_toEnd,
      Submodule.finrank_baseChange_of_isComplemented _ (exists_isCompl _)]
  rw [isCentralizerRegular_iff_forall_finrank_range_le,
    isCentralizerRegular_iff_forall_finrank_range_le]
  refine ⟨fun h y ↦ by simpa only [hrank] using h (1 ⊗ₜ[K] y), fun h z ↦ ?_⟩
  -- With `z = ∑ aᵢ ⊗ vᵢ`, the matrix of `ad z` is the value at `a` of a matrix of polynomials whose
  -- value at a point `k` over `K` is the matrix of `ad (∑ kᵢ vᵢ)`.
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  let b := Module.finBasis K L
  let P : Matrix _ _ (MvPolynomial (A × L) K) :=
    Matrix.of fun r c ↦ ∑ i ∈ S, C (toMatrix b b (ad K L i.2) r c) * X i
  have hA : toMatrix (b.baseChange A) (b.baseChange A)
      (ad A (A ⊗[K] L) (∑ i ∈ S, i.1 ⊗ₜ i.2)) = P.map (aeval Prod.fst) := by
    ext r c
    simp [P, toMatrix_apply, Algebra.smul_def, mul_comm]
  have hK (k : A × L → K) :
      toMatrix b b (ad K L (∑ i ∈ S, k i • i.2)) = P.map (eval k) := by
    ext r c
    simp [P, toMatrix_apply, mul_comm]
  obtain ⟨k, hk⟩ := P.exists_rank_map_aeval_le (Prod.fst : A × L → A)
  rw [← hA, ← hK, rank_toMatrix, rank_toMatrix] at hk
  exact hk.trans ((h _).trans (hrank x).ge)

end LieAlgebra

/-! ### Invariance under Lie algebra isomorphisms -/

namespace LieEquiv

open LieAlgebra

universe u v

variable {K : Type*} {L : Type u} {L' : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  [LieRing L'] [LieAlgebra K L']

/-- The adjoint endomorphisms of corresponding elements under a Lie algebra isomorphism
have ranges of the same dimension, even for infinite-dimensional Lie algebras. -/
@[simp]
theorem finrank_range_ad_apply (e : L ≃ₗ⁅K⁆ L') (x : L) :
    finrank K (range (ad K L' (e x))) = finrank K (range (ad K L x)) := by
  rw [← conj_ad_apply, LinearEquiv.conj_apply, LinearEquiv.range_comp,
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]

/-- The adjoint endomorphisms of corresponding elements under a Lie algebra isomorphism have
eigenspaces of the same dimension, even for infinite-dimensional Lie algebras. -/
@[simp]
theorem finrank_eigenspace_ad_apply (e : L ≃ₗ⁅K⁆ L') (x : L) (μ : K) :
    finrank K ((ad K L' (e x)).eigenspace μ) = finrank K ((ad K L x).eigenspace μ) := by
  rw [TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv) (f := ad K L x)
    (g := ad K L' (e x)) (fun y ↦ e.map_lie x y) μ]
  exact (e.toLinearEquiv.ofSubmodule' _).finrank_eq.symm

/-- **Regularity is invariant under Lie algebra isomorphisms**, in particular under the adjoint
action of a group acting by Lie algebra automorphisms. -/
@[simp]
theorem isCentralizerRegular_apply_iff (e : L ≃ₗ⁅K⁆ L') {x : L} :
    IsCentralizerRegular K (e x) ↔ IsCentralizerRegular K x := by
  refine ⟨fun h y ↦ ?_, fun h y' ↦ ?_⟩
  · have := Cardinal.lift_le.{u}.2 (h (e y))
    rwa [lift_rank_ker_ad_apply, lift_rank_ker_ad_apply, Cardinal.lift_le] at this
  · obtain ⟨y, rfl⟩ := e.surjective y'
    rw [← Cardinal.lift_le.{u}, coe_toLieHom, lift_rank_ker_ad_apply,
      lift_rank_ker_ad_apply, Cardinal.lift_le]
    exact h y

end LieEquiv
