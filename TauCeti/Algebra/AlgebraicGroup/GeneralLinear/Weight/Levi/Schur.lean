/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Geometry
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.MvPolynomial.Evaluation.Dual

import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WordMonomial
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# The Schur map for a weight Levi

The entries of the `d`-fold Kronecker power of the generic block-diagonal matrix are
homogeneous of degree `d` in the ambient matrix coordinates. Applying a linear functional
on that homogeneous component to these entries gives the Schur map. Over a local ring
with residue field of size at least `d + Fintype.card n`, where `n` indexes the matrix,
Kronecker powers of the invertible block-diagonal matrices span its image, even after
mapping the matrices to another coefficient ring.

For a functional defined on all polynomials, the entry at a pair of words `(a, b)` is its value at
the monomial `∏ k, X (a k, b k)` if each pair of letters lies in a block, and zero otherwise
(`TauCeti.GeneralLinear.blockSchurMap_comp_subtype_apply`).

Over any commutative semiring, the image of the Schur map consists of the matrices that vanish
outside the blocks and are invariant under simultaneous permutations of the tensor places
(`TauCeti.GeneralLinear.mem_range_blockSchurMap_iff`). It contains the identity and the Kronecker
powers of the block-diagonal matrices, and it is closed under multiplication
(`TauCeti.GeneralLinear.one_mem_range_blockSchurMap`,
`TauCeti.GeneralLinear.mul_mem_range_blockSchurMap`).

For a constant labelling there is no block condition, and over a commutative ring and a finite
index type this image is the matrix form of the Schur algebra `TauCeti.SchurAlgebra`:
`TauCeti.SchurAlgebra.equivWordHecke` identifies that algebra with the permutation Hecke algebra
of the invariant matrices on pairs of words, and
`TauCeti.SchurAlgebra.mul_apply_homogeneousWordMonomial` is the matrix product there. The lemmas
here add the block condition of an arbitrary labelling and need neither subtraction nor, except for
products, a finite index type; both accounts rest on
`TauCeti.MatrixMonoid.wordPairCount_eq_wordPairCount_iff`.

This is the block-diagonal version of the spanning argument in Benson and Doty,
*Schur–Weyl duality over finite fields*, and corresponds to
`New.Average.eq_top_of_schurMap_eq_leviMonomialValues` in lsernau/grh-lean at `72fead1`.
-/

public noncomputable section

open Matrix MvPolynomial

namespace TauCeti.GeneralLinear

variable {d : ℕ} {n α R : Type*} [DecidableEq α] [CommSemiring R]

private theorem rename_kroneckerPower_mem_homogeneousSubmodule (w : n → α) (a b : Fin d → n) :
    rename Subtype.val ((weightLeviPolynomialGenericMatrix R w).kroneckerPower (Fin d) a b) ∈
      homogeneousSubmodule (n × n) R d := by
  apply (mem_homogeneousSubmodule _ _).2
  apply IsHomogeneous.rename_isHomogeneous
  simpa using (weightLeviPolynomialGenericMatrix R w).isHomogeneous_kroneckerPower
    (isHomogeneous_weightLeviPolynomialGenericMatrix w) a b

/-- Apply a functional on the degree-`d` polynomials in all matrix entries to the entries of
the generic block-diagonal Kronecker power. -/
def blockSchurMap (w : n → α) (d : ℕ) :
    Module.Dual R (homogeneousSubmodule (n × n) R d) →ₗ[R] Matrix (Fin d → n) (Fin d → n) R where
  toFun l := Matrix.of fun a b ↦ l
    ⟨rename Subtype.val ((weightLeviPolynomialGenericMatrix R w).kroneckerPower (Fin d) a b),
      rename_kroneckerPower_mem_homogeneousSubmodule w a b⟩
  map_add' _ _ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, LinearMap.add_apply]
  map_smul' _ _ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, LinearMap.smul_apply, RingHom.id_apply]

/-- Each matrix entry of the Schur map is the functional applied to the corresponding
homogeneous entry of the generic Kronecker power, written in ambient coordinates. -/
@[simp]
theorem blockSchurMap_apply (w : n → α)
    (l : Module.Dual R (homogeneousSubmodule (n × n) R d)) (a b : Fin d → n) :
    blockSchurMap w d l a b = l
      ⟨rename Subtype.val ((weightLeviPolynomialGenericMatrix R w).kroneckerPower (Fin d) a b),
        by exact rename_kroneckerPower_mem_homogeneousSubmodule w a b⟩ := (rfl)

/-- The Schur map sends evaluation at ambient coordinates to the Kronecker power of the
block-diagonal matrix specified by those coordinates. -/
@[simp]
theorem blockSchurMap_aeval (w : n → α) (y : n × n → R) :
    blockSchurMap w d ((aeval y).toLinearMap.comp (homogeneousSubmodule (n × n) R d).subtype) =
      ((weightLeviPolynomialGenericMatrix R w).map (eval (y ∘ Subtype.val))).kroneckerPower
        (Fin d) := by
  ext a b
  simp [eval_rename, kroneckerPower_apply]

/-- The entry `(a, b)` of the block Schur map of a form `l` on all polynomials is `l` at the
monomial `∏ k, X (a k, b k)` if each pair `(a k, b k)` lies in a block of `w`, and zero
otherwise. -/
theorem blockSchurMap_comp_subtype_apply (w : n → α) (l : Module.Dual R (MvPolynomial (n × n) R))
    (a b : Fin d → n) :
    blockSchurMap w d (l ∘ₗ (homogeneousSubmodule (n × n) R d).subtype) a b =
      if ∀ k, w (a k) = w (b k) then l (monomial (∑ k, Finsupp.single (a k, b k) 1) 1)
      else 0 := by
  simp only [blockSchurMap_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    kroneckerPower_apply]
  split_ifs with h
  · rw [map_prod, monomial_sum_one]
    refine congrArg l (Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [weightLeviPolynomialGenericMatrix_apply_of_eq R w (h k), rename_X, X]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ k)
      (weightLeviPolynomialGenericMatrix_apply_of_ne R w hk), map_zero, map_zero]

variable [Fintype n] [DecidableEq n] {W : Type*} [CommRing W]

private theorem range_blockSchurMap_aeval (w : n → α) (ι : W →+* R) (d : ℕ) :
    Set.range (fun y : {y : n × n → W //
        IsUnit (eval y (rename Subtype.val (weightLeviPolynomialGenericMatrix W w).det))} ↦
      blockSchurMap w d ((aeval (ι ∘ y.val)).toLinearMap.comp
        (homogeneousSubmodule (n × n) R d).subtype)) =
    Set.range (fun g : TauCeti.leviSubgroup w W ↦
      ((g.val : Matrix n n W).map ι).kroneckerPower (Fin d)) := by
  ext A
  simp only [Set.mem_range, blockSchurMap_aeval, Function.comp_assoc,
    weightLeviPolynomialGenericMatrix_map_eval_comp]
  constructor
  · rintro ⟨y, rfl⟩
    let z : {z : WeightLeviIndex w → W //
        IsUnit (eval z (weightLeviPolynomialGenericMatrix W w).det)} :=
      ⟨y.val ∘ Subtype.val, by simpa only [eval_rename] using y.property⟩
    obtain ⟨g, hg⟩ := (range_weightLeviPolynomialGenericMatrix_map_eval W w).le
      (Set.mem_range_self z)
    dsimp only at hg
    exact ⟨g, by rw [hg]⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨z, hz⟩ := (range_weightLeviPolynomialGenericMatrix_map_eval W w).ge
      (Set.mem_range_self g)
    -- Extend the block coordinates to an ambient evaluation point.
    obtain ⟨y, hy⟩ := Subtype.val_injective.surjective_comp_right z.val
    dsimp only at hy hz
    refine ⟨⟨y, ?_⟩, ?_⟩
    · simpa only [eval_rename, hy] using z.property
    · rw [hy, hz]

/-- If the residue field of `W` has at least `d + Fintype.card n` elements, a submodule containing
every form whose Schur image is a Kronecker power of a Levi matrix mapped along `ι` is the
whole dual of the degree-`d` polynomials in the ambient matrix entries. -/
theorem eq_top_of_blockSchurMap_eq_kroneckerPower_leviSubgroup [IsLocalRing W]
    (w : n → α) (ι : W →+* R)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    (S : Submodule R (Module.Dual R (homogeneousSubmodule (n × n) R d)))
    (hS : ∀ l (g : TauCeti.leviSubgroup w W), blockSchurMap w d l =
      ((g.val : Matrix n n W).map ι).kroneckerPower (Fin d) → l ∈ S) : S = ⊤ := by
  have hdet : (rename Subtype.val (weightLeviPolynomialGenericMatrix W w).det).IsHomogeneous
      (Fintype.card n) := by
    apply IsHomogeneous.rename_isHomogeneous
    simpa using (weightLeviPolynomialGenericMatrix W w).isHomogeneous_det
      (isHomogeneous_weightLeviPolynomialGenericMatrix w)
  have hrange := range_blockSchurMap_aeval w ι d
  have hn := Set.range_nonempty (fun g : TauCeti.leviSubgroup w W ↦
    ((g.val : Matrix n n W).map ι).kroneckerPower (Fin d))
  rw [← hrange, Set.range_nonempty_iff_nonempty] at hn
  obtain ⟨y₀⟩ := hn
  apply top_le_iff.mp
  rw [← hdet.span_range_aeval_eq_top ι hcard ⟨y₀.val, y₀.property⟩]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨g, hg⟩ := hrange.le (Set.mem_range_self y)
  exact hS _ g hg.symm

/-- Over a local ring `W` with residue field of size at least `d + Fintype.card n`, the `d`-fold
Kronecker powers of Levi matrices, mapped along `ι`, span the image of the block Schur map. -/
theorem span_kroneckerPower_leviSubgroup_eq_range [IsLocalRing W]
    (w : n → α) (ι : W →+* R)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W)) :
    Submodule.span R (Set.range fun g : TauCeti.leviSubgroup w W ↦
      ((g.val : Matrix n n W).map ι).kroneckerPower (Fin d)) =
      LinearMap.range (blockSchurMap w d) := by
  apply le_antisymm
  · rw [← range_blockSchurMap_aeval]
    exact Submodule.span_le.2 fun _ ⟨y, hy⟩ ↦ ⟨_, hy⟩
  · rw [← Submodule.map_top, Submodule.map_le_iff_le_comap]
    apply top_le_iff.mpr
    apply eq_top_of_blockSchurMap_eq_kroneckerPower_leviSubgroup w ι hcard
    intro l g hl
    rw [Submodule.mem_comap, hl]
    exact Submodule.subset_span ⟨g, rfl⟩

section Range

variable {n α R : Type*} [DecidableEq α] [CommSemiring R] {w : n → α}
  {A B : Matrix (Fin d → n) (Fin d → n) R}

/-- The image of the block Schur map consists of the matrices on the `d`-th tensor power that
vanish outside the blocks of `w` and are invariant under simultaneous permutations of the
tensor places. -/
theorem mem_range_blockSchurMap_iff :
    A ∈ LinearMap.range (blockSchurMap w d) ↔
      (∀ a b, (∃ k, w (a k) ≠ w (b k)) → A a b = 0) ∧
        ∀ (σ : Equiv.Perm (Fin d)) (a b : Fin d → n), A (a ∘ σ) (b ∘ σ) = A a b := by
  classical
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨fun a b ⟨k, hk⟩ ↦ ?_, fun σ a b ↦ ?_⟩
    · rw [blockSchurMap_apply, ← map_zero l]
      refine congrArg l (Subtype.ext ?_)
      simp only [kroneckerPower_apply, ZeroMemClass.coe_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (weightLeviPolynomialGenericMatrix_apply_of_ne R w hk), map_zero]
    · rw [blockSchurMap_apply, blockSchurMap_apply]
      refine congrArg l (Subtype.ext (congrArg (rename Subtype.val) ?_))
      simp only [kroneckerPower_apply]
      exact Equiv.prod_comp σ fun k ↦ weightLeviPolynomialGenericMatrix R w (a k) (b k)
  · rintro ⟨hblock, hperm⟩
    -- Take the form whose value at the monomial `∏ k, X (a k, b k)` is `A a b`.
    let c : (n × n →₀ ℕ) → R := Function.extend
      (fun ab : (Fin d → n) × (Fin d → n) ↦ MatrixMonoid.wordPairCount ab.1 ab.2)
      (fun ab ↦ A ab.1 ab.2) 0
    have hfac : (fun ab : (Fin d → n) × (Fin d → n) ↦ A ab.1 ab.2).FactorsThrough
        fun ab ↦ MatrixMonoid.wordPairCount ab.1 ab.2 := fun x y h ↦ by
      obtain ⟨σ, ha, hb⟩ := MatrixMonoid.wordPairCount_eq_wordPairCount_iff.1 h
      exact (hperm σ x.1 x.2).symm.trans (congrArg₂ A ha hb)
    have hc (a b : Fin d → n) : c (MatrixMonoid.wordPairCount a b) = A a b :=
      hfac.extend_apply 0 (a, b)
    refine ⟨(basisMonomials (n × n) R).constr R c ∘ₗ
      (homogeneousSubmodule (n × n) R d).subtype, ?_⟩
    ext a b
    rw [blockSchurMap_comp_subtype_apply]
    split_ifs with h
    · rw [← MatrixMonoid.wordPairCount_def, ← hc a b, ← (basisMonomials (n × n) R).constr_basis R c,
        coe_basisMonomials]
    · exact (hblock a b (not_forall.1 h)).symm

/-- The Kronecker power of a block-diagonal matrix lies in the image of the block Schur map. -/
theorem kroneckerPower_mem_range_blockSchurMap {M : Matrix n n R}
    (hM : ∀ i j, w i ≠ w j → M i j = 0) :
    M.kroneckerPower (Fin d) ∈ LinearMap.range (blockSchurMap w d) := by
  refine mem_range_blockSchurMap_iff.2 ⟨fun a b ⟨k, hk⟩ ↦ ?_, fun σ a b ↦ ?_⟩
  · rw [kroneckerPower_apply, Finset.prod_eq_zero (Finset.mem_univ k) (hM _ _ hk)]
  · simp only [kroneckerPower_apply]
    exact Equiv.prod_comp σ fun k ↦ M (a k) (b k)

/-- The identity matrix lies in the image of the block Schur map. -/
theorem one_mem_range_blockSchurMap [DecidableEq n] :
    (1 : Matrix (Fin d → n) (Fin d → n) R) ∈ LinearMap.range (blockSchurMap w d) := by
  rw [← kroneckerPower_one]
  exact kroneckerPower_mem_range_blockSchurMap fun i j hij ↦ one_apply_ne (ne_of_apply_ne w hij)

/-- The image of the block Schur map is closed under multiplication. -/
theorem mul_mem_range_blockSchurMap [Fintype n] (hA : A ∈ LinearMap.range (blockSchurMap w d))
    (hB : B ∈ LinearMap.range (blockSchurMap w d)) :
    A * B ∈ LinearMap.range (blockSchurMap w d) := by
  rw [mem_range_blockSchurMap_iff] at hA hB ⊢
  refine ⟨fun a b ⟨k, hk⟩ ↦ ?_, fun σ a b ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : w (a k) = w (c k)
    · rw [hB.1 c b ⟨k, hc ▸ hk⟩, mul_zero]
    · rw [hA.1 a c ⟨k, hc⟩, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl n))]
    exact Finset.sum_congr rfl fun c _ ↦ congrArg₂ (· * ·) (hA.2 σ a c) (hB.2 σ c b)

end Range

end TauCeti.GeneralLinear
