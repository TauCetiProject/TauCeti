/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Geometry
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Kronecker
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.MvPolynomial.Evaluation.Dual

/-!
# The Schur map for a weight Levi

The entries of the `d`-fold Kronecker power of the generic block-diagonal matrix are
homogeneous of degree `d` in the ambient matrix coordinates. Applying a linear functional
on that homogeneous component to these entries gives the Schur map. Over a local ring
with residue field of size at least `d + Fintype.card n`, where `n` indexes the matrix,
Kronecker powers of the invertible block-diagonal matrices span its image, even after
mapping the matrices to another coefficient ring.

This is the block-diagonal version of the spanning argument in Benson and Doty,
*Schur–Weyl duality over finite fields*, and corresponds to
`New.Average.eq_top_of_schurMap_eq_leviMonomialValues` in lsernau/grh-lean at `72fead1`.
The column map corresponds to `New.Average.tensorOrbit` in the same source.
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

/-- Extract a column of the Schur map as a linear function of its input. -/
def blockSchurColumn (w : n → α) (a : Fin d → n) :
    Module.Dual R (homogeneousSubmodule (n × n) R d) →ₗ[R] ((Fin d → n) → R) :=
  (LinearMap.proj a ∘ₗ (Matrix.colLinearEquiv (Fin d → n) (Fin d → n) R R).toLinearMap) ∘ₗ
    blockSchurMap w d

/-- The Schur column map is the Schur map followed by projection onto column `a`. -/
theorem blockSchurColumn_def (w : n → α) (a : Fin d → n) :
    blockSchurColumn (R := R) w a =
      (LinearMap.proj a ∘ₗ (Matrix.colLinearEquiv (Fin d → n) (Fin d → n) R R).toLinearMap) ∘ₗ
        blockSchurMap w d := (rfl)

/-- Evaluate a Schur column by taking the corresponding column of the Schur matrix. -/
@[simp] theorem blockSchurColumn_apply (w : n → α) (a : Fin d → n)
    (l : Module.Dual R (homogeneousSubmodule (n × n) R d)) :
    blockSchurColumn w a l = (blockSchurMap w d l).col a := (rfl)

/-- The Schur map sends evaluation at ambient coordinates to the Kronecker power of the
block-diagonal matrix specified by those coordinates. -/
@[simp]
theorem blockSchurMap_aeval (w : n → α) (y : n × n → R) :
    blockSchurMap w d ((aeval y).toLinearMap.comp (homogeneousSubmodule (n × n) R d).subtype) =
      ((weightLeviPolynomialGenericMatrix R w).map (eval (y ∘ Subtype.val))).kroneckerPower
        (Fin d) := by
  ext a b
  simp [eval_rename, kroneckerPower_apply]

variable [Fintype n] [DecidableEq n] {W : Type*} [CommRing W]

private theorem range_blockSchurMap_aeval (w : n → α) (ι : W →+* R) (d : ℕ) :
    Set.range (fun y : {y : n × n → W //
        IsUnit (eval y (rename Subtype.val (weightLeviPolynomialGenericMatrix W w).det))} ↦
      blockSchurMap w d ((aeval (ι ∘ y.val)).toLinearMap.comp
        (homogeneousSubmodule (n × n) R d).subtype)) =
    Set.range (fun g : TauCeti.leviSubgroup w W ↦
      leviKroneckerPower w ι d g) := by
  ext A
  simp only [Set.mem_range, blockSchurMap_aeval, leviKroneckerPower_apply, Function.comp_assoc,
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
      leviKroneckerPower w ι d g → l ∈ S) : S = ⊤ := by
  have hdet : (rename Subtype.val (weightLeviPolynomialGenericMatrix W w).det).IsHomogeneous
      (Fintype.card n) := by
    apply IsHomogeneous.rename_isHomogeneous
    simpa using (weightLeviPolynomialGenericMatrix W w).isHomogeneous_det
      (isHomogeneous_weightLeviPolynomialGenericMatrix w)
  have hrange := range_blockSchurMap_aeval w ι d
  have hn := Set.range_nonempty (fun g : TauCeti.leviSubgroup w W ↦
    leviKroneckerPower w ι d g)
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
      leviKroneckerPower w ι d g) =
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

end TauCeti.GeneralLinear
