/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Geometry
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Evaluation.Dual

/-!
# The Schur map for a weight Levi

The entries of the `d`-fold Kronecker power of the generic block-diagonal matrix are
homogeneous of degree `d`. Applying a linear functional on that homogeneous component to
these entries gives the Schur map. Over a local ring with residue field of size at least
`d + N`, Kronecker powers of the invertible block-diagonal matrices span its image, even
after mapping the matrices to another coefficient ring.

This is the block-diagonal version of the spanning argument in Benson and Doty,
*Schur–Weyl duality over finite fields*, and corresponds to
`New.Average.eq_top_of_schurMap_eq_leviMonomialValues` in lsernau/grh-lean at `72fead1`.
-/

public noncomputable section

open Matrix MvPolynomial

namespace TauCeti.GeneralLinear

variable {N d : ℕ} {R : Type*} [CommRing R]

/-- Every entry of the generic block-diagonal matrix is homogeneous of degree one. -/
theorem isHomogeneous_weightLeviPolynomialGenericMatrix (w : Fin N → ℤ) (i j : Fin N) :
    (weightLeviPolynomialGenericMatrix R w i j).IsHomogeneous 1 := by
  by_cases h : w i = w j
  · rw [weightLeviPolynomialGenericMatrix_apply_of_eq R w h]
    exact isHomogeneous_X _ _
  · rw [weightLeviPolynomialGenericMatrix_apply_of_ne R w h]
    exact isHomogeneous_zero _ _ _

/-- Apply a functional on degree-`d` polynomials to the entries of the generic Kronecker power. -/
def blockSchurMap (w : Fin N → ℤ) (d : ℕ) :
    Module.Dual R (homogeneousSubmodule (WeightLeviIndex w) R d) →ₗ[R]
      Matrix (Fin d → Fin N) (Fin d → Fin N) R where
  toFun l := Matrix.of fun a b ↦ l
    ⟨(weightLeviPolynomialGenericMatrix R w).kroneckerPower (Fin d) a b,
      by
        simpa using (weightLeviPolynomialGenericMatrix R w).isHomogeneous_kroneckerPower
          (isHomogeneous_weightLeviPolynomialGenericMatrix w) a b⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Each matrix entry of the Schur map is the functional applied to the corresponding
homogeneous entry of the generic Kronecker power. -/
@[simp]
theorem blockSchurMap_apply (w : Fin N → ℤ)
    (l : Module.Dual R (homogeneousSubmodule (WeightLeviIndex w) R d)) (a b : Fin d → Fin N) :
    blockSchurMap w d l a b = l
      ⟨(weightLeviPolynomialGenericMatrix R w).kroneckerPower (Fin d) a b,
        by
          simpa using (weightLeviPolynomialGenericMatrix R w).isHomogeneous_kroneckerPower
            (isHomogeneous_weightLeviPolynomialGenericMatrix w) a b⟩ := (rfl)

/-- The Schur map sends evaluation to the Kronecker power of the evaluated matrix. -/
@[simp]
theorem blockSchurMap_aeval (w : Fin N → ℤ) (y : WeightLeviIndex w → R) :
    blockSchurMap w d ((aeval y).toLinearMap.comp
        (homogeneousSubmodule (WeightLeviIndex w) R d).subtype) =
      ((weightLeviPolynomialGenericMatrix R w).map (eval y)).kroneckerPower (Fin d) := by
  ext a b
  simp [kroneckerPower_apply]

/-- If the residue field of `W` has at least `d + N` elements, a submodule containing every
form whose Schur image is a Kronecker power of a Levi matrix mapped along `ι` is the whole dual. -/
theorem eq_top_of_blockSchurMap_eq_kroneckerPower_leviSubgroup {W : Type*}
    [CommRing W] [IsLocalRing W] (w : Fin N → ℤ) (ι : W →+* R)
    (hcard : ((d + N : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    (S : Submodule R (Module.Dual R (homogeneousSubmodule (WeightLeviIndex w) R d)))
    (hS : ∀ l (g : TauCeti.leviSubgroup w W), blockSchurMap w d l =
      ((g.val : Matrix (Fin N) (Fin N) W).map ι).kroneckerPower (Fin d) → l ∈ S) : S = ⊤ := by
  have hdet : (weightLeviPolynomialGenericMatrix W w).det.IsHomogeneous N := by
    simpa using (weightLeviPolynomialGenericMatrix W w).isHomogeneous_det
      (isHomogeneous_weightLeviPolynomialGenericMatrix w)
  have hrange := range_weightLeviPolynomialGenericMatrix_map_eval W w
  have hone : (1 : Matrix (Fin N) (Fin N) W) ∈
      Set.range (fun g : TauCeti.leviSubgroup w W ↦ (g.val : Matrix (Fin N) (Fin N) W)) :=
    ⟨1, rfl⟩
  rw [← hrange] at hone
  obtain ⟨y₀, _⟩ := hone
  apply top_le_iff.mp
  rw [← hdet.span_range_aeval_eq_top ι hcard ⟨y₀.val, y₀.property⟩]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, rfl⟩
  have hy := Set.mem_range_self (f := fun y : {y : WeightLeviIndex w → W //
    IsUnit (eval y (weightLeviPolynomialGenericMatrix W w).det)} ↦
      (weightLeviPolynomialGenericMatrix W w).map (eval y.val)) y
  rw [hrange] at hy
  obtain ⟨g, hg⟩ := hy
  dsimp only at hg
  exact hS _ g (by rw [blockSchurMap_aeval, weightLeviPolynomialGenericMatrix_map_eval_comp, ← hg])

/-- Over a local ring `W` with residue field of size at least `d + N`, the `d`-fold Kronecker
powers of Levi matrices, mapped along `ι`, span the image of the block Schur map over `R`. -/
theorem span_kroneckerPower_leviSubgroup_eq_range {W : Type*} [CommRing W] [IsLocalRing W]
    (w : Fin N → ℤ) (ι : W →+* R)
    (hcard : ((d + N : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W)) :
    Submodule.span R (Set.range fun g : TauCeti.leviSubgroup w W ↦
      (((g.val : GL (Fin N) W) : Matrix (Fin N) (Fin N) W).map ι).kroneckerPower (Fin d)) =
      LinearMap.range (blockSchurMap w d) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have hg := Set.mem_range_self (f := fun g : TauCeti.leviSubgroup w W ↦
      (g.val : Matrix (Fin N) (Fin N) W)) g
    rw [← range_weightLeviPolynomialGenericMatrix_map_eval W w] at hg
    obtain ⟨y, hy⟩ := hg
    dsimp only at hy
    exact ⟨(aeval (ι ∘ y.val)).toLinearMap.comp (homogeneousSubmodule _ _ _).subtype,
      by rw [blockSchurMap_aeval, weightLeviPolynomialGenericMatrix_map_eval_comp, hy]⟩
  · rw [← Submodule.map_top, Submodule.map_le_iff_le_comap]
    apply top_le_iff.mpr
    apply eq_top_of_blockSchurMap_eq_kroneckerPower_leviSubgroup w ι hcard
    intro l g hl
    rw [Submodule.mem_comap, hl]
    exact Submodule.subset_span ⟨g, rfl⟩

end TauCeti.GeneralLinear
