/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DeformedReflection
public import TauCeti.GroupTheory.Coxeter.Geometric.Integral

/-!
# Integral reflections of a graph

The integral Gram matrix of a graph Coxeter system is the graph Cartan matrix.
Consequently the Artin action at `q = -1` is the pullback of the faithful integral
geometric representation. This identifies exactly which braids act alike after
specialization, even for graphs with singular Cartan matrix.
-/

public section

namespace SimpleGraph

open TauCeti

variable {V : Type*} (G : SimpleGraph V)

variable [DecidableEq V]

/-- The integral Gram matrix records exactly the diagonal and adjacency of the graph. -/
theorem integralGramMatrix_coxeterMatrix [DecidableRel G.Adj] :
    G.coxeterMatrix.integralGramMatrix = G.graphCartanMatrix ℤ := by
  ext i j
  rw [graphCartanMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  by_cases h : G.Adj i j
  · simpa [hij, h] using
      G.coxeterMatrix.integralGramMatrix_of_eq_three (G.coxeterMatrix_apply_of_adj h)
  simpa [hij, h] using
    G.coxeterMatrix.integralGramMatrix_of_eq_two (G.coxeterMatrix_apply_of_not_adj hij h)

variable [Fintype V] {W : Type*} [Group W] (cs : CoxeterSystem G.coxeterMatrix W)

local notation "ρ" => cs.reflectionRepresentationOfBasis
  (A := G.coxeterMatrix.integralGramMatrix)
  (FaithfulSMul.algebraMap_injective ℤ ℝ)
  (fun i j ↦ G.coxeterMatrix.algebraMap_integralGramMatrix_eq_two_mul_geometricForm_of_le_three
    (G.coxeterMatrix_le_three i j)) (Pi.basisFun ℤ V)

/-- Specializing a braid at minus one gives the integral geometric action of its
Coxeter image in the standard vertex basis. -/
theorem deformedReflectionRepresentation_neg_one_apply (b : ArtinGroup G.coxeterMatrix)
    (x : V → ℤ) :
    G.deformedReflectionRepresentation (-1 : ℤˣ) b x =
      ρ (ArtinGroup.toCoxeterGroup cs b) x := by
  classical
  let ψ := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (V → ℤ)).toMonoidHom.comp
    (ρ).asGroupHom
  have he (w : W) (y : V → ℤ) : ψ w y = ρ w y := by
    simp [ψ, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
      Representation.asGroupHom_apply]
  have h : G.deformedReflectionRepresentation (-1 : ℤˣ) =
      ψ.comp (ArtinGroup.toCoxeterGroup cs) := by
    apply ArtinGroup.hom_ext
    intro i
    rw [deformedReflectionRepresentation_gen, MonoidHom.comp_apply, ArtinGroup.toCoxeterGroup_gen]
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℤ V).ext
    intro j
    simp only [LinearEquiv.coe_toLinearMap, he,
      CoxeterSystem.reflectionRepresentationOfBasis_simple_basis]
    simp only [Pi.basisFun_apply, deformedReflection_apply, Units.val_neg, Units.val_one,
      deformedCartanRow_neg_one_single, integralGramMatrix_coxeterMatrix]
  rw [h, MonoidHom.comp_apply, he]

/-- The integral specialization distinguishes precisely the images in the Coxeter group. -/
theorem deformedReflectionRepresentation_neg_one_eq_iff (a b : ArtinGroup G.coxeterMatrix) :
    G.deformedReflectionRepresentation (-1 : ℤˣ) a =
        G.deformedReflectionRepresentation (-1 : ℤˣ) b ↔
      ArtinGroup.toCoxeterGroup cs a = ArtinGroup.toCoxeterGroup cs b := by
  have hinj : Function.Injective ρ :=
    CoxeterSystem.reflectionRepresentationOfBasis_injective _ _ _ _
  rw [← hinj.eq_iff]
  simp only [LinearEquiv.ext_iff, LinearMap.ext_iff,
    G.deformedReflectionRepresentation_neg_one_apply cs]

end SimpleGraph
