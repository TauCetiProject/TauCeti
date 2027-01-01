/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.Invariants.Diagonal
import TauCeti.Algebra.Coalgebra.Comodule.Weight.MonoidAlgebra

/-!
# Weight spaces and invariants of a split torus

For a finite set of coordinates, exponent vectors index the internal direct sum of weight
spaces. A torus point acts on each summand by the corresponding monomial. Thus restricting
a torsion-free representation over a domain along a group homomorphism into the torus
retains precisely the summands whose characters are trivial on the image.
-/

public section

namespace TauCeti.SplitTorus

variable {σ : Type*} [Fintype σ]

/-- The weight spaces of a split torus form an internal direct sum indexed by exponent
vectors. This decomposition does not require torsion-freeness. -/
theorem isInternal_weightSpace_weightCharacter (R V : Type*) [CommSemiring R]
    [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) V] :
    DirectSum.IsInternal fun μ : σ → ℤ ↦ Comodule.weightSpace R _ V (weightCharacter μ) := by
  simp_rw [weightCharacter_def]
  -- Match the classical equality used by `Comodule.isInternal_weightSpace`.
  let : DecidableEq (Multiplicative (σ →₀ ℤ)) := Classical.decEq _
  exact (Comodule.isInternal_weightSpace R (Multiplicative (σ →₀ ℤ)) V).comp_equiv
    (Finsupp.equivFunOnFinite.symm.trans Multiplicative.ofAdd)

variable {R V : Type*} [CommRing R]

/-- A torus point acts on a weight vector by its weight monomial. -/
theorem basePointsRepresentation_apply_of_mem_weightSpace [AddCommMonoid V] [Module R V]
    [Comodule R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) V]
    (s : σ → Rˣ) {μ : σ → ℤ} {v : V}
    (hv : v ∈ Comodule.weightSpace R _ V (weightCharacter μ)) :
    Comodule.basePointsRepresentation V (pointsMulEquiv.symm s) v =
      (torusCharacter s μ : R) • v := by
  rw [← Comodule.groupLikeWeightSpace_single_one] at hv
  rw [Comodule.basePointsRepresentation_apply_of_mem_weightSpace _ hv,
    ← DiagonalizableGroup.charOfPoint_apply_coe, charOfPoint_weightCharacter,
    MulEquiv.apply_symm_apply]

/-- The invariants under a group mapping to a split torus are the sum of the weight
spaces whose monomials are trivial on the image. -/
theorem invariants_basePointsRepresentation_comp {G : Type*} [Group G]
    [IsCancelMulZero R] (V : Type*) [AddCommGroup V] [Module R V]
    [Comodule R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) V]
    [Module.IsTorsionFree R V] (f : G →* (σ → Rˣ)) :
    Representation.invariants ((Comodule.basePointsRepresentation V).comp
      ((pointsMulEquiv (R := R)).symm.toMonoidHom.comp f)) =
      ⨆ μ : {μ : σ → ℤ // ∀ g, (torusCharacter (f g) μ : R) = 1},
        Comodule.weightSpace R _ V (weightCharacter μ.val) := by
  refine Representation.invariants_eq_iSup_of_isInternal _
    (isInternal_weightSpace_weightCharacter (σ := σ) R V)
    (fun μ g ↦ (torusCharacter (f g) μ : R)) ?_
  intro μ g v hv
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    basePointsRepresentation_apply_of_mem_weightSpace _ hv]

end TauCeti.SplitTorus
