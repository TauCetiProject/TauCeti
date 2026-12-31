/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.WeightSupport

/-!
# The projection onto finitely many weights

Let `π : C → R[X]` be a coalgebra morphism, for instance the restriction of functions from an affine
group scheme to a diagonalizable group with character group `X`. For a finite set `T` of weights,
the functional `π.weightSum T` on `C` sums the coefficients of `π c` at the elements of `T`. It is
an idempotent of the convolution algebra, and it acts on every `C`-comodule as the projection onto
the sum of the weight submodules for the weights in `T`.

## Main definitions

* `CoalgHom.weightSum`: the functional above.

## Main results

* `CoalgHom.isIdempotentElem_weightSum`: it is idempotent for convolution.
* `CoalgHom.convolutionAction_weightSum`: it acts as the sum of the projections
  `TauCeti.Comodule.weightProj` for the weights in `T`.
* `CoalgHom.convolutionAction_weightSum_of_mem_weightSpace`: its action on a weight vector.
* `CoalgHom.range_convolutionAction_weightSum`: its image on a comodule is the sum of the weight
  submodules for the weights in `T`.
* `CoalgHom.hasWeightsIn_corestrict_iff`: the weights of a comodule lie in `T` exactly when
  `π.weightSum T` acts on it as the identity.
* `CoalgHom.exists_finset_le_range_convolutionAction_weightSum`: a finitely generated submodule of a
  comodule lies in this image for some finite `T`, which can be chosen stable under a finite group
  acting on the weights.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

open TauCeti TauCeti.Comodule TauCeti.DiagonalizableGroup WithConv

open scoped Pointwise

namespace CoalgHom

variable {R C X : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  (π : C →ₗc[R] MonoidAlgebra R X)

/-- The functional on `C` which sums the coefficients of `π c` at the weights in `T`. -/
noncomputable def weightSum (T : Finset X) : WithConv (C →ₗ[R] R) :=
  π.convPrecomp (toConv (∑ x ∈ T, monoidCoeff R X x))

variable (T : Finset X)

/-- Unfolding `CoalgHom.weightSum`. -/
theorem weightSum_def :
    π.weightSum T = π.convPrecomp (toConv (∑ x ∈ T, monoidCoeff R X x)) :=
  (rfl)

/-- The functional `π.weightSum T` sums the coefficients of `π c` at the weights in `T`. -/
@[simp]
theorem weightSum_ofConv_apply (c : C) : (π.weightSum T).ofConv c = ∑ x ∈ T, (π c).coeff x := by
  simp [weightSum_def]

/-- The functional `π.weightSum T` is the sum over `T` of the pulled-back coefficient
functionals. -/
theorem weightSum_eq_sum :
    π.weightSum T = ∑ x ∈ T, π.convPrecomp (toConv (monoidCoeff R X x)) := by
  rw [weightSum_def, toConv_sum, map_sum]

/-- The functional `π.weightSum T` is idempotent for convolution. -/
theorem isIdempotentElem_weightSum : IsIdempotentElem (π.weightSum T) := by
  rw [weightSum_eq_sum]
  exact (orthogonalIdempotents_convPrecomp_monoidCoeff π).isIdempotentElem_sum

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

variable (V) in
/-- The functional `π.weightSum T` acts as the sum of the projections onto the weight submodules for
the weights in `T`. -/
theorem convolutionAction_weightSum :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
    convolutionAction (M := V) (π.weightSum T) = ∑ x ∈ T, weightProj R X V x := by
  rw [weightSum_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ convolutionAction_convPrecomp_monoidCoeff V π x

/-- The functional `π.weightSum T` acts on vectors of weight `x` as the identity if `x ∈ T`, and as
zero otherwise. -/
theorem convolutionAction_weightSum_of_mem_weightSpace [DecidableEq X] {x : X} {v : V}
    (hv : v ∈ weightSpace V π x) :
    convolutionAction (π.weightSum T) v = if x ∈ T then v else 0 := by
  rw [weightSum_def, convolutionAction_convPrecomp_of_mem_weightSpace hv]
  simp [Finsupp.single_apply, ite_smul]

variable (V) in
/-- The image of the action of `π.weightSum T` is the sum of the weight submodules for the weights
in `T`. -/
theorem range_convolutionAction_weightSum :
    LinearMap.range (convolutionAction (M := V) (π.weightSum T)) = ⨆ x ∈ T, weightSpace V π x := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun x hx v hv ↦ ⟨v, ?_⟩)
  · rintro - ⟨v, rfl⟩
    rw [weightSum_eq_sum, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun x hx ↦ Submodule.mem_iSup_of_mem x <|
      Submodule.mem_iSup_of_mem hx (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v)
  · rw [π.convolutionAction_weightSum_of_mem_weightSpace T hv, ite_eq_left hx]

variable (V) in
/-- The weights of a comodule `V` along `π` lie in the finite set `T` if and only if `π.weightSum T`
acts on `V` as the identity. -/
theorem hasWeightsIn_corestrict_iff :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
    HasWeightsIn R X V T ↔ ∀ v : V, convolutionAction (π.weightSum T) v = v := by
  classical
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  refine ⟨fun h v ↦ ?_, fun h ↦ hasWeightsIn_iff.mpr fun g hg ↦
    (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_⟩
  · rw [convolutionAction_weightSum, LinearMap.sum_apply]
    exact h.sum_weightProj v
  · rw [← weightSpace_eq_comoduleWeightSpace] at hv
    exact (h v).symm.trans <|
      (π.convolutionAction_weightSum_of_mem_weightSpace T hv).trans (ite_eq_right hg)

/-- Let a finite monoid `Γ` act on the set of weights. Every finitely generated submodule of a
comodule lies in the image of `π.weightSum T` for some finite set `T` which is stable under `Γ`. -/
theorem exists_finset_le_range_convolutionAction_weightSum (Γ : Type*) [Monoid Γ] [Finite Γ]
    [MulAction Γ X] {N : Submodule R V} (hN : N.FG) :
    ∃ T : Finset X, (∀ (γ : Γ), ∀ x ∈ T, γ • x ∈ T) ∧
      N ≤ LinearMap.range (convolutionAction (M := V) (π.weightSum T)) := by
  classical
  let := Fintype.ofFinite Γ
  obtain ⟨S, hS⟩ := ((Submodule.fg_iff_compact N).mp hN).exists_finset_of_le_iSup (weightSpace V π)
    (le_top.trans (isInternal_weightSpace V π).submodule_iSup_eq_top.ge)
  refine ⟨(Finset.univ : Finset Γ) • S, fun γ x hx ↦ ?_, ?_⟩
  · obtain ⟨δ, -, y, hy, rfl⟩ := Finset.mem_smul.mp hx
    exact mul_smul γ δ y ▸ Finset.smul_mem_smul (Finset.mem_univ (γ * δ)) hy
  · rw [range_convolutionAction_weightSum]
    exact hS.trans <| biSup_mono fun x hx ↦
      one_smul Γ x ▸ Finset.smul_mem_smul (Finset.mem_univ 1) hx

end CoalgHom
