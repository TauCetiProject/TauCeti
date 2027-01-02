/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Center
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.Geometry.Manifold.GroupAction.SmoothFunctions
public import TauCeti.RingTheory.Derivation.Lie

/-!
# Differentiation of complex smooth functions on a Lie group

Let `G` be a real Lie group. The complexified Lie algebra acts on the complex-valued smooth
functions on `G` by left-invariant vector fields, that is, by differentiating right translation.
This is a Lie module structure, so the enveloping algebra acts through
`TauCeti.UniversalEnvelopingAlgebra.representation`. Its operators commute with left translation
`TauCeti.smoothLeftTranslate`. So for a subgroup `Δ` of `G` they preserve
`TauCeti.smoothLeftInvariant`, the smooth functions on `Δ \ G`. Right translation
`TauCeti.smoothRightTranslate` intertwines the action with its twist by the adjoint action.

## Main results

* `TauCeti.Lie.smoothLeftTranslate_representation`: the enveloping algebra commutes with left
  translation.
* `TauCeti.Lie.representation_mem_smoothLeftInvariant`: the enveloping algebra preserves left
  invariance.
* `TauCeti.Lie.representation_complexSmoothConstants`: the enveloping algebra acts on constants
  through its counit.
* `TauCeti.Lie.smoothRightTranslate_lie`, `TauCeti.Lie.smoothRightTranslate_representation`: right
  translation is covariant for the adjoint action on the Lie algebra and on the enveloping algebra.
* `TauCeti.Lie.smoothRightTranslate_centralAction`: the same for the centre of the enveloping
  algebra.
* `TauCeti.Lie.isCenterFinite_smoothRightTranslate`: right translation preserves finiteness under
  the centre of the enveloping algebra.
-/

public section

noncomputable section

open scoped ContDiff LieGroup Manifold TensorProduct
open VectorField

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complexified Lie algebra acts on complex smooth functions by left-invariant derivations. -/
instance instLieRingModuleSmoothFunction :
    LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  LieRingModule.compLieHom _
    ((Derivation.toLinearMapLieHom ℂ _).comp (complexLeftInvariantDerivation I G))

/-- The action of the complexified Lie algebra on complex smooth functions is complex linear. -/
instance instLieModuleSmoothFunction :
    LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  LieModule.compLieHom _
    ((Derivation.toLinearMapLieHom ℂ _).comp (complexLeftInvariantDerivation I G))

/-- The bracket of the Lie algebra with a function is the left-invariant derivation. -/
theorem lie_eq_complexLeftInvariantDerivation (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⁅X, f⁆ = complexLeftInvariantDerivation I G X f :=
  LinearMap.congr_fun (Derivation.toLinearMapLieHom_apply _) f

/-- The enveloping algebra acts on constants through the augmentation, which is its counit. -/
@[simp]
theorem representation_complexSmoothConstants
    (u : _root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (c : ℂ) :
    UniversalEnvelopingAlgebra.representation ℂ _ _ u
        (complexSmoothConstants c : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      Coalgebra.counit (R := ℂ) u • (complexSmoothConstants c : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) := by
  rw [← algebraMap_eq_complexSmoothConstants, ← Bialgebra.counitAlgHom_apply,
    UniversalEnvelopingAlgebra.counitAlgHom_eq_lift_zero]
  apply LieHom.representation_apply_of_lie_eq_smul
  intro X
  rw [lie_eq_complexLeftInvariantDerivation, Derivation.map_algebraMap, zero_apply,
    zero_smul]

/-- Constants are finite under the centre of the enveloping algebra. -/
@[simp]
theorem isCenterFinite_complexSmoothConstants (c : ℂ) :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (complexSmoothConstants c : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :=
  .of_mem_centerEigenspace (UniversalEnvelopingAlgebra.mem_centerEigenspace.2 fun z ↦
    representation_complexSmoothConstants z.val c)

/-- Differentiation by left-invariant vector fields commutes with left translation. -/
theorem smoothLeftTranslate_lie (g : G) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftTranslate I G g ⁅X, f⁆ = ⁅X, smoothLeftTranslate I G g f⁆ := by
  simp only [lie_eq_complexLeftInvariantDerivation]
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [TensorProduct.tmul_eq_smul_one_tmul z X, map_smul, smul_apply]
    congr 1
    ext x
    have h : ⇑(smoothLeftTranslate I G g f) = f ∘ (g⁻¹ * ·) :=
      funext (smoothLeftTranslate_apply g f)
    rw [smoothLeftTranslate_apply, complexLeftInvariantDerivation_one_tmul_apply,
      complexLeftInvariantDerivation_one_tmul_apply, h,
      mvfderiv_comp_apply x (f.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)),
      mfderiv_mul_left_mulInvariantVectorField]
  | add X Y hX hY => simp only [map_add, add_apply, hX, hY]

/-- **The enveloping algebra commutes with left translation.** -/
theorem smoothLeftTranslate_representation (g : G)
    (u : _root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftTranslate I G g (UniversalEnvelopingAlgebra.representation ℂ _ _ u f) =
      UniversalEnvelopingAlgebra.representation ℂ _ _ u (smoothLeftTranslate I G g f) :=
  UniversalEnvelopingAlgebra.map_representation _ _ _ _
    { toLinearMap := smoothLeftTranslate I G g, map_lie' := smoothLeftTranslate_lie g _ _ } u f

/-- Left invariant functions are stable under the complexified Lie algebra. -/
theorem lie_mem_smoothLeftInvariant {Δ : Subgroup G} {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : f ∈ smoothLeftInvariant I Δ) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    ⁅X, f⁆ ∈ smoothLeftInvariant I Δ := by
  rw [mem_smoothLeftInvariant_iff_smoothLeftTranslate_eq] at hf ⊢
  exact fun δ hδ ↦ by rw [smoothLeftTranslate_lie, hf δ hδ]

/-- Left invariant functions are stable under the enveloping algebra. -/
theorem representation_mem_smoothLeftInvariant {Δ : Subgroup G} {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : f ∈ smoothLeftInvariant I Δ)
    (u : _root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniversalEnvelopingAlgebra.representation ℂ _ _ u f ∈ smoothLeftInvariant I Δ := by
  rw [mem_smoothLeftInvariant_iff_smoothLeftTranslate_eq] at hf ⊢
  exact fun δ hδ ↦ by rw [smoothLeftTranslate_representation, hf δ hδ]

/-- **Right translation is covariant for the complexified adjoint representation.** -/
theorem smoothRightTranslate_lie (g : G) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothRightTranslate I G g ⁅X, f⁆ = ⁅complexAd I G g X, smoothRightTranslate I G g f⁆ := by
  simp only [lie_eq_complexLeftInvariantDerivation]
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [complexAd_tmul, TensorProduct.tmul_eq_smul_one_tmul z X,
      TensorProduct.tmul_eq_smul_one_tmul z (tangentAd (I := I) g X)]
    simp only [map_smul, smul_apply]
    congr 1
    ext x
    have h : ⇑(smoothRightTranslate I G g f) = f ∘ (· * g) :=
      funext (smoothRightTranslate_apply g f)
    rw [smoothRightTranslate_apply, complexLeftInvariantDerivation_one_tmul_apply,
      complexLeftInvariantDerivation_one_tmul_apply, h,
      mvfderiv_comp_apply x (f.contMDiff.mdifferentiableAt (by simp))
        (mdifferentiableAt_mul_right (a := g) (b := x)),
      mfderiv_mul_right_mulInvariantVectorField, tangentAd_apply,
      adjointContinuousLinearMap_inv_adjointContinuousLinearMap]
  | add X Y hX hY => simp only [map_add, add_apply, hX, hY]

/-- **Right translation is covariant for the adjoint action on the enveloping algebra.** -/
theorem smoothRightTranslate_representation (g : G)
    (u : _root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothRightTranslate I G g (UniversalEnvelopingAlgebra.representation ℂ _ _ u f) =
      UniversalEnvelopingAlgebra.representation ℂ _ _
        (UniversalEnvelopingAlgebra.map ℂ ((tangentAd (I := I) g).baseChange ℂ).toLieHom u)
        (smoothRightTranslate I G g f) :=
  _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie
    ((tangentAd (I := I) g).baseChange ℂ).toLieHom (smoothRightTranslate I G g)
    (fun X v ↦ by rw [smoothRightTranslate_lie, complexAd_apply, LieEquiv.coe_toLieHom]) u f

/-- **Derivatives of a right translate**: `R(u) R(g) f = R(g) R(Ad(g⁻¹) u) f`. -/
theorem representation_smoothRightTranslate (g : G)
    (u : _root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    UniversalEnvelopingAlgebra.representation ℂ _ _ u (smoothRightTranslate I G g f) =
      smoothRightTranslate I G g (UniversalEnvelopingAlgebra.representation ℂ _ _
        (UniversalEnvelopingAlgebra.map ℂ ((tangentAd (I := I) g⁻¹).baseChange ℂ).toLieHom u)
        f) := by
  have h := smoothRightTranslate_representation g⁻¹ u (smoothRightTranslate I G g f)
  rw [Representation.inv_self_apply] at h
  rw [← h, Representation.self_inv_apply]

/-- Right translation is covariant for the action of the centre of the enveloping algebra. The
adjoint action `TauCeti.Lie.centerAd` on the centre may be nontrivial, if the group is not
connected. -/
theorem smoothRightTranslate_centralAction (g : G)
    (z : Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothRightTranslate I G g (UniversalEnvelopingAlgebra.centralAction ℂ _ _ z f) =
      UniversalEnvelopingAlgebra.centralAction ℂ _ _ (centerAd I G g z)
        (smoothRightTranslate I G g f) := by
  rw [centerAd_apply]
  exact UniversalEnvelopingAlgebra.map_centralAction_of_map_lie _ _
    (fun X v ↦ by rw [smoothRightTranslate_lie, complexAd_apply]) z f

/-- Right translation preserves finiteness under the centre of the enveloping algebra. The
translation may act nontrivially on the centre, if the group is not connected. -/
theorem isCenterFinite_smoothRightTranslate {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) (g : G) :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (smoothRightTranslate I G g f) :=
  hf.map_of_map_lie ((tangentAd (I := I) g).baseChange ℂ) (smoothRightTranslate I G g)
    fun X v ↦ by rw [smoothRightTranslate_lie, complexAd_apply]

end TauCeti.Lie
