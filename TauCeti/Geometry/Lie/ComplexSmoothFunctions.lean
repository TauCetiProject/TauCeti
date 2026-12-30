/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.Geometry.Manifold.GroupAction.SmoothFunctions
public import TauCeti.RingTheory.Derivation.Lie

/-!
# Translation and differentiation of complex smooth functions on a Lie group

Let `G` be a real Lie group. The group acts on the complex-valued smooth functions on `G` by left
translation, `(g • f) x = f (g⁻¹ * x)`, and by right translation, `(g • f) x = f (x * g)`. The
complexified Lie algebra acts by left-invariant vector fields, that is, by differentiating right
translation. This is a Lie module structure, so the enveloping algebra acts through
`TauCeti.UniversalEnvelopingAlgebra.representation`. Right translation and the operators of the
enveloping algebra commute with left translation.

For a subgroup `Δ` of `G`, the functions with `f (δ * x) = f x` for `δ ∈ Δ` are the smooth
functions on `Δ \ G`. They are stable under right translation and under the Lie algebra.

## Main definitions

* `TauCeti.Lie.smoothLeftTranslate`, `TauCeti.Lie.smoothRightTranslate`: the two representations of
  `G` on `C^∞(G, ℂ)`.
* `TauCeti.Lie.smoothLeftInvariant`: the left `Δ`-invariant functions.

## Main results

* `TauCeti.Lie.smoothLeftTranslate_representation`: the enveloping algebra commutes with left
  translation.
* `TauCeti.Lie.smoothRightTranslate_mem_smoothLeftInvariant` and
  `TauCeti.Lie.representation_mem_smoothLeftInvariant`: left invariance is preserved by right
  translation and by the enveloping algebra.
-/

public section

noncomputable section

open scoped ContDiff LieGroup Manifold Pointwise TensorProduct
open VectorField

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

section Translation

variable [ContMDiffMul I ∞ G]

variable (I G) in
/-- Left translation of complex smooth functions, `(g • f) x = f (g⁻¹ * x)`. -/
def smoothLeftTranslate : Representation ℂ G C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  complexSmoothFunctionRep I G ∞ G

@[simp]
theorem smoothLeftTranslate_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    smoothLeftTranslate I G g f x = f (g⁻¹ * x) := by
  rw [smoothLeftTranslate, complexSmoothFunctionRep_apply_apply, smul_eq_mul]

variable (I G) in
/-- Right translation of complex smooth functions, `(g • f) x = f (x * g)`. This is the action of
the opposite group on the right, along the isomorphism `g ↦ g⁻¹`. -/
def smoothRightTranslate : Representation ℂ G C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (complexSmoothFunctionRep I G ∞ Gᵐᵒᵖ).comp (MulEquiv.inv' G).toMonoidHom

@[simp]
theorem smoothRightTranslate_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    smoothRightTranslate I G g f x = f (x * g) := by
  simp [smoothRightTranslate]

variable (I) in
/-- The complex smooth functions on `G` with `f (δ * x) = f x` for all `δ ∈ Δ`. They are the smooth
functions on `Δ \ G`. -/
def smoothLeftInvariant (Δ : Subgroup G) : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (complexSmoothFunctionRep I G ∞ Δ).invariants

/-- Left invariance is the pointwise condition `f (δ * x) = f x`. -/
@[simp]
theorem mem_smoothLeftInvariant_iff {Δ : Subgroup G} {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ smoothLeftInvariant I Δ ↔ ∀ δ ∈ Δ, ∀ x, f (δ * x) = f x := by
  simp [smoothLeftInvariant, Subgroup.smul_def]

/-- A function is left `Δ`-invariant when left translation by `Δ` fixes it. -/
theorem mem_smoothLeftInvariant_iff_smoothLeftTranslate_eq {Δ : Subgroup G}
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ smoothLeftInvariant I Δ ↔ ∀ δ ∈ Δ, smoothLeftTranslate I G δ f = f := by
  simp only [mem_smoothLeftInvariant_iff, ContMDiffMap.ext_iff, smoothLeftTranslate_apply]
  exact ⟨fun h δ hδ ↦ h δ⁻¹ (Δ.inv_mem hδ), fun h δ hδ ↦ by simpa using h δ⁻¹ (Δ.inv_mem hδ)⟩

/-- A larger group has fewer invariant functions. -/
theorem smoothLeftInvariant_antitone : Antitone (smoothLeftInvariant I (G := G)) :=
  fun _ _ h _ hf ↦ mem_smoothLeftInvariant_iff.mpr fun δ hδ ↦
    mem_smoothLeftInvariant_iff.mp hf δ (h hδ)

/-- Right translation preserves left invariance. -/
theorem smoothRightTranslate_mem_smoothLeftInvariant {Δ : Subgroup G}
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hf : f ∈ smoothLeftInvariant I Δ) (g : G) :
    smoothRightTranslate I G g f ∈ smoothLeftInvariant I Δ :=
  mem_smoothLeftInvariant_iff.mpr fun δ hδ x ↦ by
    simpa only [smoothRightTranslate_apply, mul_assoc] using
      mem_smoothLeftInvariant_iff.mp hf δ hδ (x * g)

/-- Left translation by `g` carries left `Δ`-invariant functions to left `g Δ g⁻¹`-invariant
ones. -/
theorem smoothLeftTranslate_mem_smoothLeftInvariant {Δ : Subgroup G}
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hf : f ∈ smoothLeftInvariant I Δ) (g : G) :
    smoothLeftTranslate I G g f ∈ smoothLeftInvariant I (MulAut.conj g • Δ) := by
  refine mem_smoothLeftInvariant_iff.mpr fun δ hδ x ↦ ?_
  obtain ⟨δ, hδ, rfl⟩ := hδ
  simpa [mul_assoc] using mem_smoothLeftInvariant_iff.mp hf δ hδ (g⁻¹ * x)

end Translation

variable [LieGroup I ∞ G] [CompleteSpace E]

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

end TauCeti.Lie
