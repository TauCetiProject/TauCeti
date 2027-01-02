/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.Basic

/-!
# Operators on the space of functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points, `H` a height on `G × D` and
`Γ` a subgroup of `G × D`. The space `UniformModerateGrowth I H Γ` of left `Γ`-invariant functions
of uniform moderate growth carries the locally convex final topology of its stages, the spaces of
functions with a fixed open level and a fixed exponent. This file proves that the following maps are
continuous:

* the inclusions for a smaller group `Γ` and for a height which bounds the given one polynomially;
  in particular polynomially equivalent heights define the same topological vector space, although
  the exponents of the stages change;
* the derived action of the enveloping algebra;
* right translation by an element of `G × D`. It maps the stage of level `J` to the stage of the
  conjugate level, so it acts on the union of the stages but not on a single one.

## Main definitions

* `TauCeti.UniformModerateGrowth.inclusion`: the inclusion for a smaller group and a larger height.
* `TauCeti.UniformModerateGrowth.congrHeight`: the topological isomorphism of the spaces of two
  polynomially equivalent heights.
* `TauCeti.UniformModerateGrowth.representation`: the action of the enveloping algebra by continuous
  operators.
* `TauCeti.UniformModerateGrowth.contRepresentation`: the action of `G × D` by right translation, by
  continuous operators.

## Main results

* `TauCeti.UniformModerateGrowth.representation_contRepresentation`:
  `R(u) R(y) = R(y) R(Ad(y∞⁻¹) u)`.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
-/

public section

noncomputable section

open Asymptotics Function
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' H'' : GroupHeight (G × D)} {Γ Γ' Γ'' : Subgroup (G × D)} {J J' : OpenSubgroup D}
  {N N' : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformModerateGrowth

/-! ### Change of the height and of the group -/

/-- **The inclusion for a smaller group and a larger height**: a function of uniform moderate growth
for `H` has uniform moderate growth for every height `H'` which bounds `H` polynomially, and the
inclusion is continuous. -/
def inclusion (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H) :
    UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H' Γ' :=
  codRestrictL (toSmooth I H Γ) fun J N ↦
    have ⟨k, hk⟩ := h.exists_rpow_isBigO_pow H.one_le N
    ⟨J, k, UniformGrowthStage.inclusion hΓ le_rfl (by simpa using hk), by simp⟩

@[simp]
theorem toSmooth_inclusion (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H)
    (f : UniformModerateGrowth I H Γ) :
    toSmooth I H' Γ' (inclusion hΓ h f) = toSmooth I H Γ f := by
  simp [inclusion]

theorem inclusion_injective (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H) :
    Injective (inclusion (I := I) hΓ h) := fun f g hfg ↦
  ext <| by simpa using congrArg (toSmooth I H' Γ') hfg

@[simp]
theorem inclusion_self (h : HasModerateGrowth H H) (f : UniformModerateGrowth I H Γ) :
    inclusion le_rfl h f = f :=
  ext <| by simp

@[simp]
theorem inclusion_inclusion (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H) (hΓ' : Γ'' ≤ Γ')
    (h' : HasModerateGrowth H'' H') (f : UniformModerateGrowth I H Γ) :
    inclusion hΓ' h' (inclusion hΓ h f) =
      inclusion (hΓ'.trans hΓ) (h.comp (φ := id) h' H''.nonneg) f :=
  ext <| by simp

/-- On the stages the inclusion is the inclusion of the stages, for exponents with
`H ^ N = O(H' ^ N')`. -/
theorem inclusion_ofStage (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H)
    (hN : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N')
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    inclusion hΓ h (ofStage I H Γ J N f) =
      ofStage I H' Γ' J N' (UniformGrowthStage.inclusion hΓ le_rfl hN f) :=
  ext <| by simp

variable (I Γ) in
/-- **Polynomially equivalent heights define the same topological vector space** of functions of
uniform moderate growth. -/
def congrHeight (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    UniformModerateGrowth I H Γ ≃L[ℂ] UniformModerateGrowth I H' Γ :=
  .ofContinuousLinearMap (inclusion le_rfl h) (inclusion le_rfl h')
    (ContinuousLinearMap.ext fun _ ↦ by simp) (ContinuousLinearMap.ext fun _ ↦ by simp)

@[simp]
theorem toSmooth_congrHeight (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H')
    (f : UniformModerateGrowth I H Γ) :
    toSmooth I H' Γ (congrHeight I Γ h h' f) = toSmooth I H Γ f :=
  toSmooth_inclusion le_rfl h f

@[simp]
theorem congrHeight_symm (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    (congrHeight I Γ h h').symm = congrHeight I Γ h' h :=
  (rfl)

/-! ### The derived action -/

private def reprCLM (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H Γ :=
  codRestrictL (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions I G D) u ∘ₗ
    toSmooth I H Γ) fun J N ↦
      ⟨J, N, UniformGrowthStage.representation I H Γ J.toSubgroup N u, by simp⟩

private theorem toSmooth_reprCLM (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ (reprCLM u f) = UniversalEnvelopingAlgebra.representation ℂ _
      (adelicSmoothFunctions I G D) u (toSmooth I H Γ f) := by
  simp [reprCLM]

variable (I H Γ) in
/-- **The derived action**: the enveloping algebra acts on the functions of uniform moderate growth
by continuous operators. On the underlying smooth functions it is
`TauCeti.UniversalEnvelopingAlgebra.representation`. -/
protected def representation : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
    (UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H Γ) where
  toFun := reprCLM
  map_one' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  map_mul' u v := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  map_zero' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  map_add' u v := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  commutes' c := ContinuousLinearMap.ext fun f ↦ ext <| by
    simp [toSmooth_reprCLM, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem toSmooth_representation (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ (UniformModerateGrowth.representation I H Γ u f) =
      UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions I G D) u
        (toSmooth I H Γ f) :=
  toSmooth_reprCLM u f

/-- The inclusions of the stages commute with the derived action. -/
theorem representation_ofStage (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    UniformModerateGrowth.representation I H Γ u (ofStage I H Γ J N f) =
      ofStage I H Γ J N (UniformGrowthStage.representation I H Γ J.toSubgroup N u f) :=
  ext <| by simp

/-- The inclusions for a smaller group and a larger height commute with the derived action. -/
theorem inclusion_representation (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformModerateGrowth I H Γ) :
    inclusion hΓ h (UniformModerateGrowth.representation I H Γ u f) =
      UniformModerateGrowth.representation I H' Γ' u (inclusion hΓ h f) :=
  ext <| by simp

/-! ### Right translation -/

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

private def translateCLM (y : G × D) :
    UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H Γ :=
  codRestrictL (adelicSmoothFunctions.rightTranslate I G D y ∘ₗ toSmooth I H Γ) fun J N ↦
    ⟨⟨MulAut.conj y.2 • J.toSubgroup, J.isOpen.smul (ConjAct.toConjAct y.2)⟩, N,
      UniformGrowthStage.rightTranslate y, by simp⟩

private theorem toSmooth_translateCLM (y : G × D) (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ (translateCLM y f) =
      adelicSmoothFunctions.rightTranslate I G D y (toSmooth I H Γ f) := by
  simp [translateCLM]

variable (I H Γ) in
/-- **The action of `G × D` on the functions of uniform moderate growth** by right translation,
`R(y) f x = f (x * y)`, by continuous operators. -/
def contRepresentation : ContRepresentation ℂ (G × D) (UniformModerateGrowth I H Γ) :=
  .ofMonoidHom
    { toFun := translateCLM
      map_one' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_translateCLM]
      map_mul' y z := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_translateCLM] }

@[simp]
theorem toSmooth_contRepresentation (y : G × D) (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ (contRepresentation I H Γ y f) =
      adelicSmoothFunctions.rightTranslate I G D y (toSmooth I H Γ f) :=
  toSmooth_translateCLM y f

/-- On the stage of level `J`, right translation by `y` is the right translation of the stages, with
values in the stage of any open level `J' ≤ y_f J y_f⁻¹`. -/
theorem contRepresentation_ofStage (y : G × D)
    (hJ : J'.toSubgroup ≤ MulAut.conj y.2 • J.toSubgroup)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    contRepresentation I H Γ y (ofStage I H Γ J N f) =
      ofStage I H Γ J' N (UniformGrowthStage.inclusion le_rfl hJ (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate y f)) :=
  ext <| by simp

/-- **Derivatives of a right translate**: `R(u) R(y) f = R(y) R(Ad(y∞⁻¹) u) f`. -/
theorem representation_contRepresentation (y : G × D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformModerateGrowth I H Γ) :
    UniformModerateGrowth.representation I H Γ u (contRepresentation I H Γ y f) =
      contRepresentation I H Γ y (UniformModerateGrowth.representation I H Γ
        (UniversalEnvelopingAlgebra.map ℂ
          ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f) :=
  ext <| by
    simp only [toSmooth_representation, toSmooth_contRepresentation, representation_rightTranslate]

/-- The inclusions for a smaller group and a larger height commute with right translation. -/
theorem inclusion_contRepresentation (hΓ : Γ' ≤ Γ) (h : HasModerateGrowth H' H) (y : G × D)
    (f : UniformModerateGrowth I H Γ) :
    inclusion hΓ h (contRepresentation I H Γ y f) =
      contRepresentation I H' Γ' y (inclusion hΓ h f) :=
  ext <| by simp only [toSmooth_inclusion, toSmooth_contRepresentation]

end Translation

end UniformModerateGrowth

end TauCeti
