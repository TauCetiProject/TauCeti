/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.IwasawaManifold.Coefficients

/-!
# The first holomorphic Hodge number of the Iwasawa manifold

Evaluation on the invariant frame identifies `H^(1,0)` with three copies of `ℂ`. In particular
the inclusion of the invariant one-forms computes Dolbeault cohomology in this bidegree.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IwasawaManifold

open SmoothAlmostComplexStructure

local notation "Iᵣ" => 𝓘(ℝ, Cover)
local notation "I𝕔" => 𝓘(ℂ, Cover)
local notation "J" => ofComplexManifold Cover IwasawaManifold
local notation "Z" => Dolbeault.closedForms Cover IwasawaManifold ℂ 1 0

private theorem linear_expansion (L : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ) (a b c : ℂ) :
    L (a, b, c) = L (1, 0, 0) * a + L (0, 1, 0) * b + L (0, 0, 1) * c := by
  have he : (a, b, c) =
      a • ((1, 0, 0) : ℂ × ℂ × ℂ) + b • (0, 1, 0) + c • (0, 0, 1) := by
    ext <;> simp
  rw [he, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_comm a, mul_comm b, mul_comm c]

/-- Every holomorphic one-form is a constant linear combination of the invariant one-forms.
One may read off the coefficients at any single point. -/
theorem coframe_expansion (η : Z) (x : IwasawaManifold) :
    η.val.val = coframeCoeff η x (1, 0, 0) • alpha + coframeCoeff η x (0, 1, 0) • beta +
      coframeCoeff η x (0, 0, 1) • gamma := by
  refine Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  have he : coframeCoeff η y (coframe y u) = η.val.val.val y ![u] := by
    refine (coframeCoeff_apply _ _ _).trans ?_
    exact congrArg (fun z : Cover ↦ η.val.val.val y ![z]) ((coframe y).symm_apply_apply u)
  rw [← he, coframeCoeff_eq η y x]
  refine (congrArg (coframeCoeff η x) (coframe_apply y u)).trans ?_
  rw [linear_expansion]
  rfl

/-- Coordinates of a holomorphic one-form in the invariant coframe. -/
private def coordinates (x : IwasawaManifold) : Z →ₗ[ℂ] ℂ × ℂ × ℂ where
  toFun η :=
    (coframeCoeff η x (1, 0, 0), coframeCoeff η x (0, 1, 0), coframeCoeff η x (0, 0, 1))
  map_add' η μ := by
    simp only [coframeCoeff_apply, Submodule.coe_add]
    rfl
  map_smul' c η := by
    simp only [coframeCoeff_apply, Submodule.coe_smul]
    rfl

private theorem coordinates_injective (x : IwasawaManifold) :
    Function.Injective (coordinates x) := by
  intro η μ h
  obtain ⟨h₁, h₂, h₃⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  refine Subtype.ext (Subtype.ext ?_)
  rw [coframe_expansion η x, coframe_expansion μ x, h₁, h₂, h₃]

/-- The holomorphic one-form with the given invariant coefficients. -/
def invariantOneForm (a b c : ℂ) : Z :=
  ⟨⟨a • alpha + b • beta + c • gamma, ((J).mem_typeForms _ _ _).mpr <|
    ((isOfType_alpha.smul a).add (isOfType_beta.smul b)).add (isOfType_gamma.smul c)⟩,
    (Dolbeault.mem_closedForms _ _ _).mpr <| by
      change (J).delBar (a • alpha + b • beta + c • gamma) = 0
      simp⟩

@[simp] theorem coe_invariantOneForm (a b c : ℂ) :
    (invariantOneForm a b c).val.val = a • alpha + b • beta + c • gamma :=
  (rfl)

/-- Evaluation of an invariant one-form in the dual frame is the usual dot product. -/
@[simp] theorem coframeCoeff_invariantOneForm (a b c : ℂ) (x : IwasawaManifold) (w : ℂ × ℂ × ℂ) :
    coframeCoeff (invariantOneForm a b c) x w = a * w.1 + b * w.2.1 + c * w.2.2 := by
  rw [coframeCoeff_apply]
  exact congrArg (fun z : ℂ × ℂ × ℂ ↦ a * z.1 + b * z.2.1 + c * z.2.2)
    (coframe_symm_apply x w)

private theorem coordinates_surjective (x : IwasawaManifold) :
    Function.Surjective (coordinates x) := by
  rintro ⟨a, b, c⟩
  refine ⟨invariantOneForm a b c, ?_⟩
  simp [coordinates, coframeCoeff_invariantOneForm]

/-- **The Dolbeault group of bidegree `(1,0)` of the Iwasawa manifold.** The coordinates
of a holomorphic one-form in the invariant coframe identify its class with a triple of
complex numbers. -/
def oneZeroEquiv :
    dolbeaultCohomology Cover IwasawaManifold ℂ 1 0 ≃ₗ[ℂ] ℂ × ℂ × ℂ :=
  (dolbeaultCohomology.mkZeroEquiv 1).symm.trans <|
    LinearEquiv.ofBijective (coordinates (mk 0))
      ⟨coordinates_injective _, coordinates_surjective _⟩

/-- Read off the coordinates of a Dolbeault class at any point. -/
theorem oneZeroEquiv_mk (x : IwasawaManifold) (η : Z) :
    oneZeroEquiv (dolbeaultCohomology.mk 1 0 η) =
      (coframeCoeff η x (1, 0, 0), coframeCoeff η x (0, 1, 0), coframeCoeff η x (0, 0, 1)) := by
  rw [oneZeroEquiv, LinearEquiv.trans_apply, ← dolbeaultCohomology.mkZeroEquiv_apply,
    LinearEquiv.symm_apply_apply, coframeCoeff_eq η x (mk 0)]
  rfl

/-- The inverse sends a triple to the class of the corresponding invariant form. -/
@[simp] theorem oneZeroEquiv_symm_apply (a b c : ℂ) :
    oneZeroEquiv.symm (a, b, c) = dolbeaultCohomology.mk 1 0 (invariantOneForm a b c) := by
  rw [LinearEquiv.symm_apply_eq, oneZeroEquiv_mk (mk 0)]
  simp

/-- **The Iwasawa manifold has `h^(1,0) = 3`.** -/
theorem finrank_dolbeaultCohomology_one_zero :
    Module.finrank ℂ (dolbeaultCohomology Cover IwasawaManifold ℂ 1 0) = 3 := by
  rw [oneZeroEquiv.finrank_eq]
  simp

end TauCeti.IwasawaManifold
