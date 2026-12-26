/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Isotropy.Bundle
public import TauCeti.Geometry.Manifold.LieAlgebroid.Transformation
public import TauCeti.Geometry.Manifold.VectorField.Real

/-!
# Checks: isotropy Lie algebras

* **The bracket at a point is not defined by values.** On `Tℝ`, `[∂_x, x ∂_x] = ∂_x`, which is
  nonzero at `0` although `x ∂_x` vanishes there. So the hypothesis that `a(x)` is isotropic in
  `TauCeti.LieAlgebroid.bracket_apply_congr_right` cannot be dropped.
* **Rotations of `ℝ³`.** For the transformation algebroid of the rotation action of `so(3)` on
  `ℝ³`, the isotropy at `x ≠ 0` is the line of rotations about `x`, and at `0` it is all of
  `so(3)`. So the anchor has rank `2` on `ℝ³ ∖ {0}`, where the isotropy algebras form a smooth
  line bundle of Lie algebras, and rank `0` at `0`: on no neighbourhood of `0` is the rank
  constant.
-/

public section

noncomputable section

open Bundle Manifold Module Matrix LieAlgebra.Orthogonal VectorField
open scoped ContDiff Topology

namespace TauCeti.LieAlgebroid

/-! ### The bracket of `∂_x` and `x ∂_x` on `ℝ` -/

local notation "VFℝ" => Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯
local notation "C∞ℝ" => C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯

/-- The vector field `x ∂_x` on `ℝ`. -/
def idSmulConstVectorFieldSection : VFℝ :=
  (ContMDiffMap.id : C∞ℝ) • constVectorFieldSection ∞ (1 : ℝ)

@[simp]
theorem idSmulConstVectorFieldSection_apply (x : ℝ) :
    idSmulConstVectorFieldSection x = x • constVectorFieldSection ∞ (1 : ℝ) x := by
  rw [idSmulConstVectorFieldSection, ContMDiffSection.smul_apply, ContMDiffMap.id_apply]

/-- The vector field `x ∂_x` vanishes at `0`. -/
theorem idSmulConstVectorFieldSection_apply_zero : idSmulConstVectorFieldSection 0 = 0 := by
  rw [idSmulConstVectorFieldSection_apply, zero_smul]

/-- `[∂_x, x ∂_x] = ∂_x` in the tangent algebroid of `ℝ`. -/
theorem tangent_bracket_constVectorFieldSection_one_idSmulConstVectorFieldSection :
    (tangent 𝓘(ℝ, ℝ) ℝ).bracket (constVectorFieldSection ∞ (1 : ℝ)) idSmulConstVectorFieldSection =
      constVectorFieldSection ∞ (1 : ℝ) := by
  rw [tangent_bracket_real, idSmulConstVectorFieldSection,
    ContMDiffSection.realFieldCoord_smul_constVectorFieldSection,
    ContMDiffSection.realFieldCoord_constVectorFieldSection_one, Derivation.map_one_eq_zero,
    mul_zero, sub_zero, one_mul]
  convert one_smul C∞ℝ (constVectorFieldSection ∞ (1 : ℝ))
  ext x
  simp only [lineDerivation_apply_apply, fderiv_apply_one_eq_deriv, ContMDiffMap.coe_one,
    Pi.one_apply, ContMDiffMap.coe_id]
  exact deriv_id x

/-- **The bracket at a point is not determined by values.** The sections `x ∂_x` and `0` agree at
`0`, but their brackets with `∂_x` do not. -/
theorem not_forall_bracket_apply_congr_right :
    ¬ ∀ a b b' : VFℝ, b 0 = b' 0 →
      (tangent 𝓘(ℝ, ℝ) ℝ).bracket a b 0 = (tangent 𝓘(ℝ, ℝ) ℝ).bracket a b' 0 := by
  intro h
  have h₀ := h (constVectorFieldSection ∞ (1 : ℝ)) idSmulConstVectorFieldSection 0
    (by simp)
  rw [tangent_bracket_constVectorFieldSection_one_idSmulConstVectorFieldSection, map_zero] at h₀
  simp at h₀

/-! ### Rotations of `ℝ³` -/

section Rotation

attribute [local instance 100] LieRing.ofAssociativeRing

/-! The Lie subalgebra `so(3)` of the matrices carries the subspace topology; these instances are
those of the underlying submodule. -/

local instance : IsTopologicalAddGroup (so (Fin 3) ℝ) :=
  inferInstanceAs (IsTopologicalAddGroup (so (Fin 3) ℝ).toSubmodule)

local instance : ContinuousSMul ℝ (so (Fin 3) ℝ) :=
  inferInstanceAs (ContinuousSMul ℝ (so (Fin 3) ℝ).toSubmodule)

local instance : FiniteDimensional ℝ (so (Fin 3) ℝ) :=
  inferInstanceAs (FiniteDimensional ℝ (so (Fin 3) ℝ).toSubmodule)

/-- The infinitesimal action of `so(3)` on `ℝ³` by the linear vector fields `x ↦ A x`. -/
abbrev rotationAction : InfinitesimalAction (so (Fin 3) ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) :=
  (InfinitesimalAction.linear (Fin 3 → ℝ)).comp (LieModule.toEnd ℝ (so (Fin 3) ℝ) (Fin 3 → ℝ))

/-- The transformation algebroid of the rotation action of `so(3)` on `ℝ³`. -/
def rotationAlgebroid :
    LieAlgebroid 𝓘(ℝ, Fin 3 → ℝ) (TrivialModel ℝ (so (Fin 3) ℝ))
      (Bundle.Trivial (Fin 3 → ℝ) (so (Fin 3) ℝ)) :=
  rotationAction.lieAlgebroid

/-- The rotation algebroid is the transformation algebroid of `rotationAction`, so the lemmas
about `TauCeti.InfinitesimalAction.lieAlgebroid`, such as its bracket
`TauCeti.InfinitesimalAction.lieAlgebroid_bracket_apply`, apply to it. -/
theorem rotationAlgebroid_eq : rotationAlgebroid = rotationAction.lieAlgebroid :=
  (rfl)

/-- The anchor of the rotation algebroid at `x` sends `û` to `-(u ⨯₃ x)`. -/
theorem rotationAlgebroid_anchor_apply_soThreeEquiv (x u : Fin 3 → ℝ) :
    rotationAlgebroid.anchor x (soThreeEquiv ℝ u) =
      (-(u ⨯₃ x) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) := by
  simp only [rotationAlgebroid, InfinitesimalAction.lieAlgebroid_anchor_apply,
    InfinitesimalAction.comp_apply, InfinitesimalAction.linear_apply, LieModule.toEnd_apply_apply,
    LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply, coe_soThreeEquiv,
    crossProductMatrix_mulVec]
  -- The negation in the tangent space at `x` is that of `ℝ³`.
  rfl

/-- The isotropy of the rotation algebroid at `x` consists of the `û` with `u ⨯₃ x = 0`. -/
theorem soThreeEquiv_mem_isotropy_rotationAlgebroid_iff (x u : Fin 3 → ℝ) :
    soThreeEquiv ℝ u ∈ rotationAlgebroid.isotropy x ↔ u ⨯₃ x = 0 := by
  rw [rotationAlgebroid_eq, InfinitesimalAction.isotropy_lieAlgebroid,
    LieSubalgebra.mem_toSubmodule, InfinitesimalAction.mem_isotropy_iff]
  simp only [InfinitesimalAction.comp_apply, InfinitesimalAction.linear_apply,
    LieModule.toEnd_apply_apply, LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply,
    coe_soThreeEquiv, crossProductMatrix_mulVec]
  -- The zero of the tangent space at `x` is that of `ℝ³`.
  exact Iff.rfl

/-- **The isotropy of the rotations at `x` is the coadjoint stabilizer of `ν_x`**, the `û` with
`u ⨯₃ x = 0`. -/
theorem isotropy_rotationAlgebroid_eq_lieAnnihilator (x : Fin 3 → ℝ) :
    rotationAlgebroid.isotropy x =
      (lieAnnihilator ℝ (so (Fin 3) ℝ) (soThreeDualEquiv ℝ x)).toSubmodule := by
  ext ξ
  obtain ⟨u, rfl⟩ := (soThreeEquiv ℝ).surjective ξ
  rw [soThreeEquiv_mem_isotropy_rotationAlgebroid_iff, LieSubalgebra.mem_toSubmodule,
    soThreeEquiv_mem_lieAnnihilator_iff]

/-- **The isotropy at `x ≠ 0` is the line of rotations about `x`.** -/
theorem isotropy_rotationAlgebroid {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    rotationAlgebroid.isotropy x = ℝ ∙ soThreeEquiv ℝ x := by
  rw [isotropy_rotationAlgebroid_eq_lieAnnihilator,
    lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv hx]

/-- **The isotropy at `0` is all of `so(3)`**, and `0` is the only point with this isotropy. -/
theorem isotropy_rotationAlgebroid_eq_top_iff (x : Fin 3 → ℝ) :
    rotationAlgebroid.isotropy x = ⊤ ↔ x = 0 := by
  rw [isotropy_rotationAlgebroid_eq_lieAnnihilator, LieSubalgebra.toSubmodule_eq_top,
    lieAnnihilator_soThreeDualEquiv_eq_top_iff]

/-- The ranks of the anchor and of the isotropy of the rotations add up to `3`. -/
theorem finrank_anchorDistribution_add_finrank_isotropy_rotationAlgebroid (x : Fin 3 → ℝ) :
    finrank ℝ (rotationAlgebroid.anchorDistribution x) +
      finrank ℝ (rotationAlgebroid.isotropy x) = 3 := by
  rw [rotationAlgebroid.finrank_anchorDistribution_add_finrank_isotropy x,
    ← (TrivialModel.equiv ℝ (so (Fin 3) ℝ)).toLinearEquiv.finrank_eq, finrank_so_three]

/-- The anchor of the rotation algebroid has rank `2` away from `0`. -/
theorem finrank_anchorDistribution_rotationAlgebroid {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    finrank ℝ (rotationAlgebroid.anchorDistribution x) = 2 := by
  have h := finrank_anchorDistribution_add_finrank_isotropy_rotationAlgebroid x
  rw [isotropy_rotationAlgebroid hx,
    finrank_span_singleton ((soThreeEquiv ℝ).map_ne_zero_iff.mpr hx)] at h
  omega

/-- The anchor of the rotation algebroid vanishes at `0`. -/
theorem finrank_anchorDistribution_rotationAlgebroid_zero :
    finrank ℝ (rotationAlgebroid.anchorDistribution 0) = 0 := by
  have h := finrank_anchorDistribution_add_finrank_isotropy_rotationAlgebroid 0
  rw [(isotropy_rotationAlgebroid_eq_top_iff 0).mpr rfl, finrank_top, finrank_so_three] at h
  omega

/-- **The rank of the anchor jumps at `0`**: on no neighbourhood of `0` is it constant. -/
theorem not_exists_eventually_finrank_anchorDistribution_rotationAlgebroid_eq :
    ¬ ∃ r, ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), finrank ℝ (rotationAlgebroid.anchorDistribution x) = r := by
  rintro ⟨r, hr⟩
  have h₀ := hr.self_of_nhds
  rw [finrank_anchorDistribution_rotationAlgebroid_zero] at h₀
  obtain ⟨x, hx, hx₀⟩ := ((hr.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : Fin 3 → ℝ)}ᶜ))).exists
  rw [finrank_anchorDistribution_rotationAlgebroid hx₀] at hx
  omega

/-- The regular locus `ℝ³ ∖ {0}` of the rotation algebroid, on which its anchor has constant
rank. -/
def rotationRegularLocus : TopologicalSpace.Opens (Fin 3 → ℝ) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The regular locus of the rotation algebroid consists of the nonzero vectors. -/
theorem mem_rotationRegularLocus_iff {x : Fin 3 → ℝ} : x ∈ rotationRegularLocus ↔ x ≠ 0 :=
  Iff.rfl

/-- On `ℝ³ ∖ {0}` the anchor of the rotation algebroid has constant rank `2`. -/
theorem finrank_anchorDistribution_restrict_rotationRegularLocus (x : rotationRegularLocus) :
    finrank ℝ ((rotationAlgebroid.restrict rotationRegularLocus).anchorDistribution x) = 2 :=
  (rotationAlgebroid.finrank_anchorDistribution_restrict rotationRegularLocus x).trans
    (finrank_anchorDistribution_rotationAlgebroid (mem_rotationRegularLocus_iff.mp x.property))

/-- **The smooth isotropy bundle of the rotations away from `0`**: over `ℝ³ ∖ {0}` the isotropy
algebras of the rotation algebroid form a smooth bundle of Lie algebras, with zero anchor
(`TauCeti.LieAlgebroid.isotropyLieAlgebroid_anchor`) and the pointwise isotropy bracket
(`TauCeti.LieAlgebroid.isotropyLieAlgebroid_bracket_apply`). -/
abbrev rotationIsotropyLieAlgebroid :=
  (rotationAlgebroid.restrict rotationRegularLocus).isotropyLieAlgebroid
    finrank_anchorDistribution_restrict_rotationRegularLocus

/-- The fibres of the isotropy bundle of the rotations over `ℝ³ ∖ {0}` are the lines of rotations
about the base points. -/
theorem isotropy_restrict_rotationRegularLocus (x : rotationRegularLocus) :
    (rotationAlgebroid.restrict rotationRegularLocus).isotropy x = ℝ ∙ soThreeEquiv ℝ x :=
  (rotationAlgebroid.isotropy_restrict rotationRegularLocus x).trans
    (isotropy_rotationAlgebroid (mem_rotationRegularLocus_iff.mp x.property))

end Rotation

end TauCeti.LieAlgebroid
