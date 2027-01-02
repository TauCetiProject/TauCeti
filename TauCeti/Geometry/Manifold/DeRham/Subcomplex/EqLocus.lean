/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Subcomplex

/-!
# Forms with equal pullbacks along two smooth maps

For two smooth maps `f g : N → M`, the smooth forms on `M` with `f^*ω = g^*ω` form a submodule
(`TauCeti.SmoothForm.mpullbackEqLocus`), closed under exterior differentiation, changes of
coefficients and wedge products; the real ones form a subcomplex of the de Rham complex of `M`
(`TauCeti.SmoothForm.mpullbackEqLocusSubcomplex`).

For the source and target maps of a smooth quiver these are the invariant forms on its objects.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [IsManifold I ∞ M]
  [IsManifold I' ∞ N] {f g : N → M} (hf : ContMDiff I' I ∞ f) (hg : ContMDiff I' I ∞ g)
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)

/-- The smooth forms `ω` on `M` whose pullbacks along two smooth maps `f g : N → M` agree,
`f^*ω = g^*ω`. -/
def mpullbackEqLocus : Submodule ℝ (SmoothForm I M V k) :=
  LinearMap.eqLocus (mpullback f hf) (mpullback g hg)

variable {hf hg V k}

/-- A form lies in the equalizer of two pullbacks exactly when its two pullbacks agree. -/
@[simp]
theorem mem_mpullbackEqLocus_iff {φ : SmoothForm I M V k} :
    φ ∈ mpullbackEqLocus hf hg V k ↔ mpullback f hf φ = mpullback g hg φ :=
  LinearMap.mem_eqLocus

/-- The exterior derivative of a form with equal pullbacks has equal pullbacks. -/
theorem mextDerivₗ_mem_mpullbackEqLocus {φ : SmoothForm I M V k}
    (hφ : φ ∈ mpullbackEqLocus hf hg V k) :
    mextDerivₗ I k φ ∈ mpullbackEqLocus hf hg V (k + 1) := by
  rw [mem_mpullbackEqLocus_iff] at hφ ⊢
  rw [← mextDerivₗ_mpullback, ← mextDerivₗ_mpullback, hφ]

/-- A continuous linear map of the coefficients preserves equality of pullbacks. -/
theorem mapCoeff_mem_mpullbackEqLocus {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {φ : SmoothForm I M V k} (hφ : φ ∈ mpullbackEqLocus hf hg V k) :
    mapCoeff L φ ∈ mpullbackEqLocus hf hg W k := by
  rw [mem_mpullbackEqLocus_iff] at hφ ⊢
  rw [mpullback_mapCoeff, mpullback_mapCoeff, hφ]

/-- Wedge products, with any continuous bilinear coefficient pairing, preserve equality of
pullbacks. -/
theorem wedgeWith_mem_mpullbackEqLocus {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] (μ : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {l : ℕ}
    {φ : SmoothForm I M V₁ k} {η : SmoothForm I M V₂ l}
    (hφ : φ ∈ mpullbackEqLocus hf hg V₁ k) (hη : η ∈ mpullbackEqLocus hf hg V₂ l) :
    wedgeWith μ φ η ∈ mpullbackEqLocus hf hg V₃ (k + l) := by
  rw [mem_mpullbackEqLocus_iff] at hφ hη ⊢
  rw [mpullback_wedgeWith, mpullback_wedgeWith, hφ, hη]

/-- Wedge products of real-valued forms with equal pullbacks have equal pullbacks. -/
theorem wedge_mem_mpullbackEqLocus {l : ℕ} {φ : SmoothForm I M ℝ k} {η : SmoothForm I M ℝ l}
    (hφ : φ ∈ mpullbackEqLocus hf hg ℝ k) (hη : η ∈ mpullbackEqLocus hf hg ℝ l) :
    wedge φ η ∈ mpullbackEqLocus hf hg ℝ (k + l) := by
  rw [wedge_def]
  exact wedgeWith_mem_mpullbackEqLocus _ hφ hη

variable (hf hg) in
/-- The real forms with equal pullbacks along two smooth maps, as a subcomplex of the de Rham
complex. -/
def mpullbackEqLocusSubcomplex : DeRhamSubcomplex I M where
  forms := mpullbackEqLocus hf hg ℝ
  mextDerivₗ_mem := mextDerivₗ_mem_mpullbackEqLocus

/-- The forms of the subcomplex of forms with equal pullbacks are the forms with equal pullbacks. -/
@[simp]
theorem mpullbackEqLocusSubcomplex_forms :
    (mpullbackEqLocusSubcomplex hf hg).forms k = mpullbackEqLocus hf hg ℝ k :=
  (rfl)

end TauCeti.SmoothForm
