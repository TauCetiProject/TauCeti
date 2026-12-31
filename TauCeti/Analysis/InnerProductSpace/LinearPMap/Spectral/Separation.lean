/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Thinking
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Separation of real spectral sets for partial operators

For partial linear maps on real or complex inner product spaces, `realSpectrum`
selects the real points of the partial-operator spectrum. `SpectralSetsSeparated`
records a uniform lower bound on distances between selected real spectral
sets, allowing different operators and underlying spaces.

Separation is symmetric, remains valid with a weaker distance bound, and is
preserved when either selected set is restricted. These properties provide
hypotheses for perturbation bounds between spectral subspaces.

Adapted from the Kitware DKPS formalization,
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/Closed.lean`.
-/

public section

namespace LinearPMap

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The real points of a partial linear map's spectrum, viewed as a subset of `ℝ`. -/
def realSpectrum (A : E →ₗ.[𝕜] E) : Set ℝ :=
  (fun x : ℝ => (x : 𝕜)) ⁻¹' A.spectrum

/-- A real scalar is in `realSpectrum` exactly when its image in the scalar field
belongs to the partial-operator spectrum. -/
@[simp] theorem mem_realSpectrum_iff {A : E →ₗ.[𝕜] E} {a : ℝ} :
    a ∈ realSpectrum A ↔ (a : 𝕜) ∈ A.spectrum :=
  Iff.rfl

/-- A uniform lower bound on the distance between selected parts of the real
spectra of two partial linear maps. A strictly positive bound witnesses
spectral separation. -/
def SpectralSetsSeparated (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F)
    (s t : Set ℝ) (d : ℝ) : Prop :=
  ∀ a ∈ realSpectrum A, a ∈ s →
    ∀ b ∈ realSpectrum B, b ∈ t → d ≤ |a - b|

/-- Characterization of separation by a distance bound on every selected
pair of real spectral points. -/
theorem spectralSetsSeparated_iff
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {s t : Set ℝ} {d : ℝ} :
    SpectralSetsSeparated A B s t d ↔
      ∀ a ∈ realSpectrum A, a ∈ s →
        ∀ b ∈ realSpectrum B, b ∈ t → d ≤ |a - b| :=
  Iff.rfl

/-- Establish spectral-set separation from a uniform distance bound. -/
theorem SpectralSetsSeparated.of_forall
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {s t : Set ℝ} {d : ℝ}
    (h : ∀ a ∈ realSpectrum A, a ∈ s →
      ∀ b ∈ realSpectrum B, b ∈ t → d ≤ |a - b|) :
    SpectralSetsSeparated A B s t d :=
  spectralSetsSeparated_iff.mpr h

/-- Extract the separation bound for two selected real spectral points. -/
theorem SpectralSetsSeparated.bound
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {s t : Set ℝ} {d : ℝ}
    (h : SpectralSetsSeparated A B s t d)
    {a b : ℝ} (ha : a ∈ realSpectrum A) (has : a ∈ s)
    (hb : b ∈ realSpectrum B) (hbt : b ∈ t) :
    d ≤ |a - b| :=
  (spectralSetsSeparated_iff.mp h) a ha has b hb hbt

/-- The separation lower bound extends to the closures of the selected spectral sets. -/
theorem SpectralSetsSeparated.le_norm_sub_of_mem_closure
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F} {s t : Set ℝ} {d : ℝ}
    (h : SpectralSetsSeparated A B s t d)
    {z w : 𝕜} (hz : z ∈ _root_.closure (A.spectrum ∩ ((↑) : ℝ → 𝕜) '' s))
    (hw : w ∈ _root_.closure (B.spectrum ∩ ((↑) : ℝ → 𝕜) '' t)) :
    d ≤ ‖z - w‖ := by
  have hmem : ‖z - w‖ ∈ _root_.closure (Set.Ici d) :=
    map_mem_closure₂ (f := fun z w ↦ ‖z - w‖) ((continuous_fst.sub continuous_snd).norm)
      hz hw fun z₀ hz₀ w₀ hw₀ ↦ by
      obtain ⟨hzA, a, has, rfl⟩ := hz₀
      obtain ⟨hwB, b, hbt, rfl⟩ := hw₀
      have hab := h.bound (mem_realSpectrum_iff.2 hzA) has (mem_realSpectrum_iff.2 hwB) hbt
      simpa only [Set.mem_Ici, ← RCLike.ofReal_sub, RCLike.norm_ofReal] using hab
  rwa [isClosed_Ici.closure_eq] at hmem

/-- Exchanging both operators and their selected spectral sets preserves
spectral separation. -/
theorem SpectralSetsSeparated.symm
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {s t : Set ℝ} {d : ℝ}
    (h : SpectralSetsSeparated A B s t d) :
    SpectralSetsSeparated B A t s d := by
  apply SpectralSetsSeparated.of_forall
  intro b hb ht a ha hs
  simpa [abs_sub_comm] using h.bound ha hs hb ht

/-- A smaller lower bound still separates the selected spectral sets. -/
theorem SpectralSetsSeparated.mono_gap
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {s t : Set ℝ} {d e : ℝ}
    (h : SpectralSetsSeparated A B s t d) (hed : e ≤ d) :
    SpectralSetsSeparated A B s t e := by
  apply SpectralSetsSeparated.of_forall
  intro a ha hs b hb ht
  exact hed.trans (h.bound ha hs hb ht)

/-- Restricting either selected real spectral set preserves separation. -/
theorem SpectralSetsSeparated.mono_sets
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {s s' t t' : Set ℝ} {d : ℝ}
    (h : SpectralSetsSeparated A B s t d)
    (hs : s' ⊆ s) (ht : t' ⊆ t) :
    SpectralSetsSeparated A B s' t' d := by
  apply SpectralSetsSeparated.of_forall
  intro a ha has' b hb hbt'
  exact h.bound ha (hs has') hb (ht hbt')

/-- If the full real spectra of `A` and `B` are separated by a strictly positive distance and
`A` is self-adjoint, then the full spectra of `A` and `B` are disjoint. -/
theorem SpectralSetsSeparated.disjoint_spectrum [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F} {δ : ℝ}
    (hsep : SpectralSetsSeparated A B Set.univ Set.univ δ)
    (hA : IsSelfAdjoint A) (hδ : 0 < δ) :
    Disjoint A.spectrum B.spectrum := by
  refine Set.disjoint_left.2 fun z hzA hzB ↦ ?_
  obtain ⟨a, rfl⟩ := hA.spectrum_subset_range_ofReal hzA
  have h := hsep.bound (mem_realSpectrum_iff.2 hzA) trivial (mem_realSpectrum_iff.2 hzB) trivial
  rw [sub_self, abs_zero] at h
  exact (not_le_of_gt hδ) h

end LinearPMap
