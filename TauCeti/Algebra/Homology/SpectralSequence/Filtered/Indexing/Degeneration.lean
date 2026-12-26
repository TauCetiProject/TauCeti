/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.Algebra.Homology.SpectralSequence.Tower

/-!
# Degeneration of the spectral sequence of a decreasing filtration

The spectral sequence of a decreasing filtration `F^p` of a cochain complex is the one of the
increasing filtration `t ↦ F^{-t}` in other coordinates, with page `r` read as page `r + 1`. This
file translates degeneration between the two.

## Main results

* `CochainComplex.decreasingFiltrationSpectralSequence_degeneratesAt_iff`: the spectral sequence of
  `F` degenerates at page `r` if and only if that of `t ↦ F^{-t}` degenerates at page `r + 1`.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ} (F : ℤ → Subobject K)

/-- The spectral sequence of a decreasing filtration `F` degenerates at page `r` if and only if the
spectral sequence of the increasing filtration `t ↦ F^{-t}` degenerates at page `r + 1`. -/
theorem decreasingFiltrationSpectralSequence_degeneratesAt_iff (hF : Antitone F) (r r' : ℤ)
    (hr : 1 ≤ r) (hr' : r + 1 = r') :
    (decreasingFiltrationSpectralSequence F hF).DegeneratesAt r hr ↔
      (spectralSequence (filtrationFunctor _ (hF.comp fun _ _ h ↦ neg_le_neg h))).DegeneratesAt
        r' (by lia) := by
  rw [(decreasingFiltrationSpectralSequence F hF).degeneratesAt_iff r hr,
    (spectralSequence _).degeneratesAt_iff r' (by lia)]
  refine ⟨fun h s hs i j ↦ ?_, fun h s hs ⟨p, q⟩ ⟨p', q'⟩ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ t, t + 1 = s := ⟨s - 1, by lia⟩
    obtain ⟨⟨p, q⟩, rfl⟩ := decreasingFiltrationBidegreeEquiv.surjective i
    obtain ⟨⟨p', q'⟩, rfl⟩ := decreasingFiltrationBidegreeEquiv.surjective j
    rw [decreasingFiltrationBidegreeEquiv_apply, decreasingFiltrationBidegreeEquiv_apply,
      ← cancel_epi (decreasingFiltrationSpectralSequencePageXIso F hF s (s + 1) (by lia) rfl
      p q _ _ rfl rfl).hom]
    exact (decreasingFiltrationSpectralSequencePageXIso_hom_d F hF s (s + 1) (by lia) rfl
      p q p' q').trans (by rw [h s (by lia), zero_comp, comp_zero])
  · rw [← cancel_mono (decreasingFiltrationSpectralSequencePageXIso F hF s (s + 1) (by lia) rfl
      p' q' _ _ rfl rfl).hom, ← decreasingFiltrationSpectralSequencePageXIso_hom_d,
      h (s + 1) (by lia), zero_comp, comp_zero]

end CochainComplex
