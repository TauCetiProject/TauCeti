/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison

/-!
# Vanishing of the spectral sequence in negative total degrees

For a filtered cochain complex of modules in degrees `ℕ`, extension by zero gives zero cochains
in negative degrees. The spectral sequence therefore vanishes in negative total degrees on
every page from the first onwards. For vanishing in nonnegative degrees at a zero graded piece,
see `CochainComplex.SubmoduleFiltration.subsingleton_page_of_F_le` in `AlmostCycle`.

## Main results

* `CochainComplex.SubmoduleFiltration.isZero_spectralSequence_page_X_of_neg`: the entry
  `E_r^{s,t}` of the spectral sequence is zero if `s + t < 0`.

* `CochainComplex.SubmoduleFiltration.degeneratesAt_iff_pageD_eq_zero`: degeneration is
  equivalent to vanishing of the differentials on the almost-cycle pages.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
* J. P. May, *A primer on spectral sequences*: the spectral sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-- The spectral sequence of a filtration of a cochain complex in degrees `ℕ` is zero in negative
total degrees: `E_r^{s,t} = 0` if `s + t < 0`. -/
theorem isZero_spectralSequence_page_X_of_neg {r : ℤ} (hr : 1 ≤ r) {s t : ℤ} (h : s + t < 0) :
    IsZero ((𝓕.spectralSequence.page r).X (s, t)) := by
  apply isZero_decreasingFiltrationSpectralSequence_page_X _ 𝓕.antitone_extendSubobject hr
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  refine IsZero.of_epi ((cokernel.π (Subobject.ofLE (𝓕.extendSubobject (s + 1))
    (𝓕.extendSubobject s) (𝓕.antitone_extendSubobject (by lia)))).f (s + t)) ?_
  exact (K.isZero_extend_X ComplexShape.embeddingUpNat (s + t)
    (fun j ↦ by simp; omega)).of_mono ((𝓕.extendSubobject s).arrow.f (s + t))

/-- Degeneration from page `a` onward can be tested on the differentials of the almost-cycle
quotients. No condition on the support of the filtration is required. -/
theorem degeneratesAt_iff_pageD_eq_zero {a : ℤ} (ha : 1 ≤ a) :
    𝓕.spectralSequence.DegeneratesAt a ha ↔
      ∀ r : ℤ, a ≤ r → ∀ (k : ℕ) (s : ℤ), 𝓕.pageD r s (s + r) rfl k = 0 := by
  rw [𝓕.spectralSequence.degeneratesAt_iff a ha]
  constructor
  · intro h r hr k s
    have hr' := ha.trans hr
    have hn : s + (k - s) = (k : ℤ) := by omega
    have hm : s + r + (k - s + (1 - r)) = (↑(k + 1 : ℕ) : ℤ) := by omega
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (𝓕.spectralSequencePageXIso hr' s k _ hn).toLinearEquiv.surjective x
    -- `Iso.toLinearEquiv` on modules acts by the underlying linear map of its forward morphism.
    change 𝓕.pageD r s (s + r) rfl k
      ((𝓕.spectralSequencePageXIso hr' s k _ hn).hom.hom y) = 0
    rw [← 𝓕.spectralSequencePageXIso_hom_d_apply hr' rfl hn hm, h r hr]
    exact map_zero _
  · rintro h r hr ⟨s, t⟩ ⟨u, v⟩
    have hr' := ha.trans hr
    by_cases hst : s + t < 0
    · exact (𝓕.isZero_spectralSequence_page_X_of_neg hr' hst).eq_of_src _ _
    by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (s, t) (u, v)
    · simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hrel
      obtain ⟨rfl, rfl⟩ := hrel
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hst)
      have hm : s + r + (t + (1 - r)) = (↑(k + 1 : ℕ) : ℤ) := by omega
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      apply 𝓕.spectralSequencePageXIso_hom_injective hr' hm
      rw [𝓕.spectralSequencePageXIso_hom_d_apply hr' rfl hk hm, h r hr]
      exact (map_zero _).symm
    · exact (𝓕.spectralSequence.page r hr').shape _ _ hrel

end SubmoduleFiltration

end CochainComplex
