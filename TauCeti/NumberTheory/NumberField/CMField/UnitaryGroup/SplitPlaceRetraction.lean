/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace

/-!
# Local retractions at split places of the finite adelic unitary group

For a CM field `E`, a finite index type `ι`, and a split finite place `w` of `E`
(`w.conjPlace ≠ w`), the embedding `ofSplitPlace E ι w hw : GL_n(E_w) → G_f` and the local
`proj E ι w : G_f → GL_n(E_w)` form a group retraction localized at `{w, w.conjPlace}`:
`(proj E ι w).comp (ofSplitPlace E ι w hw) = id`, the image of `ofSplitPlace` is
`supportedOn E ι {w, w.conjPlace}`, the kernel of `proj E ι w` is
`supportedOn E ι {w, w.conjPlace}ᶜ`, and integrality on `{w, w.conjPlace}` coincides with
integrality of the component at `w`.

In an extension `E' / E` of CM fields where `u` is the unique finite place of `E'` lying over a
split place `w` of `E`, `u` is automatically split, the places of `E'` lying over `w` or
`w.conjPlace` are precisely `{u, u.conjPlace}`, and `(ofSplitPlace E' ι u, proj E' ι u)` is a local
retraction at those places whose integral level `integralOn` is the preimage of `GL_n(𝒪_u)`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.proj_comp_ofSplitPlace`: `proj E ι w` retracts
  `ofSplitPlace E ι w hw`.
* `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_eq_one_iff`: an element of `G_f` is `1` at
  `w.conjPlace` iff it is `1` at `w`.
* `TauCeti.finiteAdelicUnitaryGroup.ker_proj_eq_supportedOn_compl_pair`: the kernel of `proj E ι w`
  is `supportedOn E ι {w, w.conjPlace}ᶜ`.
* `TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_comap_proj`: integrality on
  `{w, w.conjPlace}` is equivalent to integrality at `w`.
* `TauCeti.finiteAdelicUnitaryGroup.setOf_liesOver_pair_eq_pair`: when `u` is the unique place of
  `E'` above `w`, the places above `{w, w.conjPlace}` are `{u, u.conjPlace}`.
* `TauCeti.finiteAdelicUnitaryGroup.splitPlace_retraction_above_unique`: the local retraction and
  integrality identification at the unique place `u` above a split place `w`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` (`New.isLocalRetraction_ofSplitPlace`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

section SingleField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- At a split place `w`, `proj E ι w` is a left inverse to `ofSplitPlace E ι w hw`. -/
@[simp]
theorem proj_comp_ofSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    (proj E ι w).comp (ofSplitPlace E ι w hw) = MonoidHom.id _ :=
  MonoidHom.ext (proj_ofSplitPlace_self hw)

/-- An element of `G_f` has component `1` at `w.conjPlace` iff it has component `1` at `w`. -/
theorem proj_conjPlace_eq_one_iff (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    proj E ι w.conjPlace g = 1 ↔ proj E ι w g = 1 := by
  have himp (u : HeightOneSpectrum (𝓞 E)) (h : proj E ι u g = 1) :
      proj E ι u.conjPlace g = 1 := by
    rw [proj_conjPlace, h, map_one, map_one]
  exact ⟨fun h ↦ conjPlace_conjPlace w ▸ himp w.conjPlace h, himp w⟩

/-- The kernel of `proj E ι w` consists of the elements of `G_f` supported off
`{w, w.conjPlace}`. -/
theorem ker_proj_eq_supportedOn_compl_pair (w : HeightOneSpectrum (𝓞 E)) :
    (proj E ι w).ker = supportedOn E ι ({w, w.conjPlace}ᶜ) := by
  ext g
  simp only [MonoidHom.mem_ker, mem_supportedOn_iff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_not]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ h w (Or.inl rfl)⟩
  rcases hv with rfl | rfl
  · exact h
  · exact (proj_conjPlace_eq_one_iff g w).mpr h

/-- Integrality of `g ∈ G_f` on `{w, w.conjPlace}` is equivalent to integrality of
`proj E ι w g`. -/
theorem integralOn_pair_eq_comap_proj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w, w.conjPlace} =
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range.comap
        (proj E ι w) := by
  ext g
  simp only [mem_integralOn_iff, Subgroup.mem_comap, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h w (Or.inl rfl), fun h v hv ↦ ?_⟩
  rcases hv with rfl | rfl
  · exact h
  · exact (proj_conjPlace_mem_range_iff g w).mpr h

end SingleField

section Extension

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E']

/-- If `u` is the unique finite place of `E'` lying over `w`, then the finite places of `E'` lying
over `w` or `w.conjPlace` are precisely `{u, u.conjPlace}`. -/
theorem setOf_liesOver_pair_eq_pair {w : HeightOneSpectrum (𝓞 E)} {u : HeightOneSpectrum (𝓞 E')}
    (h_unique : ∀ v : HeightOneSpectrum (𝓞 E'), v.asIdeal.LiesOver w.asIdeal ↔ v = u) :
    {v : HeightOneSpectrum (𝓞 E') |
      v.asIdeal.LiesOver w.asIdeal ∨ v.asIdeal.LiesOver w.conjPlace.asIdeal} =
      {u, u.conjPlace} := by
  have hu_over : u.asIdeal.LiesOver w.asIdeal := (h_unique u).mpr rfl
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hv | hv)
    · exact Or.inl ((h_unique v).mp hv)
    · have hvc : v.conjPlace.asIdeal.LiesOver w.asIdeal := by
        simpa only [conjPlace_conjPlace] using
          (liesOver_conjPlace_of_liesOver (K := E) (E := E') (v := v) (u := w.conjPlace))
      have heq : v.conjPlace = u := (h_unique v.conjPlace).mp hvc
      exact Or.inr (by rw [← heq, conjPlace_conjPlace])
  · rintro (rfl | rfl)
    · exact Or.inl hu_over
    · exact Or.inr (liesOver_conjPlace_of_liesOver (K := E) (E := E') (v := u) (u := w))

/-- When `w` is a split place of `E` and `u` is the unique place of `E'` lying over `w`, `u` is
split, `(ofSplitPlace E' ι u, proj E' ι u)` is a local retraction at the places `S` of `E'` lying
over `{w, w.conjPlace}`, and `integralOn E' ι S` is the preimage of `GL_n(𝒪_u)` under
`proj E' ι u`. -/
theorem splitPlace_retraction_above_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : HeightOneSpectrum (𝓞 E)} {u : HeightOneSpectrum (𝓞 E')} (hw : w.conjPlace ≠ w)
    (h_unique : ∀ v : HeightOneSpectrum (𝓞 E'), v.asIdeal.LiesOver w.asIdeal ↔ v = u) :
    let S : Set (HeightOneSpectrum (𝓞 E')) :=
      {v | v.asIdeal.LiesOver w.asIdeal ∨ v.asIdeal.LiesOver w.conjPlace.asIdeal}
    let hu : u.conjPlace ≠ u :=
      have : u.asIdeal.LiesOver w.asIdeal := (h_unique u).mpr rfl
      conjPlace_ne_of_liesOver (K := E) (E := E') (v := u) (u := w) hw
    (proj E' ι u).comp (ofSplitPlace E' ι u hu) = MonoidHom.id _ ∧
      (ofSplitPlace E' ι u hu).range = supportedOn E' ι S ∧
      (proj E' ι u).ker = supportedOn E' ι Sᶜ ∧
      integralOn E' ι S =
        (GeneralLinearGroup.map (n := ι) (u.adicCompletionIntegers E').subtype).range.comap
          (proj E' ι u) := by
  have : u.asIdeal.LiesOver w.asIdeal := (h_unique u).mpr rfl
  have hu : u.conjPlace ≠ u := conjPlace_ne_of_liesOver (K := E) (E := E') (v := u) (u := w) hw
  have hS := setOf_liesOver_pair_eq_pair h_unique
  refine ⟨proj_comp_ofSplitPlace hu, ?_, ?_, ?_⟩
  · rw [hS]
    ext g
    simpa [MonoidHom.mem_range, mem_supportedOn_iff, not_or] using
      (Set.ext_iff.mp (range_ofSplitPlace (E := E') (ι := ι) hu) g)
  · rw [hS]; exact ker_proj_eq_supportedOn_compl_pair u
  · rw [hS]; exact integralOn_pair_eq_comap_proj u

end Extension

end TauCeti.finiteAdelicUnitaryGroup
