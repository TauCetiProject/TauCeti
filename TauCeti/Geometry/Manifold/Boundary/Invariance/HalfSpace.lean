/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Normed.Affine.HalfSpace
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Topology.Closure

/-!
# Invariance of domain in closed half-spaces

Let `R = {y | c ≤ ℓ y}` and `R' = {z | c' ≤ ℓ' z}` be closed half-spaces of real normed spaces of
the same finite dimension, for continuous linear functionals `ℓ` and `ℓ'` (for `ℓ = 0` and
`c ≤ 0` the half-space is the whole space). A map `h` defined on a relatively open subset `W` of
`R`, continuous and injective there, and sending the interior points of `R` to interior points of
`R'` and the others to points of `R'` outside its interior, maps `W` onto a relatively open subset
of `R'` (`TauCeti.image_mem_nhdsWithin_setOfPred_le_of_continuousOn_of_injOn`). That `h` takes
values in `R'` at all follows from continuity, since the interior of `R` is dense in `R`. This is
invariance of domain for the half-space models of manifolds with boundary.

Away from the boundary hyperplane `ℓ = c` it is invariance of domain
(`IsOpen.image_of_continuousOn_of_injOn`). At a point of the hyperplane, `h` is doubled across it:
on the reflection of `W` in the hyperplane `ℓ = c`, the doubled map is the reflection in the
hyperplane `ℓ' = c'` of `h` read through the reflection. Since `h` keeps both the hyperplanes and
the open half-spaces, the doubled map is continuous and injective on an open set of the ambient
space, so it has open image, and the part of that image in `R'` is the image of `h`. The
reflections are `TauCeti.hyperplaneReflectionAlong`, and the interiors of the half-spaces are
read with `ContinuousLinearMap.interior_setOfPred_le`.

The boundary condition is needed: the inclusion of `[0, 1)` into `[0, ∞)` shifted by one,
`t ↦ t + 1`, is continuous and injective, but its image `[1, 2)` is not open in `[0, ∞)`.

## Main results

* `TauCeti.image_mem_nhdsWithin_setOfPred_le_of_continuousOn_of_injOn`: invariance of domain in
  closed half-spaces.
-/

public section

open Set Module Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ℓ : StrongDual ℝ E} {c : ℝ} {ℓ' : StrongDual ℝ F} {c' : ℝ} {W : Set E} {h : E → F}

/-- A map continuous on a relatively open subset `W` of the closed half-space `{y | c ≤ ℓ y}`,
sending the interior points of the half-space into the closed set `{z | c' ≤ ℓ' z}`, sends all of
`W` there: the interior of the half-space is dense in it. -/
private theorem mapsTo_setOfPred_le_of_continuousOn (hW : ∀ y ∈ W, W ∈ 𝓝[{y | c ≤ ℓ y}] y)
    (hWR : W ⊆ {y | c ≤ ℓ y}) (hc : ContinuousOn h W)
    (hint : ∀ y ∈ W, y ∈ interior {y | c ≤ ℓ y} → h y ∈ interior {z | c' ≤ ℓ' z}) :
    MapsTo h W {z | c' ≤ ℓ' z} := by
  intro y hy
  by_cases hyi : y ∈ interior {y | c ≤ ℓ y}
  · exact interior_subset (hint y hy hyi)
  obtain ⟨hℓ, -⟩ := (ℓ.notMem_interior_setOfPred_le_iff (hWR hy)).mp hyi
  -- The interior of the half-space is dense in it, so interior points of `W` approach `y`.
  have hcl : y ∈ closure (W ∩ interior {y | c ≤ ℓ y}) := by
    refine closure_mono (subset_inter interior_subset (interior_mono hWR))
      (mem_closure_interior_of_mem_nhdsWithin (hW y hy) ?_)
    rw [ℓ.interior_setOfPred_le hℓ, ℓ.closure_setOfPred_lt hℓ]
    exact hWR hy
  have := ((hc y hy).mono inter_subset_left).mem_closure hcl fun z hz =>
    interior_subset (hint z hz.1 hz.2)
  rwa [(isClosed_le continuous_const ℓ'.continuous).closure_eq] at this

variable {O : Set E} {e : E} {e' : F}

/-- The double of `h` across the hyperplanes `ℓ = c` and `ℓ' = c'`: `h` on the half-space
`c ≤ ℓ`, and on the other side `h` conjugated by the reflections in the two hyperplanes. -/
private noncomputable def double (ℓ : StrongDual ℝ E) (c : ℝ) (e : E) (ℓ' : StrongDual ℝ F)
    (c' : ℝ) (e' : F) (h : E → F) (z : E) : F :=
  if c ≤ ℓ z then h z
  else hyperplaneReflectionAlong ℓ' e' c' (h (hyperplaneReflectionAlong ℓ e c z))

/-- On the half-space `c ≤ ℓ`, the double is `h`. -/
private theorem double_of_le {z : E} (hz : c ≤ ℓ z) : double ℓ c e ℓ' c' e' h z = h z :=
  ite_eq_left hz

/-- Off the half-space `c ≤ ℓ`, the double is `h` conjugated by the reflections. -/
private theorem double_of_not_le {z : E} (hz : ¬c ≤ ℓ z) :
    double ℓ c e ℓ' c' e' h z =
      hyperplaneReflectionAlong ℓ' e' c' (h (hyperplaneReflectionAlong ℓ e c z)) :=
  ite_eq_right hz

/-- The double of a map which keeps the hyperplanes is continuous on an open set `O` which meets
the half-space `c ≤ ℓ` inside `W` and whose part on the other side is reflected into `W`. -/
private theorem continuousOn_double (hc : ContinuousOn h W)
    (hOW : ∀ z ∈ O, c ≤ ℓ z → z ∈ W)
    (hρW : ∀ z ∈ O, ℓ z ≤ c → hyperplaneReflectionAlong ℓ e c z ∈ W)
    (hbd : ∀ z ∈ W, ℓ z = c → ℓ' (h z) = c') :
    ContinuousOn (double ℓ c e ℓ' c' e' h) O := by
  unfold double
  refine ContinuousOn.if (fun z hz => ?_) ((hc.mono fun z hz => ?_)) ?_
  · -- On the hyperplane, `h z` lies on the other hyperplane, which the reflection fixes.
    have hzc : ℓ z = c := (frontier_le_subset_eq continuous_const ℓ.continuous hz.2).symm
    rw [hyperplaneReflectionAlong_of_eq hzc,
      hyperplaneReflectionAlong_of_eq (hbd z (hOW z hz.1 hzc.ge) hzc)]
  · exact hOW z hz.1 ((isClosed_le continuous_const ℓ.continuous).closure_subset hz.2)
  · refine continuous_hyperplaneReflectionAlong.comp_continuousOn
      (hc.comp continuous_hyperplaneReflectionAlong.continuousOn fun z hz => hρW z hz.1 ?_)
    exact closure_lt_subset_le ℓ.continuous continuous_const (by simpa only [not_le] using hz.2)

/-- On the side `ℓ < c`, the double takes values strictly on the side `ℓ' < c'`. -/
private theorem apply_double_lt (he : ℓ e = 1) (he' : ℓ' e' = 1)
    (hside : ∀ z ∈ W, c < ℓ z ↔ c' < ℓ' (h z)) {z : E}
    (hzW : hyperplaneReflectionAlong ℓ e c z ∈ W)
    (hz : ¬c ≤ ℓ z) : ℓ' (double ℓ c e ℓ' c' e' h z) < c' := by
  have hlt : c < ℓ (hyperplaneReflectionAlong ℓ e c z) := by
    rw [apply_hyperplaneReflectionAlong he]; linarith
  have := (hside _ hzW).mp hlt
  rw [double_of_not_le hz, apply_hyperplaneReflectionAlong he']
  linarith

/-- The double of a map injective on `W`, which keeps the hyperplanes and the open half-spaces,
is injective on `O`. -/
private theorem injOn_double (he : ℓ e = 1) (he' : ℓ' e' = 1) (hinj : InjOn h W)
    (hmaps : MapsTo h W {z | c' ≤ ℓ' z}) (hOW : ∀ z ∈ O, c ≤ ℓ z → z ∈ W)
    (hρW : ∀ z ∈ O, ℓ z ≤ c → hyperplaneReflectionAlong ℓ e c z ∈ W)
    (hside : ∀ z ∈ W, c < ℓ z ↔ c' < ℓ' (h z)) : InjOn (double ℓ c e ℓ' c' e' h) O := by
  intro z₁ hz₁ z₂ hz₂ hg
  by_cases h₁ : c ≤ ℓ z₁ <;> by_cases h₂ : c ≤ ℓ z₂
  · rw [double_of_le h₁, double_of_le h₂] at hg
    exact hinj (hOW z₁ hz₁ h₁) (hOW z₂ hz₂ h₂) hg
  · -- One value lies in the half-space `c' ≤ ℓ'`, the other strictly outside.
    have := apply_double_lt he he' hside (hρW z₂ hz₂ (le_of_not_ge h₂)) h₂
    have h₁' : c' ≤ ℓ' (h z₁) := hmaps (hOW z₁ hz₁ h₁)
    rw [← hg, double_of_le h₁] at this
    linarith
  · have := apply_double_lt he he' hside (hρW z₁ hz₁ (le_of_not_ge h₁)) h₁
    have h₂' : c' ≤ ℓ' (h z₂) := hmaps (hOW z₂ hz₂ h₂)
    rw [hg, double_of_le h₂] at this
    linarith
  · rw [double_of_not_le h₁, double_of_not_le h₂] at hg
    have := congrArg (hyperplaneReflectionAlong ℓ' e' c') hg
    rw [hyperplaneReflectionAlong_hyperplaneReflectionAlong he',
      hyperplaneReflectionAlong_hyperplaneReflectionAlong he'] at this
    have := congrArg (hyperplaneReflectionAlong ℓ e c) (hinj (hρW z₁ hz₁ (le_of_not_ge h₁))
      (hρW z₂ hz₂ (le_of_not_ge h₂)) this)
    rwa [hyperplaneReflectionAlong_hyperplaneReflectionAlong he,
      hyperplaneReflectionAlong_hyperplaneReflectionAlong he] at this

variable [FiniteDimensional ℝ F]

/-- **Invariance of domain in closed half-spaces.** Let `R = {y | c ≤ ℓ y}` and
`R' = {z | c' ≤ ℓ' z}` be closed half-spaces of real normed spaces `E` and `F` of the same finite
dimension, and let `W ⊆ R` be relatively open in `R`. Let `h` be continuous and injective on `W`,
sending a point of `W` into the interior of `R'` exactly when it lies in the interior of `R`. Then
the image of `W` is a neighbourhood in `R'` of each of its points. That `h` maps all of `W` into
`R'` follows from continuity. -/
theorem image_mem_nhdsWithin_setOfPred_le_of_continuousOn_of_injOn
    (hW : ∀ y ∈ W, W ∈ 𝓝[{y | c ≤ ℓ y}] y) (hWR : W ⊆ {y | c ≤ ℓ y}) (hc : ContinuousOn h W)
    (hinj : InjOn h W)
    (hint : ∀ y ∈ W, h y ∈ interior {z | c' ≤ ℓ' z} ↔ y ∈ interior {y | c ≤ ℓ y})
    (hEF : finrank ℝ E = finrank ℝ F) {y : E} (hy : y ∈ W) :
    h '' W ∈ 𝓝[{z | c' ≤ ℓ' z}] (h y) := by
  have hmaps := mapsTo_setOfPred_le_of_continuousOn hW hWR hc fun z hz => (hint z hz).mpr
  by_cases hyi : y ∈ interior {y | c ≤ ℓ y}
  · -- Away from the boundary hyperplane this is invariance of domain.
    have hWy : W ∈ 𝓝 y := by
      simpa only [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hyi)] using hW y hy
    obtain ⟨U, hUW, hU, hyU⟩ := mem_nhds_iff.mp hWy
    have hopen := hU.image_of_continuousOn_of_injOn (M := E) (N := F) (hc.mono hUW)
      (hinj.mono hUW) hEF
    exact mem_nhdsWithin_of_mem_nhds
      (Filter.mem_of_superset (hopen.mem_nhds ⟨y, hyU, rfl⟩) (image_mono hUW))
  -- On the boundary hyperplane, double `h` across the two hyperplanes.
  obtain ⟨hℓ, hyc⟩ := (ℓ.notMem_interior_setOfPred_le_iff (hWR hy)).mp hyi
  obtain ⟨hℓ', -⟩ := (ℓ'.notMem_interior_setOfPred_le_iff (hmaps hy)).mp
    fun h' => hyi ((hint y hy).mp h')
  have hside {z : E} (hz : z ∈ W) : c < ℓ z ↔ c' < ℓ' (h z) := by
    have := hint z hz
    rw [ℓ.interior_setOfPred_le hℓ, ℓ'.interior_setOfPred_le hℓ'] at this
    exact this.symm
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ
  obtain ⟨e', he'⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ'
  -- An open set `O` around `y`, symmetric under the reflection, meeting the half-space in `W`.
  obtain ⟨U, hU, hyU, hUW⟩ := mem_nhdsWithin.mp (hW y hy)
  set O := U ∩ hyperplaneReflectionAlong ℓ e c ⁻¹' U
  have hO : IsOpen O := hU.inter (hU.preimage continuous_hyperplaneReflectionAlong)
  have hyO : y ∈ O := ⟨hyU, by rwa [mem_preimage, hyperplaneReflectionAlong_of_eq hyc]⟩
  have hOW (z) (hz : z ∈ O) (hzc : c ≤ ℓ z) : z ∈ W := hUW ⟨hz.1, hzc⟩
  have hρW (z) (hz : z ∈ O) (hzc : ℓ z ≤ c) : hyperplaneReflectionAlong ℓ e c z ∈ W :=
    hUW ⟨hz.2, show c ≤ ℓ (hyperplaneReflectionAlong ℓ e c z) by
      rw [apply_hyperplaneReflectionAlong he]; linarith⟩
  have hbd (z) (hz : z ∈ W) (hzc : ℓ z = c) : ℓ' (h z) = c' :=
    le_antisymm (not_lt.mp fun hlt => ((hside hz).mpr hlt).ne' hzc) (hmaps hz)
  have hopen := hO.image_of_continuousOn_of_injOn (M := E) (N := F)
    (continuousOn_double hc hOW hρW hbd)
    (injOn_double he he' hinj hmaps hOW hρW fun z hz => hside hz) hEF
  refine mem_nhdsWithin.mpr ⟨_, hopen, ⟨y, hyO, double_of_le (hWR hy)⟩, ?_⟩
  -- The points of the image of the double in `R'` are values of `h`.
  rintro _ ⟨⟨z, hz, rfl⟩, hzR'⟩
  by_cases hzc : c ≤ ℓ z
  · exact ⟨z, hOW z hz hzc, (double_of_le hzc).symm⟩
  · exact absurd hzR' (not_le.mpr (apply_double_lt he he' (fun z hz => hside hz)
      (hρW z hz (le_of_not_ge hzc)) hzc))

end TauCeti
