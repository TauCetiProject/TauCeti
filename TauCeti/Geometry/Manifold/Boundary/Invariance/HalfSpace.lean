/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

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
space, so it has open image, and the part of that image in `R'` is the image of `h`.

The boundary condition is needed: the inclusion of `[0, 1)` into `[0, ∞)` shifted by one,
`t ↦ t + 1`, is continuous and injective, but its image `[1, 2)` is not open in `[0, ∞)`.

## Main results

* `ContinuousLinearMap.interior_setOfPred_le`: the interior of the closed half-space
  `{y | c ≤ ℓ y}` of a nonzero functional is the open half-space `{y | c < ℓ y}`, and
  `ContinuousLinearMap.notMem_interior_setOfPred_le_iff` reads the remaining points of the
  half-space on the hyperplane `ℓ = c`.
* `TauCeti.image_mem_nhdsWithin_setOfPred_le_of_continuousOn_of_injOn`: invariance of domain in
  closed half-spaces.
-/

public section

open Set Module Topology

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interior of the closed half-space `{y | c ≤ ℓ y}` of a nonzero continuous linear
functional `ℓ` is the open half-space `{y | c < ℓ y}`. -/
@[simp]
theorem interior_setOfPred_le (ℓ : StrongDual ℝ E) (hℓ : ℓ ≠ 0) (c : ℝ) :
    interior {y | c ≤ ℓ y} = {y | c < ℓ y} := by
  have h := (ℓ.isOpenMap_of_ne_zero hℓ).preimage_interior_eq_interior_preimage ℓ.continuous
    (Ici c)
  rw [interior_Ici] at h
  exact h.symm

/-- A point of the closed half-space `{y | c ≤ ℓ y}` lies outside its interior exactly when the
functional `ℓ` is nonzero and the point lies on the hyperplane `ℓ = c`. For `ℓ = 0` the
half-space is empty or the whole space, and has no such points. -/
theorem notMem_interior_setOfPred_le_iff (ℓ : StrongDual ℝ E) {c : ℝ} {y : E} (hy : c ≤ ℓ y) :
    y ∉ interior {y | c ≤ ℓ y} ↔ ℓ ≠ 0 ∧ ℓ y = c := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [show {y : E | c ≤ (0 : StrongDual ℝ E) y} = univ from
      eq_univ_of_forall fun z => by simpa using hy, interior_univ]
    simp
  rw [ℓ.interior_setOfPred_le hℓ, mem_ofPred_eq, not_lt]
  exact ⟨fun h => ⟨hℓ, le_antisymm h hy⟩, fun h => h.2.le⟩

end ContinuousLinearMap

namespace TauCeti

section Reflection

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The reflection `z ↦ z - 2 (ℓ z - c) • e` in the hyperplane `ℓ = c` along a vector `e` with
`ℓ e = 1`. -/
private def reflect (ℓ : StrongDual ℝ G) (c : ℝ) (e : G) (z : G) : G :=
  z - (2 * (ℓ z - c)) • e

private theorem apply_reflect {ℓ : StrongDual ℝ G} {c : ℝ} {e : G} (he : ℓ e = 1) (z : G) :
    ℓ (reflect ℓ c e z) = 2 * c - ℓ z := by
  rw [reflect, map_sub, map_smul, he, smul_eq_mul]
  ring

private theorem reflect_reflect {ℓ : StrongDual ℝ G} {c : ℝ} {e : G} (he : ℓ e = 1) (z : G) :
    reflect ℓ c e (reflect ℓ c e z) = z := by
  rw [reflect, apply_reflect he, reflect, sub_sub, ← add_smul]
  ring_nf
  simp

private theorem reflect_of_eq {ℓ : StrongDual ℝ G} {c : ℝ} {e : G} {z : G} (hz : ℓ z = c) :
    reflect ℓ c e z = z := by
  rw [reflect, hz, sub_self, mul_zero, zero_smul, sub_zero]

private theorem continuous_reflect (ℓ : StrongDual ℝ G) (c : ℝ) (e : G) :
    Continuous (reflect ℓ c e) := by
  unfold reflect
  fun_prop

end Reflection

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
  obtain ⟨hℓ, hyc⟩ := (ℓ.notMem_interior_setOfPred_le_iff (hWR hy)).mp hyi
  obtain ⟨e, he⟩ : ∃ e : E, ℓ e = 1 := by
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hℓ
    exact ⟨(ℓ u)⁻¹ • u, by simp [inv_mul_cancel₀ hu]⟩
  -- The points `y + s • e`, `s > 0`, of the interior approach `y` inside `W`.
  have hcl : y ∈ closure (W ∩ interior {y | c ≤ ℓ y}) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨T, hT, hTW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hW y hy)
    have hlim : Filter.Tendsto (fun s : ℝ => y + s • e) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun s : ℝ => y + s • e := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hst, hs⟩ := ((hlim.eventually (Filter.inter_mem ht hT)).and
      self_mem_nhdsWithin).exists
    have hlt : c < ℓ (y + s • e) := by
      rw [map_add, map_smul, he, smul_eq_mul, mul_one, hyc]
      exact lt_add_of_pos_right c hs
    refine ⟨y + s • e, hst.1, hTW ⟨hst.2, hlt.le⟩, ?_⟩
    rw [ℓ.interior_setOfPred_le hℓ]
    exact hlt
  have := ((hc y hy).mono inter_subset_left).mem_closure hcl fun z hz =>
    interior_subset (hint z hz.1 hz.2)
  rwa [(isClosed_le continuous_const ℓ'.continuous).closure_eq] at this

variable {O : Set E} {e : E} {e' : F}

/-- The double of `h` across the hyperplanes `ℓ = c` and `ℓ' = c'`: `h` on the half-space
`c ≤ ℓ`, and on the other side `h` conjugated by the reflections in the two hyperplanes. -/
private noncomputable def double (ℓ : StrongDual ℝ E) (c : ℝ) (e : E) (ℓ' : StrongDual ℝ F)
    (c' : ℝ) (e' : F) (h : E → F) (z : E) : F :=
  if c ≤ ℓ z then h z else reflect ℓ' c' e' (h (reflect ℓ c e z))

/-- The double of a map which keeps the hyperplanes is continuous on an open set `O` which meets
the half-space `c ≤ ℓ` inside `W` and whose part on the other side is reflected into `W`. -/
private theorem continuousOn_double (hc : ContinuousOn h W)
    (hOW : ∀ z ∈ O, c ≤ ℓ z → z ∈ W) (hρW : ∀ z ∈ O, ℓ z ≤ c → reflect ℓ c e z ∈ W)
    (hbd : ∀ z ∈ W, ℓ z = c → ℓ' (h z) = c') :
    ContinuousOn (double ℓ c e ℓ' c' e' h) O := by
  refine ContinuousOn.if (fun z hz => ?_) ((hc.mono fun z hz => ?_)) ?_
  · -- On the hyperplane, `h z` lies on the other hyperplane, which the reflection fixes.
    have hzc : ℓ z = c := (frontier_le_subset_eq continuous_const ℓ.continuous hz.2).symm
    rw [reflect_of_eq hzc, reflect_of_eq (hbd z (hOW z hz.1 hzc.ge) hzc)]
  · exact hOW z hz.1 ((isClosed_le continuous_const ℓ.continuous).closure_subset hz.2)
  · refine (continuous_reflect ℓ' c' e').comp_continuousOn
      (hc.comp (continuous_reflect ℓ c e).continuousOn fun z hz => hρW z hz.1 ?_)
    exact closure_lt_subset_le ℓ.continuous continuous_const (by simpa only [not_le] using hz.2)

/-- On the side `ℓ < c`, the double takes values strictly on the side `ℓ' < c'`. -/
private theorem apply_double_lt (he : ℓ e = 1) (he' : ℓ' e' = 1)
    (hside : ∀ z ∈ W, c < ℓ z ↔ c' < ℓ' (h z)) {z : E} (hzW : reflect ℓ c e z ∈ W)
    (hz : ¬c ≤ ℓ z) : ℓ' (double ℓ c e ℓ' c' e' h z) < c' := by
  have hlt : c < ℓ (reflect ℓ c e z) := by rw [apply_reflect he]; linarith
  have := (hside _ hzW).mp hlt
  rw [double, ite_eq_right hz, apply_reflect he']
  linarith

/-- The double of a map injective on `W`, which keeps the hyperplanes and the open half-spaces,
is injective on `O`. -/
private theorem injOn_double (he : ℓ e = 1) (he' : ℓ' e' = 1) (hinj : InjOn h W)
    (hmaps : MapsTo h W {z | c' ≤ ℓ' z}) (hOW : ∀ z ∈ O, c ≤ ℓ z → z ∈ W)
    (hρW : ∀ z ∈ O, ℓ z ≤ c → reflect ℓ c e z ∈ W)
    (hside : ∀ z ∈ W, c < ℓ z ↔ c' < ℓ' (h z)) : InjOn (double ℓ c e ℓ' c' e' h) O := by
  intro z₁ hz₁ z₂ hz₂ hg
  by_cases h₁ : c ≤ ℓ z₁ <;> by_cases h₂ : c ≤ ℓ z₂
  · simp only [double, h₁, h₂, ite_true] at hg
    exact hinj (hOW z₁ hz₁ h₁) (hOW z₂ hz₂ h₂) hg
  · -- One value lies in the half-space `c' ≤ ℓ'`, the other strictly outside.
    have := apply_double_lt he he' hside (hρW z₂ hz₂ (le_of_not_ge h₂)) h₂
    have h₁' : c' ≤ ℓ' (h z₁) := hmaps (hOW z₁ hz₁ h₁)
    rw [← hg, double, ite_eq_left h₁] at this
    linarith
  · have := apply_double_lt he he' hside (hρW z₁ hz₁ (le_of_not_ge h₁)) h₁
    have h₂' : c' ≤ ℓ' (h z₂) := hmaps (hOW z₂ hz₂ h₂)
    rw [hg, double, ite_eq_left h₂] at this
    linarith
  · simp only [double, h₁, h₂, ite_false] at hg
    have := congrArg (reflect ℓ' c' e') hg
    rw [reflect_reflect he', reflect_reflect he'] at this
    have := congrArg (reflect ℓ c e) (hinj (hρW z₁ hz₁ (le_of_not_ge h₁))
      (hρW z₂ hz₂ (le_of_not_ge h₂)) this)
    rwa [reflect_reflect he, reflect_reflect he] at this

variable [FiniteDimensional ℝ F]

/-- **Invariance of domain in closed half-spaces.** Let `R = {y | c ≤ ℓ y}` and
`R' = {z | c' ≤ ℓ' z}` be closed half-spaces of real normed spaces `E` and `F` of the same finite
dimension, and let `W ⊆ R` be relatively open in `R`. Let `h` be continuous and injective on `W`,
sending a point of `W` into the interior of `R'` exactly when it lies in the interior of `R`, and
sending the points of `W` outside the interior of `R` into `R'`. Then the image of `W` is a
neighbourhood in `R'` of each of its points. -/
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
  obtain ⟨e, he⟩ : ∃ e : E, ℓ e = 1 := by
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hℓ
    exact ⟨(ℓ u)⁻¹ • u, by simp [inv_mul_cancel₀ hu]⟩
  obtain ⟨e', he'⟩ : ∃ e' : F, ℓ' e' = 1 := by
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hℓ'
    exact ⟨(ℓ' u)⁻¹ • u, by simp [inv_mul_cancel₀ hu]⟩
  -- An open set `O` around `y`, symmetric under the reflection, meeting the half-space in `W`.
  obtain ⟨U, hU, hyU, hUW⟩ := mem_nhdsWithin.mp (hW y hy)
  set O := U ∩ reflect ℓ c e ⁻¹' U
  have hO : IsOpen O := hU.inter (hU.preimage (continuous_reflect ℓ c e))
  have hyO : y ∈ O := ⟨hyU, by rwa [mem_preimage, reflect_of_eq hyc]⟩
  have hOW (z) (hz : z ∈ O) (hzc : c ≤ ℓ z) : z ∈ W := hUW ⟨hz.1, hzc⟩
  have hρW (z) (hz : z ∈ O) (hzc : ℓ z ≤ c) : reflect ℓ c e z ∈ W :=
    hUW ⟨hz.2, show c ≤ ℓ (reflect ℓ c e z) by rw [apply_reflect he]; linarith⟩
  have hbd (z) (hz : z ∈ W) (hzc : ℓ z = c) : ℓ' (h z) = c' :=
    le_antisymm (not_lt.mp fun hlt => ((hside hz).mpr hlt).ne' hzc) (hmaps hz)
  have hopen := hO.image_of_continuousOn_of_injOn (M := E) (N := F)
    (continuousOn_double hc hOW hρW hbd)
    (injOn_double he he' hinj hmaps hOW hρW fun z hz => hside hz) hEF
  refine mem_nhdsWithin.mpr ⟨_, hopen, ⟨y, hyO, ite_eq_left (hWR hy)⟩, ?_⟩
  -- The points of the image of the double in `R'` are values of `h`.
  rintro _ ⟨⟨z, hz, rfl⟩, hzR'⟩
  by_cases hzc : c ≤ ℓ z
  · exact ⟨z, hOW z hz hzc, (ite_eq_left hzc).symm⟩
  · exact absurd hzR' (not_le.mpr (apply_double_lt he he' (fun z hz => hside hz)
      (hρW z hz (le_of_not_ge hzc)) hzc))

end TauCeti
