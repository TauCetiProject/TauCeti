/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Centre

/-!
# Shortening the half-trajectories of a Latour cell

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values. A broken half-trajectory leaving `x` is recorded by its end `y` and its points
on the levels `max (f y) (c i)`, and the Latour cell `Ū(x)` of a critical point `x`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) is the compact space of these records.

**Shortening.** Moving the end `y` of a broken half-trajectory back along the flow, to `φ₋ₜ(y)`
for a time `t ≥ 0`, shortens it: it runs along the same broken trajectory and stops earlier
(`TauCeti.IsAdaptedPseudoGradient.morseShortenRecord`). Its points on the levels at or below
`f (φ₋ₜ(y))` become the new end, and those on the higher levels do not change. Shortening is a
continuous self-map of `Ū(x)` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellShorten`), and it is
bijective (`TauCeti.IsAdaptedPseudoGradient.bijective_morseLatourCellShorten`): a record is
recovered from its shortening because its points on the levels between `f y` and `f (φ₋ₜ(y))` lie
on the orbit of `y`, and every record is the shortening of the record prolonged along the orbit of
its end. So it is a homeomorphism of the compact Hausdorff space `Ū(x)`
(`IsMorseSmale.isHomeomorph_morseLatourCellShorten`). It keeps the boundary
`∂Ū(x)` of the half-trajectories that break
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellShorten_mem_morseLatourCellBoundary_iff`), since
shortening neither creates nor removes a break.

**Local collars on the faces.** Let `a` be a trajectory from `x` to a critical point `z`, and `b`
an unbroken half-trajectory leaving `z`, ending at a point of the unstable manifold of `z`. The
point `a ⋆ b` of `∂Ū(x)` lies in the interior of the face at `z`. Shortening `a ⋆ b` for longer
and longer times moves its end back to `z` along the orbit of the end of `b`, so it converges to
`a ⋆ t`, the half-trajectory that follows `a` and stops at `z`
(`TauCeti.IsAdaptedPseudoGradient.tendsto_morseLatourCellShorten_morseLatourCellComp`). A local
collar of `∂Ū(x)` at `a ⋆ t`, in the sense of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`), has an open domain, which contains some shortening of `a ⋆ b`, and
shortening carries it back to a local collar at `a ⋆ b`
(`IsMorseSmale.exists_isCollar_morseLatourCellComp_of_morseLatourCellBase`). Where
`ind x = ind z + 1` the local collar at `a ⋆ t` exists
(`IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase`), so `∂Ū(x)` is locally
collared at every point of the interior of the face at `z`, in every index
(`IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_add_one`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseShortenRecord`: a record with its end moved back along the flow.
* `morseLatourCellShorten`: shortening the half-trajectories of a Latour cell, as a self-map.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `bijective_morseLatourCellShorten`, `IsMorseSmale.isHomeomorph_morseLatourCellShorten`:
  shortening is a bijection, and a homeomorphism, of the Latour cell.
* `morseLatourCellShorten_mem_morseLatourCellBoundary_iff`: it keeps the boundary.
* `tendsto_morseLatourCellShorten_morseLatourCellComp`: the shortenings of a point of a face
  converge to the half-trajectory stopping at the critical point of the face.
* `IsMorseSmale.exists_isCollar_morseLatourCellComp_of_morseLatourCellBase`: a local collar at the
  half-trajectory stopping at the critical point of a face gives local collars on the interior of
  the face.
* `IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_add_one`: the
  boundary of a Latour cell is locally collared on the interior of each face of a critical point of
  index one less.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  are manifolds with corners, and their fundamental chains).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

/-! ### Shortening a record -/

section Record

variable (hX : IsAdaptedPseudoGradient f X) (c : ι → ℝ)

/-- **A record shortened by the time `t`.** The record `(y, w)` of a broken half-trajectory, with
its end moved back along the flow to `φ₋ₜ(y)`: the end becomes `φ₋ₜ(y)`, the points on the levels
at or below `f (φ₋ₜ(y))` become `φ₋ₜ(y)`, and the points on the higher levels stay those of `w`.
For `t ≥ 0` it records the broken half-trajectory that runs along the same broken trajectory and
stops at `φ₋ₜ(y)`
(`TauCeti.IsAdaptedPseudoGradient.morseShortenRecord_mem_morseBrokenUnstableRecords`). -/
noncomputable def morseShortenRecord (t : ℝ) (yw : M × (ι → M)) : M × (ι → M) :=
  (hX.flow (-t) yw.1,
    fun i ↦ if c i ≤ f (hX.flow (-t) yw.1) then hX.flow (-t) yw.1 else yw.2 i)

/-- The end of a shortened record is the end moved back along the flow. -/
@[simp]
theorem morseShortenRecord_fst (t : ℝ) (yw : M × (ι → M)) :
    (hX.morseShortenRecord c t yw).1 = hX.flow (-t) yw.1 :=
  (rfl)

variable {hX c}

/-- On a level at or below its end, a shortened record is its end. -/
theorem morseShortenRecord_snd_of_le {t : ℝ} {yw : M × (ι → M)} {i : ι}
    (hi : c i ≤ f (hX.flow (-t) yw.1)) :
    (hX.morseShortenRecord c t yw).2 i = hX.flow (-t) yw.1 := by
  simp [morseShortenRecord, hi]

/-- On a level above its end, a shortened record is the original record. -/
theorem morseShortenRecord_snd_of_lt {t : ℝ} {yw : M × (ι → M)} {i : ι}
    (hi : f (hX.flow (-t) yw.1) < c i) : (hX.morseShortenRecord c t yw).2 i = yw.2 i := by
  simp [morseShortenRecord, hi.not_ge]

/-- **A recorded point at most as high as the orbit of the end lies on that orbit.** Let `(y, w)`
record a broken half-trajectory leaving `p`. If some point `φₛ(y)` of the orbit of `y` lies at or
above the level `max (f y) (c i)` of the recorded point `w i`, then `w i` lies on the orbit of `y`:
the components of the broken half-trajectory before its last break lie strictly above the last
critical point of its chain, which lies above the whole orbit of `y`. -/
theorem exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords {p : M} {yw : M × (ι → M)}
    (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) {i : ι} {s : ℝ}
    (hs : max (f yw.1) (c i) ≤ f (hX.flow s yw.1)) : ∃ t, hX.flow t yw.1 = yw.2 i := by
  obtain ⟨k, x, z, -, -, hxne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  refine (hrec i).2.resolve_left fun ⟨j, t, ht⟩ ↦ ?_
  -- A point of the component `j` lies strictly above `x j.succ`, hence above the orbit of `y`.
  have hzj := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (hxne j)
    (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz j))
  have hchain := hX.antitone_apply_of_chain hz (Fin.le_last j.succ)
  have hle := hX.apply_flow_le_of_chain hz hy (Fin.last k) s
  have hwi := (hrec i).1
  rw [← ht] at hwi
  linarith [hzj.1]

/-- **The recorded point on the level of a point of the orbit of the end.** Let `(y, w)` record a
broken half-trajectory leaving `p`, and let the point `φₛ(y)` of the orbit of `y` lie on the level
`max (f y) (c i)` of the recorded point `w i`. Then `w i = φₛ(y)`. -/
theorem snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords {p : M} {yw : M × (ι → M)}
    (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) {i : ι} {s : ℝ}
    (hs : f (hX.flow s yw.1) = max (f yw.1) (c i)) : yw.2 i = hX.flow s yw.1 := by
  obtain ⟨t, ht⟩ := exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords hyw hs.ge
  -- Two points of one orbit on one level are equal.
  have heq : f (hX.flow (t - s) (hX.flow s yw.1)) = f (hX.flow s yw.1) := by
    rw [← Flow.map_add, sub_add_cancel, ht, hs,
      hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords hyw]
  have := hX.flow_eq_self_of_apply_flow_eq heq
  rwa [← Flow.map_add, sub_add_cancel, ht] at this

/-- For `t ≥ 0`, moving a point back along the flow for the time `t` does not lower `f`. -/
private theorem apply_le_apply_flow_neg (hX : IsAdaptedPseudoGradient f X) {t : ℝ} (ht : 0 ≤ t)
    (y : M) : f y ≤ f (hX.flow (-t) y) := by
  simpa only [Flow.map_zero_apply] using hX.antitone_flow y (neg_nonpos.2 ht)

/-- **A shortened record records a broken half-trajectory.** For `t ≥ 0`, shortening the record of
a broken half-trajectory leaving `p` by the time `t` gives the record of a broken half-trajectory
leaving `p`, with the same chain of critical points. -/
theorem morseShortenRecord_mem_morseBrokenUnstableRecords {p : M} {t : ℝ} (ht : 0 ≤ t)
    {yw : M × (ι → M)} (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) :
    hX.morseShortenRecord c t yw ∈ hX.morseBrokenUnstableRecords p c := by
  obtain ⟨k, x, z, hx0, hxc, hxne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  have hyt := hX.apply_le_apply_flow_neg ht yw.1
  refine hX.mem_morseBrokenUnstableRecords.2
    ⟨k, x, z, hx0, hxc, hxne, hz, (Flow.apply_mem_unstableSet_iff _ _).2 hy, fun i ↦ ?_⟩
  rcases le_or_gt (c i) (f (hX.flow (-t) yw.1)) with hi | hi
  · rw [morseShortenRecord_snd_of_le hi, morseShortenRecord_fst, max_eq_left hi]
    exact ⟨rfl, Or.inr ⟨0, Flow.map_zero_apply _ _⟩⟩
  · rw [morseShortenRecord_snd_of_lt hi, morseShortenRecord_fst, max_eq_right hi.le, (hrec i).1,
      max_eq_right (hyt.trans hi.le)]
    refine ⟨rfl, (hrec i).2.imp id fun ⟨s, hs⟩ ↦ ⟨s + t, ?_⟩⟩
    rw [Flow.map_add, ← Flow.map_add _ t, add_neg_cancel, Flow.map_zero_apply, hs]

/-- **Shortening keeps a half-trajectory unbroken, and only then.** For `t ≥ 0` and levels below
`f p`, the shortened record of a broken half-trajectory leaving `p` records an unbroken
half-trajectory exactly when the original record does. -/
theorem morseShortenRecord_mem_morseUnstableRecords_iff {p : M} (hcp : ∀ i, c i < f p) {t : ℝ}
    (ht : 0 ≤ t) {yw : M × (ι → M)} (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) :
    hX.morseShortenRecord c t yw ∈ hX.morseUnstableRecords p c ↔
      yw ∈ hX.morseUnstableRecords p c := by
  have hyt := hX.apply_le_apply_flow_neg ht yw.1
  simp only [mem_morseUnstableRecords, morseShortenRecord_fst, Flow.apply_mem_unstableSet_iff]
  refine and_congr_right fun hy ↦ forall_congr' fun i ↦ ?_
  rcases le_or_gt (c i) (f (hX.flow (-t) yw.1)) with hi | hi
  · -- On a low level the shortened record is its end, and the original record is the point of
    -- the orbit of the end on the level `max (f y) (c i)`.
    simp only [morseShortenRecord_snd_of_le hi, hX.upperLevelPoint_of_le hi, true_iff]
    obtain ⟨s, hs⟩ := hX.exists_upperLevelPoint_eq_flow (c i) yw.1
    rw [hs]
    exact snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords hyw
      (hs ▸ hX.apply_upperLevelPoint_eq_max hy (hcp i))
  · rw [morseShortenRecord_snd_of_lt hi,
      hX.upperLevelPoint_flow hy (hcp i) (hyt.trans hi.le) hi.le]

/-- **Shortening is injective on the broken half-trajectories.** For `t ≥ 0`, two records of
broken half-trajectories leaving `p` with the same shortened record are equal. -/
theorem injOn_morseShortenRecord {p : M} {t : ℝ} (ht : 0 ≤ t) :
    InjOn (hX.morseShortenRecord c t) (hX.morseBrokenUnstableRecords p c) := by
  intro yw hyw yw' hyw' h
  -- The ends agree, as the time maps of the flow are injective.
  have h₁ : yw.1 = yw'.1 := by
    have := congrArg (hX.flow t) (congrArg Prod.fst h)
    simpa only [morseShortenRecord_fst, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
      using this
  refine Prod.ext h₁ (funext fun i ↦ ?_)
  rcases le_or_gt (c i) (f (hX.flow (-t) yw.1)) with hi | hi
  · -- Both recorded points lie on the orbit of the common end, on the level `max (f y) (c i)`.
    obtain ⟨s, hs⟩ := exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords hyw
      (max_le (hX.apply_le_apply_flow_neg ht yw.1) hi)
    have hv : f (hX.flow s yw'.1) = max (f yw'.1) (c i) := by
      rw [← h₁, hs]
      exact hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords hyw i
    rw [← hs, snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords hyw' hv, h₁]
  · have := congrFun (congrArg Prod.snd h) i
    rwa [morseShortenRecord_snd_of_lt hi, morseShortenRecord_snd_of_lt (h₁ ▸ hi)] at this

/-- **Every broken half-trajectory is a shortened one.** For `t ≥ 0`, every record of a broken
half-trajectory leaving `p` is the shortened record of a broken half-trajectory leaving `p`: the
one prolonged along the orbit of its end for the time `t`. -/
theorem surjOn_morseShortenRecord {p : M} {t : ℝ} (ht : 0 ≤ t) :
    SurjOn (hX.morseShortenRecord c t) (hX.morseBrokenUnstableRecords p c)
      (hX.morseBrokenUnstableRecords p c) := by
  intro yw hyw
  obtain ⟨k, x, z, hx0, hxc, hxne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  -- The prolonged end `y = φₜ(y')` of the record `(y', w')`.
  set y := hX.flow t yw.1
  have hyy : hX.flow (-t) y = yw.1 := Flow.map_neg_apply_map _ _ _
  have hle : f y ≤ f yw.1 := by
    simpa only [Flow.map_zero_apply] using hX.antitone_flow yw.1 ht
  -- On each level at or below `f y'`, a point of the orbit between `y` and `y'` on the level
  -- `max (f y) (c i)`, by the intermediate value theorem.
  have hmid : ∀ i, c i ≤ f yw.1 → ∃ s, f (hX.flow s y) = max (f y) (c i) := by
    intro i hi
    have hcont : ContinuousOn (fun s ↦ f (hX.flow s y)) (Icc (-t) 0) :=
      (hX.mdifferentiable.continuous.comp
        (hX.flow.continuous continuous_id continuous_const)).continuousOn
    have hmem : max (f y) (c i) ∈ Icc (f (hX.flow 0 y)) (f (hX.flow (-t) y)) :=
      ⟨by rw [Flow.map_zero_apply]; exact le_max_left _ _, by rw [hyy]; exact max_le hle hi⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (neg_nonpos.2 ht) hcont hmem
    exact ⟨s, hs⟩
  choose! σ hσ using hmid
  let w : ι → M := fun i ↦ if c i ≤ f yw.1 then hX.flow (σ i) y else yw.2 i
  refine ⟨(y, w), hX.mem_morseBrokenUnstableRecords.2 ⟨k, x, z, hx0, hxc, hxne, hz,
    (Flow.apply_mem_unstableSet_iff _ _).2 hy, fun i ↦ ?_⟩, Prod.ext hyy (funext fun i ↦ ?_)⟩
  · rcases le_or_gt (c i) (f yw.1) with hi | hi
    · simp only [w, hi, ↓reduceIte]
      exact ⟨hσ i hi, Or.inr ⟨σ i, rfl⟩⟩
    · simp only [w, hi.not_ge, ↓reduceIte]
      refine ⟨by rw [(hrec i).1, max_eq_right hi.le, max_eq_right (hle.trans hi.le)],
        (hrec i).2.imp id fun ⟨s, hs⟩ ↦ ⟨s + -t, ?_⟩⟩
      rw [Flow.map_add, hyy, hs]
  · rcases le_or_gt (c i) (f (hX.flow (-t) y)) with hi | hi
    · rw [morseShortenRecord_snd_of_le (yw := (y, w)) hi]
      refine hyy.trans ?_
      rw [snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords hyw (s := 0)
        (by rw [Flow.map_zero_apply, max_eq_left (hyy ▸ hi)]), Flow.map_zero_apply]
    · rw [morseShortenRecord_snd_of_lt (yw := (y, w)) hi]
      simp only [w, (hyy ▸ hi).not_ge, ↓reduceIte]

end Record

/-! ### Shortening the half-trajectories of a Latour cell -/

section Cell

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}

variable (hX c) in
/-- **Shortening the half-trajectories of a Latour cell.** For a time `t ≥ 0`, the self-map of the
Latour cell `Ū(x)` that moves the end of every broken half-trajectory back along the flow for the
time `t` (`TauCeti.IsAdaptedPseudoGradient.morseShortenRecord`). -/
noncomputable def morseLatourCellShorten (x : M) (t : ℝ≥0) :
    C(hX.morseLatourCell c x, hX.morseLatourCell c x) where
  toFun w := ⟨hX.morseShortenRecord ((c ⁻¹' Iio (f x)).domRestrict c) t w,
    mem_morseLatourCell.2
      (morseShortenRecord_mem_morseBrokenUnstableRecords t.coe_nonneg
        (mem_morseLatourCell.1 w.property))⟩
  continuous_toFun := by
    have hfl : Continuous fun w : hX.morseLatourCell c x ↦
        hX.flow (-(t : ℝ)) (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
      hX.flow.continuous continuous_const (continuous_fst.comp continuous_subtypeVal)
    refine (hfl.prodMk (continuous_pi fun i ↦ ?_)).subtype_mk _
    refine Continuous.if_le hfl
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)) continuous_const
      (hX.mdifferentiable.continuous.comp hfl) fun w hw ↦ ?_
    -- On the level of the shortened end, the recorded point is the shortened end.
    refine (snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 w.property) ?_).symm
    rw [← hw, max_eq_right]
    exact hw ▸ hX.apply_le_apply_flow_neg t.coe_nonneg _

/-- The record underlying a shortened half-trajectory is the shortened record. -/
@[simp]
theorem coe_morseLatourCellShorten_apply (x : M) (t : ℝ≥0) (w : hX.morseLatourCell c x) :
    (hX.morseLatourCellShorten c x t w : M × (c ⁻¹' Iio (f x) → M)) =
      hX.morseShortenRecord ((c ⁻¹' Iio (f x)).domRestrict c) t w :=
  (rfl)

/-- **Shortening is a bijection of the Latour cell.** -/
theorem bijective_morseLatourCellShorten (x : M) (t : ℝ≥0) :
    Bijective (hX.morseLatourCellShorten c x t) :=
  ⟨fun w w' h ↦ Subtype.ext (injOn_morseShortenRecord t.coe_nonneg
      (mem_morseLatourCell.1 w.property) (mem_morseLatourCell.1 w'.property)
      (congrArg Subtype.val h)),
    fun w ↦
      have ⟨v, hv, hvw⟩ := surjOn_morseShortenRecord (hX := hX) t.coe_nonneg
        (mem_morseLatourCell.1 w.property)
      ⟨⟨v, mem_morseLatourCell.2 hv⟩, Subtype.ext hvw⟩⟩

/-- **Shortening is a homeomorphism of the Latour cell.** For a Morse function, a Morse–Smale
pseudo-gradient and countably many levels avoiding the critical values, the Latour cell is compact,
and shortening is a continuous bijection of it. -/
theorem IsMorseSmale.isHomeomorph_morseLatourCellShorten [Countable ι] (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (x : M)
    (t : ℝ≥0) : IsHomeomorph (hX.morseLatourCellShorten c x t) :=
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  isHomeomorph_iff_continuous_bijective.2 ⟨map_continuous _, bijective_morseLatourCellShorten x t⟩

/-- **Shortening keeps the boundary of the Latour cell**: a shortened half-trajectory breaks
exactly when the original one does. -/
theorem morseLatourCellShorten_mem_morseLatourCellBoundary_iff {x : M} {t : ℝ≥0}
    {w : hX.morseLatourCell c x} :
    hX.morseLatourCellShorten c x t w ∈ hX.morseLatourCellBoundary c x ↔
      w ∈ hX.morseLatourCellBoundary c x := by
  simp only [mem_morseLatourCellBoundary, coe_morseLatourCellShorten_apply]
  exact not_congr (morseShortenRecord_mem_morseUnstableRecords_iff (fun i ↦ i.property) t.coe_nonneg
    (mem_morseLatourCell.1 w.property))

/-- **Shortening a point of a face back to the critical point of the face.** Let `a` be a broken
trajectory from `x` to a critical point `z` and `b` an unbroken half-trajectory leaving `z`. As
`t → ∞`, shortening `a ⋆ b` by the time `t` converges to `a` followed by the trivial
half-trajectory at `z`: the end of `b` runs back to `z` along its orbit. -/
theorem tendsto_morseLatourCellShorten_morseLatourCellComp
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x z : criticalPoints 𝓘(ℝ, E) f}
    (a : hX.morseBrokenTrajectorySpace c x z) {b : hX.morseLatourCell c z}
    (hb : b ∉ hX.morseLatourCellBoundary c z) :
    Tendsto (fun t : ℝ≥0 ↦ hX.morseLatourCellShorten c x t (hX.morseLatourCellComp hc x z (a, b)))
      atTop (𝓝 (hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z))) := by
  have hy := hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hb
  -- The end of `b` runs back to `z`.
  have hend : Tendsto (fun t : ℝ≥0 ↦ hX.flow (-(t : ℝ)) (b : M × (c ⁻¹' Iio (f z) → M)).1) atTop
      (𝓝 (z : M)) :=
    (Flow.mem_unstableSet.1 hy).comp
      (tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have hval : Tendsto (fun t : ℝ≥0 ↦ f (hX.flow (-(t : ℝ)) (b : M × (c ⁻¹' Iio (f z) → M)).1))
      atTop (𝓝 (f z)) :=
    (hX.mdifferentiable.continuous.tendsto _).comp hend
  refine tendsto_subtype_rng.2 (Prod.tendsto_iff _ _ |>.2 ⟨?_, tendsto_pi_nhds.2 fun i ↦ ?_⟩)
  · simpa only [coe_morseLatourCellShorten_apply, morseShortenRecord_fst,
      coe_morseLatourCellComp_apply, coe_morseLatourCellBase] using hend
  simp only [coe_morseLatourCellShorten_apply, coe_morseLatourCellComp_apply,
    coe_morseLatourCellBase]
  rcases (hc i z).lt_or_gt with hi | hi
  · -- Below the level of `z` the shortened record is its end, which tends to `z`.
    rw [concatUnstableRecords_of_gt _ _ _ hi]
    exact hend.congr' ((hval.eventually (lt_mem_nhds hi)).mono fun t ht ↦
      (morseShortenRecord_snd_of_le ht.le).symm)
  · -- Above the level of `z` it is eventually the record of `a`.
    rw [concatUnstableRecords_of_lt _ _ _ hi]
    exact tendsto_const_nhds.congr' ((hval.eventually (gt_mem_nhds hi)).mono fun t ht ↦
      ((morseShortenRecord_snd_of_lt ht).trans (concatUnstableRecords_of_lt _ _ _ hi)).symm)

/-- **Local collars on a face from the local collar at its critical point.** Let `a` be a broken
trajectory from `x` to a critical point `z`, and `b` an unbroken half-trajectory leaving `z`. If
the boundary `∂Ū(x)` of the Latour cell of `x` has a local collar, in the sense of Brown's
collaring theorem (`TauCeti.IsLocallyCollared`), at the half-trajectory `a ⋆ t` that follows `a`
and stops at `z`, then it has one at `a ⋆ b`: an open neighbourhood `U` of `a ⋆ b` in `∂Ū(x)`
with a collar, an open embedding `U × [0, 1) → Ū(x)` which is the inclusion at depth `0` and meets
the boundary only at depth `0`. For a Morse function, a Morse–Smale pseudo-gradient and countably
many levels avoiding the critical values and dense between `f z` and `f x`. -/
theorem IsMorseSmale.exists_isCollar_morseLatourCellComp_of_morseLatourCellBase [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x z : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f z) (f x) ⊆ closure (range c)) (a : hX.morseBrokenTrajectorySpace c x z)
    {b : hX.morseLatourCell c z} (hb : b ∉ hX.morseLatourCellBoundary c z)
    (H : ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, b),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 := by
  obtain ⟨U, hU, hmem, hcol⟩ := H
  set w := hX.morseLatourCellComp hc x z (a, b)
  have hw : w ∈ hX.morseLatourCellBoundary c x :=
    hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _
  -- Some shortening of `a ⋆ b` lies in `U`.
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (⟨hX.morseLatourCellShorten c x t w,
      morseLatourCellShorten_mem_morseLatourCellBoundary_iff.2 hw⟩ :
        hX.morseLatourCellBoundary c x) ∈ U :=
    ((tendsto_subtype_rng.2 (tendsto_morseLatourCellShorten_morseLatourCellComp hc a hb)).eventually
      (hU.mem_nhds hmem)).exists
  -- Shortening is a homeomorphism of the Latour cell keeping its boundary, so it carries the local
  -- collar at the shortening back to `a ⋆ b`.
  let Θ := (h.isHomeomorph_morseLatourCellShorten hf hc x t).homeomorph
  let e : hX.morseLatourCellBoundary c x ≃ₜ hX.morseLatourCellBoundary c x :=
    Θ.subtype fun _ ↦ morseLatourCellShorten_mem_morseLatourCellBoundary_iff.symm
  have hew : e.symm ⟨_, morseLatourCellShorten_mem_morseLatourCellBoundary_iff.2 hw⟩ = ⟨w, hw⟩ :=
    e.symm_apply_apply ⟨w, hw⟩
  exact hew ▸ exists_isCollar_of_homeomorph e.symm Θ.symm (fun _ ↦ rfl) ⟨U, hU, ht, hcol⟩

/-- **The boundary of a Latour cell is locally collared on the faces of index one less.** Let `a` be
a trajectory from `x` to a critical point `z` with `ind x = ind z + 1`, and `b` an unbroken
half-trajectory leaving `z`. Under the Morse–Smale condition, if no level `c i` is a critical value
and the levels are dense between the critical values, then the boundary `∂Ū(x)` of the Latour cell
of `x` has a local collar at `a ⋆ b`, in the sense of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`): an open neighbourhood `U` of `a ⋆ b` in `∂Ū(x)` with a collar, an
open embedding `U × [0, 1) → Ū(x)` which is the inclusion at depth `0` and meets the boundary only
at depth `0`. This holds for the trivial half-trajectory `b` at `z`
(`IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase`), and so for every `b`
(`IsMorseSmale.exists_isCollar_morseLatourCellComp_of_morseLatourCellBase`). -/
theorem IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_add_one
    [Countable ι] (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (a : hX.morseBrokenTrajectorySpace c x z) {b : hX.morseLatourCell c z}
    (hb : b ∉ hX.morseLatourCellBoundary c z) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, b),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 :=
  h.exists_isCollar_morseLatourCellComp_of_morseLatourCellBase hf hc (hdense x z) a hb
    (h.exists_isCollar_morseLatourCellComp_morseLatourCellBase hc hf hdense hxz a)

end Cell

end IsAdaptedPseudoGradient

end TauCeti
