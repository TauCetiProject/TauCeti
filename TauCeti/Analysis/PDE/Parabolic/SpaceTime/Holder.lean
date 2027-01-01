/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
public import TauCeti.Analysis.Holder.Interpolation
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Parabolic Hölder seminorms on time slabs

For a function `v` on a set of parabolic space-time, typically the closed time slab `E × [a, b]`,
the parabolic `α`-Hölder seminorm `[v]_{α,par}` is Mathlib's `eHolderNorm α v`, taken with respect
to the parabolic distance `dist x y + √|t - s|`. This file identifies it with the supremum of the
parabolic difference quotients and, on slabs, compares it with two separate seminorms:

* the *spatial* seminorm `spaceEHolderNorm α v`, the supremum over times `t` of the `α`-Hölder
  seminorms of the slices `x ↦ v (x, t)`;
* the *temporal* seminorm `timeEHolderNorm γ v`, the supremum over positions `x` of the
  `γ`-Hölder seminorms of the slices `t ↦ v (x, t)`, with respect to the ordinary time distance
  `|t - s|`.

A function is parabolically `α`-Hölder exactly when it is `α`-Hölder in space and `α / 2`-Hölder
in time, uniformly, with
`max (spaceEHolderNorm α v) (timeEHolderNorm (α / 2) v) ≤ eHolderNorm α v`
and `eHolderNorm α v ≤ spaceEHolderNorm α v + timeEHolderNorm (α / 2) v`.

For a function `u` of the coordinates, twice differentiable in space and differentiable in time,
the temporal `(1 + α) / 2` seminorm of the spatial gradient `D_x u` on a slab is at most the sum of
the parabolic `α` seminorms of the Hessian `D_x² u` and of the time derivative `∂ₜ u`. Thus this
seminorm, which enters the norm of `C^{2+α, 1+α/2}`, is controlled by the other top-order terms.

Bounded Lipschitz maps on ordinary space-time also give uniformly parabolic Hölder maps
under translations of space and time.

Finally, a bounded `α`-Hölder field on space is a time-independent bounded parabolically
`α`-Hölder field on any slab, since the spatial position is `1`-Lipschitz for the parabolic
distance; symmetrically, a bounded `α / 2`-Hölder function on `[a, b]` lifts to a spatially
constant bounded parabolically `α`-Hölder field, and separate uniform spatial `α`-Hölder and
temporal `α / 2`-Hölder bounds assemble into an element of `HolderSpace α`. Precomposing with a
spatial isometric equivalence or with time reversal gives linear isometric equivalences between
slab Hölder spaces.

## Main declarations

* `TauCeti.ParabolicSpaceTime.exists_holderWith_comp_coords`: the bounded Lipschitz bridge
  from ordinary space-time to parabolic Hölder maps, uniformly under translation.
* `TauCeti.ParabolicSpaceTime.eHolderNorm_eq_iSup_dist_add_sqrt`: the parabolic seminorm is the
  supremum of `dist (v p) (v q) / (dist x y + √|t - s|) ^ α`.
* `TauCeti.ParabolicSpaceTime.spaceEHolderNorm`, `TauCeti.ParabolicSpaceTime.timeEHolderNorm`:
  the separate spatial and temporal seminorms.
* `TauCeti.ParabolicSpaceTime.holderWith_of_holderOnWith_slab`: the time slices of a
  parabolically Hölder function on a slab are Hölder in space with the same constant.
* `TauCeti.ParabolicSpaceTime.eHolderNorm_le_timeEHolderNorm`,
  `TauCeti.ParabolicSpaceTime.memHolder_timeSlice_of_timeEHolderNorm_lt_top`: each time slice is
  controlled by the temporal seminorm.
* `TauCeti.ParabolicSpaceTime.timeEHolderNorm_le_of_lipschitzWith`: reparametrizing time by a
  `1`-Lipschitz map, such as a restriction or a time reversal, does not increase the temporal
  seminorm.
* `TauCeti.ParabolicSpaceTime.timeEHolderNorm_comp_isometry`: postcomposition with an isometry
  preserves the temporal seminorm.
* `TauCeti.ParabolicSpaceTime.spaceEHolderNorm_le_eHolderNorm`,
  `TauCeti.ParabolicSpaceTime.timeEHolderNorm_div_two_le_eHolderNorm`,
  `TauCeti.ParabolicSpaceTime.eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm`: the
  comparison of the parabolic seminorm with the separate ones.
* `TauCeti.ParabolicSpaceTime.memHolder_slab_iff`: the corresponding characterisation of
  parabolic Hölder functions.
* `TauCeti.ParabolicSpaceTime.timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm`,
  `TauCeti.ParabolicSpaceTime.timeEHolderNorm_le_eHolderNorm_add_eHolderNorm`: control of the
  temporal seminorm of the spatial gradient.
* `TauCeti.HolderSpace.holderWith_slabMk`: the time slices of a parabolic Hölder field on a slab
  are Hölder in space, with its norm as constant.
* `TauCeti.HolderSpace.compSlabSpaceL`, `TauCeti.HolderSpace.compSlabTimeL`,
  `TauCeti.HolderSpace.timeSliceL`, `TauCeti.HolderSpace.mem_range_compSlabTimeL_iff`,
  `TauCeti.HolderSpace.ofHolderTime`: spatial `α`-Hölder fields and temporal `α / 2`-Hölder fields
  viewed as parabolic `α`-Hölder fields on a slab, with time-slice left inverse, range
  characterization, norm bounds, and norm preservation.
* `TauCeti.HolderSpace.ofHolderSpaceTime`: parabolic `α`-Hölder fields assembled from separate
  spatial and temporal bounds.
* `TauCeti.HolderSpace.slabSpaceIsometryEquivLIE`, `TauCeti.HolderSpace.slabTimeReverseLIE`:
  linear isometric equivalences between slab Hölder spaces induced by spatial isometries and time
  reversal.
* `TauCeti.HolderSpace.compLipschitzL_inclusion_compLipschitzL_slabProjIcc`,
  `TauCeti.HolderSpace.norm_compLipschitzL_slabProjIcc`: holding a parabolic Hölder field on
  `E × [a', b']` constant in time outside `[a', b']` extends it to a larger slab, keeping its norm.

## References

* N. V. Krylov, *Lectures on elliptic and parabolic equations in Hölder spaces*, AMS, 1996.
* A. Lunardi, *Linear and nonlinear diffusion problems*, lecture notes, Cortona, 2004.
-/

public section
noncomputable section

open Set
open scoped ENNReal NNReal

namespace HolderOnWith

variable {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
  {C α : ℝ≥0} {g : ℝ → F}

/-- An `α / 2`-Hölder function on a set of times pulls back to an `α`-Hölder function
on any parabolic set whose time coordinates lie in that set, with the same constant. -/
theorem comp_parabolicTime {s : Set (TauCeti.ParabolicSpaceTime E)} {t : Set ℝ}
    (hg : HolderOnWith C (α / 2) g t)
    (hst : MapsTo (TauCeti.ParabolicSpaceTime.time (E := E)) s t) :
    HolderOnWith C α (fun p : TauCeti.ParabolicSpaceTime E ↦ g p.time) s := by
  intro p hp q hq
  calc
    edist (g p.time) (g q.time) ≤ C * edist p.time q.time ^ ((α / 2 : ℝ≥0) : ℝ) :=
      hg p.time (hst hp) q.time (hst hq)
    _ = C * (edist p.time q.time ^ (1 / 2 : ℝ)) ^ (α : ℝ) := by
      rw [← ENNReal.rpow_mul]
      congr 2
      push_cast
      ring
    _ ≤ C * edist p q ^ (α : ℝ) := by
      gcongr
      exact TauCeti.ParabolicSpaceTime.edist_time_rpow_le p q

/-- A function that is `α / 2`-Hölder on `[a, b]` is `α`-Hölder on the parabolic
slab over `[a, b]`, with the same constant. -/
theorem comp_parabolicTime_slab {a b : ℝ} (hg : HolderOnWith C (α / 2) g (Icc a b)) :
    HolderWith C α (fun p : TauCeti.ParabolicSpaceTime.slab (E := E) a b ↦
      g (p : TauCeti.ParabolicSpaceTime E).time) :=
  (hg.comp_parabolicTime (fun _ hp ↦ TauCeti.ParabolicSpaceTime.mem_slab.1 hp)).holderWith

end HolderOnWith

namespace HolderWith

/-- An `α / 2`-Hölder function of time is `α`-Hölder on parabolic space-time, with the
same constant. -/
theorem comp_parabolicTime {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {C α : ℝ≥0} {g : ℝ → F} (hg : HolderWith C (α / 2) g) :
    HolderWith C α (fun p : TauCeti.ParabolicSpaceTime E ↦ g p.time) :=
  holderOnWith_univ.1 ((hg.holderOnWith univ).comp_parabolicTime (mapsTo_univ _ _))

end HolderWith

namespace TauCeti.ParabolicSpaceTime

variable {E F : Type*} {a b : ℝ}

/-- Bounded Lipschitz maps on ordinary space-time are uniformly Hölder for the
parabolic distance, even when time ranges over the whole real line. -/
theorem exists_holderWith_comp_coords [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α : ℝ≥0} (hα : α ≤ 1) {f : E × ℝ → F}
    {K : ℝ≥0} (hf : LipschitzWith K f) {M : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ M) :
    ∃ C : ℝ≥0, ∀ z : E × ℝ,
      HolderWith C α (fun p : ParabolicSpaceTime E ↦ f (p.space - z.1, p.time - z.2)) := by
  let C : ℝ≥0 := ⟨max (K : ℝ) (2 * M), le_max_of_le_left K.coe_nonneg⟩
  have hbig (p q : E × ℝ) : dist (f p) (f q) ≤ 2 * M := by
    calc
      _ ≤ ‖f p‖ + ‖f q‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * M := by linarith [hbound p, hbound q]
  refine ⟨C, fun z ↦ ?_⟩
  have hdist (p q : ParabolicSpaceTime E) :
      dist (f (p.space - z.1, p.time - z.2)) (f (q.space - z.1, q.time - z.2)) ≤
        C * dist p q := by
    by_cases hd : dist p q ≤ 1
    · have ht := (abs_time_sub_le_dist_sq p q).trans (pow_le_of_le_one dist_nonneg hd two_ne_zero)
      calc
        _ ≤ K * dist (p.space - z.1, p.time - z.2) (q.space - z.1, q.time - z.2) :=
          hf.dist_le_mul _ _
        _ ≤ K * dist p q := by
          gcongr
          simpa [Prod.dist_eq, dist_sub_right, Real.dist_eq] using
            max_le (dist_space_le p q) ht
        _ ≤ C * dist p q := by gcongr; exact le_max_left _ _
    · calc
        _ ≤ 2 * M := hbig _ _
        _ ≤ C * dist p q := by
          have hc : 2 * M ≤ (C : ℝ) := le_max_right _ _
          nlinarith [C.coe_nonneg]
  have hlip : LipschitzWith C
      (fun p : ParabolicSpaceTime E ↦ f (p.space - z.1, p.time - z.2)) :=
    LipschitzWith.of_dist_le_mul hdist
  have hzero : HolderWith C 0
      (fun p : ParabolicSpaceTime E ↦ f (p.space - z.1, p.time - z.2)) := by
    intro p q
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    exact (hbig _ _).trans (le_max_right _ _)
  simpa using hzero.of_le_of_le hlip.holderWith (by positivity : 0 ≤ α) hα

/-- The parabolic Hölder seminorm of a function on a set of parabolic space-time is the supremum
of the parabolic difference quotients `dist (v p) (v q) / (dist x y + √|t - s|) ^ α` over distinct
points `p = (x, t)` and `q = (y, s)`. -/
theorem eHolderNorm_eq_iSup_dist_add_sqrt [MetricSpace E] [PseudoMetricSpace F] (α : ℝ≥0)
    {S : Set (ParabolicSpaceTime E)} (v : S → F) :
    eHolderNorm α v = ⨆ (p) (q) (_ : p ≠ q), ENNReal.ofReal (dist (v p) (v q) /
      (dist (p : ParabolicSpaceTime E).space (q : ParabolicSpaceTime E).space +
        √|(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time|) ^ (α : ℝ)) := by
  simp_rw [eHolderNorm_eq_iSup_dist, Subtype.dist_eq, dist_eq]

variable [PseudoEMetricSpace F]

/-- The spatial `α`-Hölder seminorm of a function on the slab `E × [a, b]`: the supremum over
times `t ∈ [a, b]` of the `α`-Hölder seminorms of the slices `x ↦ v (x, t)`. -/
def spaceEHolderNorm [PseudoEMetricSpace E] (α : ℝ≥0) (v : slab (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ t : Icc a b, eHolderNorm α fun x => v (slabMk x t)

/-- The temporal `γ`-Hölder seminorm of a function on the slab `E × [a, b]`: the supremum over
positions `x` of the `γ`-Hölder seminorms of the slices `t ↦ v (x, t)`, with respect to the
ordinary distance `|t - s|` on `[a, b]`. -/
def timeEHolderNorm (γ : ℝ≥0) (v : slab (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ x : E, eHolderNorm γ fun t : Icc a b => v (slabMk x t)

/-- The spatial seminorm is bounded by `C` exactly when the seminorm of every time slice is. On a
metric space `E`, `spaceEHolderNorm_le_iff` turns this into the Hölder inequality. -/
theorem spaceEHolderNorm_le_iff_forall_eHolderNorm_le [PseudoEMetricSpace E] {α : ℝ≥0}
    {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    spaceEHolderNorm α v ≤ C ↔ ∀ t : Icc a b, eHolderNorm α (fun x ↦ v (slabMk x t)) ≤ C :=
  iSup_le_iff

/-- The spatial seminorm is bounded by `C` exactly when every time slice satisfies the
`α`-Hölder inequality with constant `C`. -/
theorem spaceEHolderNorm_le_iff [MetricSpace E] {α : ℝ≥0} {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    spaceEHolderNorm α v ≤ C ↔ ∀ (t : Icc a b) (x y : E),
      edist (v (slabMk x t)) (v (slabMk y t)) ≤ C * edist x y ^ (α : ℝ) := by
  simp only [spaceEHolderNorm_le_iff_forall_eHolderNorm_le, eHolderNorm_le_iff]

/-- A function of the coordinates that is parabolically `α`-Hölder on the slab `E × [a, b]` is
`α`-Hölder in space, with the same constant, on every time slice of the slab. -/
theorem holderWith_of_holderOnWith_slab [PseudoEMetricSpace E] {f : ℝ → E → F} {H α : ℝ≥0}
    {s : ℝ} (hpar : HolderOnWith H α (fun p : ParabolicSpaceTime E => f p.time p.space)
      (slab a b)) (hs : s ∈ Icc a b) : HolderWith H α (f s) := by
  intro y z
  simpa [edist_ofCoords] using hpar (ofCoords y s) (by simpa using hs) (ofCoords z s)
    (by simpa using hs)

/-- The temporal seminorm is bounded by `C` exactly when every spatial position satisfies the
`γ`-Hölder inequality in time with constant `C`. -/
theorem timeEHolderNorm_le_iff {γ : ℝ≥0} {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    timeEHolderNorm γ v ≤ C ↔ ∀ (x : E) (t s : Icc a b),
      edist (v (slabMk x t)) (v (slabMk x s)) ≤ C * edist t s ^ (γ : ℝ) := by
  simp only [timeEHolderNorm, iSup_le_iff, eHolderNorm_le_iff]

/-- The Hölder seminorm of each time slice is bounded by the temporal seminorm. -/
theorem eHolderNorm_le_timeEHolderNorm (γ : ℝ≥0) (v : slab (E := E) a b → F) (x : E) :
    eHolderNorm γ (fun t : Icc a b => v (slabMk x t)) ≤ timeEHolderNorm γ v :=
  le_iSup (fun x => eHolderNorm γ fun t : Icc a b => v (slabMk x t)) x

/-- If the temporal `γ`-seminorm is finite, then every time slice is `γ`-Hölder. -/
theorem memHolder_timeSlice_of_timeEHolderNorm_lt_top {γ : ℝ≥0} {v : slab (E := E) a b → F}
    (h : timeEHolderNorm γ v < ∞) (x : E) : MemHolder γ fun t : Icc a b => v (slabMk x t) :=
  eHolderNorm_lt_top.1 ((eHolderNorm_le_timeEHolderNorm γ v x).trans_lt h)

/-- Reparametrizing time by a `1`-Lipschitz map does not increase the temporal seminorm: if
`w (x, t) = v (x, φ t)` on the slab `E × [a', b']` for a `1`-Lipschitz `φ : [a', b'] → [a, b]`,
such as the inclusion of a subinterval or the reversal `t ↦ T - t`, then
`[w]_{t,γ} ≤ [v]_{t,γ}`. -/
theorem timeEHolderNorm_le_of_lipschitzWith {a' b' : ℝ} {γ : ℝ≥0} {v : slab (E := E) a b → F}
    {w : slab (E := E) a' b' → F} {φ : Icc a' b' → Icc a b} (hφ : LipschitzWith 1 φ)
    (hw : ∀ x t, w (slabMk x t) = v (slabMk x (φ t))) :
    timeEHolderNorm γ w ≤ timeEHolderNorm γ v := by
  refine timeEHolderNorm_le_iff.2 fun x t s ↦ ?_
  rw [hw, hw]
  calc edist (v (slabMk x (φ t))) (v (slabMk x (φ s)))
      ≤ timeEHolderNorm γ v * edist (φ t) (φ s) ^ (γ : ℝ) :=
        timeEHolderNorm_le_iff.1 le_rfl x (φ t) (φ s)
    _ ≤ timeEHolderNorm γ v * edist t s ^ (γ : ℝ) := by
        gcongr
        simpa using hφ t s

/-- Postcomposition with an isometry preserves the temporal Hölder seminorm. -/
theorem timeEHolderNorm_comp_isometry {G : Type*} [PseudoEMetricSpace G] {γ : ℝ≥0}
    {e : F → G} (he : Isometry e) (v : slab (E := E) a b → F) :
    timeEHolderNorm γ (e ∘ v) = timeEHolderNorm γ v := by
  refine le_antisymm (timeEHolderNorm_le_iff.2 fun x t s ↦ ?_)
    (timeEHolderNorm_le_iff.2 fun x t s ↦ ?_)
  · simpa only [Function.comp_apply, he.edist_eq] using
      timeEHolderNorm_le_iff.1 (le_refl (timeEHolderNorm γ v)) x t s
  · simpa only [Function.comp_apply, ← he.edist_eq] using
      timeEHolderNorm_le_iff.1 (le_refl (timeEHolderNorm γ (e ∘ v))) x t s

/-- The parabolic `α`-seminorm is bounded by the sum of the spatial `α`-seminorm and the temporal
`α / 2`-seminorm. -/
theorem eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm [PseudoEMetricSpace E] (α : ℝ≥0)
    (v : slab (E := E) a b → F) :
    eHolderNorm α v ≤ spaceEHolderNorm α v + timeEHolderNorm (α / 2) v := by
  rw [eHolderNorm_eq_iSup]
  refine iSup₂_le fun p q ↦ iSup_le fun _ ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
  have hspace : edist x y ^ (α : ℝ) ≤ edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
    rw [edist_slabMk]
    gcongr
    exact le_self_add
  have htime : edist t s ^ ((α / 2 : ℝ≥0) : ℝ) ≤ edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
    rw [← edist_slabMk_same_space_rpow x t s, edist_slabMk, edist_slabMk, edist_self, zero_add]
    gcongr
    exact le_add_self
  -- Move first in space at the time `t`, then in time at the position `y`.
  calc edist (v (slabMk x t)) (v (slabMk y s)) / edist (slabMk x t) (slabMk y s) ^ (α : ℝ)
      ≤ (edist (v (slabMk x t)) (v (slabMk y t)) + edist (v (slabMk y t)) (v (slabMk y s))) /
          edist (slabMk x t) (slabMk y s) ^ (α : ℝ) :=
        ENNReal.div_le_div_right (edist_triangle _ _ _) _
    _ ≤ edist (v (slabMk x t)) (v (slabMk y t)) / edist x y ^ (α : ℝ) +
          edist (v (slabMk y t)) (v (slabMk y s)) / edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
        rw [ENNReal.add_div]
        exact add_le_add (ENNReal.div_le_div_left hspace _) (ENNReal.div_le_div_left htime _)
    _ ≤ spaceEHolderNorm α v + timeEHolderNorm (α / 2) v :=
        add_le_add
          ((edist_div_rpow_le_eHolderNorm α (fun x ↦ v (slabMk x t)) x y).trans
            (spaceEHolderNorm_le_iff_forall_eHolderNorm_le.1 le_rfl t))
          ((edist_div_rpow_le_eHolderNorm _ (fun t ↦ v (slabMk y t)) t s).trans
            (eHolderNorm_le_timeEHolderNorm _ v y))

variable [MetricSpace E]

/-- The spatial seminorm is bounded by the parabolic seminorm: at a common time, the parabolic
distance is the spatial distance. -/
theorem spaceEHolderNorm_le_eHolderNorm (α : ℝ≥0) (v : slab (E := E) a b → F) :
    spaceEHolderNorm α v ≤ eHolderNorm α v := by
  refine spaceEHolderNorm_le_iff.2 fun t x y => ?_
  simpa [edist_slabMk] using edist_le_eHolderNorm_mul α v (slabMk x t) (slabMk y t)

/-- The temporal `α / 2`-seminorm is bounded by the parabolic `α`-seminorm: at a common position,
the parabolic distance is the square root of the time distance. -/
theorem timeEHolderNorm_div_two_le_eHolderNorm (α : ℝ≥0) (v : slab (E := E) a b → F) :
    timeEHolderNorm (α / 2) v ≤ eHolderNorm α v := by
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  rw [← edist_slabMk_same_space_rpow x t s]
  exact edist_le_eHolderNorm_mul α v (slabMk x t) (slabMk x s)

/-- A function on a slab that is `α`-Hölder in space with constant `C₁` on every time slice and
`α / 2`-Hölder in time with constant `C₂` at every position is parabolically `α`-Hölder with
constant `C₁ + C₂`. -/
theorem holderWith_of_holderWith_slices {α C₁ C₂ : ℝ≥0} {v : slab (E := E) a b → F}
    (hspace : ∀ t : Icc a b, HolderWith C₁ α fun x ↦ v (slabMk x t))
    (htime : ∀ x : E, HolderWith C₂ (α / 2) fun t : Icc a b ↦ v (slabMk x t)) :
    HolderWith (C₁ + C₂) α v := by
  have h := (eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α v).trans
    (add_le_add (spaceEHolderNorm_le_iff.2 fun t x y ↦ hspace t x y)
      (timeEHolderNorm_le_iff.2 fun x t s ↦ htime x t s))
  intro p q
  simpa only [ENNReal.coe_add] using eHolderNorm_le_iff.1 h p q

/-- A function on a slab is parabolically `α`-Hölder exactly when it is `α`-Hölder in space and
`α / 2`-Hölder in time, uniformly in the other variable. -/
theorem memHolder_slab_iff {α : ℝ≥0} {v : slab (E := E) a b → F} :
    MemHolder α v ↔ spaceEHolderNorm α v < ∞ ∧ timeEHolderNorm (α / 2) v < ∞ := by
  rw [← eHolderNorm_lt_top]
  refine ⟨fun h => ⟨(spaceEHolderNorm_le_eHolderNorm α v).trans_lt h,
    (timeEHolderNorm_div_two_le_eHolderNorm α v).trans_lt h⟩, fun h => ?_⟩
  exact (eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α v).trans_lt
    (ENNReal.add_lt_top.2 h)

end TauCeti.ParabolicSpaceTime

/-! ### The temporal seminorm of the spatial gradient -/

namespace TauCeti.ParabolicSpaceTime

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {u : E → ℝ → F}
  {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}

/-- **The temporal seminorm of the spatial gradient is controlled.** Let `u (x, t)` be twice
differentiable in `x ∈ E` and differentiable in `t` within `[a, b]`, with spatial derivatives
`u'`, `u''` and time derivative `uₜ`. On the slab `E × [a, b]`, the temporal `(1 + α) / 2`
seminorm of the gradient `u'` is at most the sum of the temporal `α / 2` seminorm of the Hessian
`u''` and the spatial `α` seminorm of `uₜ`. -/
theorem timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    timeEHolderNorm ((1 + α) / 2)
        (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
      timeEHolderNorm (α / 2)
          (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p)) +
        spaceEHolderNorm α
          (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p)) := by
  set C₂ := timeEHolderNorm (α / 2)
    (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p))
  set Cₜ := spaceEHolderNorm α
    (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p))
  rcases eq_or_ne C₂ ∞ with h₂ | h₂
  · simp [h₂]
  rcases eq_or_ne Cₜ ∞ with hₜ | hₜ
  · simp [hₜ]
  have hC₂ : ∀ y, HolderOnWith C₂.toNNReal (α / 2) (u'' y) (Icc a b) := fun y t ht s hs => by
    simpa [ENNReal.coe_toNNReal h₂] using timeEHolderNorm_le_iff.1 (le_refl C₂) y ⟨t, ht⟩ ⟨s, hs⟩
  have hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ.toNNReal α (uₜ · t) := fun t ht y z => by
    simpa [ENNReal.coe_toNNReal hₜ] using spaceEHolderNorm_le_iff.1 (le_refl Cₜ) ⟨t, ht⟩ y z
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  have := holderOnWith_Icc_of_hasFDerivAt_of_hasDerivWithinAt hu' hu'' huₜ hC₂ hCₜ x t t.property s
      s.property
  simpa [ENNReal.coe_toNNReal h₂, ENNReal.coe_toNNReal hₜ, Subtype.edist_eq] using this

/-- **The temporal seminorm of the spatial gradient is controlled by parabolic seminorms.** On
the slab `E × [a, b]`, the temporal `(1 + α) / 2` seminorm of the spatial gradient of `u` is at
most the sum of the parabolic `α` seminorms of its Hessian and of its time derivative. In
particular it is finite whenever these are. -/
theorem timeEHolderNorm_le_eHolderNorm_add_eHolderNorm (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    timeEHolderNorm ((1 + α) / 2)
        (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
      eHolderNorm α
          (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p)) +
        eHolderNorm α
          (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p)) :=
  (timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm α hu' hu'' huₜ).trans
    (add_le_add (timeEHolderNorm_div_two_le_eHolderNorm α _) (spaceEHolderNorm_le_eHolderNorm α _))

end TauCeti.ParabolicSpaceTime

namespace TauCeti.HolderSpace

open ParabolicSpaceTime
open scoped BoundedContinuousFunction

private theorem holderWith_of_space_time {α : ℝ≥0} {E Y : Type*} [MetricSpace E]
    [PseudoEMetricSpace Y] {a b : ℝ} {K H : ℝ≥0} {f : E → ℝ → Y}
    (hK : ∀ t ∈ Icc a b, HolderWith K α (f · t))
    (hH : ∀ x, HolderOnWith H (α / 2) (f x) (Icc a b)) :
    HolderWith (K + H) α fun p : slab (E := E) a b ↦
      f (p : ParabolicSpaceTime E).space (slabTime p) :=
  holderWith_of_holderWith_slices (fun t x y ↦ by simpa using hK t t.property x y)
    (fun x t s ↦ by simpa [Subtype.edist_eq] using hH x t t.property s s.property)

variable {α : ℝ≥0} {E Y : Type*} [MetricSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a b : ℝ}

/-! ### Time slices of Hölder fields on a slab -/

/-- The time slices of a parabolic Hölder field on a slab are Hölder in space, with its norm as
constant. -/
theorem holderWith_slabMk (F : HolderSpace α (slab (E := E) a b) Y) (t : Icc a b) :
    HolderWith ‖F‖₊ α fun x ↦ F (slabMk x t) := fun x y ↦ by
  simpa [edist_slabMk] using F.holderWith_nnnorm (slabMk x t) (slabMk y t)

/-! ### Spatial, temporal, and separate space-time Hölder fields on a slab -/

/-- A bounded `α`-Hölder field on space, viewed as a time-independent bounded parabolically
`α`-Hölder field on the slab `E × [a, b]`: precomposition with the spatial position, which is
`1`-Lipschitz for the parabolic distance. -/
def compSlabSpaceL : HolderSpace α E Y →L[ℝ] HolderSpace α (slab (E := E) a b) Y :=
  compLipschitzL _ lipschitzWith_slabSpace

@[simp] theorem compSlabSpaceL_apply (f : HolderSpace α E Y) (p : slab (E := E) a b) :
    compSlabSpaceL f p = f (p : ParabolicSpaceTime E).space :=
  compLipschitzL_apply _ _ _

/-- Viewing a Hölder field on space as a time-independent field on a slab does not increase the
Hölder-space norm. -/
theorem norm_compSlabSpaceL_le_one :
    ‖(compSlabSpaceL : HolderSpace α E Y →L[ℝ] HolderSpace α (slab (E := E) a b) Y)‖ ≤ 1 :=
  norm_compLipschitzL_le_one _

/-- The Hölder-space norm of a time-independent field on a slab is at most that of the field on
space. -/
theorem norm_compSlabSpaceL_apply_le (f : HolderSpace α E Y) :
    ‖(compSlabSpaceL f : HolderSpace α (slab (E := E) a b) Y)‖ ≤ ‖f‖ :=
  (compSlabSpaceL.le_of_opNorm_le norm_compSlabSpaceL_le_one f).trans_eq (one_mul _)

/-- On a nonempty time interval, lifting a spatial `α`-Hölder field to a slab preserves its norm. -/
@[simp] theorem norm_compSlabSpaceL_apply [Nonempty (Icc a b)] (f : HolderSpace α E Y) :
    ‖compSlabSpaceL (a := a) (b := b) f‖ = ‖f‖ := by
  obtain ⟨t₀⟩ := ‹Nonempty (Icc a b)›
  exact le_antisymm (norm_compSlabSpaceL_apply_le f)
    (norm_le_norm_of_apply_comp (ι := (slabMk · t₀)) (fun _ ↦ by simp)
      fun _ _ ↦ by simp [edist_slabMk])

/-- A bounded `α / 2`-Hölder function of time on `[a, b]`, viewed as a spatially constant bounded
parabolically `α`-Hölder field on the slab `E × [a, b]`. -/
def compSlabTimeL : HolderSpace (α / 2) (Icc a b) Y →L[ℝ] HolderSpace α (slab (E := E) a b) Y :=
  (castLIE (div_mul_cancel₀ α two_ne_zero)).toLinearIsometry.toContinuousLinearMap.comp
    (compHolderL slabTime continuous_slabTime holderWith_slabTime)

@[simp] theorem compSlabTimeL_apply (f : HolderSpace (α / 2) (Icc a b) Y) (p : slab (E := E) a b) :
    compSlabTimeL f p = f (slabTime p) := by simp [compSlabTimeL]

/-- Viewing a temporal `α / 2`-Hölder function on a slab does not increase its norm, even when the
spatial fibre is empty. -/
theorem norm_compSlabTimeL_le_one :
    ‖compSlabTimeL (α := α) (E := E) (Y := Y) (a := a) (b := b)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa [compSlabTimeL] using
      norm_compHolderL_apply_le continuous_slabTime (holderWith_slabTime (E := E)) f

/-- The Hölder-space norm of a spatially constant field on a slab is at most that of the temporal
field on `[a, b]`. -/
theorem norm_compSlabTimeL_apply_le (f : HolderSpace (α / 2) (Icc a b) Y) :
    ‖compSlabTimeL (E := E) f‖ ≤ ‖f‖ :=
  (compSlabTimeL.le_of_opNorm_le norm_compSlabTimeL_le_one f).trans_eq (one_mul _)

/-- On a nonempty spatial domain, lifting a temporal `α / 2`-Hölder function to a slab preserves
its norm. -/
@[simp] theorem norm_compSlabTimeL_apply [Nonempty E] (f : HolderSpace (α / 2) (Icc a b) Y) :
    ‖compSlabTimeL (E := E) f‖ = ‖f‖ := by
  obtain ⟨x⟩ := ‹Nonempty E›
  exact le_antisymm (norm_compSlabTimeL_apply_le f)
    (norm_le_norm_of_apply_comp (ι := slabMk x) (fun _ ↦ by simp)
      fun t s ↦ (edist_slabMk_same_space_rpow x t s α).le)

/-- Evaluating a parabolic `α`-Hölder field on `slab a b` along the time slice at a fixed spatial
point `x`, as a bounded linear map into `HolderSpace (α / 2) (Icc a b) Y`. -/
def timeSliceL (x : E) :
    HolderSpace α (slab (E := E) a b) Y →L[ℝ] HolderSpace (α / 2) (Icc a b) Y :=
  (castLIE (mul_one_div α 2)).toLinearIsometry.toContinuousLinearMap.comp
    (compHolderL (timeSlice x) (timeSlice x).continuous (holderWith_timeSlice x))

/-- Evaluation of `timeSliceL` at a time point in `[a, b]`. -/
@[simp]
theorem timeSliceL_apply (x : E) (F : HolderSpace α (slab (E := E) a b) Y) (t : Icc a b) :
    timeSliceL x F t = F (slabMk x t) := by
  simp [timeSliceL]

/-- Evaluating a parabolic Hölder field along a fixed spatial time slice does not increase its
norm. -/
theorem norm_timeSliceL_apply_le (x : E) (F : HolderSpace α (slab (E := E) a b) Y) :
    ‖timeSliceL x F‖ ≤ ‖F‖ := by
  simpa [timeSliceL] using
    norm_compHolderL_apply_le (timeSlice (E := E) (a := a) (b := b) x).continuous
      (holderWith_timeSlice x) F

/-- Evaluating a parabolic Hölder field along a fixed spatial time slice has operator norm at
most `1`. -/
theorem norm_timeSliceL_le_one (x : E) :
    ‖(timeSliceL x :
      HolderSpace α (slab (E := E) a b) Y →L[ℝ] HolderSpace (α / 2) (Icc a b) Y)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ by
    simpa only [one_mul] using norm_timeSliceL_apply_le x F

/-- Evaluating a space-independent slab field along a spatial time slice recovers the original
temporal field. -/
@[simp]
theorem timeSliceL_compSlabTimeL (x : E) (f : HolderSpace (α / 2) (Icc a b) Y) :
    timeSliceL (E := E) x (compSlabTimeL f) = f := by
  ext t
  simp

/-- A parabolic `α`-Hölder field on `slab a b` lies in the range of `compSlabTimeL` if and only
if it is independent of the spatial coordinate. -/
theorem mem_range_compSlabTimeL_iff (F : HolderSpace α (slab (E := E) a b) Y) :
    F ∈ Set.range (compSlabTimeL (α := α) (E := E) (Y := Y) (a := a) (b := b)) ↔
      ∀ x y : E, ∀ t : Icc a b, F (slabMk x t) = F (slabMk y t) := by
  constructor
  · rintro ⟨f, rfl⟩ x y t
    simp
  · intro h
    by_cases hE : Nonempty E
    · obtain ⟨x⟩ := hE
      refine ⟨timeSliceL x F, ext fun p ↦ ?_⟩
      rw [compSlabTimeL_apply, timeSliceL_apply]
      conv_rhs => rw [← slabMk_space_slabTime p]
      exact h x (p : ParabolicSpaceTime E).space (slabTime p)
    · refine ⟨0, ext fun p ↦ False.elim (hE ⟨(p : ParabolicSpaceTime E).space⟩)⟩

/-- Lift an `(α / 2)`-Hölder map `f : ℝ → Y` on `[a, b]` (`0 < α`) to a spatially constant bounded
parabolically `α`-Hölder field on `E × [a, b]`. -/
def ofHolderTime (hα : 0 < α) {H : ℝ≥0} {f : ℝ → Y}
    (hH : HolderOnWith H (α / 2) f (Icc a b)) : HolderSpace α (slab (E := E) a b) Y :=
  compSlabTimeL (ofHolderOnWith (half_pos hα) (Metric.isBounded_Icc a b) hH)

@[simp] theorem ofHolderTime_apply (hα : 0 < α) {H : ℝ≥0} {f : ℝ → Y}
    (hH : HolderOnWith H (α / 2) f (Icc a b)) (p : slab (E := E) a b) :
    ofHolderTime hα hH p = f (slabTime p) := by simp [ofHolderTime]

/-- If `f` is bounded in norm by `M` and `(α / 2)`-Hölder with constant `H` on `[a, b]`, its
spatially constant lift `ofHolderTime` has parabolic `α`-Hölder norm at most `M + H`. -/
theorem norm_ofHolderTime_le (hα : 0 < α) {M H : ℝ≥0} {f : ℝ → Y}
    (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) (hH : HolderOnWith H (α / 2) f (Icc a b)) :
    ‖ofHolderTime (E := E) hα hH‖ ≤ (M : ℝ) + H :=
  (norm_compSlabTimeL_apply_le _).trans
    (norm_ofHolderOnWith_le (half_pos hα) (Metric.isBounded_Icc a b) M.coe_nonneg hM hH)

/-- Assemble a bounded parabolically `α`-Hölder field on `E × [a, b]` (with `0 < α`) from a map
`f : E → ℝ → Y` bounded by `M` on `E × [a, b]`, uniformly `α`-Hölder in space on each time slice,
and uniformly `α / 2`-Hölder in time on `[a, b]` at each spatial position. -/
def ofHolderSpaceTime (hα : 0 < α) {M K H : ℝ≥0} {f : E → ℝ → Y}
    (hM : ∀ x, ∀ t ∈ Icc a b, ‖f x t‖ ≤ M) (hK : ∀ t ∈ Icc a b, HolderWith K α (f · t))
    (hH : ∀ x, HolderOnWith H (α / 2) (f x) (Icc a b)) : HolderSpace α (slab (E := E) a b) Y :=
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) a b ↦ f (p : ParabolicSpaceTime E).space (slabTime p))
      ((holderWith_of_space_time hK hH).continuous hα) M fun p ↦ hM _ _ (slabTime p).property)
    (by simpa using (holderWith_of_space_time hK hH).memHolder)

@[simp] theorem ofHolderSpaceTime_apply (hα : 0 < α) {M K H : ℝ≥0} {f : E → ℝ → Y}
    (hM : ∀ x, ∀ t ∈ Icc a b, ‖f x t‖ ≤ M) (hK : ∀ t ∈ Icc a b, HolderWith K α (f · t))
    (hH : ∀ x, HolderOnWith H (α / 2) (f x) (Icc a b)) (p : slab (E := E) a b) :
    ofHolderSpaceTime hα hM hK hH p = f (p : ParabolicSpaceTime E).space (slabTime p) := by
  simp [ofHolderSpaceTime, ofBoundedContinuousFunction_apply]

/-- The parabolic `α`-Hölder norm of `ofHolderSpaceTime` is at most `M + K + H`. -/
theorem norm_ofHolderSpaceTime_le (hα : 0 < α) {M K H : ℝ≥0} {f : E → ℝ → Y}
    (hM : ∀ x, ∀ t ∈ Icc a b, ‖f x t‖ ≤ M) (hK : ∀ t ∈ Icc a b, HolderWith K α (f · t))
    (hH : ∀ x, HolderOnWith H (α / 2) (f x) (Icc a b)) :
    ‖ofHolderSpaceTime hα hM hK hH‖ ≤ (M : ℝ) + K + H := by
  refine (norm_le_of_norm_le_of_holderWith (M := M) (K := K + H) M.coe_nonneg
    (fun p ↦ ?_) ?_).trans (by push_cast; linarith)
  · simpa using hM (p : ParabolicSpaceTime E).space (slabTime p) (slabTime p).property
  · convert holderWith_of_space_time hK hH using 1; ext p; simp

/-- Pulling back a bounded parabolic Hölder field along a spatial isometric equivalence
`e : E ≃ᵢ E'`, as a linear isometric equivalence
`C_b^{α,α/2}(E' × [a, b]) ≃ₗᵢ C_b^{α,α/2}(E × [a, b])`. -/
def slabSpaceIsometryEquivLIE {E' : Type*} [MetricSpace E'] (e : E ≃ᵢ E') :
    HolderSpace α (slab (E := E') a b) Y ≃ₗᵢ[ℝ] HolderSpace α (slab (E := E) a b) Y :=
  compIsometryEquivLIE α Y (slabSpaceIsometryEquiv e)

@[simp]
theorem slabSpaceIsometryEquivLIE_apply {E' : Type*} [MetricSpace E'] (e : E ≃ᵢ E')
    (f : HolderSpace α (slab (E := E') a b) Y) (p : slab (E := E) a b) :
    slabSpaceIsometryEquivLIE e f p = f (slabSpaceMap e p) := by
  simp [slabSpaceIsometryEquivLIE]

@[simp]
theorem slabSpaceIsometryEquivLIE_symm {E' : Type*} [MetricSpace E'] (e : E ≃ᵢ E') :
    (slabSpaceIsometryEquivLIE (α := α) (Y := Y) (a := a) (b := b) e).symm =
      slabSpaceIsometryEquivLIE e.symm := by
  simp [slabSpaceIsometryEquivLIE]

/-- Time reversal `t ↦ T - t` on bounded parabolic Hölder fields, as a linear isometric
equivalence `C_b^{α,α/2}(E × [a, b]) ≃ₗᵢ C_b^{α,α/2}(E × [a', b'])` where `a' = T - b` and
`b' = T - a`. -/
def slabTimeReverseLIE {a' b' : ℝ} (T : ℝ) (ha : a' = T - b) (hb : b' = T - a) :
    HolderSpace α (slab (E := E) a b) Y ≃ₗᵢ[ℝ] HolderSpace α (slab (E := E) a' b') Y :=
  compIsometryEquivLIE α Y (slabTimeReverse T ha hb)

@[simp]
theorem slabTimeReverseLIE_apply {a' b' : ℝ} (T : ℝ) (ha : a' = T - b) (hb : b' = T - a)
    (f : HolderSpace α (slab (E := E) a b) Y) (p : slab (E := E) a' b') :
    slabTimeReverseLIE T ha hb f p = f (slabTimeReverse T ha hb p) := by
  simp [slabTimeReverseLIE]

@[simp]
theorem slabTimeReverseLIE_symm {a' b' : ℝ} (T : ℝ) (ha : a' = T - b) (hb : b' = T - a) :
    (slabTimeReverseLIE (α := α) (E := E) (Y := Y) T ha hb).symm =
      slabTimeReverseLIE T (by rw [hb, sub_sub_cancel]) (by rw [ha, sub_sub_cancel]) := by
  simp [slabTimeReverseLIE]

theorem slabTimeReverseLIE_eq_compLipschitzL {a' b' : ℝ} (T : ℝ) (ha : a' = T - b)
    (hb : b' = T - a) (f : HolderSpace α (slab (E := E) a b) Y) :
    slabTimeReverseLIE T ha hb f =
      compLipschitzL _ (slabTimeReverse T ha hb).isometry.lipschitzWith f :=
  compIsometryEquivLIE_eq_compLipschitzL _ f

/-- Holding a bounded Hölder map on `E × [a', b']` constant in time outside `[a', b']`, and then
restricting it back to `E × [a', b']`, gives the original map. -/
@[simp]
theorem compLipschitzL_inclusion_compLipschitzL_slabProjIcc {a' b' : ℝ} (h : a' ≤ b')
    (hs : slab (E := E) a' b' ⊆ slab a b) (f : HolderSpace α (slab (E := E) a' b') Y) :
    compLipschitzL _ (LipschitzWith.inclusion hs)
        (compLipschitzL _ (lipschitzWith_slabProjIcc (a := a) (b := b) h) f) = f :=
  ext fun p ↦ by simp

/-- Holding a bounded Hölder map on `E × [a', b']` constant in time outside `[a', b']`, as a map
on the larger slab `E × [a, b]`, keeps its norm. -/
theorem norm_compLipschitzL_slabProjIcc {a' b' : ℝ} (h : a' ≤ b')
    (hs : slab (E := E) a' b' ⊆ slab a b) (f : HolderSpace α (slab (E := E) a' b') Y) :
    ‖compLipschitzL _ (lipschitzWith_slabProjIcc (a := a) (b := b) h) f‖ = ‖f‖ := by
  refine le_antisymm (norm_compLipschitzL_apply_le _ f) ?_
  conv_lhs => rw [← compLipschitzL_inclusion_compLipschitzL_slabProjIcc h hs f]
  exact norm_compLipschitzL_apply_le _ _

end TauCeti.HolderSpace
