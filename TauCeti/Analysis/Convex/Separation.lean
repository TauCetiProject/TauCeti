/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
-- Proof-only: strict separation, Riesz representation, and affine-span interiority in finite
-- dimension; a Euclidean model of a finite-dimensional normed space.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Topology.Algebra.Affine.Span

/-!
# Separation of points from open convex sets and supporting hyperplanes

In a real Hilbert space, a point outside a nonempty open convex set `W` is strictly separated from
`W` by a continuous linear functional (`geometric_hahn_banach_open_point`). By the Riesz
representation, such a functional is a positive multiple of the height `x ↦ ⟪u, x⟫` along a unit
vector `u`. Hence a point which, along every unit vector, is at most as high as some point of `W`
lies in `W`.

In finite dimension, every point `x ∉ interior C` outside the interior of a nonempty convex set
`C` admits a hyperplane through `x` with `C` on one side
(`Convex.exists_ne_zero_forall_closure_inner_sub_nonpos`); at a frontier point this is a
supporting hyperplane (Rockafellar's Theorem 11.6). When `interior C` is nonempty this comes from
separating `x` from `interior C`, and when `interior C` is empty `affineSpan ℝ C` is a proper
closed affine subspace whose orthogonal complement supplies a nonzero normal, along which every
point of `closure C` has the same height
(`Convex.exists_ne_zero_forall_closure_inner_eq_of_interior_eq_empty`). A hyperplane through `x`
with `C` on one side also exists with a nonzero continuous linear functional in place of a nonzero
normal in any finite-dimensional real Hausdorff topological vector space
(`Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior`), by a Euclidean model.

A point `x` outside the intrinsic interior of a nonempty convex set `C` even admits a
*nontrivial* such hyperplane, one that does not contain `C`: it separates `{x}` and `C` properly
(`Convex.exists_forall_inner_le_and_exists_inner_lt_of_notMem_intrinsicInterior`; Rockafellar's
Theorem 11.3 for `{x}` and `C`, and his Theorem 11.6, a nontrivial supporting hyperplane, for
`x ∈ C`). A point outside `closure C` is strictly separated from `closure C`. For `x ∈ closure C`,
inside the direction `V` of the affine span of `C`, the translate `C - x` is a convex set with `0`
on its frontier, so the previous result gives a nonzero normal `y ∈ V`; a normal in `V` which is
constant on `C` would be orthogonal to all of `V`, hence zero. The same holds with continuous
linear functionals in place of inner products in any finite-dimensional real Hausdorff
topological vector space
(`Convex.exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior`), by a Euclidean
model.
Such a functional cuts out a proper exposed face of `C` through a point `x ∈ C`, which is how
relative-frontier points reduce the dimension in the Minkowski–Carathéodory theorem.

## Main results

* `Convex.subset_of_forall_exists_inner_le`: if along every unit vector each point of a set `U` is
  at most as high as some point of a nonempty open convex set `W`, then `U` is contained in `W`.
* `Convex.exists_ne_zero_forall_closure_inner_eq_of_interior_eq_empty`: a convex set `C` with empty
  interior in a finite-dimensional real inner product space lies in a hyperplane: for `c ∈ C` there
  is a nonzero vector `y` with `⟪z, y⟫ = ⟪c, y⟫` for all `z ∈ closure C`.
* `Convex.exists_ne_zero_forall_closure_inner_sub_nonpos`: at every point `x` outside the interior
  of a nonempty convex set `C` in a finite-dimensional real inner product space, there is a nonzero
  vector `y` with `⟪z - x, y⟫ ≤ 0` for all `z ∈ closure C`.
* `Convex.exists_norm_eq_one_forall_inner_sub_le_infDist_compl`: for every point `x` of a proper
  convex set `C` in a finite-dimensional real inner product space, there is a unit vector `v` with
  `⟪z - x, v⟫ ≤ dist(x, Cᶜ)` for all `z ∈ C`.
* `Convex.exists_forall_inner_le_and_exists_inner_lt_of_notMem_intrinsicInterior`: at every point
  `x` outside the intrinsic interior of a nonempty convex set `C` in a finite-dimensional real
  inner product space, there is a `y` with `⟪c, y⟫ ≤ ⟪x, y⟫` for all `c ∈ C`, strictly for some
  `c ∈ C`.
* `Convex.exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior`: the same with a
  continuous linear functional, in a finite-dimensional real Hausdorff topological vector space.
* `Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior`: at every point `x` outside the
  interior of a nonempty convex set `C` in a finite-dimensional real Hausdorff topological vector
  space, some nonzero continuous linear functional `l` has `l c ≤ l x` for all `c ∈ C`.
* `TauCeti.exists_affine_le_of_strictConvex`: lower semicontinuous data on the frontier of a
  compact strictly convex set are approached from below at each frontier point by continuous affine
  functions.
* `TauCeti.exists_finset_subset_forall_exists_mul_norm_le_inner_sub`: finitely many points of a
  set `A` in a finite-dimensional real inner product space surround an interior point `t` of the
  convex hull of `A` uniformly: in every direction `η` one of them lies at height at least
  `κ * ‖η‖` above `t`, for a fixed `κ > 0`.
* `Convex.exists_nonneg_weights_of_forall_exists_nonneg`: a theorem of the alternative
  (Fan–Glicksberg–Hoffman). If a nonempty convex set of vectors `κ → ℝ`, `κ` finite, contains no
  vector with all coordinates negative, then nonnegative weights, not all zero, have nonnegative
  weighted sum on the set.
* `Convex.exists_pos_weights_of_isUpperSet`: a closed convex upper set of vectors `ι → ℝ`, `ι`
  finite, that is bounded below is strictly separated from each point outside it by a functional
  with positive coefficients.
* `Convex.exists_forall_snd_le_of_notMem`: a closed convex set `C ⊆ E × ℝ`, with `E` a real locally
  convex space, lies below the graph of a continuous affine function through any point `(x, a) ∉ C`
  that is above some point `(x, b)` of `C`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorems 11.3
  and 11.6.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, Theorem 2.4.7.
* K. Fan, I. Glicksberg and A. J. Hoffman, *Systems of inequalities involving convex functions*,
  Proc. Amer. Math. Soc. **8** (1957), 617–622.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, Progress in Nonlinear Differential Equations and
  their Applications 44, Birkhäuser, 2001, Theorem 1.6.2.
* D. Hartenstine, *The Dirichlet problem for the Monge–Ampère equation in convex (but not strictly
  convex) domains*, Electron. J. Differential Equations 2006 (2006), no. 138, Theorem 2.1.

`TauCeti.exists_finset_subset_forall_exists_mul_norm_le_inner_sub` is adapted from
`CKSD/Inference/ExponentialFamilyMLE.lean` in the lean-CKSD project,
https://github.com/bjbraams/lean-CKSD.
`Convex.exists_nonneg_weights_of_forall_exists_nonneg` is adapted from the separation step
(`exists_nonneg_separator`) of `CKMA/Analysis/Convex/Duality/KKT.lean` of B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>).
-/

public section

open Set
open scoped RealInnerProductSpace

/-- **Containment in an open convex set from directional heights.** If along every unit vector `u`
each point `x ∈ U` is at most as high as some point `a` of a nonempty open convex set `W`, that
is `⟪u, x⟫ ≤ ⟪u, a⟫`, then `U ⊆ W`: a point outside `W` is strictly separated from it by a
continuous linear functional, which is a positive multiple of the height along a unit vector. -/
theorem Convex.subset_of_forall_exists_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U W : Set E} (hW : Convex ℝ W) (hWo : IsOpen W)
    (hWn : W.Nonempty) (hUW : ∀ u : E, ‖u‖ = 1 → ∀ x ∈ U, ∃ a ∈ W, ⟪u, x⟫ ≤ ⟪u, a⟫) :
    U ⊆ W := by
  intro x hx
  by_contra hxW
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hW hWo hxW
  set w := (InnerProductSpace.toDual ℝ E).symm f
  have hfw (y : E) : f y = ⟪w, y⟫ := InnerProductSpace.toDual_symm_apply.symm
  have hw : w ≠ 0 := by
    rintro hw
    obtain ⟨a, ha⟩ := hWn
    simpa [hfw, hw] using hf a ha
  obtain ⟨a, ha, hax⟩ := hUW _ (norm_smul_inv_norm (𝕜 := ℝ) hw) x hx
  rw [real_inner_smul_left, real_inner_smul_left,
    mul_le_mul_iff_of_pos_left (by simpa using hw), ← hfw, ← hfw] at hax
  exact (hf a ha).not_ge hax

/-- At a frontier point `z` of a compact strictly convex set `K`, lower semicontinuous boundary data
are approached from below by affine functions: for `c < g z` some affine function is at most `g` on
the frontier and larger than `c` at `z` (for continuous data on a strictly convex domain, proof of
Gutiérrez, Theorem 1.6.2; Hartenstine 2006, Theorem 2.1). -/
theorem TauCeti.exists_affine_le_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {g : E → ℝ} (hK : IsCompact K) (hKs : StrictConvex ℝ K)
    (hg : LowerSemicontinuousOn g (frontier K)) {z : E} (hz : z ∈ frontier K) {c : ℝ}
    (hc : c < g z) :
    ∃ (f : StrongDual ℝ E) (b : ℝ), (∀ y ∈ frontier K, f y + b ≤ g y) ∧ c < f z + b := by
  have hfK : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hfc : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hfK
  rcases K.subsingleton_or_nontrivial with hKn | ⟨x₁, hx₁, x₂, hx₂, hne⟩
  · exact ⟨0, g z, fun y hy => by simp [hKn (hfK hy) (hfK hz)], by simpa using hc⟩
  have hint : (interior K).Nonempty :=
    ⟨_, hKs hx₁ hx₂ hne one_half_pos one_half_pos (add_halves 1)⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKs.convex.interior isOpen_interior hz.2
  have hle (y : E) (hy : y ∈ K) : f y ≤ f z :=
    le_on_closure (fun x hx => (hf x hx).le) f.continuous.continuousOn continuousOn_const <| by
      rw [hKs.convex.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hy
  -- By strict convexity the functional `f` attains its maximum on `K` only at `z`.
  have hlt (y : E) (hy : y ∈ frontier K) (hyz : y ≠ z) : f y < f z := by
    refine (hle y (hfK hy)).lt_of_ne fun heq => ?_
    have h := hf _ (hKs (hfK hy) (hfK hz) hyz one_half_pos one_half_pos (add_halves 1))
    rw [map_add, map_smul, map_smul, heq, ← add_smul] at h
    norm_num at h
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  -- Off a neighbourhood of `z` where `g > c'`, a large multiple of `f - f z` lies below `g`.
  obtain ⟨N, hN, hNg⟩ := mem_nhdsWithin.1 (hg z hz c' hc')
  have hKN : IsCompact (frontier K \ N) := hfc.diff hN
  obtain ⟨η, hη, hηK⟩ := hKN.exists_forall_le' (f := fun y => f z - f y) (by fun_prop)
    fun y hy => sub_pos.2 (hlt y hy.1 fun h => hy.2 (h ▸ hNg.1))
  obtain ⟨m, hm⟩ := hg.bddBelow_of_isCompact hfc
  have hC : 0 ≤ |c' - m| / η := by positivity
  refine ⟨(|c' - m| / η) • f, c' - |c' - m| / η * f z, fun y hy => ?_, by simpa using hcc'⟩
  simp only [smul_apply, smul_eq_mul]
  by_cases hyN : y ∈ N
  · have h1 : c' < g y := hNg.2 ⟨hyN, hy⟩
    nlinarith [hle y (hfK hy)]
  · have h1 : m ≤ g y := hm (mem_image_of_mem g hy)
    have h2 := mul_le_mul_of_nonneg_left (hηK y ⟨hy, hyN⟩) hC
    rw [div_mul_cancel₀ _ hη.ne'] at h2
    linarith [le_abs_self (c' - m)]

/-- **A convex set with empty interior lies in a hyperplane.** If a convex set `C` in a
finite-dimensional real inner product space has empty interior and `c ∈ C`, then some nonzero vector
`y` has `⟪z, y⟫ = ⟪c, y⟫` for all `z ∈ closure C`: any nonzero `y` orthogonal to the affine span of
`C` does. -/
theorem Convex.exists_ne_zero_forall_closure_inner_eq_of_interior_eq_empty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E}
    (hC : Convex ℝ C) (hint : interior C = ∅) {c : E} (hc : c ∈ C) :
    ∃ y : E, y ≠ 0 ∧ ∀ z ∈ closure C, ⟪z, y⟫ = ⟪c, y⟫ := by
  have hdir : (affineSpan ℝ C).direction ≠ ⊤ := by
    rw [Ne, AffineSubspace.direction_eq_top_iff_of_nonempty ⟨c, subset_affineSpan ℝ C hc⟩,
      ← hC.interior_nonempty_iff_affineSpan_eq_top, hint]
    exact Set.not_nonempty_empty
  obtain ⟨y, hy, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.1 hdir)
  refine ⟨y, hy0, fun z hz ↦ ?_⟩
  rw [← sub_eq_zero, ← inner_sub_left]
  exact Submodule.inner_right_of_mem_orthogonal (AffineSubspace.vsub_mem_direction
    (TauCeti.closure_subset_affineSpan C hz) (subset_affineSpan ℝ C hc)) hy

/-- **A hyperplane through a point outside the interior with `C` on one side** (a supporting
hyperplane at frontier points: Rockafellar, *Convex Analysis*, Theorem 11.6). Let `C` be a
nonempty convex set in a finite-dimensional real inner product space `E`. At every point
`x ∉ interior C` there is a nonzero vector `y` such that `⟪z - x, y⟫ ≤ 0` for all `z ∈ closure C`;
at a frontier point of `C` this is a supporting hyperplane. No nonemptiness of `interior C` is
required. -/
theorem Convex.exists_ne_zero_forall_closure_inner_sub_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hCne : C.Nonempty) {x : E} (hx : x ∉ interior C) :
    ∃ y : E, y ≠ 0 ∧ ∀ z ∈ closure C, ⟪z - x, y⟫ ≤ 0 := by
  rcases (interior C).eq_empty_or_nonempty with hint_empty | hint
  · obtain ⟨c, hc⟩ := hCne
    obtain ⟨y, hy0, hy⟩ :=
      hC.exists_ne_zero_forall_closure_inner_eq_of_interior_eq_empty hint_empty hc
    -- the normal `y` has the same height on all of `closure C`
    have hconst (z : E) (hz : z ∈ closure C) : ⟪z - x, y⟫ = ⟪c - x, y⟫ := by
      rw [inner_sub_left, inner_sub_left, hy z hz]
    rcases le_total ⟪c - x, y⟫ 0 with hle | hle
    · exact ⟨y, hy0, fun z hz => (hconst z hz).trans_le hle⟩
    · refine ⟨-y, neg_ne_zero.2 hy0, fun z hz => ?_⟩
      rw [inner_neg_right, hconst z hz, neg_nonpos]
      exact hle
  · have hcl_int : interior (closure C) = interior C :=
      hC.interior_closure_eq_interior_of_nonempty_interior hint
    obtain ⟨L, hL0, hcl_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hC.closure
      (hcl_int ▸ hx) (hcl_int.symm ▸ hint)
    refine ⟨(InnerProductSpace.toDual ℝ E).symm L, by simpa using hL0, fun z hz => ?_⟩
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, map_sub, sub_nonpos]
    exact hcl_le z hz

/-- A proper convex set, seen from one of its points `x`, lies in a half-space whose bounding
hyperplane is as far from `x` as the complement of the set: for some unit vector `v`,
`⟪z - x, v⟫ ≤ dist(x, Cᶜ)` for all `z ∈ C`. The set need not be open or closed. -/
theorem Convex.exists_norm_eq_one_forall_inner_sub_le_infDist_compl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hproper : C ≠ univ) {x : E} (hx : x ∈ C) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ z ∈ C, ⟪z - x, v⟫ ≤ Metric.infDist x Cᶜ := by
  obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  obtain ⟨v, hv, hsupport⟩ := hC.exists_ne_zero_forall_closure_inner_sub_nonpos ⟨x, hx⟩ hy.2
  have hν : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  refine ⟨‖v‖⁻¹ • v, hν, fun z hz ↦ ?_⟩
  have hzy : ⟪z - x, v⟫ ≤ ⟪y - x, v⟫ := by
    simpa only [inner_sub_left, sub_nonpos, sub_le_sub_iff_right] using
      hsupport z (subset_closure hz)
  calc
    ⟪z - x, ‖v‖⁻¹ • v⟫ ≤ ⟪y - x, ‖v‖⁻¹ • v⟫ := by
      simp only [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left hzy (by positivity)
    _ ≤ ‖y - x‖ := by simpa only [hν, mul_one] using real_inner_le_norm (y - x) (‖v‖⁻¹ • v)
    _ = Metric.infDist x Cᶜ := by rw [hdist, dist_comm, dist_eq_norm]

/-- **Proper separation of a point off the relative interior** (Rockafellar, *Convex Analysis*,
Theorem 11.3 for `{x}` and `C`; a nontrivial supporting hyperplane for `x ∈ C`, Rockafellar,
Theorem 11.6, and Borwein–Vanderwerff, Theorem 2.4.7). At a point `x` outside the intrinsic
interior of a nonempty convex set `C` in a finite-dimensional real inner product space, there is a
vector `y` with `⟪c, y⟫ ≤ ⟪x, y⟫` for all `c ∈ C` and `⟪c, y⟫ < ⟪x, y⟫` for some `c ∈ C`: the
hyperplane through `x` with normal `y` has `C` on one side and does not contain `C`. -/
theorem Convex.exists_forall_inner_le_and_exists_inner_lt_of_notMem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E}
    (hC : Convex ℝ C) (hCne : C.Nonempty) {x : E} (hxi : x ∉ intrinsicInterior ℝ C) :
    ∃ y : E, (∀ c ∈ C, ⟪c, y⟫ ≤ ⟪x, y⟫) ∧ ∃ c ∈ C, ⟪c, y⟫ < ⟪x, y⟫ := by
  obtain ⟨c₀, hc₀⟩ := hCne
  by_cases hx : x ∉ closure C
  · -- a point outside `closure C` is strictly separated from it
    obtain ⟨f, u, hfC, hfx⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hx
    set y := (InnerProductSpace.toDual ℝ E).symm f
    have hlt (c : E) (hc : c ∈ C) : ⟪c, y⟫ < ⟪x, y⟫ := by
      rw [real_inner_comm y c, real_inner_comm y x, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply]
      exact (hfC c (subset_closure hc)).trans hfx
    exact ⟨y, fun c hc => (hlt c hc).le, c₀, hc₀, hlt c₀ hc₀⟩
  push Not at hx
  -- translate `C` by `-x` into the direction `V` of its affine span, where `0` is a frontier point
  have hxA : x ∈ affineSpan ℝ C := TauCeti.closure_subset_affineSpan C hx
  set V := (affineSpan ℝ C).direction
  set D : Set V := {v | x + (v : E) ∈ C}
  have hmem (c : E) (hc : c ∈ C) : (⟨c - x, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ C hc) hxA⟩ : V) ∈ D := by
    simpa [D] using hc
  have h0 : (0 : V) ∈ frontier D := (TauCeti.add_mem_intrinsicFrontier_iff (c := x) 0).1 (by
    rw [Submodule.coe_zero, add_zero, ← closure_sdiff_intrinsicInterior]
    exact ⟨hx, hxi⟩)
  obtain ⟨w, hw0, hw⟩ :=
    (TauCeti.convex_setOf_add_mem hC).exists_ne_zero_forall_closure_inner_sub_nonpos
      ⟨_, hmem c₀ hc₀⟩ h0.2
  have hle (c : E) (hc : c ∈ C) : ⟪c, (w : E)⟫ ≤ ⟪x, (w : E)⟫ := by
    have := hw _ (subset_closure (hmem c hc))
    rwa [sub_zero, Submodule.coe_inner, inner_sub_left, sub_nonpos] at this
  refine ⟨w, hle, ?_⟩
  by_contra! h
  -- otherwise `w` is orthogonal to the direction `V`, which contains it
  have hker : Submodule.span ℝ ((· -ᵥ c₀) '' C) ≤ LinearMap.ker (innerₗ E (w : E)) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    simp [inner_sub_right, real_inner_comm, le_antisymm (hle c hc) (h c hc),
      le_antisymm (hle c₀ hc₀) (h c₀ hc₀)]
  have hwV : (w : E) ∈ Submodule.span ℝ ((· -ᵥ c₀) '' C) :=
    vectorSpan_eq_span_vsub_set_right ℝ hc₀ ▸ direction_affineSpan ℝ C ▸ w.property
  exact hw0 (Subtype.ext (inner_self_eq_zero.1 (hker hwV)))

/-- **Proper separation of a point off the relative interior, by a continuous linear
functional.** At a point `x` outside the intrinsic interior of a nonempty convex set `C` in a
finite-dimensional real Hausdorff topological vector space, some continuous linear functional `l`
has `l c ≤ l x` for all `c ∈ C` and `l c < l x` for some `c ∈ C`. -/
theorem Convex.exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] {C : Set V}
    (hC : Convex ℝ C) (hCne : C.Nonempty) {x : V} (hxi : x ∉ intrinsicInterior ℝ C) :
    ∃ l : StrongDual ℝ V, (∀ c ∈ C, l c ≤ l x) ∧ ∃ c ∈ C, l c < l x := by
  -- transport `C` to a Euclidean space and pull back the inner-product support
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hxi' : e x ∉ intrinsicInterior ℝ (e '' C) := by
    rw [← e.coe_toContinuousAffineEquiv, ContinuousAffineEquiv.intrinsicInterior_image]
    rintro ⟨z, hz, hze⟩
    exact hxi (e.injective hze ▸ hz)
  obtain ⟨y, hle, c, ⟨c, hc, rfl⟩, hlt⟩ :=
    Convex.exists_forall_inner_le_and_exists_inner_lt_of_notMem_intrinsicInterior
      (hC.linear_image e.toLinearMap) (hCne.image e) hxi'
  refine ⟨(innerSL ℝ y).comp e.toContinuousLinearMap, fun c' hc' => ?_, c, hc, ?_⟩
  · simpa [real_inner_comm] using hle _ (mem_image_of_mem e hc')
  · simpa [real_inner_comm] using hlt

/-- **A hyperplane through a point off the interior, by a continuous linear functional.** At a
point `x` outside the interior of a nonempty convex set `C` in a finite-dimensional real Hausdorff
topological vector space, some nonzero continuous linear functional `l` has `l c ≤ l x` for all
`c ∈ C`. -/
theorem Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] {C : Set V}
    (hC : Convex ℝ C) (hCne : C.Nonempty) {x : V} (hxi : x ∉ interior C) :
    ∃ l : StrongDual ℝ V, l ≠ 0 ∧ ∀ c ∈ C, l c ≤ l x := by
  -- transport `C` to a Euclidean space and pull back the inner-product normal
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hxi' : e x ∉ interior (e '' C) := by
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_interior]
    rintro ⟨z, hz, hze⟩
    exact hxi (e.injective hze ▸ hz)
  obtain ⟨y, hy0, hle⟩ :=
    (hC.linear_image e.toLinearMap).exists_ne_zero_forall_closure_inner_sub_nonpos
      (hCne.image e) hxi'
  refine ⟨(innerSL ℝ y).comp e.toContinuousLinearMap, fun hl => hy0 ?_, fun c hc => ?_⟩
  · simpa using congrArg (fun l : StrongDual ℝ V => l (e.symm y)) hl
  · have := hle _ (subset_closure (mem_image_of_mem e hc))
    simp only [inner_sub_left, sub_nonpos] at this
    simpa [real_inner_comm] using this

/-- **Finitely many points of a set surround an interior point of its convex hull.** If `t` lies
in the interior of the convex hull of a set `A` in a finite-dimensional real inner product space,
then there are a finite set `F ⊆ A` and `κ > 0` such that in every direction `η` some `y ∈ F` lies
at height at least `κ * ‖η‖` above `t`, that is `κ * ‖η‖ ≤ ⟪η, y - t⟫`. -/
theorem TauCeti.exists_finset_subset_forall_exists_mul_norm_le_inner_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {t : E}
    (ht : t ∈ interior (convexHull ℝ A)) :
    ∃ F : Finset E, ↑F ⊆ A ∧ ∃ κ > 0, ∀ η : E, ∃ y ∈ F, κ * ‖η‖ ≤ ⟪η, y - t⟫ := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
  set d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  -- `t` and the points `t ± (ε / 2) • b i` lie in the convex hull of `A`
  let z : Option (Fin d × Bool) → E := fun p ↦ p.elim t fun q ↦
    t + ((if q.2 then 1 else -1) * (ε / 2)) • b q.1
  have hz (p : Option (Fin d × Bool)) : z p ∈ convexHull ℝ A := by
    rcases p with _ | ⟨i, s⟩
    · exact interior_subset ht
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    cases s <;> simp [z, norm_smul, b.orthonormal.1 i, abs_of_pos hε, hε]
  have hG (p : Option (Fin d × Bool)) :
      ∃ G : Finset E, ↑G ⊆ A ∧ z p ∈ convexHull ℝ (G : Set E) := by
    simpa [convexHull_eq_union_convexHull_finite_subsets A] using hz p
  choose G hGA hzG using hG
  refine ⟨Finset.univ.biUnion G, by simpa using hGA, ε / 2 / (d + 1), by positivity, fun η ↦ ?_⟩
  -- in direction `η`, each `z p` is at most as high as some point of `F`
  have hgo (p : Option (Fin d × Bool)) :
      ∃ y ∈ Finset.univ.biUnion G, ⟪η, z p - t⟫ ≤ ⟪η, y - t⟫ := by
    obtain ⟨y, hy, hle⟩ := ((innerSL ℝ η).toLinearMap.convexOn convex_univ)
      |>.exists_ge_of_mem_convexHull (subset_univ _) (hzG p)
    refine ⟨y, Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, hy⟩, ?_⟩
    simpa [inner_sub_right] using hle
  have hnorm : ‖η‖ ≤ ∑ i, |⟪b i, η⟫| := by
    conv_lhs => rw [← b.sum_repr' η]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · obtain ⟨y, hy, hle⟩ := hgo none
    refine ⟨y, hy, ?_⟩
    simpa [z, le_antisymm (by simpa using hnorm) (norm_nonneg η)] using hle
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |⟪b i, η⟫|)
    Finset.univ_nonempty
  have hsum : ‖η‖ ≤ (d + 1) * |⟪b j, η⟫| := by
    have h := hnorm.trans (Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ hj i hi)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    nlinarith [abs_nonneg ⟪b j, η⟫]
  obtain ⟨y, hy, hle⟩ := hgo (some (j, decide (0 ≤ ⟪b j, η⟫)))
  refine ⟨y, hy, le_trans ?_ hle⟩
  have hzt : ⟪η, z (some (j, decide (0 ≤ ⟪b j, η⟫))) - t⟫ = ε / 2 * |⟪b j, η⟫| := by
    simp only [z, Option.elim_some, add_sub_cancel_left, inner_smul_right, real_inner_comm η]
    rcases le_or_gt 0 ⟪η, b j⟫ with h | h
    · simp [h, abs_of_nonneg h]
    · simp [h.not_ge, abs_of_neg h]
  rw [hzt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

namespace Convex

open Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {P Q : Set V}

/-- A nonempty convex set and a nonempty convex subset of its affine span disjoint from
its relative interior admit a weak separation by a functional nonconstant on the first set.

Adapted from `Mei/Analysis/Convex/Separation.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex. -/
theorem exists_separating_of_disjoint_intrinsicInterior (hP : Convex ℝ P)
    (hQ : Convex ℝ Q) (hneP : P.Nonempty) (hneQ : Q.Nonempty)
    (hPQ : Q ⊆ affineSpan ℝ P) (hdisj : Disjoint (intrinsicInterior ℝ P) Q) :
    ∃ (l : V →L[ℝ] ℝ) (c : ℝ),
      l.toLinearMap.comp (vectorSpan ℝ P).subtype ≠ 0 ∧
        (∀ x ∈ P, l x ≤ c) ∧ ∀ y ∈ Q, c ≤ l y := by
  classical
  obtain ⟨q, hq⟩ := hneP
  let A := affineSpan ℝ P
  let qA : A := ⟨q, subset_affineSpan ℝ P hq⟩
  let : Nonempty A := ⟨qA⟩
  let e := AffineIsometryEquiv.vaddConst ℝ qA
  let a : A.direction →ᵃ[ℝ] V := A.subtype.comp e.toAffineEquiv.toAffineMap
  have ha_coe (v : A.direction) : a v = (e v : V) := by
    simp only [a, AffineMap.comp_apply, AffineSubspace.subtype_apply,
      AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv]
  have ha (v : A.direction) : a v = (v : V) + q := by
    simpa [e, qA, vadd_eq_add] using ha_coe v
  -- In these coordinates the relative interior is the ordinary interior.
  have hpreimage (s : Set V) : a ⁻¹' s = e.toHomeomorph ⁻¹' ((↑) ⁻¹' s : Set A) := by
    ext v
    simp only [mem_preimage, ha_coe, AffineIsometryEquiv.coe_toHomeomorph]
  have hint : interior (a ⁻¹' P) = a ⁻¹' intrinsicInterior ℝ P := by
    rw [hpreimage, ← e.toHomeomorph.preimage_interior, hpreimage]
    congr 1
    ext x
    simp only [A, mem_preimage, mem_intrinsicInterior, Subtype.coe_inj, exists_eq_right]
  have hne_preimage {s : Set V} (hs : s ⊆ A) (hne : s.Nonempty) : (a ⁻¹' s).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨x - q, A.vsub_mem_direction (hs hx) qA.property⟩, ?_⟩
    simpa only [mem_preimage, ha, sub_add_cancel] using hx
  obtain ⟨f, c, hf, hfP, hfQ⟩ := geometric_hahn_banach_of_nonempty_interior
    (hP.affine_preimage a) (hQ.affine_preimage a) (hint.symm ▸ hdisj.preimage a)
    (hint.symm ▸ hne_preimage TauCeti.intrinsicInterior_subset_affineSpan
      (Set.Nonempty.intrinsicInterior hP ⟨q, hq⟩)) (hne_preimage hPQ hneQ)
  -- Extend the linear functional, absorbing the coordinate origin into the cutoff.
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_extend
  let l : V →L[ℝ] ℝ := ⟨g, g.continuous_of_finiteDimensional⟩
  have hl (v : A.direction) : l v = f v := DFunLike.congr_fun hg v
  refine ⟨l, c + l q, ?_, ?_, ?_⟩
  · intro hz
    apply hf
    ext v
    have hv : (v : V) ∈ vectorSpan ℝ P := by
      simpa only [A, direction_affineSpan] using v.property
    have he := DFunLike.congr_fun hz ⟨v, hv⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply,
      ContinuousLinearMap.coe_coe, zero_apply, hl] using he
  · intro x hx
    let v : A.direction := ⟨x - q, A.vsub_mem_direction (subset_affineSpan ℝ P hx) qA.property⟩
    have hv : v ∈ a ⁻¹' P := by simpa only [mem_preimage, ha, v, sub_add_cancel] using hx
    simpa only [← hl, v, map_sub, sub_le_iff_le_add] using hfP v hv
  · intro x hx
    let v : A.direction := ⟨x - q, A.vsub_mem_direction (hPQ hx) qA.property⟩
    have hv : v ∈ a ⁻¹' Q := by simpa only [mem_preimage, ha, v, sub_add_cancel] using hx
    simpa only [← hl, v, map_sub, le_sub_iff_add_le] using hfQ v hv

end Convex

/-- **A theorem of the alternative for convex sets** (Fan–Glicksberg–Hoffman). If a nonempty
convex set `S` of vectors `κ → ℝ`, with `κ` finite, contains no vector whose coordinates are all
negative, then some weights `w j ≥ 0`, not all zero, make `∑ j, w j * p j` nonnegative on `S`. -/
theorem Convex.exists_nonneg_weights_of_forall_exists_nonneg {κ : Type*} [Fintype κ]
    {S : Set (κ → ℝ)} (hS : Convex ℝ S) (hne : S.Nonempty) (hN : ∀ p ∈ S, ∃ j, 0 ≤ p j) :
    ∃ w : κ → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < ∑ j, w j ∧ ∀ p ∈ S, 0 ≤ ∑ j, w j * p j := by
  classical
  -- separate `S` from the open negative orthant
  have hdisj : Disjoint (univ.pi fun _ : κ => Iio (0 : ℝ)) S :=
    Set.disjoint_left.2 fun p hp hpS => by
      obtain ⟨j, hj⟩ := hN p hpS
      exact (Set.mem_Iio.1 (Set.mem_univ_pi.1 hp j)).not_ge hj
  obtain ⟨φ, c, hNφ, hSφ⟩ := geometric_hahn_banach_open
    (convex_pi fun _ _ => convex_Iio 0) (isOpen_set_pi finite_univ fun _ _ => isOpen_Iio) hS hdisj
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨j₀, -⟩ := hN p₀ hp₀
  set w : κ → ℝ := fun j => φ fun k => if j = k then 1 else 0
  have hφ (p : κ → ℝ) : φ p = ∑ j, w j * p j := by
    have h := LinearMap.pi_apply_eq_sum_univ φ.toLinearMap p
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe, mul_comm (p _)] at h
    exact h
  -- the values of the separator at the points `-s - t eⱼ` of the orthant, `s > 0`, `t ≥ 0`
  have hneg (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (j : κ) : -(s * ∑ k, w k) - t * w j < c := by
    have h := hNφ (fun k => -s - if j = k then t else 0) (Set.mem_univ_pi.2 fun k => by
      rw [Set.mem_Iio]
      split_ifs <;> linarith)
    simpa only [hφ, mul_sub, mul_neg, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, mul_comm s, mul_comm t] using h
  have hw (j : κ) : 0 ≤ w j := by
    by_contra! hj
    have h := hneg 1 (|c + ∑ k, w k| / -w j) one_pos (div_nonneg (abs_nonneg _) (by linarith)) j
    rw [div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hj.ne, mul_neg_one] at h
    linarith [le_abs_self (c + ∑ k, w k)]
  have hσ : 0 < ∑ j, w j := by
    refine (Finset.sum_nonneg fun j _ => hw j).lt_of_ne fun h0 => ?_
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j).1 h0.symm
    have h := hSφ p₀ hp₀
    rw [hφ, Finset.sum_eq_zero fun j hj => by rw [hw0 j hj, zero_mul]] at h
    linarith [hneg 1 0 one_pos le_rfl j₀]
  have hc : 0 ≤ c := by
    by_contra! hc
    have h := hneg (-c / ∑ k, w k) 0 (div_pos (neg_pos.2 hc) hσ) le_rfl j₀
    rw [div_mul_cancel₀ _ hσ.ne', zero_mul, sub_zero, neg_neg] at h
    exact lt_irrefl c h
  exact ⟨w, hw, hσ, fun p hp => hc.trans ((hφ p) ▸ hSφ p hp)⟩

/-- **Separation by positive weights.** A closed convex upper set `U` of vectors `ι → ℝ`, with `ι`
finite, that is bounded below is strictly separated from every point `p ∉ U` by a functional with
positive coefficients: some weights `w i > 0` and `c` have `∑ i, w i * p i < c ≤ ∑ i, w i * v i`
for all `v ∈ U`. -/
theorem Convex.exists_pos_weights_of_isUpperSet {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
    (hU : Convex ℝ U) (hUc : IsClosed U) (hUu : IsUpperSet U) (hUb : BddBelow U) {p : ι → ℝ}
    (hp : p ∉ U) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∃ c : ℝ, ∑ i, w i * p i < c ∧ ∀ v ∈ U, c ≤ ∑ i, w i * v i := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, _, lt_add_one _, by simp⟩
  obtain ⟨m, hm⟩ := hUb
  obtain ⟨φ, u, hφp, hφU⟩ := geometric_hahn_banach_point_closed hU hUc hp
  set l : ι → ℝ := fun i ↦ φ fun j ↦ if i = j then 1 else 0
  have hφ (v : ι → ℝ) : φ v = ∑ i, l i * v i := by
    have h := LinearMap.pi_apply_eq_sum_univ φ.toLinearMap v
    simpa only [smul_eq_mul, ContinuousLinearMap.coe_coe, mul_comm (v _)] using h
  -- The coefficients are nonnegative since `U` is an upper set.
  have hl (i : ι) : 0 ≤ l i := by
    by_contra! hneg
    set t := (φ v₀ - u) / -l i
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 (hφU v₀ hv₀).le) (neg_nonneg.2 hneg.le)
    have hmem : v₀ + t • (fun j ↦ if i = j then 1 else 0 : ι → ℝ) ∈ U :=
      hUu (le_add_of_nonneg_right (smul_nonneg ht fun j ↦ by dsimp only; split_ifs <;> norm_num))
        hv₀
    have hlt := hφU _ hmem
    have htl : t * l i = u - φ v₀ := by
      simp only [t]
      field_simp [hneg.ne]
      ring
    rw [map_add, map_smul, smul_eq_mul] at hlt
    linarith
  -- Perturb the coefficients to make them positive, using the lower bound `m` on `U`.
  set M := ∑ i, m i
  set η := (u - φ p) / (|∑ i, p i - M| + 1)
  have hη : 0 < η := div_pos (sub_pos.2 hφp) (by positivity)
  have hexp (v : ι → ℝ) : ∑ i, (l i + η) * v i = φ v + η * ∑ i, v i := by
    rw [hφ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun i ↦ l i + η, fun i ↦ add_pos_of_nonneg_of_pos (hl i) hη, u + η * M, ?_,
    fun v hv ↦ ?_⟩
  · have h₁ := hexp p
    have h₂ : η * (∑ i, p i - M) < u - φ p := by
      calc η * (∑ i, p i - M) ≤ η * |∑ i, p i - M| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
        _ < η * (|∑ i, p i - M| + 1) := by gcongr; exact lt_add_one _
        _ = u - φ p := div_mul_cancel₀ _ (by positivity)
    linarith
  · have h₁ := hexp v
    have h₂ : η * M ≤ η * ∑ i, v i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm hv i) hη.le
    linarith [hφU v hv]

/-- **Non-vertical separation.** Let `C` be a closed convex subset of `E × ℝ`, for a real locally
convex space `E`. If `(x, a) ∉ C` lies above a point `(x, b)` of `C`, then some continuous affine
function `l + c` with value `a` at `x` lies above `C`. -/
theorem Convex.exists_forall_snd_le_of_notMem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C : Set (E × ℝ)} (hC : Convex ℝ C) (hCc : IsClosed C) {x : E} {a b : ℝ} (hb : (x, b) ∈ C)
    (hba : b < a) (ha : (x, a) ∉ C) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ p ∈ C, p.2 ≤ l p.1 + c) ∧ l x + c = a := by
  obtain ⟨L, u, hLC, hLa⟩ := geometric_hahn_banach_closed_point hC hCc ha
  replace hLC (p : E × ℝ) (hp : p ∈ C) : L p < L (x, a) := (hLC p hp).trans hLa
  set m : ℝ := L (0, 1)
  have hL (y : E) (t : ℝ) : L (y, t) = L (y, 0) + t * m := by
    rw [show (y, t) = (y, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]
  -- The separating hyperplane is not vertical.
  have hm : 0 < m := by
    have h := hLC _ hb
    rw [hL x b, hL x a] at h
    nlinarith
  refine ⟨-(m⁻¹ • L.comp (.inl ℝ E ℝ)), a + m⁻¹ * L (x, 0), fun ⟨y, t⟩ hp ↦ ?_, by simp⟩
  have h := hLC _ hp
  rw [hL y t, hL x a] at h
  have key : t ≤ m⁻¹ * (L (x, 0) + a * m - L (y, 0)) := by
    rw [le_inv_mul_iff₀ hm]
    linarith
  have hexp : m⁻¹ * (L (x, 0) + a * m - L (y, 0)) = -(m⁻¹ * L (y, 0)) + (a + m⁻¹ * L (x, 0)) := by
    field_simp
    ring
  simpa [hexp] using key
