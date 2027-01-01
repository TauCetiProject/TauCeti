/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Hypersurface
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.PositiveDefinite
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Subspace

/-!
# The causal type of an immersion into a Lorentzian manifold

Let `F : S → M` be a map into a manifold with a Lorentzian metric `g` of any class `C^k`,
continuous metrics included. At a point `y`, the map is *spacelike*, *timelike* or *null* according
to the causal type of the subspace `dF_y(T_y S)` of the tangent space at `F y`: all its vectors are
spacelike, it contains a timelike vector, or `g` is degenerate on it. Exactly one of these holds.
An immersion is spacelike, timelike or null when it has this type at every point. In codimension
one the null immersions are the null hypersurfaces
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface`.

Being timelike is an open condition on `y` for a `C¹` map, and being spacelike is one for a `C¹`
immersion. The metric that `g` induces on a spacelike immersed manifold is Riemannian. For an
immersion of class `C^m` it has class `C^n` for all `n ≤ k` with `n + 1 ≤ m`.

## Main definitions

In the namespace `TauCeti.Manifold.LorentzianMetric`:

* `IsSpacelikeAt`, `IsTimelikeAt`, `IsNullAt`: the causal type of a map at a point.
* `IsSpacelikeImmersion`, `IsTimelikeImmersion`, `IsNullImmersion`: immersions of one causal type.
* `IsSpacelikeImmersion.inducedRiemannianMetric`: the Riemannian metric induced on a spacelike
  immersed manifold.

## Main results

* `isSpacelikeAt_or_isTimelikeAt_or_isNullAt`, `IsSpacelikeAt.not_isTimelikeAt`,
  `IsSpacelikeAt.not_isNullAt` and `IsTimelikeAt.not_isNullAt`: the trichotomy.
* `isNullAt_iff`: a map is null where its tangent image contains a null vector and no timelike one.
* `isSpacelikeAt_iff_exists_isTimelike`: a map is spacelike where it has a timelike normal vector.
* `IsTimelikeAt.eventually`, `IsSpacelikeAt.eventually`: the two open conditions.
* `isNullHypersurface_iff_isNullImmersion`: null hypersurfaces are the null immersions of
  codimension one.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on causal
  character.
-/

public section

noncomputable section

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : LorentzianMetric I M k) (F : S → M) (y : S)

/-! ### The causal type at a point -/

variable (J) in
/-- A map `F : S → M` is **spacelike at `y`** for a Lorentzian metric when all vectors of
`dF_y(T_y S)` are spacelike. -/
def IsSpacelikeAt : Prop :=
  ∀ v ∈ (mfderiv J I F y).range, (g (F y)).toBilinForm.IsSpacelike v

variable (J) in
/-- A map `F : S → M` is **timelike at `y`** for a Lorentzian metric when `dF_y(T_y S)` contains a
timelike vector. -/
def IsTimelikeAt : Prop :=
  ∃ v ∈ (mfderiv J I F y).range, (g (F y)).toBilinForm.IsTimelike v

variable (J) in
/-- A map `F : S → M` is **null at `y`** for a Lorentzian metric when the metric is degenerate on
`dF_y(T_y S)`. -/
def IsNullAt : Prop :=
  ¬ ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).Nondegenerate

variable {g F y}

/-- A map is spacelike at `y` when all vectors of `dF_y(T_y S)` are spacelike. -/
theorem isSpacelikeAt_iff_forall_mem_range :
    g.IsSpacelikeAt J F y ↔
      ∀ v ∈ (mfderiv J I F y).range, (g (F y)).toBilinForm.IsSpacelike v :=
  Iff.rfl

/-- A map is timelike at `y` when `dF_y(T_y S)` contains a timelike vector. -/
theorem isTimelikeAt_iff_exists_mem_range :
    g.IsTimelikeAt J F y ↔
      ∃ v ∈ (mfderiv J I F y).range, (g (F y)).toBilinForm.IsTimelike v :=
  Iff.rfl

/-- A map is spacelike at `y` when `dF_y` takes spacelike values. -/
theorem isSpacelikeAt_iff :
    g.IsSpacelikeAt J F y ↔
      ∀ v : TangentSpace J y, (g (F y)).toBilinForm.IsSpacelike (mfderiv J I F y v) :=
  forall_mem_range

/-- A map is timelike at `y` when `dF_y` takes a timelike value. -/
theorem isTimelikeAt_iff :
    g.IsTimelikeAt J F y ↔
      ∃ v : TangentSpace J y, (g (F y)).toBilinForm.IsTimelike (mfderiv J I F y v) :=
  exists_range_iff

/-- A map is null at `y` when the metric is degenerate on `dF_y(T_y S)`. -/
theorem isNullAt_iff_not_nondegenerate :
    g.IsNullAt J F y ↔
      ¬ ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).Nondegenerate :=
  Iff.rfl

/-- A map is null at `y` exactly when `dF_y(T_y S)` contains a null vector and no timelike
vector. -/
theorem isNullAt_iff :
    g.IsNullAt J F y ↔
      (∃ v ∈ (mfderiv J I F y).range, (g (F y)).toBilinForm.IsNull v) ∧
        ∀ v ∈ (mfderiv J I F y).range, ¬ (g (F y)).toBilinForm.IsTimelike v :=
  (g.isLorentzian (F y)).not_restrict_nondegenerate_iff

/-- A map is not null at a point exactly when it is spacelike or timelike there. -/
theorem not_isNullAt_iff : ¬ g.IsNullAt J F y ↔ g.IsSpacelikeAt J F y ∨ g.IsTimelikeAt J F y :=
  not_not.trans (g.isLorentzian (F y)).restrict_nondegenerate_iff

/-- **The causal trichotomy.** At every point a map is spacelike, timelike or null. -/
theorem isSpacelikeAt_or_isTimelikeAt_or_isNullAt :
    g.IsSpacelikeAt J F y ∨ g.IsTimelikeAt J F y ∨ g.IsNullAt J F y := by
  rw [← or_assoc, ← not_isNullAt_iff]
  exact (em _).symm

/-- A map is not both spacelike and timelike at a point. -/
theorem IsSpacelikeAt.not_isTimelikeAt (h : g.IsSpacelikeAt J F y) : ¬ g.IsTimelikeAt J F y :=
  fun ⟨v, hv, hvt⟩ ↦ hvt.not_isSpacelike (h v hv)

/-- A map is not both spacelike and null at a point. -/
theorem IsSpacelikeAt.not_isNullAt (h : g.IsSpacelikeAt J F y) : ¬ g.IsNullAt J F y :=
  not_isNullAt_iff.2 (.inl h)

/-- A map is not both timelike and null at a point. -/
theorem IsTimelikeAt.not_isNullAt (h : g.IsTimelikeAt J F y) : ¬ g.IsNullAt J F y :=
  not_isNullAt_iff.2 (.inr h)

/-- A map is timelike at `y` exactly when the metric restricts to a Lorentzian form on
`dF_y(T_y S)`. -/
theorem isTimelikeAt_iff_isLorentzian_restrict :
    g.IsTimelikeAt J F y ↔
      ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).IsLorentzian :=
  (g.isLorentzian (F y)).isLorentzian_restrict_iff.symm

/-- **A map is spacelike exactly where it has a timelike normal vector.** -/
theorem isSpacelikeAt_iff_exists_isTimelike :
    g.IsSpacelikeAt J F y ↔
      ∃ n ∈ g.val.orthogonalNormalSpace J F y, (g (F y)).toBilinForm.IsTimelike n := by
  rw [ContMDiffNondegenerateMetric.orthogonalNormalSpace_def, val_apply]
  exact (g.isLorentzian (F y)).exists_isTimelike_orthogonal_iff.symm

/-! ### The induced form of a spacelike map -/

/-- The form induced by a spacelike map with injective differential is positive definite. -/
theorem IsSpacelikeAt.inducedForm_pos (h : g.IsSpacelikeAt J F y)
    (hinj : Injective (mfderiv J I F y)) {v : TangentSpace J y} (hv : v ≠ 0) :
    0 < g.val.inducedForm J F y v v := by
  rw [ContMDiffNondegenerateMetric.inducedForm_apply, val_apply]
  exact (LinearMap.BilinForm.isSpacelike_iff.1 (isSpacelikeAt_iff.1 h v)).resolve_right
    ((map_ne_zero_iff _ hinj).2 hv)

/-- The form induced by a spacelike map with injective differential is nondegenerate. -/
theorem IsSpacelikeAt.nondegenerate_inducedForm (h : g.IsSpacelikeAt J F y)
    (hinj : Injective (mfderiv J I F y)) : (g.val.inducedForm J F y).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_of_anisotropic _ <|
    (LinearMap.BilinForm.anisotropic_toQuadraticMap_iff _).2 fun _ hv ↦
      not_not.1 fun hv0 ↦ (h.inducedForm_pos hinj hv0).ne' hv

/-- The form induced by a spacelike map with injective differential is invertible as a map into the
continuous dual. -/
theorem IsSpacelikeAt.isInvertible_inducedFormL (h : g.IsSpacelikeAt J F y)
    (hinj : Injective (mfderiv J I F y)) : (g.val.inducedFormL J F y).IsInvertible :=
  have : FiniteDimensional ℝ E := (g.isLorentzian (F y)).finiteDimensional
  ContMDiffNondegenerateMetric.isInvertible_inducedFormL_of_nondegenerate
    (h.nondegenerate_inducedForm hinj)

/-! ### Open conditions -/

section Open

variable [IsManifold J 1 S]

/-- **Being timelike is an open condition** for a `C¹` map and a continuous metric. -/
theorem IsTimelikeAt.eventually (h : g.IsTimelikeAt J F y) (hF : ContMDiffAt J I 1 F y) :
    ∀ᶠ z in 𝓝 y, g.IsTimelikeAt J F z := by
  obtain ⟨v, hv⟩ := isTimelikeAt_iff.1 h
  -- Extend `v` to a continuous vector field on `S`, and take its image under `dF`.
  have hV := (hF.mfderiv_apply_sectionAlong (b := id) (n := 0)
    (FiberBundle.contMDiffAt_extend J E' v) (by simp)).continuousAt
  filter_upwards [hV.preimage_mem_nhds (g.isOpen_setOf_isTimelike.mem_nhds
    (by simpa only [mem_ofPred_eq, id_eq, FiberBundle.extend_apply_self] using hv))] with z hz
  exact isTimelikeAt_iff.2 ⟨_, hz⟩

/-- **Being spacelike is an open condition** at a point where the differential is injective, for a
`C¹` map and a continuous metric. -/
theorem IsSpacelikeAt.eventually (h : g.IsSpacelikeAt J F y) (hF : ContMDiffAt J I 1 F y)
    (hinj : Injective (mfderiv J I F y)) : ∀ᶠ z in 𝓝 y, g.IsSpacelikeAt J F z := by
  obtain ⟨n, hn, hnt⟩ := isSpacelikeAt_iff_exists_isTimelike.1 h
  -- Extend the timelike normal vector `n` to a continuous normal field near `y`.
  obtain ⟨ν, rfl, hν, hνn⟩ :=
    g.val.exists_contMDiffAt_eventually_mem_orthogonalNormalSpace J F (n := 0) hF bot_le
      (by simp) (h.isInvertible_inducedFormL hinj) hn
  filter_upwards [hνn,
    hν.continuousAt.preimage_mem_nhds (g.isOpen_setOf_isTimelike.mem_nhds hnt)] with z hz hzt
  exact isSpacelikeAt_iff_exists_isTimelike.2 ⟨ν z, hz, hzt⟩

/-- The points at which a `C¹` map is timelike form an open set. -/
theorem isOpen_setOf_isTimelikeAt (hF : ContMDiff J I 1 F) :
    IsOpen {y | g.IsTimelikeAt J F y} :=
  isOpen_iff_mem_nhds.2 fun y hy ↦ hy.eventually (hF y)

/-- The points at which a `C¹` immersion is spacelike form an open set. -/
theorem isOpen_setOf_isSpacelikeAt (hF : Manifold.IsImmersion J I 1 F) :
    IsOpen {y | g.IsSpacelikeAt J F y} :=
  isOpen_iff_mem_nhds.2 fun y hy ↦
    hy.eventually (hF.contMDiff y) (hF.mfderiv_injective one_ne_zero y)

end Open

/-! ### Immersions of one causal type -/

variable (J g F) in
/-- A **spacelike immersion** into a Lorentzian manifold: a `C¹` immersion that is spacelike at
every point. -/
structure IsSpacelikeImmersion : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- All vectors of every tangent image are spacelike. -/
  isSpacelikeAt (y : S) : g.IsSpacelikeAt J F y

variable (J g F) in
/-- A **timelike immersion** into a Lorentzian manifold: a `C¹` immersion that is timelike at every
point. -/
structure IsTimelikeImmersion : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- Every tangent image contains a timelike vector. -/
  isTimelikeAt (y : S) : g.IsTimelikeAt J F y

variable (J g F) in
/-- A **null immersion** into a Lorentzian manifold: a `C¹` immersion that is null at every
point. -/
structure IsNullImmersion : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- The metric is degenerate on every tangent image. -/
  isNullAt (y : S) : g.IsNullAt J F y

/-- **Null hypersurfaces** of a Lorentzian manifold are the null immersions of codimension one. -/
theorem isNullHypersurface_iff_isNullImmersion :
    g.val.IsNullHypersurface J F ↔
      g.IsNullImmersion J F ∧ finrank ℝ E' + 1 = finrank ℝ E :=
  ⟨fun h ↦ ⟨⟨h.isImmersion, fun y ↦ by
      simpa only [isNullAt_iff_not_nondegenerate, val_apply] using h.not_nondegenerate y⟩,
      h.finrank_add_one⟩,
    fun h ↦ ⟨h.1.isImmersion, h.2, fun y ↦ by
      simpa only [isNullAt_iff_not_nondegenerate, val_apply] using h.1.isNullAt y⟩⟩

/-! ### The induced Riemannian metric -/

namespace IsSpacelikeImmersion

/-- The differential of a spacelike immersion is injective. -/
theorem mfderiv_injective (hF : g.IsSpacelikeImmersion J F) (y : S) :
    Injective (mfderiv J I F y) :=
  hF.isImmersion.mfderiv_injective one_ne_zero y

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ S] {m n : ℕ∞ω}

/-- **The induced Riemannian metric** of a spacelike immersion of class `C^m` for a Lorentzian
metric of class `C^k`. It has class `C^n` for every `n ≤ k` with `n + 1 ≤ m`. -/
def inducedRiemannianMetric (hF : g.IsSpacelikeImmersion J F) (hFm : ContMDiff J I m F)
    (hnk : n ≤ k) (hnm : n + 1 ≤ m) :
    ContMDiffRiemannianMetric J n E' (TangentSpace J : S → Type _) :=
  ContMDiffNondegenerateMetric.toContMDiffRiemannianMetric
    (g.val.inducedMetric J F hFm hnk hnm fun y ↦
      (hF.isSpacelikeAt y).nondegenerate_inducedForm (hF.mfderiv_injective y))
    fun y v hv ↦ by
      simpa using (hF.isSpacelikeAt y).inducedForm_pos (hF.mfderiv_injective y) hv

/-- The induced Riemannian metric pairs two tangent vectors as `g` pairs their images. -/
@[simp]
theorem inducedRiemannianMetric_inner (hF : g.IsSpacelikeImmersion J F)
    (hFm : ContMDiff J I m F) (hnk : n ≤ k) (hnm : n + 1 ≤ m) (y : S) (v w : TangentSpace J y) :
    (hF.inducedRiemannianMetric hFm hnk hnm).inner y v w =
      g (F y) (mfderiv J I F y v) (mfderiv J I F y w) := by
  simp [inducedRiemannianMetric]

/-- As a nondegenerate metric, the induced Riemannian metric is the metric induced by `g`. -/
@[simp]
theorem toNondegenerateMetric_inducedRiemannianMetric (hF : g.IsSpacelikeImmersion J F)
    (hFm : ContMDiff J I m F) (hnk : n ≤ k) (hnm : n + 1 ≤ m) :
    (hF.inducedRiemannianMetric hFm hnk hnm).toNondegenerateMetric =
      g.val.inducedMetric J F hFm hnk hnm fun y ↦
        (hF.isSpacelikeAt y).nondegenerate_inducedForm (hF.mfderiv_injective y) :=
  ContMDiffNondegenerateMetric.toNondegenerateMetric_toContMDiffRiemannianMetric _ _

end IsSpacelikeImmersion

end TauCeti.Manifold.LorentzianMetric
