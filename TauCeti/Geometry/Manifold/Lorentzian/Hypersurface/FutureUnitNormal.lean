/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Hypersurface.CausalType
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.UnitNormal

/-!
# The future unit normal of a spacelike hypersurface

Let `g` be a Lorentzian metric of class `C^k` on `M`, continuous metrics included, with a time
orientation `τ`, and let `F : S → M` have injective differential and codimension one. Where `F` is
spacelike, exactly one normal vector `ν` is future-directed timelike with `g(ν, ν) = -1`. This is
the *future unit normal* of `F`. It is a global field along `F`: no orientation of `S` or `M` is
needed. If `F` is of class `C^m`, then `ν` is of class `C^n` for all `n ≤ k` with `n + 1 ≤ m`.

The regularity does not depend on the timelike vector fields that represent `τ`, which are only
continuous. Near a point `y`, the vector `ν y` extends to a `C^n` normal field, which stays
future-directed timelike by continuity; dividing it by its length gives a unit normal, which is `ν`
by uniqueness.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.futureUnitNormal`: the future unit normal.

## Main results

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `existsUnique_isFutureTimelike_normal`: existence and uniqueness of the future unit normal at a
  point.
* `futureUnitNormal_mem`, `isFutureTimelike_futureUnitNormal`, `apply_futureUnitNormal_self`,
  `eq_futureUnitNormal`: its characterization.
* `futureUnitNormal_neg`: the opposite time orientation has the opposite unit normal.
* `contMDiffAt_futureUnitNormal`, `contMDiff_futureUnitNormal`: regularity.
* `isNormalOn_futureUnitNormal`: it is a global normal of a spacelike hypersurface.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 4 (semi-Riemannian
  hypersurfaces) and Chapter 5, the section on timecones and time orientations.
-/

public section

noncomputable section

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} (τ : g.TimeOrientation) (F : S → M) (y : S)

open scoped Classical in
variable (J) in
/-- The **future unit normal** of a map `F : S → M` at `y`, for a time orientation of a Lorentzian
metric `g`: a normal vector `ν` that is future-directed timelike with `g(ν, ν) = -1`. Such a vector
exists exactly when `F` is spacelike at `y`, and the value is `0` otherwise. In codimension one,
where `dF_y` is injective, it is unique, by `eq_futureUnitNormal`. -/
def futureUnitNormal : TangentSpace I (F y) :=
  if h : ∃ n ∈ g.val.orthogonalNormalSpace J F y, τ.IsFutureTimelike n ∧ g (F y) n n = -1 then
    h.choose
  else 0

variable {F y}

/-- A map has a future-directed timelike normal vector of square `-1` where it is spacelike. -/
theorem _root_.TauCeti.Manifold.LorentzianMetric.IsSpacelikeAt.exists_isFutureTimelike_normal
    (h : g.IsSpacelikeAt J F y) :
    ∃ n ∈ g.val.orthogonalNormalSpace J F y, τ.IsFutureTimelike n ∧ g (F y) n n = -1 := by
  obtain ⟨t, ht⟩ := τ.exists_isFutureTimelike (F y)
  obtain ⟨n, hn, hnt, hnn⟩ :=
    (g.isLorentzian (F y)).exists_mem_orthogonal_mem_timeCone_apply_self
      (isSpacelikeAt_iff_forall_mem_range.1 h) ht.isTimelike
  rw [← setOf_isFutureTimelike_eq_timeCone ht] at hnt
  refine ⟨n, ?_, hnt, by simpa using hnn⟩
  rwa [ContMDiffNondegenerateMetric.orthogonalNormalSpace_def, val_apply]

/-- The future unit normal is normal. -/
theorem futureUnitNormal_mem :
    τ.futureUnitNormal J F y ∈ g.val.orthogonalNormalSpace J F y := by
  rw [futureUnitNormal]
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

/-- The future unit normal of a spacelike map is future-directed timelike. -/
theorem isFutureTimelike_futureUnitNormal (h : g.IsSpacelikeAt J F y) :
    τ.IsFutureTimelike (τ.futureUnitNormal J F y) := by
  have h' := h.exists_isFutureTimelike_normal τ
  rw [futureUnitNormal, dite_eq_left h']
  exact h'.choose_spec.2.1

/-- The future unit normal of a spacelike map has square `-1`. -/
theorem apply_futureUnitNormal_self (h : g.IsSpacelikeAt J F y) :
    g (F y) (τ.futureUnitNormal J F y) (τ.futureUnitNormal J F y) = -1 := by
  have h' := h.exists_isFutureTimelike_normal τ
  rw [futureUnitNormal, dite_eq_left h']
  exact h'.choose_spec.2.2

/-- The future unit normal is orthogonal to the tangent image. -/
@[simp]
theorem apply_futureUnitNormal_mfderiv (v : TangentSpace J y) :
    g (F y) (τ.futureUnitNormal J F y) (mfderiv J I F y v) = 0 := by
  simpa using ContMDiffNondegenerateMetric.mem_orthogonalNormalSpace_iff.1
    (τ.futureUnitNormal_mem (J := J) (F := F) (y := y)) v

/-- The future unit normal is `0` where the map is not spacelike. -/
theorem futureUnitNormal_of_not_isSpacelikeAt (h : ¬ g.IsSpacelikeAt J F y) :
    τ.futureUnitNormal J F y = 0 := by
  rw [futureUnitNormal, dite_eq_right]
  exact fun ⟨n, hn, hnt, _⟩ ↦ h (isSpacelikeAt_iff_exists_isTimelike.2 ⟨n, hn, hnt.isTimelike⟩)

/-- The future unit normal is `0` exactly where the map is not spacelike. -/
@[simp]
theorem futureUnitNormal_eq_zero_iff :
    τ.futureUnitNormal J F y = 0 ↔ ¬ g.IsSpacelikeAt J F y :=
  ⟨fun h0 h ↦ (τ.isFutureTimelike_futureUnitNormal h).ne_zero h0,
    τ.futureUnitNormal_of_not_isSpacelikeAt⟩

section Hypersurface

variable {τ}

/-- **Uniqueness of the future unit normal.** In codimension one, at a point where the differential
is injective, every future-directed timelike normal vector of square `-1` is the future unit
normal. -/
theorem eq_futureUnitNormal (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hinj : Injective (mfderiv J I F y)) {n : TangentSpace I (F y)}
    (hn : n ∈ g.val.orthogonalNormalSpace J F y) (hnt : τ.IsFutureTimelike n)
    (hnn : g (F y) n n = -1) : n = τ.futureUnitNormal J F y := by
  have h : g.IsSpacelikeAt J F y :=
    isSpacelikeAt_iff_exists_isTimelike.2 ⟨n, hn, hnt.isTimelike⟩
  have hν := τ.futureUnitNormal_mem (J := J) (F := F) (y := y)
  rw [ContMDiffNondegenerateMetric.orthogonalNormalSpace_def, val_apply] at hn hν
  refine (g.isLorentzian (F y)).eq_of_mem_orthogonal_of_apply_neg
    (finrank_range_mfderiv_add_one hinj hdim) hn hν ?_ ?_ ?_
  · simpa using hnn
  · simpa using τ.apply_futureUnitNormal_self h
  · simpa using hnt.isFutureCausal.apply_neg (τ.isFutureTimelike_futureUnitNormal h)

variable (τ) in
/-- **The future unit normal of a spacelike hypersurface**: in codimension one, at a point where the
map is spacelike with injective differential, exactly one normal vector is future-directed timelike
of square `-1`. -/
theorem existsUnique_isFutureTimelike_normal (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hinj : Injective (mfderiv J I F y)) (h : g.IsSpacelikeAt J F y) :
    ∃! n, n ∈ g.val.orthogonalNormalSpace J F y ∧ τ.IsFutureTimelike n ∧ g (F y) n n = -1 :=
  ⟨τ.futureUnitNormal J F y, ⟨τ.futureUnitNormal_mem, τ.isFutureTimelike_futureUnitNormal h,
    τ.apply_futureUnitNormal_self h⟩, fun _ hn ↦ eq_futureUnitNormal hdim hinj hn.1 hn.2.1 hn.2.2⟩

variable (τ) in
/-- The future unit normal for the opposite time orientation is the opposite vector. -/
theorem futureUnitNormal_neg (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hinj : Injective (mfderiv J I F y)) :
    (-τ).futureUnitNormal J F y = -τ.futureUnitNormal J F y := by
  by_cases h : g.IsSpacelikeAt J F y
  · refine (eq_futureUnitNormal hdim hinj (neg_mem τ.futureUnitNormal_mem) ?_ ?_).symm
    · rw [isFutureTimelike_neg_iff, neg_neg]
      exact τ.isFutureTimelike_futureUnitNormal h
    · simpa using τ.apply_futureUnitNormal_self h
  · rw [futureUnitNormal_of_not_isSpacelikeAt _ h, futureUnitNormal_of_not_isSpacelikeAt _ h,
      neg_zero]

/-! ### Regularity -/

variable [IsManifold J 1 S] {m n : ℕ∞ω}

variable (τ) in
/-- **Regularity of the future unit normal.** In codimension one, at a point where the map is `C^m`
and spacelike with injective differential, the future unit normal is a `C^n` field along the map,
for a metric of class `C^k`, `n ≤ k` and `n + 1 ≤ m`. -/
theorem contMDiffAt_futureUnitNormal (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hF : ContMDiffAt J I m F y) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hinj : Injective (mfderiv J I F y)) (h : g.IsSpacelikeAt J F y) :
    ContMDiffAt J I.tangent n (fun z ↦ TotalSpace.mk' E (F z) (τ.futureUnitNormal J F z)) y := by
  have h1m : 1 ≤ m := le_add_self.trans hnm
  -- A `C^n` normal field `V` near `y` whose value at `y` is the future unit normal.
  obtain ⟨V, hVy, hV, hVn⟩ :=
    g.val.exists_contMDiffAt_eventually_mem_orthogonalNormalSpace J F hF hnk hnm
      (h.isInvertible_inducedFormL hinj) τ.futureUnitNormal_mem
  have hVt : ∀ᶠ z in 𝓝 y, τ.IsFutureTimelike (V z) :=
    hV.continuousAt.eventually_mem (τ.isOpen_setOf_isFutureTimelike.mem_nhds
      (by simpa only [mem_ofPred_eq, hVy] using τ.isFutureTimelike_futureUnitNormal h))
  have hq : ContMDiffAt J 𝓘(ℝ) n (fun z ↦ g (F z) (V z) (V z)) y := by
    have hgF := ((g.val.contMDiff.of_le hnk) (F y)).comp y (hF.of_le (le_self_add.trans hnm))
    simpa using (contMDiffAt_totalSpace_iff.1 (ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hgF hV hV)).2
  have hc : ContMDiffAt J 𝓘(ℝ) n (fun z ↦ (√(-g (F z) (V z) (V z)))⁻¹) y := by
    have hqy : -g (F y) (V y) (V y) = 1 := by
      rw [hVy, τ.apply_futureUnitNormal_self h, neg_neg]
    have hr : ContDiffAt ℝ n (fun t : ℝ ↦ (√t)⁻¹) (-g (F y) (V y) (V y)) := by
      rw [hqy]
      exact (Real.contDiffAt_sqrt one_ne_zero).inv (by simp)
    exact hr.contMDiffAt.comp (f := fun z ↦ -g (F z) (V z) (V z)) y hq.neg
  -- By uniqueness, the future unit normal is the field `V` divided by its length.
  refine (hc.smul_totalSpace hV).congr_of_eventuallyEq ?_
  filter_upwards [hVn, hVt,
    ContMDiffNondegenerateMetric.eventually_isInvertible_inducedFormL (hF.of_le h1m)
      (h.isInvertible_inducedFormL hinj)] with z hzn hzt hzi
  have hs : 0 < (√(-g (F z) (V z) (V z)))⁻¹ := by
    simpa using LinearMap.BilinForm.isTimelike_iff.1 hzt.isTimelike
  refine congrArg (TotalSpace.mk' E (F z)) (eq_futureUnitNormal hdim
    (ContMDiffNondegenerateMetric.injective_mfderiv_of_isInvertible_inducedFormL hzi)
    (Submodule.smul_mem _ _ hzn) (hzt.smul hs) ?_).symm
  simpa using hzt.isTimelike.apply_inv_sqrt_smul_self

variable (τ) in
/-- The future unit normal of a spacelike hypersurface of class `C^m` is a `C^n` field along it, for
a metric of class `C^k`, `n ≤ k` and `n + 1 ≤ m`. -/
theorem contMDiff_futureUnitNormal (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hF : g.IsSpacelikeImmersion J F) (hFm : ContMDiff J I m F) (hnk : n ≤ k) (hnm : n + 1 ≤ m) :
    ContMDiff J I.tangent n (fun z ↦ TotalSpace.mk' E (F z) (τ.futureUnitNormal J F z)) :=
  fun y ↦ τ.contMDiffAt_futureUnitNormal hdim (hFm y) hnk hnm (hF.injective_mfderiv y)
    (hF.isSpacelikeAt y)

variable (τ) in
/-- The future unit normal is a global normal of a spacelike hypersurface. -/
theorem isNormalOn_futureUnitNormal (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hF : g.IsSpacelikeImmersion J F) :
    g.val.IsNormalOn J F (τ.futureUnitNormal J F) univ where
  continuousOn := (τ.contMDiff_futureUnitNormal hdim hF hF.isImmersion.contMDiff bot_le
    (by simp)).continuous.continuousOn
  ne_zero y _ := (τ.isFutureTimelike_futureUnitNormal (hF.isSpacelikeAt y)).ne_zero
  apply_mfderiv y _ v := by simp

end Hypersurface

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
