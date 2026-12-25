/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Disc
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.HalfLine
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# The radial collar of a closed disc bundle

Let `V → B` be a `C^n` real Riemannian vector bundle over a boundaryless manifold, `n ≥ 1`, and
let `r : B → ℝ` be a positive `C^n` radius. The closed disc bundle
`D_r = {v | ‖v‖ ≤ r (π v)}` is a manifold with boundary whose boundary is the sphere bundle
`‖v‖ = r (π v)` (`TauCeti.discBundleChartedSpace`, `TauCeti.boundary_discBundle`). This file
builds its *radial collar* `TauCeti.SmoothCollar.discBundle`, the smooth collar

`(v, t) ↦ (1 - t) • v`, for `v` in the boundary sphere bundle and `t ∈ [0, 1)`,

which moves each boundary vector towards the zero section along its own fibre. Its image is the
disc bundle with the zero section removed (`TauCeti.SmoothCollar.range_discBundle`). On that image
the collar depth is `1 - ‖v‖ / r (π v)` (`TauCeti.SmoothCollar.depth_discBundle`) and the collar
retraction is the radial projection `v ↦ (r (π v) / ‖v‖) • v` onto the sphere bundle
(`TauCeti.SmoothCollar.coe_retraction_discBundle`). Both the collar and its inverse keep the base
point.

A collar is what the gluing constructions along the boundary consume: with the radial collar, a
disc bundle can be glued along its sphere bundle, for instance to another disc bundle or to the
complement of a tubular neighbourhood. For the trivial line bundle over a point with radius one
the disc bundle is the interval `[-1, 1]`, and the collar contracts each endpoint linearly towards
the midpoint.

## Main definitions

* `TauCeti.SmoothCollar.discBundle`: the radial collar of a positive-radius closed disc bundle.

## Main results

* `TauCeti.SmoothCollar.coe_discBundle_apply`: the collar sends `(v, t)` to `(1 - t) • v` in the
  same fibre.
* `TauCeti.SmoothCollar.norm_discBundle_apply`: the vector at depth `t` over `b` has length
  `(1 - t) r b`.
* `TauCeti.SmoothCollar.range_discBundle`: the image of the collar is the set of nonzero vectors of
  the disc bundle.
* `TauCeti.SmoothCollar.depth_discBundle`, `TauCeti.SmoothCollar.coe_retraction_discBundle`: the
  depth and the retraction of the collar.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §5 (disc bundles) and §6 (collars).
-/

public section

noncomputable section

open Bundle Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {B : Type*} {V : B → Type*} {F : Type*}
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {n : ℕ∞ω} [IsManifold I n B] [ContMDiffVectorBundle n F V I]
  [IsContMDiffRiemannianBundle I n F V]
  {r : B → ℝ} {d : ℕ}

local notation "Dr" => {p : TotalSpace F V // ‖p.snd‖ ≤ r p.proj}
local notation "T" => normalIioOpens 1

/-! ### The radial collar map -/

/-- The depth coordinate of a point of `normalIioOpens 1` lies in `[0, 1)`. -/
private theorem depth_mem_Ico (t : T) : (t : EuclideanHalfSpace 1).val 0 ∈ Ico (0 : ℝ) 1 :=
  ⟨(t : EuclideanHalfSpace 1).property, mem_normalIioOpens.1 t.property⟩

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] in
/-- Scaling a vector of the closed disc bundle by `s ∈ [0, 1]` keeps it in the disc bundle. -/
private theorem norm_smul_le_of_mem_discBundle (q : Dr) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖s • q.val.snd‖ ≤ r q.val.proj := by
  rw [norm_smul, Real.norm_of_nonneg hs0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans q.property

variable (hr : ContMDiff I 𝓘(ℝ) n r) (hn : 1 ≤ n) (hrpos : ∀ b, 0 < r b)
  (hdim : Module.finrank ℝ (E × F) = d + 1)

local notation "CS" => discBundleChartedSpace (F := F) (V := V) hr hn hrpos hdim
local notation "BDr" => Set.Elem (ModelWithCorners.boundary (I := 𝓡∂ (d + 1)) Dr)

/-- A boundary point of the closed disc bundle has length equal to the radius. -/
private theorem norm_snd_of_mem_boundary (x : letI := CS; BDr) :
    ‖(x : Dr).val.snd‖ = r (x : Dr).val.proj := by
  let := CS
  exact (Set.ext_iff.1 (boundary_discBundle (F := F) (V := V) hr hn hrpos hdim) _).1 x.property

/-- The underlying map of the radial collar: `(v, t) ↦ (1 - t) • v` in the fibre of `v`. -/
private def collarFun : letI := CS; BDr × T → Dr :=
  letI := CS
  fun p ↦ ⟨⟨(p.1 : Dr).val.proj, (1 - (p.2 : EuclideanHalfSpace 1).val 0) • (p.1 : Dr).val.snd⟩,
    norm_smul_le_of_mem_discBundle (p.1 : Dr) (sub_nonneg.2 (depth_mem_Ico p.2).2.le)
      (sub_le_self _ (depth_mem_Ico p.2).1)⟩

local notation "cF" => collarFun (F := F) (V := V) hr hn hrpos hdim

/-- The radial collar has length `(1 - t) r b` over the base point `b`. -/
private theorem norm_collarFun (p : letI := CS; BDr × T) :
    ‖(cF p).val.snd‖ = (1 - (p.2 : EuclideanHalfSpace 1).val 0) * r (p.1 : Dr).val.proj := by
  -- The fibre component of `cF p` is `(1 - t) • v`, read in the fibre over the base point of `v`.
  have h : ‖(cF p).val.snd‖ = ‖(1 - (p.2 : EuclideanHalfSpace 1).val 0) • (p.1 : Dr).val.snd‖ :=
    (rfl)
  rw [h, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (depth_mem_Ico p.2).2.le),
    norm_snd_of_mem_boundary hr hn hrpos hdim p.1]

/-- The radial collar misses the zero section. -/
private theorem collarFun_ne_zero (p : letI := CS; BDr × T) : (cF p).val.snd ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_collarFun]
  exact mul_ne_zero (sub_pos.2 (depth_mem_Ico p.2).2).ne' (hrpos _).ne'

omit [IsManifold I n B] [ContMDiffVectorBundle n F V I] in
/-- At depth zero the radial collar is the inclusion of the boundary. -/
private theorem collarFun_zero (x : letI := CS; BDr) : cF (x, normalIioOpensZero one_pos) = x := by
  apply Subtype.ext
  -- At depth zero the collar point is `(1 - 0) • v` over the base point of `v`.
  change (⟨(x : Dr).val.proj,
    (1 - ((normalIioOpensZero one_pos : T) : EuclideanHalfSpace 1).val 0) • (x : Dr).val.snd⟩ :
      TotalSpace F V) = ((x : Dr) : TotalSpace F V)
  rw [coe_normalIioOpensZero]
  simp

/-- The radial collar is `C^n`. -/
private theorem contMDiff_collarFun :
    letI := CS
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡∂ (d + 1)) n cF := by
  let := CS
  refine (contMDiff_subtypeVal_comp_discBundle_iff hr hn hrpos hdim le_rfl).1 ?_
  have hx : ContMDiff (𝓡 d) (I.prod 𝓘(ℝ, F)) n (fun x : BDr ↦ ((x : Dr) : TotalSpace F V)) :=
    (contMDiff_subtypeVal_discBundle hr hn hrpos hdim).comp contMDiff_subtypeVal_boundary
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ) n (fun t : T ↦ (t : EuclideanHalfSpace 1).val 0) :=
    EuclideanHalfSpace.contMDiff_val_zero.comp (contMDiff_subtypeVal (U := T))
  exact (contMDiff_const.sub (ht.comp contMDiff_snd)).smul_totalSpace (hx.comp contMDiff_fst)

/-! ### The inverse on the punctured disc bundle -/

variable (r) in
/-- The closed disc bundle with the zero section removed, an open subset of the disc bundle. -/
private def puncturedDiscBundle : Opens Dr :=
  ⟨{q | q.val.snd ≠ 0}, by
    have h : IsOpen {p : TotalSpace F V | ‖p.snd‖ ^ 2 ≠ (0 : ℝ)} :=
      isOpen_ne_fun (contMDiff_norm_sq_bundle I n F V).continuous continuous_const
    convert h.preimage (continuous_subtypeVal (p := fun p : TotalSpace F V ↦ ‖p.snd‖ ≤ r p.proj))
      using 1
    ext q
    simp⟩

local notation "Pr" => puncturedDiscBundle (F := F) (V := V) (I := I) (n := n) r

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] in
include hrpos in
/-- The radial projection of a nonzero vector of the disc bundle has length the radius. -/
private theorem norm_radialProj (q : Dr) (hq : q.val.snd ≠ 0) :
    ‖(r q.val.proj / ‖q.val.snd‖) • q.val.snd‖ = r q.val.proj := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrpos _).le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq)]

omit [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] in
include hrpos in
/-- The depth `1 - ‖v‖ / r` of a nonzero vector `v` of the disc bundle lies in `[0, 1)`. -/
private theorem one_sub_div_mem_Ico (q : Dr) (hq : q.val.snd ≠ 0) :
    1 - ‖q.val.snd‖ / r q.val.proj ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((div_le_one (hrpos _)).2 q.property),
    sub_lt_self _ (div_pos (norm_pos_iff.2 hq) (hrpos _))⟩

/-- The inverse of the radial collar at a nonzero vector `v` of the disc bundle: the radial
projection `(r / ‖v‖) • v` and the depth `1 - ‖v‖ / r`. -/
private def collarInvAux (q : Dr) (hq : q.val.snd ≠ 0) : letI := CS; BDr × T :=
  letI := CS
  (⟨⟨⟨q.val.proj, (r q.val.proj / ‖q.val.snd‖) • q.val.snd⟩, (norm_radialProj hrpos q hq).le⟩,
      (Set.ext_iff.1 (boundary_discBundle (F := F) (V := V) hr hn hrpos hdim) _).2
        (norm_radialProj hrpos q hq)⟩,
    ⟨normalRay (1 - ‖q.val.snd‖ / r q.val.proj), by
      rw [mem_normalIioOpens, normalRay_coe_apply_of_nonneg (one_sub_div_mem_Ico hrpos q hq).1]
      exact (one_sub_div_mem_Ico hrpos q hq).2⟩)

local notation "cI" => collarInvAux (F := F) (V := V) hr hn hrpos hdim

/-- The boundary point of the inverse is the radial projection. -/
private theorem coe_collarInvAux_fst (q : Dr) (hq : q.val.snd ≠ 0) :
    (((cI q hq).1 : Dr) : TotalSpace F V) =
      ⟨q.val.proj, (r q.val.proj / ‖q.val.snd‖) • q.val.snd⟩ :=
  (rfl)

/-- The depth of the inverse is `1 - ‖v‖ / r`. -/
private theorem collarInvAux_snd_apply_zero (q : Dr) (hq : q.val.snd ≠ 0) :
    ((cI q hq).2 : EuclideanHalfSpace 1).val 0 = 1 - ‖q.val.snd‖ / r q.val.proj :=
  normalRay_coe_apply_of_nonneg (one_sub_div_mem_Ico hrpos q hq).1

/-- The inverse of the radial collar is `C^n` on the punctured disc bundle. -/
private theorem contMDiff_collarInvAux :
    letI := CS
    ContMDiff (𝓡∂ (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) n (fun y : Pr ↦ cI y.val y.property) := by
  let := CS
  -- The total-space point, its length and its base point are `C^n` on the punctured disc bundle.
  have hg : ContMDiff (𝓡∂ (d + 1)) (I.prod 𝓘(ℝ, F)) n (fun y : Pr ↦ (y.val : TotalSpace F V)) :=
    (contMDiff_subtypeVal_discBundle hr hn hrpos hdim).comp contMDiff_subtypeVal
  have hnorm : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) n (fun y : Pr ↦ ‖(y.val : TotalSpace F V).snd‖) :=
    fun y ↦ (contMDiffAt_norm_bundle (IB := I) (n := n) (F := F) (E := V)
      (z := (y.val : TotalSpace F V)) y.property).comp y (hg y)
  have hrad : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) n (fun y : Pr ↦ r (y.val : TotalSpace F V).proj) :=
    hr.comp ((Bundle.contMDiff_proj (IB := I) (F := F) V).comp hg)
  refine ContMDiff.prodMk ?_ ((TauCeti.ContMDiff.subtypeVal_comp_iff T _).1 ?_)
  · refine contMDiff_iff_comp_subtypeVal_boundary.2
      ((contMDiff_subtypeVal_comp_discBundle_iff hr hn hrpos hdim le_rfl).1 ?_)
    exact ContMDiff.smul_totalSpace
      (fun y ↦ (hrad y).div₀ (hnorm y) (norm_ne_zero_iff.2 y.property)) hg
  · exact ContMDiff.normalRay (fun y ↦ contMDiffAt_const.sub
      ((hnorm y).div₀ (hrad y) (hrpos _).ne'))
      fun y ↦ (one_sub_div_mem_Ico hrpos y.val y.property).1

open Classical in
/-- The inverse of the radial collar, extended to the zero section by a junk value `p₀`. -/
private def collarInv (p₀ : letI := CS; BDr × T) (q : Dr) : letI := CS; BDr × T :=
  if hq : q.val.snd = 0 then p₀ else cI q hq

local notation "cJ" => collarInv (F := F) (V := V) hr hn hrpos hdim

private theorem collarInv_of_ne_zero (p₀ : letI := CS; BDr × T) {q : Dr} (hq : q.val.snd ≠ 0) :
    cJ p₀ q = cI q hq :=
  dite_eq_right_of_eq_false (eq_false hq)

/-- The inverse undoes the radial collar. -/
private theorem collarInv_collarFun (p₀ p : letI := CS; BDr × T) : cJ p₀ (cF p) = p := by
  let := CS
  have hnorm := norm_collarFun hr hn hrpos hdim p
  have ht := sub_pos.2 (depth_mem_Ico p.2).2
  have hrp := hrpos (p.1 : Dr).val.proj
  rw [collarInv_of_ne_zero hr hn hrpos hdim p₀ (collarFun_ne_zero hr hn hrpos hdim p)]
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (normalIioOpens_ext ?_)
  · rw [coe_collarInvAux_fst]
    -- The collar point is `(1 - t) • v` over the base point of `v`.
    change (⟨(p.1 : Dr).val.proj, (r (p.1 : Dr).val.proj / ‖(cF p).val.snd‖) •
        (1 - (p.2 : EuclideanHalfSpace 1).val 0) • (p.1 : Dr).val.snd⟩ : TotalSpace F V) = _
    have hc : r (p.1 : Dr).val.proj / ((1 - (p.2 : EuclideanHalfSpace 1).val 0) *
        r (p.1 : Dr).val.proj) * (1 - (p.2 : EuclideanHalfSpace 1).val 0) = 1 := by
      field_simp
    rw [hnorm, smul_smul, hc, one_smul]
  · rw [collarInvAux_snd_apply_zero, hnorm]
    -- The base point of `cF p` is that of `v`.
    change 1 - (1 - (p.2 : EuclideanHalfSpace 1).val 0) * r (p.1 : Dr).val.proj /
      r (p.1 : Dr).val.proj = (p.2 : EuclideanHalfSpace 1).val 0
    rw [mul_div_cancel_right₀ _ hrp.ne', sub_sub_cancel]

/-- The radial collar undoes the inverse on the punctured disc bundle. -/
private theorem collarFun_collarInv (p₀ : letI := CS; BDr × T) {q : Dr} (hq : q.val.snd ≠ 0) :
    cF (cJ p₀ q) = q := by
  rw [collarInv_of_ne_zero hr hn hrpos hdim p₀ hq]
  refine Subtype.ext ?_
  -- The collar point is `(1 - t) • w` for the radial projection `w` of `q`, over the base point of
  -- `q`.
  change (⟨q.val.proj, (1 - ((cI q hq).2 : EuclideanHalfSpace 1).val 0) •
    (r q.val.proj / ‖q.val.snd‖) • q.val.snd⟩ : TotalSpace F V) = q.val
  rw [collarInvAux_snd_apply_zero, sub_sub_cancel, smul_smul,
    div_mul_div_cancel₀ (hrpos _).ne', div_self (norm_ne_zero_iff.2 hq), one_smul]

/-- The radial collar as a partial diffeomorphism onto the punctured disc bundle, with inverse
extended to the zero section by `p₀`. -/
private def collarPartialDiffeomorph (p₀ : letI := CS; BDr × T) :
    letI := CS
    PartialDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) (𝓡∂ (d + 1)) (BDr × T) Dr n :=
  letI := CS
  { toFun := cF
    invFun := cJ p₀
    source := univ
    target := Pr
    map_source' := fun p _ ↦ collarFun_ne_zero hr hn hrpos hdim p
    map_target' := fun _ _ ↦ mem_univ _
    left_inv' := fun p _ ↦ collarInv_collarFun hr hn hrpos hdim p₀ p
    right_inv' := fun _ hq ↦ collarFun_collarInv hr hn hrpos hdim p₀ hq
    open_source := isOpen_univ
    open_target := (Pr).isOpen
    contMDiffOn_toFun := (contMDiff_collarFun hr hn hrpos hdim).contMDiffOn
    contMDiffOn_invFun := fun q hq ↦
      (contMDiffAt_subtype_iff (U := Pr) (x := ⟨q, hq⟩) (f := cJ p₀) |>.1
        ((contMDiff_collarInvAux hr hn hrpos hdim).congr
          (fun y ↦ collarInv_of_ne_zero hr hn hrpos hdim p₀ y.property) _)).contMDiffWithinAt }

/-! ### The radial collar -/

/-- The **radial collar** of a positive-radius closed disc bundle: the smooth collar
`(v, t) ↦ (1 - t) • v`, for `v` in the boundary sphere bundle `‖v‖ = r (π v)` and `t ∈ [0, 1)`,
which moves each boundary vector towards the zero section along its fibre. -/
def SmoothCollar.discBundle : letI := CS; SmoothCollar d n Dr :=
  letI := CS
  { toFun := cF
    isLocalDiffeomorph' := fun p ↦ isLocalDiffeomorphAt_of_eqOn
      (Φ := collarPartialDiffeomorph hr hn hrpos hdim p) (mem_univ p) fun _ _ ↦ rfl
    injective' := fun p q h ↦ by
      rw [← collarInv_collarFun hr hn hrpos hdim p p, ← collarInv_collarFun hr hn hrpos hdim p q, h]
    apply_zero' := collarFun_zero hr hn hrpos hdim }

local notation "cD" => SmoothCollar.discBundle (F := F) (V := V) hr hn hrpos hdim

/-- The radial collar sends `(v, t)` to `(1 - t) • v`, in the fibre of `v`. -/
@[simp]
theorem SmoothCollar.coe_discBundle_apply (p : letI := CS; BDr × T) :
    ((cD p : Dr) : TotalSpace F V) =
      ⟨(p.1 : Dr).val.proj, (1 - (p.2 : EuclideanHalfSpace 1).val 0) • (p.1 : Dr).val.snd⟩ :=
  (rfl)

/-- The radial collar sends depth `t` over the base point `b` to a vector of length
`(1 - t) r b`. -/
theorem SmoothCollar.norm_discBundle_apply (p : letI := CS; BDr × T) :
    ‖(cD p : Dr).val.snd‖ = (1 - (p.2 : EuclideanHalfSpace 1).val 0) * r (p.1 : Dr).val.proj :=
  norm_collarFun hr hn hrpos hdim p

/-- The radial collar sends `cI q` to `q`, for a nonzero vector `q` of the disc bundle. -/
private theorem discBundle_collarInvAux (q : Dr) (hq : q.val.snd ≠ 0) : cD (cI q hq) = q := by
  have h := collarFun_collarInv hr hn hrpos hdim (cI q hq) hq
  rwa [collarInv_of_ne_zero hr hn hrpos hdim _ hq] at h

/-- The image of the radial collar is the closed disc bundle with the zero section removed. -/
@[simp]
theorem SmoothCollar.range_discBundle : range cD = {q : Dr | q.val.snd ≠ 0} := by
  ext q
  refine ⟨?_, fun hq ↦ ⟨cI q hq, discBundle_collarInvAux hr hn hrpos hdim q hq⟩⟩
  rintro ⟨p, rfl⟩
  exact collarFun_ne_zero hr hn hrpos hdim p

/-- A point of the image of the radial collar is a nonzero vector. -/
private theorem snd_ne_zero_of_mem_opensRange (q : letI := CS; (cD).opensRange) :
    (q : Dr).val.snd ≠ 0 := by
  let := CS
  have hq : (q : Dr) ∈ range cD := by
    rw [← SmoothCollar.coe_opensRange]
    exact q.property
  rwa [SmoothCollar.range_discBundle] at hq

/-- The depth of a vector `v` in the image of the radial collar is `1 - ‖v‖ / r (π v)`. -/
theorem SmoothCollar.depth_discBundle (q : letI := CS; (cD).opensRange) :
    letI := CS
    (cD).depth q = 1 - ‖(q : Dr).val.snd‖ / r (q : Dr).val.proj := by
  let := CS
  have hq := snd_ne_zero_of_mem_opensRange hr hn hrpos hdim q
  rw [(cD).depth_eq_of_apply_eq (discBundle_collarInvAux hr hn hrpos hdim _ hq),
    collarInvAux_snd_apply_zero]

/-- The retraction of the radial collar is the radial projection `v ↦ (r (π v) / ‖v‖) • v` onto
the boundary sphere bundle. -/
theorem SmoothCollar.coe_retraction_discBundle (q : letI := CS; (cD).opensRange) :
    letI := CS
    (((cD).retraction q : Dr) : TotalSpace F V) =
      ⟨(q : Dr).val.proj, (r (q : Dr).val.proj / ‖(q : Dr).val.snd‖) • (q : Dr).val.snd⟩ := by
  let := CS
  have hq := snd_ne_zero_of_mem_opensRange hr hn hrpos hdim q
  rw [(cD).retraction_eq_of_apply_eq (discBundle_collarInvAux hr hn hrpos hdim _ hq),
    coe_collarInvAux_fst]

end TauCeti
