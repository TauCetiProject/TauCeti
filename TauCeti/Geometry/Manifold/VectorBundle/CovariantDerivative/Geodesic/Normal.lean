/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.Differential

/-!
# Normal domains of a connection

Let `∇` be a connection on the tangent bundle of `M`. A *normal domain* of `∇` at `p` is an open
star-shaped neighbourhood `U` of the origin of `T_p M`, inside the domain of the exponential map, on
which `exp_p` restricts to a homeomorphism onto an open subset `exp_p '' U` of `M`, the associated
*normal neighbourhood* of `p`. No metric enters, and no regularity of `exp_p` or of its inverse is
part of the definition. When the connection is `C^n`, the inverse is `C^n` near the image of every
`v ∈ U` at which the differential `d(exp_p)_v` is invertible.

For a `C¹` connection on a smooth Hausdorff manifold without boundary the origin of `T_p M` has
arbitrarily small normal domains on which every differential is invertible, by the inverse function
theorem.

The inverse of `exp_p` on a normal domain is `CovariantDerivative.log`, a total function with junk
values outside the normal neighbourhood. The *position vector field* of a normal neighbourhood is
`P (exp_p v) = γ_v'(1)`, the velocity on arrival of the geodesic from `p`.

For the Levi-Civita connection of a Riemannian metric, `TauCeti.Manifold.IsNormalDomain` is the
notion with the exponential map a diffeomorphism; the comparison is
`TauCeti.Manifold.isNormalDomain_iff_leviCivitaConnection`.

## Main definitions

* `CovariantDerivative.IsNormalDomain`: **normal domains.**
* `CovariantDerivative.log`: the inverse of the exponential map on a normal domain.
* `CovariantDerivative.IsNormalDomain.toOpenPartialHomeomorph`: the exponential map and the
  logarithm as a homeomorphism from a normal domain onto its normal neighbourhood.
* `CovariantDerivative.positionField`: the position vector field of a normal neighbourhood.

## Main results

* `CovariantDerivative.exists_isNormalDomain_subset`: **existence of normal domains** inside any
  neighbourhood of the origin.
* `CovariantDerivative.isNormalDomain_of_isInvertible_mfderivExp`: an open star-shaped set on which
  `exp_p` is injective with invertible differentials is a normal domain.
* `CovariantDerivative.IsNormalDomain.isOpen_image` and
  `CovariantDerivative.IsNormalDomain.continuousOn_log`: a normal neighbourhood is open, and the
  logarithm is continuous on it.
* `CovariantDerivative.IsNormalDomain.contMDiffAt_log` and
  `CovariantDerivative.IsNormalDomain.contMDiffOn_log`: the logarithm of a `C^n` connection is `C^n`
  where the differential of the exponential map is invertible.
* `CovariantDerivative.IsNormalDomain.positionField_exp`: `P (exp_p v) = d(exp_p)_v v`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic`: normal domains of a Riemannian
  metric.
-/

public section

open Bundle Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions

variable [IsManifold I 2 M] (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- A **normal domain** of the connection `cov` at `p`: an open star-shaped neighbourhood `U` of the
origin of `T_p M`, inside the domain of the exponential map, on which `exp_p` is a homeomorphism
onto an open subset of `M`. The image `exp_p '' U` is the associated *normal neighbourhood* of
`p`. -/
protected structure IsNormalDomain (p : M) (U : Set (TangentSpace I p)) : Prop where
  /-- A normal domain is open. -/
  isOpen : IsOpen U
  /-- A normal domain contains the origin. -/
  zero_mem : (0 : TangentSpace I p) ∈ U
  /-- A normal domain is star-shaped about the origin. -/
  starConvex : StarConvex ℝ (0 : TangentSpace I p) U
  /-- A normal domain lies in the domain of the exponential map. -/
  subset_expDomain : U ⊆ cov.expDomain p
  /-- The exponential map restricts to a homeomorphism from a normal domain onto an open subset of
  the manifold. -/
  isOpenEmbedding_domRestrict : IsOpenEmbedding (U.domRestrict (cov.exp p))

/-- **The logarithm** at `p` relative to a set `U` of tangent vectors: a chosen preimage in `U`
under `exp_p`. When `U` is a normal domain it inverts `exp_p` on the normal neighbourhood
`exp_p '' U`; elsewhere its value is junk. -/
protected def log (p : M) (U : Set (TangentSpace I p)) : M → TangentSpace I p :=
  invFunOn (cov.exp p) U

/-- The logarithm relative to `U` is `invFunOn` for the exponential map on `U`. -/
protected theorem log_def (p : M) (U : Set (TangentSpace I p)) :
    cov.log p U = invFunOn (cov.exp p) U :=
  (rfl)

/-- **The position vector field** of the normal neighbourhood `exp_p '' U`: its value at
`x = exp_p v`, `v ∈ U`, is the velocity `γ_v'(1)` with which the geodesic with initial velocity `v`
arrives at `x`. Outside `exp_p '' U` its value is junk. -/
protected def positionField (p : M) (U : Set (TangentSpace I p)) (x : M) : TangentSpace I x :=
  -- The velocity lives in the tangent space at `exp_p (log_p x)`, which is `x` on the normal
  -- neighbourhood. All tangent spaces are the model space.
  tangentSpaceCast I (cov.maximalGeodesic p (cov.log p U x) 1) x
    (curveVelocity I (cov.maximalGeodesic p (cov.log p U x)) 1)

/-- The defining formula for the position vector field. -/
protected theorem positionField_def (p : M) (U : Set (TangentSpace I p)) (x : M) :
    cov.positionField p U x =
      tangentSpaceCast I (cov.maximalGeodesic p (cov.log p U x) 1) x
        (curveVelocity I (cov.maximalGeodesic p (cov.log p U x)) 1) :=
  (rfl)

variable {cov} {p : M} {U V : Set (TangentSpace I p)} {x : M} {v : TangentSpace I p} {t : ℝ}

/-- The logarithm of a point of `exp_p '' U` lies in `U`. -/
theorem log_mem (hx : x ∈ cov.exp p '' U) : cov.log p U x ∈ U :=
  invFunOn_mem hx

/-- **The exponential map inverts the logarithm** on `exp_p '' U`. -/
@[simp]
protected theorem exp_log (hx : x ∈ cov.exp p '' U) : cov.exp p (cov.log p U x) = x :=
  invFunOn_eq hx

/-- The logarithm inverts the exponential map on every set on which the exponential map is
injective. -/
theorem log_exp_of_injOn (h : InjOn (cov.exp p) U) (hv : v ∈ U) :
    cov.log p U (cov.exp p v) = v :=
  h.leftInvOn_invFunOn hv

/-- If the exponential map is injective on `U`, then on the exponential image of a smaller set
`V ⊆ U` the logarithms relative to `V` and to `U` agree. -/
theorem log_eq_of_subset_of_injOn (h : InjOn (cov.exp p) U) (hVU : V ⊆ U)
    (hx : x ∈ cov.exp p '' V) : cov.log p V x = cov.log p U x := by
  conv_rhs => rw [← CovariantDerivative.exp_log hx]
  exact (log_exp_of_injOn h (hVU (log_mem hx))).symm

namespace IsNormalDomain

/-- The exponential map is injective on a normal domain. -/
theorem injOn (h : cov.IsNormalDomain p U) : InjOn (cov.exp p) U :=
  injOn_iff_injective.2 h.isOpenEmbedding_domRestrict.injective

/-- The exponential map is continuous on a normal domain. -/
theorem continuousOn_exp (h : cov.IsNormalDomain p U) : ContinuousOn (cov.exp p) U :=
  continuousOn_iff_continuous_domRestrict.2 h.isOpenEmbedding_domRestrict.continuous

/-- The exponential map carries open subsets of a normal domain to open sets. -/
theorem isOpen_image_of_subset (h : cov.IsNormalDomain p U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsOpen (cov.exp p '' V) := by
  have himage := h.isOpenEmbedding_domRestrict.isOpenMap _ (hV.preimage continuous_subtypeVal)
  rwa [image_domRestrict, inter_eq_left.2 hVU] at himage

/-- **A normal neighbourhood is open.** -/
theorem isOpen_image (h : cov.IsNormalDomain p U) : IsOpen (cov.exp p '' U) :=
  h.isOpen_image_of_subset h.isOpen subset_rfl

/-- An open star-shaped neighbourhood of the origin inside a normal domain is a normal domain. -/
theorem mono (h : cov.IsNormalDomain p U) (hVU : V ⊆ U) (hV : IsOpen V)
    (hzero : (0 : TangentSpace I p) ∈ V) (hstar : StarConvex ℝ (0 : TangentSpace I p) V) :
    cov.IsNormalDomain p V where
  isOpen := hV
  zero_mem := hzero
  starConvex := hstar
  subset_expDomain := hVU.trans h.subset_expDomain
  isOpenEmbedding_domRestrict :=
    h.isOpenEmbedding_domRestrict.comp
      (.inclusion hVU (hV.preimage continuous_subtypeVal))

/-- A vector of a normal domain can be shrunk towards the origin inside the normal domain. -/
theorem smul_mem (h : cov.IsNormalDomain p U) (hv : v ∈ U) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • v ∈ U :=
  starConvex_zero_iff.1 h.starConvex hv ht₀ ht₁

/-- **The logarithm inverts the exponential map** on a normal domain. -/
@[simp]
theorem log_exp (h : cov.IsNormalDomain p U) (hv : v ∈ U) : cov.log p U (cov.exp p v) = v :=
  log_exp_of_injOn h.injOn hv

/-- The logarithm does not depend on the normal domain: on the normal neighbourhood of a smaller
set `V ⊆ U`, the logarithms relative to `V` and to the normal domain `U` agree. -/
theorem log_eq_of_subset (h : cov.IsNormalDomain p U) (hVU : V ⊆ U) (hx : x ∈ cov.exp p '' V) :
    cov.log p V x = cov.log p U x :=
  log_eq_of_subset_of_injOn h.injOn hVU hx

/-- **The logarithm is continuous** on the normal neighbourhood. -/
theorem continuousOn_log (h : cov.IsNormalDomain p U) :
    ContinuousOn (cov.log p U) (cov.exp p '' U) := by
  rintro _ ⟨v, hv, rfl⟩
  refine ContinuousAt.continuousWithinAt fun W hW ↦ ?_
  rw [h.log_exp hv] at hW
  obtain ⟨O, hOW, hO, hvO⟩ := mem_nhds_iff.1 (Filter.inter_mem hW (h.isOpen.mem_nhds hv))
  refine Filter.mem_map.2 (Filter.mem_of_superset
    ((h.isOpen_image_of_subset hO (hOW.trans inter_subset_right)).mem_nhds
      (mem_image_of_mem _ hvO)) ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_preimage, h.log_exp (hOW hw).2]
  exact (hOW hw).1

/-- **The exponential homeomorphism** of a normal domain `U`: the exponential map and the logarithm
as an open partial homeomorphism from `U` onto the normal neighbourhood `exp_p '' U`. -/
def toOpenPartialHomeomorph (h : cov.IsNormalDomain p U) :
    OpenPartialHomeomorph (TangentSpace I p) M where
  toFun := cov.exp p
  invFun := cov.log p U
  source := U
  target := cov.exp p '' U
  map_source' _ := mem_image_of_mem _
  map_target' _ := log_mem
  left_inv' _ := h.log_exp
  right_inv' _ := CovariantDerivative.exp_log
  open_source := h.isOpen
  open_target := h.isOpen_image
  continuousOn_toFun := h.continuousOn_exp
  continuousOn_invFun := h.continuousOn_log

/-- The source of the exponential homeomorphism is the normal domain. -/
@[simp]
theorem toOpenPartialHomeomorph_source (h : cov.IsNormalDomain p U) :
    h.toOpenPartialHomeomorph.source = U :=
  (rfl)

/-- The target of the exponential homeomorphism is the normal neighbourhood. -/
@[simp]
theorem toOpenPartialHomeomorph_target (h : cov.IsNormalDomain p U) :
    h.toOpenPartialHomeomorph.target = cov.exp p '' U :=
  (rfl)

/-- The forward map of the exponential homeomorphism is the exponential map. -/
@[simp]
theorem coe_toOpenPartialHomeomorph (h : cov.IsNormalDomain p U) :
    ⇑h.toOpenPartialHomeomorph = cov.exp p :=
  (rfl)

/-- The inverse of the exponential homeomorphism is the logarithm. -/
@[simp]
theorem coe_toOpenPartialHomeomorph_symm (h : cov.IsNormalDomain p U) :
    ⇑h.toOpenPartialHomeomorph.symm = cov.log p U :=
  (rfl)

end IsNormalDomain

end Definitions

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov 1] {p : M} {U : Set (TangentSpace I p)} {x : M}
  {v : TangentSpace I p} {t : ℝ}

/-! ### Existence -/

/-- **A criterion for normal domains.** An open star-shaped neighbourhood of the origin in the
domain of the exponential map is a normal domain if `exp_p` is injective on it, with invertible
differentials. -/
theorem isNormalDomain_of_isInvertible_mfderivExp (hU : IsOpen U)
    (hzero : (0 : TangentSpace I p) ∈ U) (hstar : StarConvex ℝ (0 : TangentSpace I p) U)
    (hdom : U ⊆ cov.expDomain p) (hinj : InjOn (cov.exp p) U)
    (hinv : ∀ v ∈ U, (cov.mfderivExp p v).IsInvertible) : cov.IsNormalDomain p U where
  isOpen := hU
  zero_mem := hzero
  starConvex := hstar
  subset_expDomain := hdom
  isOpenEmbedding_domRestrict := by
    let L := tangentSpaceCastModel I p
    have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ((1 : ℕ∞) : ℕ∞ω)
        (fun w : E ↦ cov.exp p (L.symm w)) (L.symm ⁻¹' U) := fun w ↦ by
      simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using
        cov.isLocalDiffeomorphAt_exp le_rfl (v := L.symm w) (hdom w.property)
          (hinv _ w.property)
    refine .of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 ((cov.continuousOn_exp p).mono hdom))
      (injOn_iff_injective.1 hinj) fun O hO ↦ ?_
    -- An open subset of `U` is open in `T_p M`, so its image is open by local invertibility.
    have hO' : IsOpen (L.symm ⁻¹' (Subtype.val '' O)) :=
      (hU.isOpenMap_subtypeVal O hO).preimage L.symm.continuous
    have hsub : L.symm ⁻¹' (Subtype.val '' O) ⊆ L.symm ⁻¹' U :=
      preimage_mono (Subtype.coe_image_subset U O)
    have himage := (hlocal.isLocalHomeomorphOn.mono hsub).isOpen_image hO'
    have heq : (fun w : E ↦ cov.exp p (L.symm w)) '' (L.symm ⁻¹' (Subtype.val '' O)) =
        U.domRestrict (cov.exp p) '' O := by
      rw [← image_image (cov.exp p) L.symm, image_preimage_eq _ L.symm.surjective, domRestrict_eq,
        image_comp]
    rwa [heq] at himage

variable (cov) in
/-- **Normal domains exist.** For a `C¹` connection on a smooth Hausdorff manifold without boundary,
every neighbourhood of the origin of `T_p M` contains a normal domain on which all differentials of
the exponential map are invertible. -/
theorem exists_isNormalDomain_subset {W : Set (TangentSpace I p)}
    (hW : W ∈ 𝓝 (0 : TangentSpace I p)) :
    ∃ U ⊆ W, cov.IsNormalDomain p U ∧ ∀ v ∈ U, (cov.mfderivExp p v).IsInvertible := by
  let L := tangentSpaceCastModel I p
  have hd := cov.isLocalDiffeomorphAt_exp (n := 1) le_rfl (cov.zero_mem_expDomain p)
    (cov.isInvertible_mfderivExp_zero p)
  rw [map_zero] at hd
  obtain ⟨O, hO, hinj⟩ := hd.exists_mem_nhds_injOn
  have hsymm : Filter.Tendsto L.symm (𝓝 0) (𝓝 (0 : TangentSpace I p)) := by
    simpa using L.symm.continuous.tendsto 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem hO hd.eventually)
    (hsymm (Filter.inter_mem hW (cov.expDomain_mem_nhds_zero p))))
  have hzero : (0 : TangentSpace I p) ∈ L ⁻¹' Metric.ball 0 r := by simpa using hr
  have hinv (v : TangentSpace I p) (hv : v ∈ L ⁻¹' Metric.ball 0 r) :
      (cov.mfderivExp p v).IsInvertible :=
    cov.isInvertible_mfderivExp_of_isLocalDiffeomorphAt one_ne_zero (hball hv).1.2
  refine ⟨L ⁻¹' Metric.ball 0 r, fun v hv ↦ by simpa [L] using (hball hv).2.1,
    isNormalDomain_of_isInvertible_mfderivExp (Metric.isOpen_ball.preimage L.continuous) hzero
      (((convex_ball (0 : E) r).linear_preimage L.toLinearMap).starConvex hzero)
      (fun v hv ↦ by simpa [L] using (hball hv).2.2) (fun v hv w hw hvw ↦ ?_) hinv, hinv⟩
  refine L.injective (hinj (hball hv).1.1 (hball hw).1.1 ?_)
  simp only [L, ContinuousLinearEquiv.symm_apply_apply]
  exact hvw

namespace IsNormalDomain

/-! ### The base point and the radial geodesics -/

/-- The base point belongs to its normal neighbourhoods. -/
theorem self_mem_image (h : cov.IsNormalDomain p U) : p ∈ cov.exp p '' U :=
  ⟨0, h.zero_mem, cov.exp_zero p⟩

/-- A normal neighbourhood is a neighbourhood of the base point. -/
theorem image_mem_nhds (h : cov.IsNormalDomain p U) : cov.exp p '' U ∈ 𝓝 p :=
  h.isOpen_image.mem_nhds h.self_mem_image

/-- The logarithm vanishes at the base point. -/
@[simp]
theorem log_self (h : cov.IsNormalDomain p U) : cov.log p U p = 0 := by
  simpa only [CovariantDerivative.exp_zero] using h.log_exp h.zero_mem

/-- The radial geodesic of a vector of a normal domain is defined on `[0, 1]`. -/
theorem mem_geodesicInterval (h : cov.IsNormalDomain p U) (hv : v ∈ U) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : t ∈ cov.geodesicInterval p v :=
  cov.smul_mem_expDomain_iff.1 (h.subset_expDomain (h.smul_mem hv ht₀ ht₁))

/-- **The radial segment is a geodesic**: in a normal neighbourhood, `t ↦ exp_p (t v)` is a geodesic
on `[0, 1]` from `p` to `exp_p v`. -/
theorem isGeodesicOn_exp_smul_Icc (h : cov.IsNormalDomain p U) (hv : v ∈ U) :
    cov.IsGeodesicOn (fun t : ℝ ↦ cov.exp p (t • v)) (Icc 0 1) :=
  (cov.isGeodesicOn_exp_smul p v).mono (uniqueDiffOn_Icc zero_lt_one)
    fun _ ht ↦ h.mem_geodesicInterval hv ht.1 ht.2

/-! ### Regularity of the logarithm -/

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The logarithm of a `C^n` connection is `C^n`** at `exp_p v` for every vector `v` of a normal
domain at which the differential of the exponential map is invertible, for `1 ≤ n ≤ ∞`. The tangent
space at `p` is read in the model space `E`. -/
theorem contMDiffAt_log {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (h : cov.IsNormalDomain p U) (hv : v ∈ U) (hinv : (cov.mfderivExp p v).IsInvertible) :
    ContMDiffAt I 𝓘(ℝ, E) n (fun x ↦ tangentSpaceCastModel I p (cov.log p U x)) (cov.exp p v) := by
  let L := tangentSpaceCastModel I p
  have hd := cov.isLocalDiffeomorphAt_exp hn (h.subset_expDomain hv) hinv
  have hUL : L.symm ⁻¹' U ∈ 𝓝 (L v) :=
    (h.isOpen.preimage L.symm.continuous).mem_nhds (by simpa [L] using hv)
  -- Near `exp_p v` the logarithm is the inverse of `exp_p` on a small open set about `v`.
  obtain ⟨O, hO, hOo, hvO⟩ := mem_nhds_iff.1 (Filter.inter_mem hd.eventually hUL)
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, E) I n (fun w : E ↦ cov.exp p (L.symm w)) O :=
    fun w ↦ (hO w.property).1
  have hinj : InjOn (fun w : E ↦ cov.exp p (L.symm w)) O := fun a ha b hb hab ↦
    L.symm.injective (h.injOn (hO ha).2 (hO hb).2 hab)
  have himage : (fun w : E ↦ cov.exp p (L.symm w)) '' O ∈ 𝓝 (cov.exp p v) :=
    (hlocal.isLocalHomeomorphOn.isOpen_image hOo).mem_nhds
      ⟨L v, hvO, by simp only [L.symm_apply_apply]⟩
  refine ((hlocal.contMDiffOn_invFunOn hOo hinj).contMDiffAt himage).congr_of_eventuallyEq
    (Filter.eventually_of_mem himage ?_)
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [h.log_exp (v := L.symm w) (hO hw).2, hinj.leftInvOn_invFunOn hw, L.apply_symm_apply]

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The logarithm of a `C^n` connection is `C^n` on the normal neighbourhood** when the
differential of the exponential map is invertible throughout the normal domain, for `1 ≤ n ≤ ∞`: the
exponential map is then a `C^n` diffeomorphism from the normal domain onto the normal
neighbourhood. -/
theorem contMDiffOn_log {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (h : cov.IsNormalDomain p U) (hinv : ∀ v ∈ U, (cov.mfderivExp p v).IsInvertible) :
    ContMDiffOn I 𝓘(ℝ, E) n (fun x ↦ tangentSpaceCastModel I p (cov.log p U x))
      (cov.exp p '' U) := by
  rintro _ ⟨v, hv, rfl⟩
  exact (h.contMDiffAt_log hn hv (hinv v hv)).contMDiffWithinAt

/-! ### The position vector field -/

/-- **The position vector field is the radial differential of the exponential map**:
`P (exp_p v) = d(exp_p)_v v` for `v` in the normal domain. -/
@[simp]
theorem positionField_exp (h : cov.IsNormalDomain p U) (hv : v ∈ U) :
    cov.positionField p U (cov.exp p v) = cov.mfderivExp p v v := by
  have hvel := cov.curveVelocity_maximalGeodesic
    (h.mem_geodesicInterval hv zero_le_one le_rfl)
  rw [one_smul] at hvel
  rw [CovariantDerivative.positionField_def, h.log_exp hv]
  -- `tangentSpaceCast` is the identity of the model space.
  exact hvel

/-- The position vector field vanishes at the base point. -/
@[simp]
theorem positionField_self (h : cov.IsNormalDomain p U) : cov.positionField p U p = 0 := by
  have hpos := h.positionField_exp h.zero_mem
  rw [map_zero, CovariantDerivative.exp_zero] at hpos
  exact hpos

end IsNormalDomain

end CovariantDerivative

end
