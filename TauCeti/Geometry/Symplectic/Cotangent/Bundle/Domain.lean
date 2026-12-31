/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.EulerField
public import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity
public import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import TauCeti.Topology.FiberBundle.Separation

/-!
# The unit codisc bundle is a Liouville domain

Let `M` be a compact smooth Riemannian manifold without boundary, with cotangent bundle
`T*M = TauCeti.CotangentBundle I M`, Liouville form `λ = p dq` and canonical symplectic form
`ω = -dλ`, which is nondegenerate (`TauCeti.CotangentBundle.isSymplectic_symplecticForm`). The
radial field `Z = p ∂_p`, the Euler vector field of the bundle, is the Liouville field of the
primitive `-λ` of `ω` (`TauCeti.CotangentBundle.symplecticForm_interior_vectorBundleEulerField`).

The unit codisc bundle `D*M = {‖p‖ ≤ 1}` is compact, and it is the sublevel set of the norm of
covectors, which is continuous on `T*M` and smooth off the zero section. Along the fibre ray
`t ↦ t • z` the norm is `t ↦ |t| ‖z.2‖`, so the differential of the norm sends `Z` to `‖z.2‖`
(`TauCeti.CotangentBundle.mfderiv_norm_snd_vectorBundleEulerField`), which is `1 > 0` on the unit
cosphere bundle `S*M = {‖p‖ = 1}`. Hence `(D*M, -λ)` is a Liouville domain in `(T*M, ω)` with
Liouville field `p ∂_p` (`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`). It is the
Liouville domain on which the symplectic homology and the capacities of cotangent bundles are
computed; its boundary is `S*M` (`TauCeti.CotangentBundle.frontier_codiscBundle`), of restricted
contact type (`TauCeti.CotangentBundle.isRestrictedContactType_cosphereBundle`). The flow of
`p ∂_p` multiplies the norm of covectors by `e^t`
(`TauCeti.CotangentBundle.norm_snd_flowOf_vectorBundleEulerField`), so the codisc bundle
`{‖p‖ ≤ c}` of any radius `c > 0` is a Liouville domain too.

The flow of `p ∂_p` is the fibre dilation `p ↦ e^t p`, defined for all time, and it shrinks every
covector into `D*M`. So `T*M` is the completion of `D*M`
(`TauCeti.CotangentBundle.isLiouvilleCompletion_codiscBundle`): every covector outside `D*M` is
`e^t p` for exactly one unit covector `p` and one time `t > 0`, and the radial coordinate `e^t` of
the cylindrical end is the norm of the covector
(`TauCeti.CotangentBundle.liouvilleRadialCoordinate_codiscBundle`). The skeleton of the radial
field, the set of covectors whose forward trajectory stays in a compact set, is the zero section
(`TauCeti.liouvilleSkeleton_vectorBundleEulerField`), whatever `M`. The same holds on an open subset
`U` of `T*M`: the skeleton of the Liouville field of `-λ` on `U` consists of the zero covectors in
`U` (`TauCeti.CotangentBundle.liouvilleSkeleton_of_interior_eq_neg_liouvilleForm`).

Nearby choices of primitive, base or subset do not give Liouville domains:

* the primitive `λ` itself has differential `-ω`, so no set is a Liouville domain for `ω` with
  the primitive `λ` (`TauCeti.CotangentBundle.not_isLiouvilleDomain_liouvilleForm`);
* since `D*M` is compact exactly when `M` is, the codisc bundle of a noncompact manifold, such as
  `ℝ`, is not a Liouville domain (`TauCeti.CotangentBundle.not_isLiouvilleDomain_codiscBundle`);
* since the skeleton of a completion is compact and the zero section projects onto `M`, the
  cotangent bundle of a noncompact manifold, such as `T*ℝ`, is the completion of no Liouville
  domain for `-λ` (`TauCeti.CotangentBundle.not_isLiouvilleCompletion`);
* the backward flow `p ↦ e^(-t) p` of `p ∂_p` preserves every Liouville domain `W` for `-λ`, so
  `W` is star-shaped in the fibres and contains the zero covector below each of its points
  (`TauCeti.CotangentBundle.mk_smul_mem_of_isLiouvilleDomain`). Hence no nonempty set of nonzero
  covectors is such a Liouville domain
  (`TauCeti.CotangentBundle.not_isLiouvilleDomain_of_forall_snd_ne_zero`): not a shell
  `{a ≤ ‖p‖ ≤ b}`, `0 < a ≤ b` (`TauCeti.CotangentBundle.not_isLiouvilleDomain_shell`), nor a
  finite union of shells. For `a < b`, `p ∂_p` is transverse to the boundary of the shell, but
  along its inner boundary sphere `‖p‖ = a` it points into the shell.

## Main results

* `TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`: `D*M` is a Liouville domain for the
  canonical symplectic form, with primitive `-λ`.
* `TauCeti.CotangentBundle.frontier_codiscBundle`: the boundary of `D*M` is `S*M`.
* `TauCeti.CotangentBundle.isLiouvilleDomain_setOf_norm_snd_le`,
  `TauCeti.CotangentBundle.frontier_setOf_norm_snd_le`: the same for the codisc bundle
  `{‖p‖ ≤ c}` of any radius `c > 0`, with boundary `{‖p‖ = c}`.
* `TauCeti.CotangentBundle.isLiouvilleCompletion_codiscBundle`: `T*M` is its completion.
* `TauCeti.CotangentBundle.liouvilleRadialCoordinate_codiscBundle`: the radial coordinate of the
  completion is the norm of covectors outside `D*M`.
* `TauCeti.CotangentBundle.not_isLiouvilleCompletion`: the cotangent bundle of a noncompact
  manifold is not a completion for the primitive `-λ`.
* `TauCeti.CotangentBundle.liouvilleSkeleton_of_interior_eq_neg_liouvilleForm`: the skeleton of the
  Liouville field of `-λ` on an open subset of `T*M` is the set of its zero covectors.
* `TauCeti.CotangentBundle.not_isLiouvilleDomain_liouvilleForm`: `λ` is the primitive of no
  Liouville domain for `ω`.
* `TauCeti.CotangentBundle.not_isLiouvilleDomain_codiscBundle`: the codisc bundle of a noncompact
  manifold is not a Liouville domain.
* `TauCeti.CotangentBundle.mk_smul_mem_of_isLiouvilleDomain`: a Liouville domain for `-λ` is
  star-shaped in the fibres.
* `TauCeti.CotangentBundle.not_isLiouvilleDomain_of_forall_snd_ne_zero`,
  `TauCeti.CotangentBundle.not_isLiouvilleDomain_shell`: sets of nonzero covectors, such as shells,
  are not Liouville domains for `-λ`.

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1 (the unit codisc bundle as a Liouville domain).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
-/

public section

open Bundle Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

section Codisc

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- **The radial field crosses the unit cosphere bundle outwards.** Along `S*M`, the differential
of the norm of covectors sends the radial field `p ∂_p` to `‖p‖ = 1 > 0`. -/
theorem mvfderiv_norm_snd_vectorBundleEulerField_pos {z : CotangentBundle I M}
    (hz : z ∈ cosphereBundle I M) :
    0 < mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun z : CotangentBundle I M ↦ ‖z.snd‖) z
      (vectorBundleEulerField I z) := by
  -- `mvfderiv` is `mfderiv` read in `ℝ`, and the norm of covectors sends `p ∂_p` to `‖p‖`.
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mfderiv_norm_snd_vectorBundleEulerField (snd_ne_zero_of_mem_cosphereBundle hz)]
  exact (mem_cosphereBundle.1 hz).symm ▸ one_pos

/-- **The unit codisc bundle is a Liouville domain.** For a compact smooth Riemannian manifold
`M` without boundary, the unit codisc bundle `D*M` is a Liouville domain in `T*M` for the
canonical symplectic form `ω = -dλ`, with primitive `-λ`: its Liouville field, the radial field
`p ∂_p`, points strictly outwards along the unit cosphere bundle, the level `‖p‖ = 1` of the norm
of covectors. -/
theorem isLiouvilleDomain_codiscBundle [CompactSpace M] :
    IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M) (codiscBundle I M) where
  isNondegenerate := isSymplectic_symplecticForm.isNondegenerate
  mextDeriv_eq := mextDeriv_neg_liouvilleForm
  isCompact := isCompact_codiscBundle
  subset_interior := by simp [ModelWithCorners.interior_eq_univ]
  exists_liouville_outward :=
    ⟨vectorBundleEulerField I, contMDiff_vectorBundleEulerField,
      symplecticForm_interior_vectorBundleEulerField_eq_coe_neg, fun z ↦ ‖z.snd‖, 1,
      continuous_norm_snd, Set.ext fun _ ↦ mem_codiscBundle, fun z hz ↦
        ⟨contMDiffAt_norm_snd_of_mem_cosphereBundle z hz,
          mvfderiv_norm_snd_vectorBundleEulerField_pos hz⟩⟩

/-- **The boundary of the codisc bundle of radius `c > 0` is the cosphere bundle of radius `c`**:
the radial field `p ∂_p` crosses the level `‖p‖ = c` of the norm of covectors outwards, since the
norm of covectors differentiates it to `‖p‖`. -/
theorem frontier_setOf_norm_snd_le {c : ℝ} (hc : 0 < c) :
    frontier {z : CotangentBundle I M | ‖z.snd‖ ≤ c} = {z | ‖z.snd‖ = c} :=
  frontier_setOf_le_eq_of_mvfderiv_pos (Z := vectorBundleEulerField I) continuous_norm_snd
    fun z hz ↦ by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_norm_snd_vectorBundleEulerField ((norm_pos_iff (a := z.snd)).1 (hz ▸ hc)), hz]
      exact hc

/-- **The boundary of the unit codisc bundle is the unit cosphere bundle**: the radial field
`p ∂_p` crosses the level `‖p‖ = 1` of the norm of covectors outwards. -/
theorem frontier_codiscBundle : frontier (codiscBundle I M) = cosphereBundle I M := by
  rw [show codiscBundle I M = {z | ‖z.snd‖ ≤ 1} from Set.ext fun _ ↦ mem_codiscBundle]
  exact frontier_setOf_norm_snd_le one_pos

/-- A unit covector lies on the boundary of the unit codisc bundle. -/
theorem coe_mem_frontier_codiscBundle (s : cosphereBundle I M) :
    (s : CotangentBundle I M) ∈ frontier (codiscBundle I M) := by
  rw [frontier_codiscBundle]
  exact s.property

/-- **The cotangent bundle is the completion of the unit codisc bundle.** For a compact smooth
Riemannian manifold `M` without boundary, `T*M` is a completion of the Liouville domain `D*M`: the
flow `p ↦ e^t p` of its Liouville field `p ∂_p` is defined for all time, and carries every
covector into `D*M`. -/
theorem isLiouvilleCompletion_codiscBundle [CompactSpace M] [T2Space M] :
    IsLiouvilleCompletion (symplecticForm I M) (-liouvilleForm I M) (codiscBundle I M) where
  toIsLiouvilleDomain := isLiouvilleDomain_codiscBundle
  exists_isCompleteVectorField := by
    have hc := isCompleteVectorField_vectorBundleEulerField (I := I)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (F := E →L[ℝ] ℝ)
    refine ⟨vectorBundleEulerField I, symplecticForm_interior_vectorBundleEulerField_eq_coe_neg, hc,
      fun z ↦ ⟨-‖z.snd‖, ?_⟩⟩
    -- The flow line of `z` is the fibre ray `t ↦ e^t z`.
    rw [flowOf_vectorBundleEulerField, mem_codiscBundle, norm_smul_snd,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ‖z.snd‖]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- **The radial flow scales the norm of covectors**: the flow `p ↦ e^t p` of the radial field
`p ∂_p` multiplies the norm of covectors by `e^t`. -/
theorem norm_snd_flowOf_vectorBundleEulerField [T2Space M] (t : ℝ) (z : CotangentBundle I M) :
    ‖(flowOf (vectorBundleEulerField I) t z).snd‖ = Real.exp t * ‖z.snd‖ := by
  rw [flowOf_vectorBundleEulerField, norm_smul_snd, Real.norm_of_nonneg (Real.exp_pos t).le]

/-- **The codisc bundle of radius `c > 0` is a Liouville domain.** For a compact smooth Riemannian
manifold `M` without boundary, the closed codisc bundle `{‖p‖ ≤ c}` is a Liouville domain for the
canonical form and the primitive `-λ`: it is the preimage of the unit codisc bundle under the
radial flow at time `-log c`. -/
theorem isLiouvilleDomain_setOf_norm_snd_le [CompactSpace M] [T2Space M] {c : ℝ} (hc : 0 < c) :
    IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M)
      {z : CotangentBundle I M | ‖z.snd‖ ≤ c} := by
  have h := (isLiouvilleDomain_codiscBundle (I := I) (M := M)).preimage_flowOf
    symplecticForm_interior_vectorBundleEulerField_eq_coe_neg
    isCompleteVectorField_vectorBundleEulerField (-Real.log c)
  convert h using 1
  ext z
  rw [Set.mem_preimage, mem_codiscBundle, norm_snd_flowOf_vectorBundleEulerField, Real.exp_neg,
    Real.exp_log hc, inv_mul_le_one₀ hc, Set.mem_ofPred_eq]

/-- **The radial coordinate of the cotangent bundle is the norm of covectors.** In the completion
`T*M` of the unit codisc bundle, the radial coordinate `r` of the cylindrical end
(`TauCeti.liouvilleRadialCoordinate`) is `‖p‖` outside `D*M`, and `1` on `D*M`. -/
theorem liouvilleRadialCoordinate_codiscBundle [CompactSpace M] [T2Space M]
    (z : CotangentBundle I M) :
    liouvilleRadialCoordinate (vectorBundleEulerField I) (codiscBundle I M) z = max 1 ‖z.snd‖ := by
  have h := isLiouvilleCompletion_codiscBundle (I := I) (M := M)
  rcases le_or_gt ‖z.snd‖ 1 with hz | hz
  · rw [max_eq_left hz]
    exact (h.liouvilleRadialCoordinate_eq_one_iff
      symplecticForm_interior_vectorBundleEulerField_eq_coe_neg).2 (mem_codiscBundle.2 hz)
  have hzpos : 0 < ‖z.snd‖ := zero_lt_one.trans hz
  have hs : normalize z ∈ frontier (codiscBundle I M) :=
    coe_mem_frontier_codiscBundle
      ⟨_, normalize_mem_cosphereBundle ((norm_pos_iff (a := z.snd)).1 hzpos)⟩
  -- `z` is the time-`log ‖z‖` image of the unit covector `z / ‖z‖` under the flow `p ↦ e^t p`.
  have hr := h.liouvilleRadialCoordinate_flowOf
    symplecticForm_interior_vectorBundleEulerField_eq_coe_neg hs (Real.log_nonneg hz.le)
  rw [flowOf_vectorBundleEulerField, Real.exp_log hzpos, mk_norm_smul_normalize] at hr
  rw [hr, max_eq_right hz.le]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- **The cotangent bundle of a noncompact manifold is not a Liouville manifold for the primitive
`-λ`**: no set `W ⊆ T*M` has completion `T*M` for the canonical form `ω` and the primitive `-λ`. The
skeleton of a completion is compact, while the skeleton of `T*M` is its zero section, which
projects onto `M`. For example `T*ℝ` is the completion of no Liouville domain for `-λ`. -/
theorem not_isLiouvilleCompletion [T2Space M] [NoncompactSpace M] (W : Set (CotangentBundle I M)) :
    ¬IsLiouvilleCompletion (symplecticForm I M) (-liouvilleForm I M) W := by
  intro h
  have hK := h.isCompact_liouvilleSkeleton symplecticForm_interior_vectorBundleEulerField_eq_coe_neg
  rw [liouvilleSkeleton_vectorBundleEulerField] at hK
  have himage : TotalSpace.proj '' {z : CotangentBundle I M | z.snd = 0} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨⟨x, 0⟩, rfl, rfl⟩
  have := hK.image (FiberBundle.continuous_proj (E →L[ℝ] ℝ) fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
  rw [himage] at this
  exact noncompact_univ M this

end Codisc

/-! ### The skeleton near the zero section -/

/-- **The skeleton of a neighbourhood of the zero section.** Let `U` be an open subset of the
cotangent bundle `T^* M` and `Z` the Liouville field on `U` of the restriction of `-λ`, that is
`ι_Z ω = -λ`. The skeleton of `Z` consists of the zero covectors in `U`. -/
theorem liouvilleSkeleton_of_interior_eq_neg_liouvilleForm [CompleteSpace E]
    [I.Boundaryless] [T2Space M] {U : Opens (CotangentBundle I M)}
    {Z : (x : U) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x}
    (hZ : RoughForm.interior Z
      (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal (symplecticForm I M)).val =
        (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
          (-liouvilleForm I M)).val) :
    liouvilleSkeleton Z = {x : U | x.val.snd = 0} := by
  have hloc : IsLocalDiffeomorph (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (Subtype.val : U → CotangentBundle I M) := isLocalDiffeomorph_subtype_val
  have hnd := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  -- The inclusion of `U` carries `Z` to the radial field `p ∂_p`.
  have hrel (x : U) : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Subtype.val : U → CotangentBundle I M) x (Z x) = vectorBundleEulerField I x.val :=
    hloc.mfderiv_apply_eq_of_interior_eq hnd rfl (SmoothForm.coe_mpullback _ _ _).symm hZ
      symplecticForm_interior_vectorBundleEulerField_eq_coe_neg x
  have hZs : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent 1 (T% Z) :=
    fun x ↦ ((hloc x).contMDiffAt_iff_of_related (by simp) (.of_forall hrel)).1
      (contMDiff_vectorBundleEulerField x.val)
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h := (hloc.mdifferentiable (by simp)).mapsTo_liouvilleSkeleton hZs
      contMDiff_vectorBundleEulerField hrel hx
    rwa [liouvilleSkeleton_vectorBundleEulerField] at h
  · refine (hZs x).mem_liouvilleSkeleton_of_eq_zero
      ((hloc.isInvertible_mfderiv (by simp) x).injective ?_)
    rw [hrel, map_zero, show x.val = ⟨x.val.proj, 0⟩ from TotalSpace.ext rfl (heq_of_eq hx),
      vectorBundleEulerField_zero]

/-! ### Sets that are not Liouville domains -/

/-- **The unit codisc bundle of a noncompact manifold is not a Liouville domain**, for any form and
primitive, since `D*M` is compact exactly when `M` is (`isCompact_codiscBundle_iff`). This applies
for instance to `M = ℝ`. -/
theorem not_isLiouvilleDomain_codiscBundle [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] [NoncompactSpace M]
    (ω : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
    (α : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1) :
    ¬ IsLiouvilleDomain ω α (codiscBundle I M) := fun h ↦
  not_compactSpace_iff.2 ‹_› (isCompact_codiscBundle_iff.1 h.isCompact)

/-- **The Liouville form itself is not the primitive of a Liouville domain.** For a nonempty
manifold of positive dimension, no set is a Liouville domain for the canonical form `ω = -dλ` with
the primitive `λ`: its differential is `-ω`. The vector field `Z` with `ι_Z ω = λ` is `-p ∂_p`,
which points into the unit codisc bundle. -/
theorem not_isLiouvilleDomain_liouvilleForm [Nonempty M] [Nontrivial E]
    (W : Set (CotangentBundle I M)) :
    ¬ IsLiouvilleDomain (symplecticForm I M) (liouvilleForm I M) W := by
  have : Nonempty (CotangentBundle I M) := ⟨⟨Classical.arbitrary M, 0⟩⟩
  have := not_isLiouvilleDomain_neg_of_mextDeriv_eq (α := -liouvilleForm I M)
    (ω := symplecticForm I M)
    mextDeriv_neg_liouvilleForm W
  rwa [neg_neg] at this

variable [T2Space M]

/-- **A Liouville domain for `-λ` is star-shaped in the fibres.** If `W ⊆ T*M` is a Liouville domain
for the canonical form `ω = -dλ` with the primitive `-λ`, then with every covector `z` it contains
`s • z` for `0 ≤ s ≤ 1`, in particular the zero covector over the same point. The Liouville field
is `p ∂_p`, whose flow `p ↦ e^t p` is complete, and the backward flow preserves a Liouville
domain. -/
theorem mk_smul_mem_of_isLiouvilleDomain {W : Set (CotangentBundle I M)}
    (h : IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M) W)
    {z : CotangentBundle I M} (hz : z ∈ W) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (⟨z.proj, s • z.snd⟩ : CotangentBundle I M) ∈ W := by
  have hc := isCompleteVectorField_vectorBundleEulerField (I := I)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (F := E →L[ℝ] ℝ)
  -- For `s > 0`, the covector `s • z` is `z` flowed backwards for the time `-log s ≥ 0`.
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 1 → (⟨z.proj, s • z.snd⟩ : CotangentBundle I M) ∈ W :=
    fun s hs hs₁ ↦ by
      have := h.flowOf_neg_mem symplecticForm_interior_vectorBundleEulerField_eq_coe_neg hc hz
        (t := -Real.log s) (neg_nonneg.2 (Real.log_nonpos hs.le hs₁))
      rwa [neg_neg, flowOf_vectorBundleEulerField, Real.exp_log hs] at this
  rcases hs₀.lt_or_eq with hs | rfl
  · exact hpos s hs hs₁
  -- For `s = 0`, the zero covector is the limit of the covectors `s • z` as `s → 0⁺`.
  have hcont : Continuous fun s : ℝ ↦ (⟨z.proj, s • z.snd⟩ : CotangentBundle I M) :=
    (FiberBundle.continuous_totalSpaceMk _ _ z.proj).comp (continuous_id.smul continuous_const)
  refine h.isClosed.mem_of_tendsto
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto _ (𝓝[>] (0 : ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using hpos s hs.1 hs.2.le

/-- **A Liouville domain for `-λ` meets the zero section**: a nonempty set of nonzero covectors is
not a Liouville domain for the canonical form with the primitive `-λ`. This applies to every shell
`{a ≤ ‖p‖ ≤ b}` with `0 < a ≤ b`, and to every finite union of such shells. For `a < b`, the
Liouville field `p ∂_p` points into the shell along its inner boundary `‖p‖ = a`. -/
theorem not_isLiouvilleDomain_of_forall_snd_ne_zero {W : Set (CotangentBundle I M)}
    (hW : W.Nonempty) (h₀ : ∀ z ∈ W, z.snd ≠ 0) :
    ¬ IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M) W := fun h ↦ by
  obtain ⟨z, hz⟩ := hW
  simpa using h₀ _ (mk_smul_mem_of_isLiouvilleDomain h hz le_rfl zero_le_one)

/-- **A shell of covectors is not a Liouville domain.** For a nonempty manifold of positive
dimension and `0 < a ≤ b`, the shell `{a ≤ ‖p‖ ≤ b}` in `T*M` is not a Liouville domain for the
canonical form with the primitive `-λ`. For `a < b`, the Liouville field `p ∂_p` is transverse to
both of its boundary components, but it points into the shell along the inner one `‖p‖ = a`. -/
theorem not_isLiouvilleDomain_shell [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [Nonempty M] [Nontrivial E] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ¬ IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M)
      {z : CotangentBundle I M | a ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ b} := by
  refine not_isLiouvilleDomain_of_forall_snd_ne_zero ?_ fun z hz h0 ↦ ?_
  · obtain ⟨z, hz⟩ := exists_norm_snd_eq (I := I) (M := M) ha.le
    exact ⟨z, hz.ge, hz ▸ hab⟩
  · rw [Set.mem_ofPred_eq, h0, (ContinuousLinearMap.opNorm_zero_iff _).2 rfl] at hz
    exact ha.not_ge hz.1

end CotangentBundle

end TauCeti
