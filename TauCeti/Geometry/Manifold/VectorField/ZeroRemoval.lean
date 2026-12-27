/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.VectorField.ZeroIndex
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.AlgebraicTopology.Singular.LocalHomology.ZeroRemoval
import TauCeti.Topology.VectorBundle.Section.Piecewise

/-!
# Removing the zeros of a vector field inside embedded balls

Let `V` be a continuous vector field on a manifold `M` of dimension `d ≥ 3`, and let `κ : ℝᵈ → M` be
an injective `C¹` local diffeomorphism, so that `κ` embeds the closed unit ball in `M`. Suppose that
`V` has no zeros on the boundary sphere of this ball and only nondegenerate zeros inside. Then `V`
can be changed inside the ball to a continuous vector field without zeros on the ball exactly when
the indices `TauCeti.zeroSign I V x` of the zeros of `V` in the ball sum to zero
(`TauCeti.finsum_zeroSign_eq_zero_iff_exists_continuous`). In the coordinates `κ` the field is a map
`ℝᵈ → ℝᵈ` whose local index at a zero is `TauCeti.zeroSign I V x`, so this is the corresponding
statement for maps, `TauCeti.HomologicalOrientation.sum_localIndex_eq_zero_iff`.

If all zeros of `V` lie in finitely many such balls with disjoint images, and the indices in each
ball sum to zero, then all zeros can be removed at once: some continuous nowhere vanishing vector
field agrees with `V` outside the open balls
(`TauCeti.exists_continuous_ne_zero_of_finsum_zeroSign_eq_zero`).

## Main results

* `TauCeti.finsum_zeroSign_eq_zero_iff_exists_continuous`: zeros in a ball can be removed exactly
  when their indices sum to zero.
* `TauCeti.exists_continuous_ne_zero_of_finsum_zeroSign_eq_zero`: removing all zeros of a vector
  field inside finitely many disjoint balls.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6.
* H. Hopf, *Vektorfelder in `n`-dimensionalen Mannigfaltigkeiten*, Math. Ann. 96 (1927), 225–249.
-/

public section

noncomputable section

open Bundle Function Metric Module Set Topology VectorField
open scoped Manifold

namespace TauCeti

variable {d : ℕ}

/-- The space `ℝᵈ`. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

section Coordinates

variable {κ : EuclideanSpace ℝ (Fin d) → M} (hκ : IsLocalDiffeomorph (𝓡 d) I 1 κ)

include hκ

omit [I.Boundaryless] in
/-- The coordinate field of a continuous vector field is continuous. -/
private theorem continuous_mpullback {V : ∀ x : M, TangentSpace I x}
    (hV : Continuous fun x ↦ (V x : TangentBundle I M)) :
    Continuous (mpullback (𝓡 d) I κ V : 𝔼 → 𝔼) := by
  have h := ContMDiff.mpullback_vectorField (m := 0) (contMDiff_zero_iff.2 hV) hκ.contMDiff
    (hκ.isInvertible_mfderiv one_ne_zero) (by simp)
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph (𝓡 d)).continuous.comp
    h.continuous)

omit [I.Boundaryless] [IsManifold I 1 M] in
/-- The derivative of `κ` carries the coordinate field to the field. -/
private theorem mfderiv_mpullback (V : ∀ x : M, TangentSpace I x) (z : 𝔼) :
    mfderiv (𝓡 d) I κ z (mpullback (𝓡 d) I κ V z) = V (κ z) :=
  (hκ.isInvertible_mfderiv one_ne_zero z).self_apply_inverse _

omit [I.Boundaryless] [IsManifold I 1 M] in
/-- The coordinate field has the same zeros as the field. -/
private theorem mpullback_eq_zero_iff (V : ∀ x : M, TangentSpace I x) (z : 𝔼) :
    mpullback (𝓡 d) I κ V z = 0 ↔ V (κ z) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mfderiv_mpullback hκ V z, h, map_zero]
  · rw [mpullback_apply, h, map_zero]

omit [I.Boundaryless] [IsManifold I 1 M] in
/-- The model space of `M` is isomorphic to `ℝᵈ`. -/
private theorem finiteDimensional_and_nontrivial (hd : d ≠ 0) :
    FiniteDimensional ℝ E ∧ Nontrivial E := by
  let e : 𝔼 ≃L[ℝ] E := (hκ 0).mfderivToContinuousLinearEquiv one_ne_zero
  have : NeZero d := ⟨hd⟩
  exact ⟨e.toLinearEquiv.finiteDimensional, e.symm.toEquiv.nontrivial⟩

/-- At a nondegenerate zero, the local index of the coordinate field is the index of the field. -/
private theorem localIndex_mpullback (hd : d ≠ 0) (o : HomologicalOrientation 𝔼 𝔼 d)
    {V : ∀ x : M, TangentSpace I x} {f : C(𝔼, 𝔼)} (hf : ⇑f = mpullback (𝓡 d) I κ V) {z : 𝔼}
    (hz : V (κ z) = 0) (hnd : zeroDet I V (κ z) ≠ 0) :
    o.localIndex o f z = zeroSign I V (κ z) := by
  obtain ⟨_, _⟩ := finiteDimensional_and_nontrivial hκ hd
  have hdet := zeroDet_mpullback (hκ z) (mdifferentiableAt_of_zeroDet_ne_zero hnd) hz
  have hdet' : (fderiv ℝ f z).det = zeroDet I V (κ z) := by
    rw [← hdet, hf]
    exact (zeroDet_modelSpace (mpullback (𝓡 d) I κ V) z).symm
  have hne : (fderiv ℝ f z).det ≠ 0 := hdet' ▸ hnd
  have hfd : DifferentiableAt ℝ f z := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hne
    exact hne (LinearMap.det_zero.trans (zero_pow (by simpa using hd)))
  rw [o.localIndex_eq_sign_det finrank_euclideanSpace_fin hfd.hasFDerivAt hne, hdet',
    zeroSign_eq_sign hnd]

/-- The coordinate field has finitely many zeros in the open ball, if they are nondegenerate and
there are none on the sphere. -/
private theorem finite_preimage_inter_ball (hd : d ≠ 0) (hinj : Injective κ)
    {V : ∀ x : M, TangentSpace I x} (f : C(𝔼, 𝔼)) (hf : ∀ z, f z = 0 ↔ V (κ z) = 0)
    (hs : ∀ z ∈ sphere (0 : 𝔼) 1, V (κ z) ≠ 0)
    (hnd : ∀ z ∈ ball (0 : 𝔼) 1, V (κ z) = 0 → zeroDet I V (κ z) ≠ 0) :
    (f ⁻¹' {0} ∩ ball (0 : 𝔼) 1).Finite := by
  obtain ⟨_, _⟩ := finiteDimensional_and_nontrivial hκ hd
  have hball : f ⁻¹' {0} ∩ ball (0 : 𝔼) 1 = f ⁻¹' {0} ∩ closedBall (0 : 𝔼) 1 := by
    refine (inter_subset_inter_right _ ball_subset_closedBall).antisymm fun z hz ↦ ⟨hz.1, ?_⟩
    by_contra h
    exact hs z (by rw [← closedBall_sdiff_ball]; exact ⟨hz.2, h⟩) ((hf z).1 hz.1)
  have hcomp : IsCompact (κ '' (f ⁻¹' {0} ∩ ball (0 : 𝔼) 1)) := by
    rw [hball]
    exact ((isCompact_closedBall _ _).inter_left (isClosed_singleton.preimage f.continuous)).image
      hκ.contMDiff.continuous
  have hdet : ∀ x ∈ κ '' (f ⁻¹' {0} ∩ ball (0 : 𝔼) 1), zeroDet I V x ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hnd z hz.2 ((hf z).1 hz.1)
  refine (hcomp.finite_of_zeroDet_ne_zero (I := I) (V := V)
    (fun x hx ↦ mdifferentiableAt_of_zeroDet_ne_zero (hdet x hx)) ?_ hdet).of_finite_image
      hinj.injOn
  rintro _ ⟨z, hz, rfl⟩
  exact (hf z).1 hz.1

omit [I.Boundaryless] in
/-- **Gluing coordinate fields into a vector field.** If a continuous map `g : ℝᵈ → ℝᵈ` agrees with
the coordinate field of `V` on the unit sphere, then some continuous vector field has coordinate
field `g` on the unit ball and agrees with `V` outside the image of the ball. -/
private theorem exists_continuous_eq_mfderiv [T2Space M] (hinj : Injective κ)
    {V : ∀ x : M, TangentSpace I x} (hV : Continuous fun x ↦ (V x : TangentBundle I M))
    (g : C(𝔼, 𝔼)) (hg : ∀ z ∈ sphere (0 : 𝔼) 1, g z = mpullback (𝓡 d) I κ V z) :
    ∃ W : ∀ x : M, TangentSpace I x, Continuous (fun x ↦ (W x : TangentBundle I M)) ∧
      (∀ z ∈ ball (0 : 𝔼) 1, W (κ z) = mfderiv (𝓡 d) I κ z (g z)) ∧
        ∀ x ∉ κ '' ball (0 : 𝔼) 1, W x = V x := by
  classical
  have hκo : IsOpenEmbedding κ :=
    .of_continuous_injective_isOpenMap hκ.contMDiff.continuous hinj hκ.isOpenMap
  -- The field with coordinate field `g`; its values off the range of `κ` play no role.
  let S : ∀ x : M, TangentSpace I x := fun x ↦
    (mfderiv (𝓡 d) I κ (invFun κ x) (g (invFun κ x)) : E)
  have hS (z : 𝔼) : S (κ z) = mfderiv (𝓡 d) I κ z (g z) := by
    have h (w : 𝔼) (hw : w = z) :
        (mfderiv (𝓡 d) I κ w (g w) : E) = mfderiv (𝓡 d) I κ z (g z) := by rw [hw]
    exact h _ (leftInverse_invFun hinj z)
  have hScont : ContinuousOn (fun x ↦ (S x : TangentBundle I M)) (range κ) := by
    rintro _ ⟨z, rfl⟩
    refine ContinuousAt.continuousWithinAt (hκo.continuousAt_iff.1 ?_)
    have h : Continuous fun z : 𝔼 ↦ tangentMap (𝓡 d) I κ ⟨z, g z⟩ :=
      (ContMDiff.continuous_tangentMap hκ.contMDiff le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph (𝓡 d)).symm.continuous.comp
          (continuous_id.prodMk g.continuous))
    exact (h.congr fun z ↦ congrArg (TotalSpace.mk (κ z)) (hS z).symm).continuousAt
  have hcl : closure (κ '' ball (0 : 𝔼) 1) ⊆ κ '' closedBall (0 : 𝔼) 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : 𝔼) 1).image hκo.continuous).isClosed
  refine ⟨(κ '' ball (0 : 𝔼) 1).piecewise S V, continuous_section_piecewise (fun x hx ↦ ?_)
    (hScont.mono (hcl.trans (image_subset_range _ _))) hV.continuousOn, fun z hz ↦ ?_,
    fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx⟩
  · rw [(hκo.isOpenMap _ isOpen_ball).frontier_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hcl hx.1
    have hz' : z ∈ sphere (0 : 𝔼) 1 := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hz, fun h ↦ hx.2 (mem_image_of_mem κ h)⟩
    rw [hS, hg z hz', mfderiv_mpullback hκ]
  · rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem κ hz), hS]

/-- **Zeros in a ball can be removed exactly when their indices sum to zero.** Let `M` be a
Hausdorff boundaryless manifold and `κ : ℝᵈ → M` an injective `C¹` local diffeomorphism, `d ≥ 3`.
Let `V` be a continuous vector field on `M` without zeros on the image of the unit sphere, and with
only nondegenerate zeros in the image of the open unit ball. Then the indices of the zeros of `V` in
this image sum to zero exactly when some continuous vector field agrees with `V` outside it and has
no zeros in the image of the closed ball. -/
theorem finsum_zeroSign_eq_zero_iff_exists_continuous [T2Space M] (hd : 3 ≤ d) (hinj : Injective κ)
    {V : ∀ x : M, TangentSpace I x} (hV : Continuous fun x ↦ (V x : TangentBundle I M))
    (hs : ∀ z ∈ sphere (0 : 𝔼) 1, V (κ z) ≠ 0)
    (hnd : ∀ z ∈ ball (0 : 𝔼) 1, V (κ z) = 0 → zeroDet I V (κ z) ≠ 0) :
    ∑ᶠ x ∈ κ '' ball (0 : 𝔼) 1 ∩ {x | V x = 0}, zeroSign I V x = 0 ↔
      ∃ W : ∀ x : M, TangentSpace I x, Continuous (fun x ↦ (W x : TangentBundle I M)) ∧
        (∀ x ∈ κ '' closedBall (0 : 𝔼) 1, W x ≠ 0) ∧ ∀ x ∉ κ '' ball (0 : 𝔼) 1, W x = V x := by
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := 𝔼) (E := 𝔼)
    finrank_euclideanSpace_fin
  -- `f` is the coordinate field of `V`.
  let f : C(𝔼, 𝔼) := ⟨mpullback (𝓡 d) I κ V, continuous_mpullback hκ hV⟩
  have hf₀ (z : 𝔼) : f z = 0 ↔ V (κ z) = 0 := mpullback_eq_zero_iff hκ V z
  have hfs (z : 𝔼) (hz : z ∈ sphere (0 : 𝔼) 1) : f z ≠ 0 := fun h ↦ hs z hz ((hf₀ z).1 h)
  have hfin : (f ⁻¹' {0} ∩ ball (0 : 𝔼) 1).Finite :=
    finite_preimage_inter_ball hκ (by omega) hinj f hf₀ hs hnd
  have hset : κ '' ball (0 : 𝔼) 1 ∩ {x | V x = 0} = κ '' (f ⁻¹' {0} ∩ ball (0 : 𝔼) 1) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, ⟨(hf₀ z).2 hx, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz₀, hz⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hf₀ z).1 hz₀⟩
  have hsum : ∑ᶠ x ∈ κ '' ball (0 : 𝔼) 1 ∩ {x | V x = 0}, zeroSign I V x =
      ∑ z ∈ hfin.toFinset, o.localIndex o f z := by
    rw [hset, finsum_mem_image hinj.injOn, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hz₀, hz⟩ := hfin.mem_toFinset.1 hz
    exact (localIndex_mpullback hκ (by omega) o (f := f) rfl ((hf₀ z).1 hz₀)
      (hnd z hz ((hf₀ z).1 hz₀))).symm
  rw [hsum, o.sum_localIndex_eq_zero_iff hd one_pos hfs hfin]
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨W, hW, hWg, hWV⟩ := exists_continuous_eq_mfderiv hκ hinj hV g fun z hz ↦
      hgf z fun h ↦ (mem_ball.1 h).ne hz
    refine ⟨W, hW, ?_, hWV⟩
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzb : z ∈ ball (0 : 𝔼) 1
    · rw [hWg z hzb]
      exact fun h ↦ hg z hz ((hκ.isInvertible_mfderiv one_ne_zero z).injective
        (h.trans (map_zero _).symm))
    · rw [hWV _ fun h ↦ hzb ((hinj.mem_set_image).1 h)]
      exact hs z (by rw [← closedBall_sdiff_ball]; exact ⟨hz, hzb⟩)
  · rintro ⟨W, hW, hW₀, hWV⟩
    refine ⟨⟨mpullback (𝓡 d) I κ W, continuous_mpullback hκ hW⟩, fun z hz h ↦
      hW₀ _ (mem_image_of_mem κ hz) ((mpullback_eq_zero_iff hκ W z).1 h), fun z hz ↦ ?_⟩
    have h := hWV (κ z) fun h ↦ hz (hinj.mem_set_image.1 h)
    exact congrArg (mfderiv (𝓡 d) I κ z).inverse h

end Coordinates

/-- **Removing all zeros of a vector field inside disjoint balls.** Let `V` be a continuous vector
field with only nondegenerate zeros on a Hausdorff boundaryless manifold, and let `κ i : ℝᵈ → M` be
finitely many injective `C¹` local diffeomorphisms, `d ≥ 3`, such that the images of the closed unit
ball are disjoint and every zero of `V` is in the image of some open unit ball. If the indices of
the zeros in each of these images sum to zero, then some continuous nowhere vanishing vector field
agrees with `V` outside the images of the open balls. -/
theorem exists_continuous_ne_zero_of_finsum_zeroSign_eq_zero [T2Space M] (hd : 3 ≤ d) {ι : Type*}
    [Finite ι] {κ : ι → 𝔼 → M} (hκ : ∀ i, IsLocalDiffeomorph (𝓡 d) I 1 (κ i))
    (hinj : ∀ i, Injective (κ i))
    (hdisj : Pairwise (Disjoint on fun i ↦ κ i '' closedBall (0 : 𝔼) 1))
    {V : ∀ x : M, TangentSpace I x} (hV : Continuous fun x ↦ (V x : TangentBundle I M))
    (hnd : ∀ x, V x = 0 → zeroDet I V x ≠ 0) (hzero : ∀ x, V x = 0 → x ∈ ⋃ i, κ i '' ball (0 : 𝔼) 1)
    (hsum : ∀ i, ∑ᶠ x ∈ κ i '' ball (0 : 𝔼) 1 ∩ {x | V x = 0}, zeroSign I V x = 0) :
    ∃ W : ∀ x : M, TangentSpace I x, Continuous (fun x ↦ (W x : TangentBundle I M)) ∧
      (∀ x, W x ≠ 0) ∧ ∀ x ∉ ⋃ i, κ i '' ball (0 : 𝔼) 1, W x = V x := by
  have hs (i : ι) (z : 𝔼) (hz : z ∈ sphere (0 : 𝔼) 1) : V (κ i z) ≠ 0 := by
    intro h
    obtain ⟨j, w, hw, hwz⟩ := mem_iUnion.1 (hzero _ h)
    obtain rfl | hij := eq_or_ne j i
    · exact (mem_ball.1 (hinj j hwz ▸ hw)).ne hz
    · exact disjoint_left.1 (hdisj hij) (mem_image_of_mem _ (ball_subset_closedBall hw))
        (hwz ▸ mem_image_of_mem _ (sphere_subset_closedBall hz))
  choose W hW hW₀ hWV using fun i ↦ (finsum_zeroSign_eq_zero_iff_exists_continuous (hκ i) hd
    (hinj i) hV (hs i) fun z _ ↦ hnd _).1 (hsum i)
  have hcl (i : ι) : closure (κ i '' ball (0 : 𝔼) 1) ⊆ κ i '' closedBall (0 : 𝔼) 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : 𝔼) 1).image (hκ i).contMDiff.continuous).isClosed
  obtain ⟨W', hW', hWU, hWV'⟩ := exists_continuous_section_eq_of_pairwise_disjoint_closure
    (fun i ↦ (hκ i).isOpenMap _ isOpen_ball)
    (fun i j hij ↦ (hdisj hij).mono (hcl i) (hcl j)) hV hW hWV
  refine ⟨W', hW', fun x ↦ ?_, hWV'⟩
  by_cases hx : x ∈ ⋃ i, κ i '' ball (0 : 𝔼) 1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hWU i x hi]
    exact hW₀ i x (image_mono ball_subset_closedBall hi)
  · rw [hWV' x hx]
    exact fun h ↦ hx (hzero x h)

end TauCeti
