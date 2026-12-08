/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Smooth Gram pairings of alternating forms

The Gram inner product on real alternating forms varies smoothly with the metric of a
finite-rank Riemannian bundle. Its normalization is the sum over increasing tuples of an
orthonormal frame, rather than over all ordered tuples. In particular, this gives the smooth
fibre pairing needed to integrate inner products of differential forms without choosing an
orientation or replacing their continuous-alternating-map fibres.

The regularity theorem works locally and at every differentiability order, for sections along an
arbitrary map into the base (`ContMDiffWithinAt.alternatingFormInner_bundle`), such as the slices of
a form on a product read along the projection to the second factor. The proof uses
the smooth orthonormal frames constructed by Gram–Schmidt and the pointwise formula
`TauCeti.alternatingFormInner_eq_sum`. The Gram inner product is then a `C^n` Riemannian metric
on the whole bundle of alternating forms (`TauCeti.alternatingFormRiemannianMetric`), recorded as
data so that the fibres keep their operator norm. Restricting `TauCeti.alternatingFormInner` to
any `C^n` subbundle of alternating forms given by `C^n` local frames likewise yields an induced
`C^n` Riemannian bundle metric (`TauCeti.alternatingFormSubbundleRiemannianMetric`).

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]
  {k : ℕ}

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {b : N → M}

/-- The Gram pairing of two `C^n` sections of the real alternating-form bundle along a map
`b : N → M` is `C^n` within a set. No orientation of the original bundle is required. -/
theorem ContMDiffWithinAt.alternatingFormInner_bundle
    {α β : ∀ p, V (b p) [⋀^Fin k]→L[ℝ] ℝ} {s : Set N} {x : N}
    (hα : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (α p)) s x)
    (hβ : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (β p)) s x) :
    ContMDiffWithinAt IN 𝓘(ℝ) n
      (fun p ↦ TauCeti.alternatingFormInner (V (b p)) k (α p) (β p)) s x := by
  classical
  let : FiniteDimensional ℝ F :=
    (VectorBundle.continuousLinearEquivAt ℝ F V (b x)).finiteDimensional
  let e := trivializationAt F V (b x)
  let c := Module.finBasis ℝ F
  let v : Fin (Module.finrank ℝ F) → ∀ y, V y := fun i y ↦
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hx : b x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (b x)
  have hb : ContMDiffWithinAt IN I n b s x := (contMDiffWithinAt_totalSpace_iff.1 hα).1
  -- The orthonormal frame of the trivialization near `b x`, read along `b`.
  have hv (i) : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (E := V) (b p) (v i (b p))) s x :=
    ((e.contMDiffOn_orthonormalBasis c i).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).comp_contMDiffWithinAt x hb
  have hval (γ : ∀ p, V (b p) [⋀^Fin k]→L[ℝ] ℝ)
      (hγ : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
        (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (γ p)) s x)
      (t : powersetCard (Fin (Module.finrank ℝ F)) k) :
      ContMDiffWithinAt IN 𝓘(ℝ) n
        (fun p ↦ γ p (fun i ↦ v (powersetCard.ofFinEmbEquiv.symm t i) (b p))) s x :=
    -- The values lie in the fibre `ℝ`, which unification cannot read back as the fibre `E₂ (b p)`
    -- of a bundle, so the trivial line bundle over `M` is named.
    (contMDiffWithinAt_totalSpace_iff.1
      (ContMDiffWithinAt.continuousAlternatingMap_bundle_apply (E₂ := Bundle.Trivial M ℝ) hγ
        (fun i ↦ hv (powersetCard.ofFinEmbEquiv.symm t i)))).2
  have hs := contMDiffWithinAt_finsetSum (t := Finset.univ) fun t _ ↦
    (hval α hα t).mul (hval β hβ t)
  have heq (p : N) (hp : b p ∈ e.baseSet) :
      (∑ t : powersetCard (Fin (Module.finrank ℝ F)) k,
        α p (fun i ↦ v (powersetCard.ofFinEmbEquiv.symm t i) (b p)) *
          β p (fun i ↦ v (powersetCard.ofFinEmbEquiv.symm t i) (b p))) =
        TauCeti.alternatingFormInner (V (b p)) k (α p) (β p) := by
    simpa only [v, dite_eq_left hp, Function.comp_def] using
      (TauCeti.alternatingFormInner_eq_sum (e.orthonormalBasis c ⟨b p, hp⟩) (α p) (β p)).symm
  exact hs.congr_of_eventuallyEq
    (Filter.mem_of_superset (hb.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds hx)) fun p hp ↦ (heq p hp).symm) ((heq x hx).symm)

/-- The Gram pairing of two alternating-form sections along a map, smooth at a point, is smooth
there. -/
theorem ContMDiffAt.alternatingFormInner_bundle
    {α β : ∀ p, V (b p) [⋀^Fin k]→L[ℝ] ℝ} {x : N}
    (hα : ContMDiffAt IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (α p)) x)
    (hβ : ContMDiffAt IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (β p)) x) :
    ContMDiffAt IN 𝓘(ℝ) n
      (fun p ↦ TauCeti.alternatingFormInner (V (b p)) k (α p) (β p)) x :=
  ContMDiffWithinAt.alternatingFormInner_bundle hα hβ

/-- The Gram pairing preserves regularity of alternating-form sections along a map on arbitrary
sets. -/
theorem ContMDiffOn.alternatingFormInner_bundle
    {α β : ∀ p, V (b p) [⋀^Fin k]→L[ℝ] ℝ} {s : Set N}
    (hα : ContMDiffOn IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (α p)) s)
    (hβ : ContMDiffOn IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (β p)) s) :
    ContMDiffOn IN 𝓘(ℝ) n
      (fun p ↦ TauCeti.alternatingFormInner (V (b p)) k (α p) (β p)) s :=
  fun x hx ↦ (hα x hx).alternatingFormInner_bundle (hβ x hx)

/-- The Gram pairing of smooth real alternating-form sections along a map is smooth. -/
theorem ContMDiff.alternatingFormInner_bundle
    {α β : ∀ p, V (b p) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContMDiff IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (α p)))
    (hβ : ContMDiff IN (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) (b p) (β p))) :
    ContMDiff IN 𝓘(ℝ) n
      (fun p ↦ TauCeti.alternatingFormInner (V (b p)) k (α p) (β p)) :=
  fun x ↦ (hα x).alternatingFormInner_bundle (hβ x)

namespace TauCeti

variable (I n F V k) in
/-- The Gram inner product `TauCeti.alternatingFormInner` on the exterior `k`-forms of a
finite-rank `C^n` Riemannian bundle `V` is a `C^n` Riemannian metric on the bundle of
alternating forms, whose fibres keep their operator-norm topology. -/
def alternatingFormRiemannianMetric [FiniteDimensional ℝ F] :
    ContMDiffRiemannianMetric I n (F [⋀^Fin k]→L[ℝ] ℝ) (fun x ↦ V x [⋀^Fin k]→L[ℝ] ℝ) :=
  let g (x : M) :=
    IsBilinearMap.toContinuousBilinearMap (𝕜 := ℝ) (E := V x [⋀^Fin k]→L[ℝ] ℝ)
      (F := V x [⋀^Fin k]→L[ℝ] ℝ) (G := ℝ) (f := fun v w ↦ alternatingFormInner (V x) k v w)
      { add_left := fun _ _ _ ↦ by simp
        smul_left := fun _ _ _ ↦ by simp
        add_right := fun _ _ _ ↦ by simp
        smul_right := fun _ _ _ ↦ by simp }
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (⟨g, by
      have hg (x : M) (v w : V x [⋀^Fin k]→L[ℝ] ℝ) :
          g x v w = alternatingFormInner (V x) k v w := rfl
      intro x
      let e := trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ) (fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) x
      have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt
        (F [⋀^Fin k]→L[ℝ] ℝ) (fun y ↦ V y [⋀^Fin k]→L[ℝ] ℝ) x
      -- The inverse chart applied to a fixed model form is a `C^n` section near `x`.
      have hsec (c : F [⋀^Fin k]→L[ℝ] ℝ) : ContMDiffAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
          (fun y ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ) (E := fun z ↦ V z [⋀^Fin k]→L[ℝ] ℝ) y
            (e.symm y c)) x := by
        rw [contMDiffAt_section_iff]
        refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
        filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
        exact congr(Prod.snd $(e.apply_mk_symm hy c))
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, contMDiffAt_clm_apply.2 fun u ↦
        contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
      refine (ContMDiffAt.alternatingFormInner_bundle (hsec u) (hsec w)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hy hy (by simp)]
      simp [hg, e]⟩ :
      Manifold.BilinearSection I (F [⋀^Fin k]→L[ℝ] ℝ) (fun x ↦ V x [⋀^Fin k]→L[ℝ] ℝ) ℝ n)
    ((Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(Manifold.mem_symmetricBilinearSections _).2 fun _ v w ↦ alternatingFormInner_comm v w,
        fun _ v hv ↦ (alternatingFormInner_self_nonneg v).lt_of_ne'
          (mt alternatingFormInner_self_eq_zero.mp hv)⟩)

/-- `TauCeti.alternatingFormRiemannianMetric` is the Gram inner product
`TauCeti.alternatingFormInner`. -/
@[simp]
theorem alternatingFormRiemannianMetric_inner [FiniteDimensional ℝ F] (x : M)
    (v w : V x [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingFormRiemannianMetric F I V n k).inner x v w = alternatingFormInner (V x) k v w := by
  rw [alternatingFormRiemannianMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  rfl

/-- Restricting the Gram inner product `TauCeti.alternatingFormInner` on exterior `k`-forms of a
finite-rank `C^n` Riemannian bundle `V` to any `C^n` subbundle `W` given by `C^n` local frames
yields an induced `C^n` Riemannian bundle metric on `W`. -/
def alternatingFormSubbundleRiemannianMetric
    {ι : Type*} [Fintype ι] {W : ∀ x, Submodule ℝ (V x [⋀^Fin k]→L[ℝ] ℝ)}
    (hW : HasLocalContMDiffSubbundleFrames I n (F [⋀^Fin k]→L[ℝ] ℝ) ι W) :
    letI := subbundleTopology (F [⋀^Fin k]→L[ℝ] ℝ) (F' := ι → ℝ) W
    letI := hW.fiberBundle
    letI := hW.vectorBundle
    ContMDiffRiemannianMetric I n (ι → ℝ) (fun x ↦ W x) :=
  letI := subbundleTopology (F [⋀^Fin k]→L[ℝ] ℝ) (F' := ι → ℝ) W
  letI := hW.fiberBundle
  letI := hW.vectorBundle
  letI := hW.contMDiffVectorBundle
  let g (x : M) :=
    IsBilinearMap.toContinuousBilinearMap (𝕜 := ℝ) (E := W x) (F := W x) (G := ℝ)
      (f := fun v w : W x ↦ alternatingFormInner (V x) k v.val w.val)
      { add_left := fun _ _ _ ↦ by simp
        smul_left := fun _ _ _ ↦ by simp
        add_right := fun _ _ _ ↦ by simp
        smul_right := fun _ _ _ ↦ by simp }
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (⟨g, by
      have hg (x : M) (v w : W x) : g x v w = alternatingFormInner (V x) k v.val w.val := rfl
      intro x
      let eW := trivializationAt (ι → ℝ) (fun y ↦ W y) x
      have hx : x ∈ eW.baseSet := FiberBundle.mem_baseSet_trivializationAt (ι → ℝ) (fun y ↦ W y) x
      have hsec (c : ι → ℝ) : ContMDiffAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
          (fun y ↦ TotalSpace.mk' (F [⋀^Fin k]→L[ℝ] ℝ) (E := fun z ↦ V z [⋀^Fin k]→L[ℝ] ℝ) y
            (eW.symm y c : V y [⋀^Fin k]→L[ℝ] ℝ)) x := by
        have hs : ContMDiffAt I (I.prod 𝓘(ℝ, ι → ℝ)) n
            (fun y ↦ TotalSpace.mk' (ι → ℝ) (E := fun z ↦ W z) y (eW.symm y c)) x := by
          rw [contMDiffAt_section_iff]
          refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
          filter_upwards [eW.open_baseSet.mem_nhds hx] with y hy
          exact congr(Prod.snd $(eW.apply_mk_symm hy c))
        exact (hW.contMDiff_totalSpace_inclusion _).comp x hs
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, contMDiffAt_clm_apply.2 fun u ↦
        contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
      refine (ContMDiffAt.alternatingFormInner_bundle (hsec u) (hsec w)).congr_of_eventuallyEq ?_
      filter_upwards [eW.open_baseSet.mem_nhds hx] with y hy
      rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hy hy (by simp)]
      simp [hg, eW]⟩ :
      Manifold.BilinearSection I (ι → ℝ) (fun x ↦ W x) ℝ n)
    ((Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(Manifold.mem_symmetricBilinearSections _).2
        fun _ v w ↦ alternatingFormInner_comm v.val w.val,
        fun _ v hv ↦ (alternatingFormInner_self_nonneg v.val).lt_of_ne'
          (mt (fun h0 ↦ Subtype.ext (alternatingFormInner_self_eq_zero.mp h0)) hv)⟩)

/-- `TauCeti.alternatingFormSubbundleRiemannianMetric` evaluates on `v, w ∈ W x` as the ambient
Gram inner product `TauCeti.alternatingFormInner`. -/
@[simp]
theorem alternatingFormSubbundleRiemannianMetric_inner
    {ι : Type*} [Fintype ι] {W : ∀ x, Submodule ℝ (V x [⋀^Fin k]→L[ℝ] ℝ)}
    (hW : HasLocalContMDiffSubbundleFrames I n (F [⋀^Fin k]→L[ℝ] ℝ) ι W)
    (x : M) (v w : W x) :
    letI := subbundleTopology (F [⋀^Fin k]→L[ℝ] ℝ) (F' := ι → ℝ) W
    letI := hW.fiberBundle
    letI := hW.vectorBundle
    (alternatingFormSubbundleRiemannianMetric hW).inner x v w =
      alternatingFormInner (V x) k
        (v : V x [⋀^Fin k]→L[ℝ] ℝ) (w : V x [⋀^Fin k]→L[ℝ] ℝ) := by
  let := subbundleTopology (F [⋀^Fin k]→L[ℝ] ℝ) (F' := ι → ℝ) W
  let := hW.fiberBundle
  let := hW.vectorBundle
  rw [alternatingFormSubbundleRiemannianMetric,
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  rfl

end TauCeti
