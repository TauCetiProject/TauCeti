/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Adjunction
public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.NormalSubbundle
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.CWComplex.Classical.CoproductPushout
public import TauCeti.Topology.CWComplex.Classical.DiscBundle
public import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric

/-!
# The cells of a Morse–Bott critical level form a relative CW complex

Let `i : S → M` be a compact nondegenerate critical submanifold of a smooth function `f` on the
level `f = c`, with Morse index `r` along it, and let `g` be a smooth fibre metric on its normal
bundle. For small `ε > 0` the sublevel `M_{c+ε} = {f ≤ c + ε}` strong deformation retracts onto
the lower sublevel `M_{c-ε} = {f ≤ c - ε}` with the negative disc bundle
`D_ε = {v ∈ ν⁻ | -½ Hessₛ (v, v) ≤ ε}` attached along its sphere bundle through a Morse–Bott normal
form `Θ` (`IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation`
and `IsCriticalSubmanifold.isPushout_negativeDiscBundle`, in the namespace
`TauCeti.SmoothEmbedding`). This file reads that attachment cell by cell: if `S` is a CW complex,
then `M_{c-ε} ∪ Θ(D_ε)` is a CW complex relative to `M_{c-ε}` with one `(m + r)`-cell for each
`m`-cell of `S`. This is Bott's form of Milnor's cell attachment theorem: when `S` is a point it has
a single `0`-cell, and the level contributes one `r`-cell, as for a nondegenerate critical point of
index `r` (`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation`).

A critical level of a Morse–Bott function usually carries several critical submanifolds
`i a : S a → M`, of different dimensions and indices `r a`, and crossing it attaches all their
negative disc bundles at once
(`TauCeti.IsMorseBottFamily.exists_sublevel_union_iUnion_negativeDiscBundle_deformation`). If every
`S a` is a CW complex, then `M_{c-ε} ∪ ⋃ a, Θ a (D_ε(i a))` is a CW complex relative to `M_{c-ε}`
with one `(m + r a)`-cell for each `m`-cell of each `S a`
(`IsCriticalSubmanifold.exists_relCWComplex_union_iUnion_negativeDiscBundle`). So the sublevel
`M_{c+ε}` strong deformation retracts onto a CW complex relative to `M_{c-ε}` with these cells
(`TauCeti.IsMorseBottFamily.exists_relCWComplex_sublevel_deformation`). This is the form of Bott's
theorem that reads the homotopy type of a Morse–Bott function's sublevels cell by cell, as Milnor's
theorem does for a Morse function.

The cells come from those of the disc bundle of a vector bundle over a CW complex relative to its
sphere bundle (`TauCeti.relCWComplexDiscBundleSphereBundle`), glued along the attaching maps
(`CategoryTheory.IsPushout.sigmaRelCWComplex`). The negative normal spaces of each `i a` form a
vector bundle `ν⁻ a` of rank `r a`, and with the inner product `-(2ε)⁻¹ Hessₛ`
(`IsCriticalSubmanifold.negativeNormalInnerProductSpace`) its unit disc and sphere bundles are
`D_ε(i a)` and `S_ε(i a)` read through the inclusion of `ν⁻ a` in the normal bundle. So the `Θ a`
attach the unit disc bundles of the `ν⁻ a` to `M_{c-ε}`, and the resulting relative CW structure on
the adjunction space is carried into `M` by the inclusion of the closed set
`M_{c-ε} ∪ ⋃ a, Θ a (D_ε(i a))`. A single critical submanifold is the case of a one-point index
type.

## Main results

In the namespace `TauCeti.SmoothEmbedding`:

* `IsCriticalSubmanifold.exists_relCWComplex_union_iUnion_negativeDiscBundle`: if the negative
  normal spaces of finitely many critical submanifolds `i a` form vector bundles of ranks `r a`, the
  `D_ε(i a)` are compact, the `Θ a` are continuous, injective and in Morse–Bott normal form on them
  and their images meet only in `M_{c-ε}`, then `M_{c-ε} ∪ ⋃ a, Θ a (D_ε(i a))` is a CW complex
  relative to `M_{c-ε}` whose `k`-cells are the pairs of an index `a` and an `m`-cell of `S a` with
  `m + r a = k`.
* `IsCriticalSubmanifold.exists_relCWComplex_union_negativeDiscBundle`: if the negative normal
  spaces form a vector bundle of rank `r`, `D_ε` is compact and `Θ` is continuous, injective and in
  Morse–Bott normal form on it, then `M_{c-ε} ∪ Θ(D_ε)` is a CW complex relative to `M_{c-ε}` whose
  `k`-cells are the `m`-cells of `S` with `m + r = k`.
* `IsNondegenerateCriticalSubmanifold.exists_relCWComplex_sublevel_deformation`: **the cell
  attachment theorem of a compact Morse–Bott submanifold.** If the band `f⁻¹[c - δ, c + δ]` is
  compact and its critical points lie on `i`, then for some `0 < ε ≤ δ` the sublevel `M_{c+ε}`
  strong deformation retracts onto a CW complex relative to `M_{c-ε}` with one `(m + r)`-cell for
  each `m`-cell of `S`.

In the namespace `TauCeti.IsMorseBottFamily`:

* `exists_relCWComplex_sublevel_deformation`: **the cell attachment theorem of a Morse–Bott
  function at a critical level.** If the band `f⁻¹[c - δ, c + δ]` is compact and the pieces are CW
  complexes, then for some `0 < ε ≤ δ` the sublevel `M_{c+ε}` strong deformation retracts onto a CW
  complex relative to `M_{c-ε}` with one `(m + λ a)`-cell for each `m`-cell of each piece `S a` on
  the level `c`, of index `λ a`.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorem 15.4.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18 (the cells of the disc bundle of a vector bundle over a CW
  complex).
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
-/

universe u

public section

noncomputable section

open Bundle CategoryTheory Function Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding


section FamilyAttachment

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M] {ι : Type u} [Finite ι]
  {E' H' : ι → Type*} {S : ι → Type u} [∀ a, NormedAddCommGroup (E' a)]
  [∀ a, NormedSpace ℝ (E' a)] [∀ a, FiniteDimensional ℝ (E' a)] [∀ a, TopologicalSpace (H' a)]
  {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)} [∀ a, TopologicalSpace (S a)]
  [∀ a, ChartedSpace (H' a) (S a)] [∀ a, IsManifold (J a) 1 (S a)] [∀ a, T2Space (S a)]
  [∀ a, CWComplex (univ : Set (S a))] {f : M → ℝ} {n : ℕ∞ω}
  {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {hn : n ≠ 0} {P : ι → Type*}
  [∀ a, NormedAddCommGroup (P a)] [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)]
  {h : ∀ a, (i a).IsCriticalSubmanifold f}
  {g : ∀ a, RiemannianMetric fun s ↦ (i a).isImmersion.NormalSpace s hn}
  {Θ : ∀ a, TotalSpace (P a) (fun s ↦ (i a).isImmersion.NormalSpace s hn) → M} {c ε : ℝ}
  {r : ι → ℕ}

namespace IsCriticalSubmanifold

/-- The adjunction space form of `exists_relCWComplex_union_iUnion_negativeDiscBundle`: the
subspace `{f ≤ c - ε} ∪ ⋃ a, Θ a (D a)` of `M` is a CW complex relative to the image of
`{f ≤ c - ε}`, with the cells of the disc bundles of the `ν⁻ a` relative to their sphere bundles. -/
private theorem exists_relCWComplex_univ_union_iUnion_negativeDiscBundle
    (hdim : ∀ a, Module.finrank ℝ (P a) = Module.finrank ℝ E - Module.finrank ℝ (E' a))
    (hV : ∀ a, letI := (i a).normalSpaceFiberBundle hn (hdim a)
      HasLocalSubbundleFrames (P a) (Fin (r a)) ((h a).negativeNormalSpace hn (g a)))
    (hε : 0 < ε) (hf : Continuous f)
    (hD : ∀ a, IsCompact ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘc : ∀ a, ContinuousOn (Θ a) ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘi : ∀ a, InjOn (Θ a) ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘ : ∀ a, ∀ x ∈ (h a).negativeDiscBundle hn (P a) (g a) ε,
      f (Θ a x) = c + 2⁻¹ * (h a).normalHessian hn x.proj x.snd x.snd)
    (hd : Pairwise fun a b ↦ Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε ∩
      Θ b '' (h b).negativeDiscBundle hn (P b) (g b) ε ⊆ {y | f y ≤ c - ε}) :
    ∃ _ : RelCWComplex (univ : Set (TopCat.of ↥({y | f y ≤ c - ε} ∪
          ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε)))
        (range (TopCat.ofHom (ContinuousMap.inclusion (subset_union_left : {y | f y ≤ c - ε} ⊆
          {y | f y ≤ c - ε} ∪ ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε)))),
      ∀ k, Nonempty (cell (univ : Set (TopCat.of ↥({y | f y ≤ c - ε} ∪
          ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε))) k ≃
        Σ a, Σ m : {m : ℕ // m + r a = k}, cell (univ : Set (S a)) m) := by
  let _ (a : ι) := (i a).normalSpaceFiberBundle hn (hdim a)
  have _ (a : ι) := (i a).normalSpaceVectorBundle hn (hdim a)
  let _ (a : ι) :=
    subbundleTopology (P a) (F' := Fin (r a) → ℝ) ((h a).negativeNormalSpace hn (g a))
  let _ (a : ι) := (hV a).fiberBundle
  have _ (a : ι) := (hV a).vectorBundle
  let _ (a : ι) := (h a).negativeNormalNorm hn (g a) hε
  let _ (a : ι) := (h a).negativeNormalInnerProductSpace hn (g a) hε
  have _ (a : ι) :
      ContinuousFiberNorm (Fin (r a) → ℝ) (fun s ↦ (h a).negativeNormalSpace hn (g a) s) :=
    ⟨(h a).continuous_norm_negativeNormalNorm hn (g a) (r a) (hdim a) hε⟩
  let _ (a : ι) := relCWComplexDiscBundleSphereBundle (Fin (r a) → ℝ)
    (fun s ↦ (h a).negativeNormalSpace hn (g a) s)
  set D := fun a ↦ (h a).negativeDiscBundle hn (P a) (g a) ε
  set L : Set M := {y | f y ≤ c - ε}
  -- `{f ≤ c - ε} ∪ ⋃ a, Θ a (D a)` is obtained by attaching the `D a` along their sphere bundles,
  -- and these are the unit disc and sphere bundles of `ν⁻ a` for the norms `-(2ε)⁻¹ Hessₛ`.
  obtain ⟨α, χ, -, -, hsq⟩ := isPushout_iUnion_negativeDiscBundle hf hD hΘc hΘi hΘ hd
  let eD (a : ι) := subbundleTotalSpaceHomeomorph (P a) ((h a).negativeNormalSpace hn (g a))
    (discBundle (Fin (r a) → ℝ) (fun s ↦ (h a).negativeNormalSpace hn (g a) s)) (D a)
    ((h a).mem_discBundle_iff_mem_negativeDiscBundle hn (P a) (g a) (r a) hε)
    fun _ hx ↦ mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx
  let eS (a : ι) := subbundleTotalSpaceHomeomorph (P a) ((h a).negativeNormalSpace hn (g a))
    (sphereBundle (Fin (r a) → ℝ) (fun s ↦ (h a).negativeNormalSpace hn (g a) s))
    ((h a).negativeSphereBundle hn (P a) (g a) ε)
    ((h a).mem_sphereBundle_iff_mem_negativeSphereBundle hn (P a) (g a) (r a) hε)
    fun _ hx ↦ ((mem_negativeSphereBundle hn).1 hx).1
  have hpush : IsPushout (Limits.Sigma.map fun a ↦ relCWBaseInclusion
        (discBundle (Fin (r a) → ℝ) (fun s ↦ (h a).negativeNormalSpace hn (g a) s)))
      ((Limits.Sigma.mapIso fun a ↦ (TopCat.isoOfHomeo (eS a)).symm).inv ≫ Limits.Sigma.desc
        fun a ↦ TopCat.ofHom (α a))
      ((Limits.Sigma.mapIso fun a ↦ (TopCat.isoOfHomeo (eD a)).symm).inv ≫ Limits.Sigma.desc
        fun a ↦ TopCat.ofHom (χ a))
      (TopCat.ofHom (ContinuousMap.inclusion (subset_union_left : L ⊆ L ∪ ⋃ a, Θ a '' D a))) :=
    hsq.flip.of_iso (Limits.Sigma.mapIso fun a ↦ (TopCat.isoOfHomeo (eS a)).symm)
      (Limits.Sigma.mapIso fun a ↦ (TopCat.isoOfHomeo (eD a)).symm) (Iso.refl _) (Iso.refl _)
      (Limits.Sigma.hom_ext _ _ fun a ↦ by
        simp only [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_mapIso_hom,
          Limits.Sigma.ι_mapIso_hom_assoc, Limits.Sigma.ι_map, TopCat.ext_iff,
          ConcreteCategory.comp_apply, Iso.symm_hom, TopCat.isoOfHomeo_inv]
        refine fun x ↦ congrArg _ (Subtype.ext ?_)
        simp only [eD, eS, ConcreteCategory.hom_ofHom, Homeomorph.coe_toContinuousMap,
          coe_subbundleTotalSpaceHomeomorph_symm_apply, ContinuousMap.inclusion_apply_coe]
        -- Both are `x` in `ν⁻ a`: `inclusion` keeps it, inside a pair `simp` cannot rewrite in.
        rfl)
      (by simp) (by simp) (by simp)
  exact ⟨hpush.sigmaRelCWComplex, fun k ↦ ⟨(hpush.sigmaRelCWComplexCellEquiv k).trans
    (Equiv.sigmaCongrRight fun a ↦ (relCWComplexDiscBundleSphereBundleCellEquiv _ _ k).trans
      (Equiv.cast (by rw [Module.finrank_fin_fun])))⟩⟩

/-- **The lower sublevel with several negative disc bundles attached is a relative CW complex.**
Let `i a : S a → M`, for `a` in a finite index type, be critical submanifolds of a continuous
function `f` on a Hausdorff manifold, each with its own model and a fibre metric `g a` on its
normal bundle, such that the negative normal spaces of `i a` have continuous local frames of size
`r a`, so that they form a vector bundle `ν⁻ a` of rank `r a`. Suppose that each `S a` is a CW
complex, that for some `ε > 0` each negative disc bundle `D a = D_ε(i a)` is compact, that `Θ a` is
continuous and injective on `D a` and puts `f` there in the Morse–Bott normal form
`f (Θ a v) = c + ½ Hessₛ (v, v)`, and that two different images `Θ a (D a)` and `Θ b (D b)` meet
only inside the lower sublevel `{f ≤ c - ε}`, as they do when they are disjoint.

Then `{f ≤ c - ε} ∪ ⋃ a, Θ a (D a)` is a CW complex relative to `{f ≤ c - ε}` whose `k`-cells
correspond to the pairs of an index `a` and an `m`-cell of `S a` with `m + r a = k`. -/
theorem exists_relCWComplex_union_iUnion_negativeDiscBundle
    (hdim : ∀ a, Module.finrank ℝ (P a) = Module.finrank ℝ E - Module.finrank ℝ (E' a))
    (hV : ∀ a, letI := (i a).normalSpaceFiberBundle hn (hdim a)
      HasLocalSubbundleFrames (P a) (Fin (r a)) ((h a).negativeNormalSpace hn (g a)))
    (hε : 0 < ε) (hf : Continuous f)
    (hD : ∀ a, IsCompact ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘc : ∀ a, ContinuousOn (Θ a) ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘi : ∀ a, InjOn (Θ a) ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘ : ∀ a, ∀ x ∈ (h a).negativeDiscBundle hn (P a) (g a) ε,
      f (Θ a x) = c + 2⁻¹ * (h a).normalHessian hn x.proj x.snd x.snd)
    (hd : Pairwise fun a b ↦ Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε ∩
      Θ b '' (h b).negativeDiscBundle hn (P b) (g b) ε ⊆ {y | f y ≤ c - ε}) :
    ∃ _ : RelCWComplex ({y | f y ≤ c - ε} ∪ ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε)
        {y | f y ≤ c - ε},
      ∀ k, Nonempty (cell ({y | f y ≤ c - ε} ∪
          ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε) k ≃
        Σ a, Σ m : {m : ℕ // m + r a = k}, cell (univ : Set (S a)) m) := by
  obtain ⟨_, hcells⟩ :=
    exists_relCWComplex_univ_union_iUnion_negativeDiscBundle hdim hV hε hf hD hΘc hΘi hΘ hd
  -- Carry the relative CW structure of the adjunction space into `M`.
  have hcl : IsClosedEmbedding (Subtype.val : ↥({y | f y ≤ c - ε} ∪
      ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε) → M) :=
    ((isClosed_le hf continuous_const).union (isClosed_iUnion_of_finite fun a ↦
      ((hD a).image_of_continuousOn (hΘc a)).isClosed)).isClosedEmbedding_subtypeVal
  refine ⟨hcl.relCWComplex (C := univ) (Subtype.coe_image_univ _) ?_,
    fun k ↦ ⟨(hcl.relCWComplexCellEquiv _ _ k).trans (hcells k).some⟩⟩
  ext y
  simp only [mem_image, mem_range]
  exact ⟨fun ⟨_, ⟨x, hx⟩, hxy⟩ ↦ hxy ▸ hx ▸ x.property,
    fun hy ↦ ⟨⟨y, Or.inl hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩

end IsCriticalSubmanifold

end FamilyAttachment

section Attachment

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω}
  {i : SmoothEmbedding J I n S M} {hn : n ≠ 0} {P : Type*} {h : i.IsCriticalSubmanifold f}
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ} {r : ℕ}

namespace IsCriticalSubmanifold

variable [T2Space M] [FiniteDimensional ℝ E'] [IsManifold J 1 S] [T2Space S]
  [CWComplex (univ : Set S)] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The lower sublevel with the negative disc bundle attached is a relative CW complex.** Let
`i : S → M` be a critical submanifold of a continuous function `f` on a Hausdorff manifold, with a
fibre metric `g` on its normal bundle, such that the negative normal spaces have continuous local
frames of size `r`, so that they form a vector bundle `ν⁻` of rank `r`. Suppose that `S` is a CW
complex, that for some `ε > 0` the negative disc bundle `D_ε` is compact, and that `Θ` is continuous
and injective on `D_ε` and puts `f` there in the Morse–Bott normal form
`f (Θ v) = c + ½ Hessₛ (v, v)`.

Then `{f ≤ c - ε} ∪ Θ(D_ε)` is a CW complex relative to `{f ≤ c - ε}` whose `k`-cells correspond
to the `m`-cells of `S` with `m + r = k`. -/
theorem exists_relCWComplex_union_negativeDiscBundle
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) (hf : Continuous f) (hD : IsCompact (h.negativeDiscBundle hn P g ε))
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘ : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    ∃ _ : RelCWComplex ({y | f y ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P g ε)
        {y | f y ≤ c - ε},
      ∀ k, Nonempty (cell ({y | f y ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P g ε) k ≃
        Σ m : {m : ℕ // m + r = k}, cell (univ : Set S) m) := by
  have := exists_relCWComplex_union_iUnion_negativeDiscBundle (ι := PUnit.{u + 1})
    (S := fun _ ↦ S) (P := fun _ ↦ P) (J := fun _ ↦ J) (i := fun _ ↦ i) (h := fun _ ↦ h)
    (g := fun _ ↦ g) (Θ := fun _ ↦ Θ) (r := fun _ ↦ r) (fun _ ↦ hdim) (fun _ ↦ hV) hε hf
    (fun _ ↦ hD) (fun _ ↦ hΘc) (fun _ ↦ hΘi) (fun _ ↦ hΘ) Subsingleton.pairwise
  rw [iUnion_const] at this
  obtain ⟨_, hcells⟩ := this
  exact ⟨_, fun k ↦ ⟨(hcells k).some.trans (Equiv.uniqueSigma _)⟩⟩

end IsCriticalSubmanifold

end Attachment

section Deformation

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- **The cell attachment theorem of a compact Morse–Bott submanifold.** Let `i : S → M` be a
nondegenerate critical submanifold of a smooth function `f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, with `S` compact, nonempty and a CW complex, `f = c` and
Morse index `r` along `i`, and let `g` be a smooth fibre metric on the normal bundle of `i`. Let
`δ > 0` be such that the band `f⁻¹[c - δ, c + δ]` is compact and all its critical points lie on
`i`.

Then for some `0 < ε ≤ δ` the sublevel `{f ≤ c + ε}` strong deformation retracts onto a CW complex
`C ⊆ {f ≤ c + ε}` relative to the lower sublevel `{f ≤ c - ε}`, whose `k`-cells correspond to the
`m`-cells of `S` with `m + r = k`. The complex is `{f ≤ c - ε}` with the negative disc bundle of
`i` attached through a Morse–Bott normal form
(`IsCriticalSubmanifold.exists_relCWComplex_union_negativeDiscBundle`). -/
theorem exists_relCWComplex_sublevel_deformation [T2Space M] [SecondCountableTopology M]
    [J.Boundaryless] [CompactSpace S] [Nonempty S] [CWComplex (univ : Set S)]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hc : ∀ s, f (i s) = c) {r : ℕ} (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {δ : ℝ} (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - δ) (c + δ) ⊆ range i) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ (C : Set M) (_ : RelCWComplex C {x | f x ≤ c - ε})
      (hC : C ⊆ {x | f x ≤ c + ε}),
      (∀ k, Nonempty (cell C k ≃ Σ m : {m : ℕ // m + r = k}, cell (univ : Set S) m)) ∧
      ∃ ρ : C({x | f x ≤ c + ε}, C), (∀ x, ρ (ContinuousMap.inclusion hC x) = x) ∧
        Nonempty (((ContinuousMap.inclusion hC).comp ρ).HomotopyRel (ContinuousMap.id _)
          {x | (x : M) ∈ C}) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  have : T2Space S := i.isEmbedding.t2Space
  obtain ⟨Θ, -, -, hΘf, ε₀, hε₀, hmain⟩ :=
    h.exists_sublevel_union_negativeDiscBundle_deformation hn hfs hc hdim g
  set ε := min δ (ε₀ / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hε₀)
  have hband : f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' Icc (c - δ) (c + δ) :=
    preimage_mono (Icc_subset_Icc (by linarith [min_le_left δ (ε₀ / 2)])
      (by linarith [min_le_left δ (ε₀ / 2)]))
  obtain ⟨hsrc, ρ, hρ, ⟨G⟩⟩ := hmain ε ⟨hε, (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous) hband)
    ((inter_subset_inter_right _ hband).trans hcrit)
  have hΘ (x) (hx : x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε) :=
    hΘf x (hsrc hx)
  -- The negative normal spaces form a smooth vector bundle of rank `r`; `∞ + 2 = ∞` in `ℕ∞ω`.
  have : IsManifold I (∞ + 2) M := inferInstanceAs (IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) S := inferInstanceAs (IsManifold J ∞ S)
  have hV := (h.hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞) le_rfl
    (fun s ↦ hfs.contMDiffAt) hdim g hr).hasLocalSubbundleFrames
  obtain ⟨hcw, hcells⟩ := h.exists_relCWComplex_union_negativeDiscBundle hdim hV hε
    hfs.continuous (h.isCompact_negativeDiscBundle hn hfs hdim g ε)
    (Θ.contMDiffOn.continuousOn.mono hsrc) (Θ.toPartialEquiv.injOn.mono hsrc) hΘ
  -- The lower sublevel and the image of the negative disc bundle lie in `{f ≤ c}`.
  have hC : {x | f x ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆
      {x | f x ≤ c + ε} := by
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · simp only [mem_ofPred_eq] at hx ⊢
      linarith
    · exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle hΘ hx).trans (by linarith)
  refine ⟨ε, hε, min_le_left _ _, _, hcw, hC, hcells,
    (ContinuousMap.inclusion inter_subset_right).comp ρ, fun x ↦ ?_, ⟨G.cast (by ext; rfl) rfl⟩⟩
  exact congrArg (ContinuousMap.inclusion inter_subset_right) (hρ ⟨x, hC x.property, x.property⟩)

end IsNondegenerateCriticalSubmanifold

end Deformation

end TauCeti.SmoothEmbedding

namespace TauCeti.IsMorseBottFamily

open SmoothEmbedding

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type u} {E' H' : ι → Type*}
  {S : ι → Type u} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  [∀ a, FiniteDimensional ℝ (E' a)] [∀ a, TopologicalSpace (H' a)]
  {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)} [∀ a, TopologicalSpace (S a)]
  [∀ a, ChartedSpace (H' a) (S a)] [∀ a, IsManifold (J a) ∞ (S a)] {f : M → ℝ}
  {i : ∀ a, SmoothEmbedding (J a) I ∞ (S a) M}

/-- **The cell attachment theorem of a Morse–Bott function at a critical level.** Let the family
`i a : S a → M` exhibit `f` as a Morse–Bott function (`TauCeti.IsMorseBottFamily`) on a Hausdorff,
second-countable, finite-dimensional, boundaryless manifold, not necessarily compact, with pieces
modelled on boundaryless models, each of them a CW complex. Let `c : ℝ` and `δ > 0` be such that
the band `f⁻¹[c - δ, c + δ]` is compact, and index the pieces on the level `f = c` by
`{a // ∀ s, f (i a s) = c}`.

Then for some `0 < ε ≤ δ` the sublevel `{f ≤ c + ε}` strong deformation retracts onto a CW complex
`C ⊆ {f ≤ c + ε}` relative to the lower sublevel `{f ≤ c - ε}`, whose `k`-cells correspond to the
pairs of a piece `a` on the level `c` and an `m`-cell of `S a` with `m + λ a = k`, where `λ a` is
the index of the piece (`TauCeti.IsMorseBottFamily.index`). The proof builds `C` as
`{f ≤ c - ε}` with the negative disc bundles of these pieces attached through Morse–Bott normal
forms, using `IsCriticalSubmanifold.exists_relCWComplex_union_iUnion_negativeDiscBundle`; the
statement records only the cells of `C`. When every piece is a point this is Milnor's cell
attachment theorem, with one `λ`-cell for each critical point of index `λ` on the level
(`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation`); if `c` is not a critical value there
are no pieces on the level and no cells. -/
theorem exists_relCWComplex_sublevel_deformation [T2Space M] [SecondCountableTopology M]
    [∀ a, (J a).Boundaryless] [∀ a, CWComplex (univ : Set (S a))] (h : IsMorseBottFamily i f)
    {c δ : ℝ} (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ (C : Set M) (_ : RelCWComplex C {x | f x ≤ c - ε})
      (hC : C ⊆ {x | f x ≤ c + ε}),
      (∀ k, Nonempty (cell C k ≃ Σ a : {a // ∀ s, f (i a s) = c},
        Σ m : {m : ℕ // m + h.index a = k}, cell (univ : Set (S a)) m)) ∧
      ∃ ρ : C({x | f x ≤ c + ε}, C), (∀ x, ρ (ContinuousMap.inclusion hC x) = x) ∧
        Nonempty (((ContinuousMap.inclusion hC).comp ρ).HomotopyRel (ContinuousMap.id _)
          {x | (x : M) ∈ C}) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim (a : ι) :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E - Module.finrank ℝ (E' a))
  let _ (a : ι) := (i a).normalSpaceFiberBundle hn (hdim a)
  let _ (a : ι) := (i a).normalSpaceVectorBundle hn (hdim a)
  have (a : ι) : T2Space (S a) := (i a).isEmbedding.t2Space
  have (a : ι) : LocallyCompactSpace (S a) := Manifold.locallyCompact_of_finiteDimensional (J a)
  have (a : ι) : SecondCountableTopology (S a) :=
    (i a).isEmbedding.isInducing.secondCountableTopology
  -- Choose smooth fibre metrics on the normal bundles, and cross the level `c`.
  let g (a : ι) := ((i a).nonempty_contMDiffRiemannianMetric_normalSpace hn (hdim a)).some
  obtain ⟨Θ, -, -, hΘf, ε₀, hε₀, hmain⟩ :=
    h.exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_isCompact hn hδ hcompact hdim g
  set ε := min δ (ε₀ / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hε₀)
  obtain ⟨hsrc, hdisj, ρ, hρ, ⟨G⟩⟩ :=
    hmain ε ⟨hε, (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩
  -- The pieces on the level `c` lie in the compact band, so they are finitely many and compact;
  -- their negative normal spaces form bundles of rank their indices.
  have hc : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
  have := h.finite_subtype_of_forall_apply_eq hcompact hc fun _ ↦ id
  have (a : {a // ∀ s, f (i a s) = c}) : CompactSpace (S a) :=
    h.compactSpace_of_forall_apply_eq hcompact hc a.property
  have hV (a : {a // ∀ s, f (i a s) = c}) :=
    (h.isNondegenerateCriticalSubmanifold a).hasLocalSubbundleFrames_negativeNormalSpace hn
      h.contMDiff (hdim a) (g a) (h.manifoldMorseIndex_eq_index hn a)
  obtain ⟨hcw, hcells⟩ := IsCriticalSubmanifold.exists_relCWComplex_union_iUnion_negativeDiscBundle
    (S := fun a : {a // ∀ s, f (i a s) = c} ↦ S a) (i := fun a ↦ i a)
    (h := fun a ↦ (h.isNondegenerateCriticalSubmanifold a).toIsCriticalSubmanifold)
    (Θ := fun a ↦ Θ a) (fun a ↦ hdim a) hV hε h.contMDiff.continuous
    (fun a ↦ (h.isNondegenerateCriticalSubmanifold a).isCompact_negativeDiscBundle hn h.contMDiff
      (hdim a) (g a) ε)
    (fun a ↦ (Θ a).contMDiffOn.continuousOn.mono (hsrc a))
    (fun a ↦ (Θ a).toPartialEquiv.injOn.mono (hsrc a)) (fun a x hx ↦ hΘf a x (hsrc a hx))
    (fun a b hab ↦ by simp [(hdisj hab).inter_eq])
  -- The lower sublevel and the images of the negative disc bundles lie in `{f ≤ c}`.
  have hC : {x | f x ≤ c - ε} ∪ ⋃ a : {a // ∀ s, f (i a s) = c}, Θ a ''
      (h.isNondegenerateCriticalSubmanifold a).negativeDiscBundle hn _ (g a).toRiemannianMetric ε ⊆
      {x | f x ≤ c + ε} := by
    rintro _ (hx | hy)
    · simp only [mem_ofPred_eq] at hx ⊢
      linarith
    · obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle
        (fun x hx ↦ hΘf a x (hsrc a hx)) hx).trans (by linarith)
  refine ⟨ε, hε, min_le_left _ _, _, hcw, hC, hcells,
    (ContinuousMap.inclusion inter_subset_right).comp ρ, fun x ↦ ?_, ⟨G.cast (by ext; rfl) rfl⟩⟩
  exact congrArg (ContinuousMap.inclusion inter_subset_right) (hρ ⟨x, hC x.property, x.property⟩)

end TauCeti.IsMorseBottFamily
