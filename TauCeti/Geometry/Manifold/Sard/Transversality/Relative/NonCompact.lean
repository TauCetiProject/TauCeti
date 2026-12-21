/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Transversality.Relative.Homotopy
import TauCeti.Geometry.Manifold.Gluing.Boundary.Double.Envelope
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Relative transversality into non-compact targets

The relative transversality homotopy theorem
(`ContinuousMap.exists_contMDiff_homotopyRel_transverse` and its versions for sources with boundary
and corners) holds for a Hausdorff σ-compact target `N` without boundary that is not compact,
provided the image of the map has compact closure: a continuous `f : M → N`, smooth near a closed
set `C` and transverse to a smooth topological embedding `g : Z → N` at the points of `C`, is
homotopic relative to `C` to a smooth map transverse to `g`, by a homotopy whose tracks stay in a
given neighbourhood `D` of the diagonal of `N`.

## Main results

* `ContinuousMap.exists_contMDiff_homotopyRel_transverse_of_isCompact_closure_range`: the theorem
  for a source without boundary.
* `ContinuousMap.exists_contMDiff_homotopyRel_transverse_halfSpace_of_isCompact_closure_range`: the
  same for a source modelled on a half-space, on the interior and the boundary separately.
* `ContinuousMap.exists_contMDiff_homotopyRel_transverse_quadrant_of_isCompact_closure_range`: the
  same for a source modelled on a quadrant, on each depth stratum.

## Implementation notes

In positive dimension the closure `K` of the image lies in the source of a partial diffeomorphism
`Φ` from `N` to a compact manifold `P` without boundary
(`IsCompact.exists_partialDiffeomorph_compactSpace`). The compact theorem applies to `Φ ∘ f` and to
`Φ ∘ g` on the open subset of `Z` that `g` maps into the source of `Φ`, with the neighbourhood
`(Φ × Φ)(D) ∪ {(p, q) | q ∉ Φ(K)}` of the diagonal of `P`. Since the homotopy starts in `Φ(K)`, its
tracks stay in the target of `Φ`, and composing with the inverse of `Φ` gives the homotopy in `N`.
Transversality is unchanged under the local diffeomorphism `Φ`. In dimension zero every
transversality condition holds, since the tangent spaces of `N` vanish, and the relative smoothing
theorem `ContinuousMap.exists_contMDiff_homotopyRel_of_isCompact_closure_range` suffices.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.36 (transversality homotopy theorem).
-/

public section

open Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ContinuousMap

variable {EX HX X EZ HZ Z EN HN N EP HP P : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IX : ModelWithCorners ℝ EX HX} {IZ : ModelWithCorners ℝ EZ HZ}
  {IN : ModelWithCorners ℝ EN HN} {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Z] [ChartedSpace HZ Z]
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace P] [ChartedSpace HP P]


/-- Following both maps by a local diffeomorphism at their common value does not change
transversality. -/
private theorem sup_range_mfderiv_comp_eq_top_iff {Φ : N → P} {h : X → N} {g : Z → N} {x : X}
    {z : Z} (hz : h x = g z) (hΦ : IsLocalDiffeomorphAt IN IP ∞ Φ (h x))
    (hh : MDifferentiableAt IX IN h x) (hg : MDifferentiableAt IZ IN g z) :
    (mfderiv IX IP (Φ ∘ h) x).range ⊔
        (((tangentSpaceCast IP (Φ (g z)) (Φ (h x))).toContinuousLinearMap).comp
          (mfderiv IZ IP (Φ ∘ g) z)).range = ⊤ ↔
      (mfderiv IX IN h x).range ⊔
        (((tangentSpaceCast IN (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤ := by
  have hΦ' : IsLocalDiffeomorphAt IN IP ∞ Φ (g z) := hz ▸ hΦ
  rw [mfderiv_comp x (hΦ.mdifferentiableAt (by simp)) hh,
    mfderiv_comp z (hΦ'.mdifferentiableAt (by simp)) hg]
  -- Over the common value, the casts are identities and both differentials of `Φ` agree.
  have key : ∀ y y' : N, y' = y → ∀ A : TangentSpace IZ z →L[ℝ] TangentSpace IN y',
      ((tangentSpaceCast IP (Φ y') (Φ y)).toContinuousLinearMap).comp
          ((mfderiv IN IP Φ y').comp A) =
        (mfderiv IN IP Φ y).comp (((tangentSpaceCast IN y' y).toContinuousLinearMap).comp A) := by
    rintro y _ rfl A
    rfl
  rw [key _ _ hz.symm, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup,
    ← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact Submodule.map_eq_top_iff (e := (hΦ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)

/-- Transversality to `Φ ∘ g` restricted to an open subset `u` of `Z`, at a point of `u`, is
transversality to `g`, when `Φ` is a local diffeomorphism at the common value. -/
private theorem sup_range_mfderiv_comp_subtypeVal_eq_top_iff {Φ : N → P}
    {h : X → N} {g : Z → N} {u : Opens Z} {x : X} {z : u} (hz : h x = g z)
    (hΦ : IsLocalDiffeomorphAt IN IP ∞ Φ (h x)) (hh : MDifferentiableAt IX IN h x)
    (hg : MDifferentiableAt IZ IN g z) :
    (mfderiv IX IP (Φ ∘ h) x).range ⊔
        (((tangentSpaceCast IP (Φ (g z)) (Φ (h x))).toContinuousLinearMap).comp
          (mfderiv IZ IP (Φ ∘ g ∘ Subtype.val) z)).range = ⊤ ↔
      (mfderiv IX IN h x).range ⊔
        (((tangentSpaceCast IN (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤ := by
  rw [← sup_range_mfderiv_comp_eq_top_iff hz hΦ hh hg]
  have hval : IsLocalDiffeomorphAt IZ IZ ∞ (Subtype.val : u → Z) z :=
    TauCeti.isLocalDiffeomorph_subtype_val z
  rw [show Φ ∘ g ∘ Subtype.val = (Φ ∘ g) ∘ (Subtype.val : u → Z) from rfl,
    hval.mfderiv_comp (by simp), ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.toLinearMap_comp (_ : TangentSpace IZ (z : Z) →L[ℝ] _),
    LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (hval.isInvertible_mfderiv (by simp)).surjective

/-- **Reduction to a compact envelope.** Let `Φ` be a partial diffeomorphism from `N` to `P` whose
source contains the closure `K` of the range of `f : X → N`, assumed compact. Suppose that for
every neighbourhood `D'` of the diagonal of `P`, the map `Φ ∘ f` is homotopic relative to `C`,
with tracks in `D'`, to a smooth map satisfying `T'`. Then `f` is homotopic relative to `C`, with
tracks in a given neighbourhood `D` of the diagonal of `N`, to a smooth map `f'` with values in the
source of `Φ` such that `Φ ∘ f'` satisfies `T'`. -/
private theorem exists_homotopyRel_of_partialDiffeomorph [T2Space P]
    (Φ : PartialDiffeomorph IN IP N P ∞) (f : C(X, N)) (hK : IsCompact (closure (range f)))
    (hKΦ : closure (range f) ⊆ Φ.source) {C : Set X} {D : Set (N × N)}
    (hD : D ∈ 𝓝ˢ (diagonal N)) (T' : (X → P) → Prop)
    (H : ∀ D' ∈ 𝓝ˢ (diagonal P), ∃ fP : C(X, P), ContMDiff IX IP ∞ fP ∧ T' fP ∧
      ∃ FP : HomotopyRel ⟨Φ ∘ f, Φ.contMDiffOn.continuousOn.comp_continuous f.continuous
          fun x ↦ hKΦ (subset_closure (mem_range_self x))⟩ fP C,
        ∀ t x, (FP (t, x), Φ (f x)) ∈ D') :
    ∃ f' : C(X, N), ContMDiff IX IN ∞ f' ∧ (∀ x, f' x ∈ Φ.source) ∧ T' (Φ ∘ f') ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  let e := Φ.toOpenPartialHomeomorph
  have hfK (x : X) : f x ∈ Φ.source := hKΦ (subset_closure (mem_range_self x))
  -- Off the compact image of `K`, any pair is allowed; near it, pairs come from `D`.
  let D' : Set (P × P) :=
    Prod.map Φ Φ '' (D ∩ Φ.source ×ˢ Φ.source) ∪ {p | p.2 ∉ Φ '' closure (range f)}
  have hD' : D' ∈ 𝓝ˢ (diagonal P) := by
    have hcl : IsClosed (Φ '' closure (range f)) :=
      (hK.image_of_continuousOn (Φ.contMDiffOn.continuousOn.mono hKΦ)).isClosed
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨p, q⟩ (rfl : p = q)
    by_cases hp : p ∈ Φ '' closure (range f)
    · obtain ⟨k, hk, rfl⟩ := hp
      have hks : (k, k) ∈ (e.prod e).source := ⟨hKΦ hk, hKΦ hk⟩
      have hDk : D ∩ Φ.source ×ˢ Φ.source ∈ 𝓝 (k, k) :=
        Filter.inter_mem (mem_nhdsSet_iff_forall.1 hD _ rfl)
          (prod_mem_nhds (Φ.open_source.mem_nhds (hKΦ hk)) (Φ.open_source.mem_nhds (hKΦ hk)))
      exact Filter.mem_of_superset ((e.prod e).image_mem_nhds hks hDk) (subset_union_left)
    · exact Filter.mem_of_superset ((hcl.isOpen_compl.preimage continuous_snd).mem_nhds hp)
        subset_union_right
  obtain ⟨fP, hfP, hT', FP, hFP⟩ := H D' hD'
  -- The tracks stay in the target of `Φ`, and read back through `Φ` they satisfy `D`.
  have htr (t : unitInterval) (x : X) : FP (t, x) ∈ Φ.target ∧ (e.symm (FP (t, x)), f x) ∈ D := by
    rcases hFP t x with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, he⟩ | hn
    · simp only [Prod.map, Prod.mk.injEq] at he
      have ha' : e a = FP (t, x) := he.1
      have hbf : b = f x := e.injOn hb (hfK x) he.2
      refine ⟨ha' ▸ e.map_source ha, ?_⟩
      rw [← ha', e.left_inv ha, ← hbf]
      exact hab
    · exact absurd (mem_image_of_mem Φ (subset_closure (mem_range_self x))) hn
  have hmem (x : X) : fP x ∈ Φ.target := by simpa using (htr 1 x).1
  let f' : C(X, N) := ⟨e.symm ∘ fP, e.continuousOn_symm.comp_continuous fP.continuous hmem⟩
  have hΦf' : Φ ∘ f' = fP := funext fun x ↦ e.right_inv (hmem x)
  refine ⟨f', Φ.symm.contMDiffOn.comp_contMDiff hfP hmem, fun x ↦ e.map_target (hmem x),
    hΦf' ▸ hT', ⟨⟨⟨fun p ↦ e.symm (FP p), e.continuousOn_symm.comp_continuous FP.continuous
      fun p ↦ (htr p.1 p.2).1⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩,
    fun t x ↦ (htr t x).2⟩
  · change e.symm (FP (0, x)) = f x
    rw [FP.apply_zero]
    exact e.left_inv (hfK x)
  · change e.symm (FP (1, x)) = e.symm (fP x)
    rw [FP.apply_one]
  · simp only [ContinuousMap.coe_mk]
    rw [FP.eq_fst t hx]
    exact e.left_inv (hfK x)

/-- The open subset of `Z` that `g` maps into the source of `Φ`. -/
private def sourceOpens (Φ : PartialDiffeomorph IN IP N P ∞) {g : Z → N} (hg : Continuous g) :
    Opens Z :=
  ⟨g ⁻¹' Φ.source, Φ.open_source.preimage hg⟩

/-- On the open subset `sourceOpens Φ hg`, the map `Φ ∘ g` is a smooth topological embedding. -/
private theorem contMDiff_isEmbedding_sourceOpens (Φ : PartialDiffeomorph IN IP N P ∞)
    {g : Z → N} (hg : ContMDiff IZ IN ∞ g) (hgi : IsEmbedding g) :
    ContMDiff IZ IP ∞ (Φ ∘ g ∘ (Subtype.val : sourceOpens Φ hg.continuous → Z)) ∧
      IsEmbedding (Φ ∘ g ∘ (Subtype.val : sourceOpens Φ hg.continuous → Z)) :=
  ⟨Φ.contMDiffOn.comp_contMDiff (hg.comp contMDiff_subtypeVal) fun z ↦ z.property,
    Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp
      ((hgi.comp IsEmbedding.subtypeVal).codRestrict _ fun z ↦ z.property)⟩

/-- A map `k` into the source of `Φ`, transverse to `g` at the points `z` with `k x = g z`, is
followed by `Φ` a map transverse to `Φ ∘ g` on `sourceOpens Φ hg`. -/
private theorem sup_range_mfderiv_comp_sourceOpens_eq_top (Φ : PartialDiffeomorph IN IP N P ∞)
    {g : Z → N} (hg : ContMDiff IZ IN ∞ g) {k : X → N} {x : X} (hk : MDifferentiableAt IX IN k x)
    (hkΦ : k x ∈ Φ.source) (z : sourceOpens Φ hg.continuous) (hxz : Φ (k x) = Φ (g z))
    (htr : k x = g z →
      (mfderiv IX IN k x).range ⊔
        (((tangentSpaceCast IN (g z) (k x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤) :
    (mfderiv IX IP (fun y ↦ Φ (k y)) x).range ⊔
      (((tangentSpaceCast IP (Φ (g z)) (Φ (k x))).toContinuousLinearMap).comp
        (mfderiv IZ IP (Φ ∘ g ∘ Subtype.val) z)).range = ⊤ := by
  have hkz : k x = g z := Φ.toOpenPartialHomeomorph.injOn hkΦ z.property hxz
  exact (sup_range_mfderiv_comp_subtypeVal_eq_top_iff hkz (Φ.isLocalDiffeomorphAt _ _ _ hkΦ) hk
    (hg.mdifferentiableAt (by simp))).2 (htr hkz)

/-- A map `k` into the source of `Φ` whose composite with `Φ` is transverse to `Φ ∘ g` on
`sourceOpens Φ hg` is transverse to `g`. -/
private theorem sup_range_mfderiv_eq_top_of_comp_sourceOpens (Φ : PartialDiffeomorph IN IP N P ∞)
    {g : Z → N} (hg : ContMDiff IZ IN ∞ g) {k : X → N} {x : X} (hk : MDifferentiableAt IX IN k x)
    (hkΦ : k x ∈ Φ.source) {z : Z} (hxz : k x = g z)
    (htr : ∀ z' : sourceOpens Φ hg.continuous, Φ (k x) = Φ (g z') →
      (mfderiv IX IP (fun y ↦ Φ (k y)) x).range ⊔
        (((tangentSpaceCast IP (Φ (g z')) (Φ (k x))).toContinuousLinearMap).comp
          (mfderiv IZ IP (Φ ∘ g ∘ Subtype.val) z')).range = ⊤) :
    (mfderiv IX IN k x).range ⊔
      (((tangentSpaceCast IN (g z) (k x)).toContinuousLinearMap).comp
        (mfderiv IZ IN g z)).range = ⊤ := by
  have hz : g z ∈ Φ.source := hxz ▸ hkΦ
  exact (sup_range_mfderiv_comp_subtypeVal_eq_top_iff (z := ⟨z, hz⟩) hxz
    (Φ.isLocalDiffeomorphAt _ _ _ hkΦ) hk (hg.mdifferentiableAt (by simp))).1
    (htr ⟨z, hz⟩ (congrArg Φ hxz))

section Main

variable [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] [T2Space X] [SigmaCompactSpace X]
  [IN.Boundaryless] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N] [SigmaCompactSpace N]
  [IZ.Boundaryless] [FiniteDimensional ℝ EZ] [IsManifold IZ ∞ Z] {g : Z → N}

/-- **Relative transversality homotopy theorem into a non-compact target.** Let `f : X → N` be a
continuous map from a Hausdorff σ-compact manifold without boundary into a Hausdorff σ-compact
manifold without boundary, whose image has compact closure, `C ⊆ X` closed, and `g : Z → N` a
smooth topological embedding of a manifold without boundary. If `f` is smooth on a neighbourhood
`U` of `C` and transverse to `g` at the points of `C`, then `f` is homotopic relative to `C` to a
smooth map transverse to `g`, by a homotopy whose tracks stay in a given neighbourhood `D` of the
diagonal. -/
theorem exists_contMDiff_homotopyRel_transverse_of_isCompact_closure_range [IX.Boundaryless]
    (f : C(X, N)) (hf : IsCompact (closure (range f))) {C U : Set X} (hC : IsClosed C)
    (hU : U ∈ 𝓝ˢ C) (hfU : ContMDiffOn IX IN ∞ f U) (hg : ContMDiff IZ IN ∞ g)
    (hgi : IsEmbedding g)
    (htr : ∀ q ∈ C, ∀ z, f q = g z →
      (mfderiv IX IN f q).range ⊔
        (((tangentSpaceCast IN (g z) (f q)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤)
    {D : Set (N × N)} (hD : D ∈ 𝓝ˢ (diagonal N)) :
    ∃ f' : C(X, N), ContMDiff IX IN ∞ f' ∧
      (∀ q z, f' q = g z →
        (mfderiv IX IN f' q).range ⊔
          (((tangentSpaceCast IN (g z) (f' q)).toContinuousLinearMap).comp
            (mfderiv IZ IN g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  obtain h0 | ⟨n, hn⟩ : Module.finrank ℝ EN = 0 ∨ ∃ n, Module.finrank ℝ EN = n + 1 :=
    (Nat.eq_zero_or_pos _).imp_right fun h ↦ ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  · -- In dimension zero every transversality condition holds, and smoothing suffices.
    have : Subsingleton EN := Module.finrank_zero_iff.mp h0
    obtain ⟨f', hf', F, hF⟩ :=
      f.exists_contMDiff_homotopyRel_of_isCompact_closure_range ⊤ hf hC hU hfU hD
    refine ⟨f', hf', fun q _ _ ↦ ?_, F, hF⟩
    have : Subsingleton (TangentSpace IN (f' q)) := ‹Subsingleton EN›
    exact Subsingleton.elim _ _
  obtain ⟨P, _, _, _, _, _, Φ, hΦ⟩ := hf.exists_partialDiffeomorph_compactSpace (I := IN) hn
  have hfΦ (q : X) : f q ∈ Φ.source := hΦ (subset_closure (mem_range_self q))
  let u := sourceOpens Φ hg.continuous
  let gP : u → P := Φ ∘ g ∘ Subtype.val
  obtain ⟨hgP, hgPi⟩ := contMDiff_isEmbedding_sourceOpens Φ hg hgi
  obtain ⟨f', hf', hf'Φ, hT', F, hF⟩ :=
    exists_homotopyRel_of_partialDiffeomorph (IX := IX) (C := C) Φ f hf hΦ hD
    (fun k ↦ ∀ q (z : u), k q = gP z →
      (mfderiv IX (𝓡 (n + 1)) k q).range ⊔
        (((tangentSpaceCast (𝓡 (n + 1)) (gP z) (k q)).toContinuousLinearMap).comp
          (mfderiv IZ (𝓡 (n + 1)) gP z)).range = ⊤)
    fun D' hD' ↦ exists_contMDiff_homotopyRel_transverse
      ⟨Φ ∘ f, Φ.contMDiffOn.continuousOn.comp_continuous f.continuous hfΦ⟩ hC hU
      (Φ.contMDiffOn.comp hfU fun q _ ↦ hfΦ q) hgP hgPi
      (fun q hq z hqz ↦ sup_range_mfderiv_comp_sourceOpens_eq_top Φ hg
        ((hfU.contMDiffAt (mem_nhdsSet_iff_forall.1 hU q hq)).mdifferentiableAt (by simp))
        (hfΦ q) z hqz (htr q hq z)) hD'
  refine ⟨f', hf', fun q z hqz ↦ ?_, F, hF⟩
  exact sup_range_mfderiv_eq_top_of_comp_sourceOpens Φ hg (hf'.mdifferentiableAt (by simp))
    (hf'Φ q) hqz (hT' q)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Relative transversality homotopy theorem into a non-compact target, for a manifold with
boundary.** The analogue of
`ContinuousMap.exists_contMDiff_homotopyRel_transverse_of_isCompact_closure_range` for a source `M`
modelled on the half-space `𝓡∂ (d + 1)`: if `f` is smooth near `C` and its restrictions to the
interior and to the boundary of `M` are transverse to `g` at the points of `C`, then `f` is
homotopic relative to `C`, within `D`, to a smooth map whose restrictions to the interior and to
the boundary are transverse to `g`. -/
theorem exists_contMDiff_homotopyRel_transverse_halfSpace_of_isCompact_closure_range
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M] (f : C(M, N))
    (hf : IsCompact (closure (range f))) {C U : Set M} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C)
    (hfU : ContMDiffOn (𝓡∂ (d + 1)) IN ∞ f U) (hg : ContMDiff IZ IN ∞ g) (hgi : IsEmbedding g)
    (hint : ∀ x : (𝓡∂ (d + 1)).interior M, (x : M) ∈ C → ∀ z, f x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IN (fun x : (𝓡∂ (d + 1)).interior M ↦ f x)
          x).range ⊔
        (((tangentSpaceCast IN (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤)
    (hbd : ∀ x : (𝓡∂ (d + 1)).boundary M, (x : M) ∈ C → ∀ z, f x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IN (fun x : (𝓡∂ (d + 1)).boundary M ↦ f x)
          x).range ⊔
        (((tangentSpaceCast IN (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤)
    {D : Set (N × N)} (hD : D ∈ 𝓝ˢ (diagonal N)) :
    ∃ f' : C(M, N), ContMDiff (𝓡∂ (d + 1)) IN ∞ f' ∧
      (∀ (x : (𝓡∂ (d + 1)).interior M) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IN (fun x : (𝓡∂ (d + 1)).interior M ↦ f' x)
            x).range ⊔
          (((tangentSpaceCast IN (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IN g z)).range = ⊤) ∧
      (∀ (x : (𝓡∂ (d + 1)).boundary M) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IN (fun x : (𝓡∂ (d + 1)).boundary M ↦ f' x)
            x).range ⊔
          (((tangentSpaceCast IN (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IN g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  obtain h0 | ⟨n, hn⟩ : Module.finrank ℝ EN = 0 ∨ ∃ n, Module.finrank ℝ EN = n + 1 :=
    (Nat.eq_zero_or_pos _).imp_right fun h ↦ ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  · -- In dimension zero every transversality condition holds, and smoothing suffices.
    have : Subsingleton EN := Module.finrank_zero_iff.mp h0
    obtain ⟨f', hf', F, hF⟩ :=
      f.exists_contMDiff_homotopyRel_of_isCompact_closure_range ⊤ hf hC hU hfU hD
    refine ⟨f', hf', fun x _ _ ↦ ?_, fun x _ _ ↦ ?_, F, hF⟩ <;>
    · have : Subsingleton (TangentSpace IN (f' x)) := ‹Subsingleton EN›
      exact Subsingleton.elim _ _
  obtain ⟨P, _, _, _, _, _, Φ, hΦ⟩ := hf.exists_partialDiffeomorph_compactSpace (I := IN) hn
  have hfΦ (q : M) : f q ∈ Φ.source := hΦ (subset_closure (mem_range_self q))
  let u := sourceOpens Φ hg.continuous
  let gP : u → P := Φ ∘ g ∘ Subtype.val
  obtain ⟨hgP, hgPi⟩ := contMDiff_isEmbedding_sourceOpens Φ hg hgi
  have hdf (q : M) (hq : q ∈ C) : MDifferentiableAt (𝓡∂ (d + 1)) IN f q :=
    (hfU.contMDiffAt (mem_nhdsSet_iff_forall.1 hU q hq)).mdifferentiableAt (by simp)
  have hi (x : (𝓡∂ (d + 1)).interior M) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (𝓡∂ (d + 1)) Subtype.val x :=
    (ModelWithCorners.contMDiff_subtypeVal_interior (n := 1) _ x).mdifferentiableAt one_ne_zero
  have hb (x : (𝓡∂ (d + 1)).boundary M) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡∂ (d + 1)) Subtype.val x :=
    (TauCeti.contMDiff_subtypeVal_boundary (k := 1) x).mdifferentiableAt one_ne_zero
  obtain ⟨f', hf', hf'Φ, ⟨hTi, hTb⟩, F, hF⟩ :=
    exists_homotopyRel_of_partialDiffeomorph (IX := 𝓡∂ (d + 1)) (C := C) Φ f hf hΦ hD
    (fun k ↦
      (∀ (x : (𝓡∂ (d + 1)).interior M) (z : u), k x = gP z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (𝓡 (n + 1))
            (fun x : (𝓡∂ (d + 1)).interior M ↦ k x) x).range ⊔
          (((tangentSpaceCast (𝓡 (n + 1)) (gP z) (k x)).toContinuousLinearMap).comp
            (mfderiv IZ (𝓡 (n + 1)) gP z)).range = ⊤) ∧
      ∀ (x : (𝓡∂ (d + 1)).boundary M) (z : u), k x = gP z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 (n + 1))
            (fun x : (𝓡∂ (d + 1)).boundary M ↦ k x) x).range ⊔
          (((tangentSpaceCast (𝓡 (n + 1)) (gP z) (k x)).toContinuousLinearMap).comp
            (mfderiv IZ (𝓡 (n + 1)) gP z)).range = ⊤)
    fun D' hD' ↦ by
      obtain ⟨fP, hfP, hTi, hTb, FP, hFP⟩ := exists_contMDiff_homotopyRel_transverse_halfSpace
        ⟨Φ ∘ f, Φ.contMDiffOn.continuousOn.comp_continuous f.continuous hfΦ⟩
        hC hU (Φ.contMDiffOn.comp hfU fun q _ ↦ hfΦ q) hgP hgPi
        (fun x hx z hxz ↦ sup_range_mfderiv_comp_sourceOpens_eq_top Φ hg
          ((hdf x hx).comp x (hi x)) (hfΦ x) z hxz (hint x hx z))
        (fun x hx z hxz ↦ sup_range_mfderiv_comp_sourceOpens_eq_top Φ hg
          ((hdf x hx).comp x (hb x)) (hfΦ x) z hxz (hbd x hx z)) hD'
      exact ⟨fP, hfP, ⟨hTi, hTb⟩, FP, hFP⟩
  have hdf' (q : M) : MDifferentiableAt (𝓡∂ (d + 1)) IN f' q := hf'.mdifferentiableAt (by simp)
  refine ⟨f', hf', fun x z hxz ↦ ?_, fun x z hxz ↦ ?_, F, hF⟩
  · exact sup_range_mfderiv_eq_top_of_comp_sourceOpens Φ hg ((hdf' x).comp x (hi x)) (hf'Φ x) hxz
      (hTi x)
  · exact sup_range_mfderiv_eq_top_of_comp_sourceOpens Φ hg ((hdf' x).comp x (hb x)) (hf'Φ x) hxz
      (hTb x)

/-- **Relative transversality homotopy theorem into a non-compact target, for a manifold with
corners.** The analogue of
`ContinuousMap.exists_contMDiff_homotopyRel_transverse_of_isCompact_closure_range` for a source `M`
modelled on the quadrant `𝓡c d`: if `f` is smooth near `C` and its restriction to every depth
stratum of `M` is transverse to `g` at the points of `C`, then `f` is homotopic relative to `C`,
within `D`, to a smooth map whose restriction to every depth stratum is transverse to `g`. -/
theorem exists_contMDiff_homotopyRel_transverse_quadrant_of_isCompact_closure_range
    [ChartedSpace (EuclideanQuadrant d) M] [IsManifold (𝓡c d) ∞ M] (f : C(M, N))
    (hf : IsCompact (closure (range f))) {C U : Set M} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C)
    (hfU : ContMDiffOn (𝓡c d) IN ∞ f U) (hg : ContMDiff IZ IN ∞ g) (hgi : IsEmbedding g)
    (htr : ∀ k, ∀ x : (𝓡c d).depthStratum M k, (x : M) ∈ C → ∀ z, f x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IN
          (fun x : (𝓡c d).depthStratum M k ↦ f x) x).range ⊔
        (((tangentSpaceCast IN (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤)
    {D : Set (N × N)} (hD : D ∈ 𝓝ˢ (diagonal N)) :
    ∃ f' : C(M, N), ContMDiff (𝓡c d) IN ∞ f' ∧
      (∀ k, ∀ (x : (𝓡c d).depthStratum M k) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IN
            (fun x : (𝓡c d).depthStratum M k ↦ f' x) x).range ⊔
          (((tangentSpaceCast IN (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IN g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  have : IsManifold (𝓡c d) 1 M := .of_le (n := ∞) (by simp)
  have hσ (k : ℕ) (x : (𝓡c d).depthStratum M k) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) (𝓡c d) Subtype.val x :=
    ((TauCeti.isImmersion_subtypeVal_depthStratum (r := 1)).contMDiff x).mdifferentiableAt
      one_ne_zero
  obtain h0 | ⟨n, hn⟩ : Module.finrank ℝ EN = 0 ∨ ∃ n, Module.finrank ℝ EN = n + 1 :=
    (Nat.eq_zero_or_pos _).imp_right fun h ↦ ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  · -- In dimension zero every transversality condition holds, and smoothing suffices.
    have : Subsingleton EN := Module.finrank_zero_iff.mp h0
    obtain ⟨f', hf', F, hF⟩ :=
      f.exists_contMDiff_homotopyRel_of_isCompact_closure_range ⊤ hf hC hU hfU hD
    refine ⟨f', hf', fun _ x _ _ ↦ ?_, F, hF⟩
    have : Subsingleton (TangentSpace IN (f' x)) := ‹Subsingleton EN›
    exact Subsingleton.elim _ _
  obtain ⟨P, _, _, _, _, _, Φ, hΦ⟩ := hf.exists_partialDiffeomorph_compactSpace (I := IN) hn
  have hfΦ (q : M) : f q ∈ Φ.source := hΦ (subset_closure (mem_range_self q))
  let u := sourceOpens Φ hg.continuous
  let gP : u → P := Φ ∘ g ∘ Subtype.val
  obtain ⟨hgP, hgPi⟩ := contMDiff_isEmbedding_sourceOpens Φ hg hgi
  obtain ⟨f', hf', hf'Φ, hT, F, hF⟩ :=
    exists_homotopyRel_of_partialDiffeomorph (IX := 𝓡c d) (C := C) Φ f hf hΦ hD
    (fun k' ↦ ∀ k, ∀ (x : (𝓡c d).depthStratum M k) (z : u), k' x = gP z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) (𝓡 (n + 1))
          (fun x : (𝓡c d).depthStratum M k ↦ k' x) x).range ⊔
        (((tangentSpaceCast (𝓡 (n + 1)) (gP z) (k' x)).toContinuousLinearMap).comp
          (mfderiv IZ (𝓡 (n + 1)) gP z)).range = ⊤)
    fun D' hD' ↦ exists_contMDiff_homotopyRel_transverse_quadrant
      ⟨Φ ∘ f, Φ.contMDiffOn.continuousOn.comp_continuous f.continuous hfΦ⟩
      hC hU (Φ.contMDiffOn.comp hfU fun q _ ↦ hfΦ q) hgP hgPi
      (fun k x hx z hxz ↦ sup_range_mfderiv_comp_sourceOpens_eq_top Φ hg
        (((hfU.contMDiffAt (mem_nhdsSet_iff_forall.1 hU x hx)).mdifferentiableAt
          (by simp)).comp x (hσ k x)) (hfΦ x) z hxz (htr k x hx z)) hD'
  refine ⟨f', hf', fun k x z hxz ↦ ?_, F, hF⟩
  exact sup_range_mfderiv_eq_top_of_comp_sourceOpens Φ hg
    ((hf'.mdifferentiableAt (by simp)).comp x (hσ k x)) (hf'Φ x) hxz (hT k x)

end Main

end ContinuousMap
