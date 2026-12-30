/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Along
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.OrbitSubmersion

import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice

/-!
# Local presentations of toric orbifolds by the torus and an isotropy group

Let `(σ, π : G → T, μ)` present a connected symplectic toric orbifold `P / ker π` for a compact
torus `T` (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). The group `G` is not determined by
the orbifold: Delzant's construction and the bundle of unitary frames present the same orbifold by
different groups. This file shows that near the class of a point `x ∈ P` the orbifold has a
presentation by the group `T × G_x` and its projection to `T`, where `G_x` is the stabilizer of `x`
in `G`. So the homomorphism `π` can be replaced, locally, by one which depends only on the isotropy
group. Two presentations by different groups `G₁` and `G₂` with isomorphic isotropy groups thus have
local presentations by one and the same group.

Let `s : S → P` be a slice at `x` for the action of `A = G_x`. The group `G × A` acts on `G × S` by
`(g, a) • (h, y) = (g h a⁻¹, a • y)` (`TauCeti.AssociatedProd`), and there are two orbit submersions
(`TauCeti.IsOrbitSubmersion`)

* `G × S → P`, `(g, y) ↦ g • s y`, along the projection `G × A → G`, onto an open subset of `P`;
* `G × S → T × S`, `(g, y) ↦ (π g, y)`, along `π × id : G × A → T × A`, which is surjective.

The presentation on `P` pulls back along the first map to one on `G × S`, which descends along the
second to one on `T × S`.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_of_isSliceAlong`: the presentation on
  `T × S` for a slice `s : S → P`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_prod_stabilizer`: the presentation by
  `T × G_x` near the class of `x`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalence of
  Lie groupoids).
-/

public section

noncomputable section

open Function Module MulAction Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} [IT.Boundaryless]
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  [CompactSpace T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}
  [PreconnectedSpace (orbitRel.Quotient π.ker P)]

omit [FiniteDimensional ℝ ET] [IT.Boundaryless] [CompactSpace T] [I.Boundaryless]
  [IP.Boundaryless] [PreconnectedSpace (orbitRel.Quotient π.ker P)] in
/-- By the invariance of `μ`, the function `(g, y) ↦ μ (g • s y)` on `G × S` is the pullback of
`(t, y) ↦ μ (s y)` along `G × S → T × S`. -/
private theorem comp_smul_eq_comp_map (h : σ.IsToricOrbifoldPresentation I π μ) {A S : Type*}
    [Group A] {θ : A →* G} {s : S → P} :
    (μ ∘ fun q : AssociatedProd θ S ↦ q.fst • s q.snd) =
      (fun q : AssociatedProd (π.comp θ) S ↦ μ (s q.snd)) ∘ AssociatedProd.map π :=
  funext fun q ↦ by simp only [comp_apply, AssociatedProd.snd_map, h.apply_smul_eq]

section Slice

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [Group A] [LieGroup IA ∞ A]
  [CompactSpace A]
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [J.Boundaryless]
  {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] [ChartedSpace HS S] [IsManifold J ∞ S]
  [MulAction A S] [ContMDiffSMul IA J ∞ A S]

omit [IT.Boundaryless] in
omit [IT.Boundaryless] in
/-- The presentation `(σ, π, μ)` pulls back along `(g, y) ↦ g • s y` to a presentation on `G × S` by
the group `G × A`, for a slice `s : S → P` along `A → G`. -/
private theorem mpullback_associatedProd (h : σ.IsToricOrbifoldPresentation I π μ) {θ : A →* G}
    {s : S → P} (hs : IsSliceAlong I IA J IP θ s)
    (hF : IsOrbitSubmersion (I.prod IA) I (I.prod J) IP (MonoidHom.fst G A)
      fun q : AssociatedProd θ S ↦ q.fst • s q.snd) :
    haveI := AssociatedProd.contMDiffSMul (J := J) (S := S) hs.contMDiff_hom
    IsToricOrbifoldPresentation (I.prod IA)
      (SmoothForm.mpullback (fun q : AssociatedProd θ S ↦ q.fst • s q.snd)
        hF.isSubmersion.contMDiff σ)
      (π.comp (MonoidHom.fst G A))
      ((fun q : AssociatedProd (π.comp θ) S ↦ μ (s q.snd)) ∘ AssociatedProd.map π) := by
  have := AssociatedProd.contMDiffSMul (J := J) (S := S) hs.contMDiff_hom
  have : ContinuousSMul A S := ContMDiffSMul.continuousSMul (I := IA) (I' := J) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  have := AssociatedProd.properSMul (S := S) hs.contMDiff_hom.continuous
  have : IsClosed ((π.comp (MonoidHom.fst G A)).ker : Set (G × A)) :=
    isClosed_singleton.preimage (h.contMDiff_hom.continuous.comp continuous_fst)
  rw [← h.comp_smul_eq_comp_map]
  -- An element of `G` preserving the orbits of the kernel in the open set `G • s(S)` lies in it.
  refine h.mpullback hF inferInstance fun g hg ↦ ?_
  obtain ⟨q⟩ := (inferInstance : Nonempty (AssociatedProd θ S))
  refine h.mem_ker_of_eventually (x := q.fst • s q.snd) ?_
  filter_upwards [hF.isSubmersion.isOpenMap.range_mem_nhds q] with x ⟨q', hq'⟩
  exact hq' ▸ hg q'

/-- **Local presentations of a toric orbifold along a slice.** Let `(σ, π : G → T, μ)` present a
connected toric orbifold `P / ker π` for a compact torus `T`, and let `s : S → P` be a slice along
`θ : A → G`, with `A` compact. Then the open part `G • s(S) / ker π` of the orbifold has a toric
orbifold presentation on `T × S` by the group `T × A` and its projection to `T`, for the action
`(t, a) • (u, y) = (t u π(θ a)⁻¹, a • y)` and the moment map `(u, y) ↦ μ (s y)`. The identification
with this open part is `[π g, y] ↦ [g • s y]`. -/
theorem exists_of_isSliceAlong (h : σ.IsToricOrbifoldPresentation I π μ) {θ : A →* G} {s : S → P}
    (hs : IsSliceAlong I IA J IP θ s) :
    haveI := AssociatedProd.contMDiffSMul (J := J) (S := S) (IA := IA) (I := IT) (n := ∞)
      (θ := π.comp θ) (h.contMDiff_hom.comp hs.contMDiff_hom)
    ∃ (Ω : SmoothTwoForm (IT.prod J) (AssociatedProd (π.comp θ) S))
      (φ : Quotient (orbitRel (MonoidHom.fst T A).ker (AssociatedProd (π.comp θ) S)) →
        Quotient (orbitRel π.ker P)),
      Ω.IsToricOrbifoldPresentation (IT.prod IA) (MonoidHom.fst T A) (fun q ↦ μ (s q.snd)) ∧
      IsToricOrbifoldMap Ω (MonoidHom.fst T A) (fun q ↦ μ (s q.snd)) σ π μ φ ∧
      IsOpenEmbedding φ ∧
      ∀ (g : G) (y : S), φ (Quotient.mk _ (.mk _ (π g) y)) = Quotient.mk _ (g • s y) := by
  have := AssociatedProd.contMDiffSMul (J := J) (S := S) hs.contMDiff_hom
  have := AssociatedProd.contMDiffSMul (J := J) (S := S) (IA := IA) (I := IT) (n := ∞)
    (θ := π.comp θ) (h.contMDiff_hom.comp hs.contMDiff_hom)
  have : ContinuousSMul A S := ContMDiffSMul.continuousSMul (I := IA) (I' := J) ∞
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup IT ∞
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  have hθ := hs.contMDiff_hom.continuous
  -- The product `G × S`, with the action of `G × A`, covers a part of `P` and the product `T × S`.
  have hF := hs.isOrbitSubmersion
  have hρ := AssociatedProd.isOrbitSubmersion_map (S := S) (J := J) (IA := IA) hθ h.contMDiff_hom
    h.surjective_hom h.surjective_groupLieAlgebraMap
  have hρs := AssociatedProd.surjective_map (θ := θ) (S := S) h.surjective_hom
  have hM := h.mpullback_associatedProd hs hF
  -- The pulled-back presentation on `G × S` descends to `T × S`.
  have := AssociatedProd.properSMul (S := S) (θ := π.comp θ) (h.contMDiff_hom.continuous.comp hθ)
  have : IsClosed ((MonoidHom.fst T A).ker : Set (T × A)) :=
    isClosed_singleton.preimage continuous_fst
  obtain ⟨Ω, hΩ, hN⟩ := exists_mpullback_eq (π := MonoidHom.fst T A) hρ hM hρs contMDiff_fst
    inferInstance
  have : ContinuousConstSMul G P :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IP) (n := ∞) g).continuous⟩
  have hφ := isToricOrbifoldMap_quotientMap (σ := σ) (π := π) hF rfl h.apply_smul_eq
  rw [h.comp_smul_eq_comp_map] at hφ
  -- The projection from `G × S` to `T × S` induces an isomorphism of toric orbifolds.
  have hπ : (MonoidHom.fst T A).comp (π.prodMap (MonoidHom.id A)) = π.comp (MonoidHom.fst G A) :=
    MonoidHom.ext fun _ ↦ rfl
  have hker := (MonoidHom.comap_ker (MonoidHom.fst T A) (π.prodMap (MonoidHom.id A))).trans
    (congrArg _ hπ)
  have he := isToricOrbifoldIso_quotientHomeomorph (σ := Ω) (π := MonoidHom.fst T A)
    (μ := fun q ↦ μ (s q.snd)) hρ hπ hN.apply_smul_eq hρs
  rw [hΩ] at he
  refine ⟨Ω, hF.quotientMap (π.comap_ker _) ∘ (hρ.quotientHomeomorph hker hρs).symm, hN,
    hφ.comp (he.symm hM hN).toIsToricOrbifoldMap hM.surjective_hom,
    (hF.isOpenEmbedding_quotientMap _).comp (Homeomorph.isOpenEmbedding _), fun g y ↦ ?_⟩
  have hgy := (hρ.quotientHomeomorph hker hρs).symm_apply_apply
    (Quotient.mk _ (.mk θ g y))
  rw [hρ.coe_quotientHomeomorph, hρ.quotientMap_mk, AssociatedProd.map_mk] at hgy
  rw [comp_apply, hgy]
  exact hF.quotientMap_mk _ _

end Slice

/-- **Local presentations of a toric orbifold by the torus and an isotropy group.** Let
`(σ, π : G → T, μ)` present a connected toric orbifold `P / ker π` for a compact torus `T`, and let
`x ∈ P` have stabilizer `G_x`. There are a smooth linear action of `G_x` on a subspace `V` of the
model space of `P`, a `G_x`-invariant open neighbourhood `W` of `0` in `V` and a slice `s : W → P`
with `s 0 = x`, such that a neighbourhood of the class of `x` in the orbifold has a toric orbifold
presentation on `T × W` by the group `T × G_x` and its projection to `T`. The action is
`(t, k) • (u, w) = (t u π(k)⁻¹, k • w)`, the moment map is `(u, w) ↦ μ (s w)`, and the
identification with the neighbourhood is `[π g, w] ↦ [g • s w]`.

The group `T × G_x` and its homomorphism to `T` depend on `G` only through the isotropy group `G_x`.
The Lie group structure of `G_x` is given by `d`. -/
theorem exists_prod_stabilizer (h : σ.IsToricOrbifoldPresentation I π μ) (x : P)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I (stabilizer G x) F) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    ∃ (V : Submodule ℝ EP) (_ : DistribMulAction (stabilizer G x) V)
      (_ : ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (stabilizer G x) V) (W : Opens V)
      (_ : MulAction (stabilizer G x) W)
      (_ : ContMDiffSMul (IT.prod 𝓘(ℝ, F)) (IT.prod 𝓘(ℝ, V)) ∞ (T × stabilizer G x)
        (AssociatedProd (π.comp (stabilizer G x).subtype) W))
      (s : W → P) (h0 : (0 : V) ∈ W)
      (Ω : SmoothTwoForm (IT.prod 𝓘(ℝ, V)) (AssociatedProd (π.comp (stabilizer G x).subtype) W))
      (φ : Quotient (orbitRel (MonoidHom.fst T (stabilizer G x)).ker
        (AssociatedProd (π.comp (stabilizer G x).subtype) W)) → Quotient (orbitRel π.ker P)),
      (∀ (k : stabilizer G x) (w : W), ((k • w : W) : V) = k • (w : V)) ∧
      IsSliceAlong I 𝓘(ℝ, F) 𝓘(ℝ, V) IP (stabilizer G x).subtype s ∧ s ⟨0, h0⟩ = x ∧
      Ω.IsToricOrbifoldPresentation (IT.prod 𝓘(ℝ, F)) (MonoidHom.fst T (stabilizer G x))
        (fun q ↦ μ (s q.snd)) ∧
      IsToricOrbifoldMap Ω (MonoidHom.fst T (stabilizer G x)) (fun q ↦ μ (s q.snd)) σ π μ φ ∧
      IsOpenEmbedding φ ∧
      ∀ (g : G) (w : W), φ (Quotient.mk _ (.mk _ (π g) w)) = Quotient.mk _ (g • s w) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := h.properSMul
  have hK : IsCompact (stabilizer G x : Set G) := ProperSMul.isCompact_stabilizer x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hK
  have := d.contMDiffSMul (I'' := IP) (M := P)
  -- A smooth equivariant slice `ι` at `x`, on an invariant complement `V` of the orbit directions.
  obtain ⟨V, _, _, hV, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := IP) I hK (F := F)
  obtain ⟨ι, hι, hι0, hdι, hιK⟩ := exists_equivariant_contMDiff_mfderiv_eq (I' := IP) 𝓘(ℝ, F)
    (K := stabilizer G x) (p := x) (fun k ↦ k.property) V.subtypeL hVK
  have : ContinuousSMul (stabilizer G x) V :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) ∞
  obtain ⟨W, hW⟩ := exists_isLinearSlice_of_finiteDimensional (I := I) (IM := IP)
    (K := stabilizer G x) (σ := ι) (.of_forall hι) (.of_forall fun v k ↦ hιK k v)
    (by rw [hι0]) (by rw [hdι]; exact V.subtype_injective)
    (by rw [hdι, hι0]; exact hV)
  let W' : Opens V := ⟨W, hW.isOpen⟩
  let _ : MulAction (stabilizer G x) W' :=
    { smul := fun k w ↦ ⟨k • (w : V), hW.smul_mem k w w.property⟩
      one_smul := fun w ↦ Subtype.ext (one_smul _ (w : V))
      mul_smul := fun k k' w ↦ Subtype.ext (mul_smul k k' (w : V)) }
  have : ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (stabilizer G x) W' :=
    ⟨(ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_fst.smul
      (contMDiff_subtypeVal.comp contMDiff_snd) : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
        fun p : stabilizer G x × W' ↦ p.1 • (p.2 : V))⟩
  have : Nonempty W' := ⟨⟨0, hW.zero_mem⟩⟩
  have hs := IsLinearSlice.isSliceAlong (W := W') hW d fun _ _ ↦ rfl
  obtain ⟨Ω, φ, hΩ⟩ := h.exists_of_isSliceAlong hs
  exact ⟨V, _, inferInstance, W', _, _, _, hW.zero_mem, Ω, φ, fun _ _ ↦ rfl, hs, hι0, hΩ⟩

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
