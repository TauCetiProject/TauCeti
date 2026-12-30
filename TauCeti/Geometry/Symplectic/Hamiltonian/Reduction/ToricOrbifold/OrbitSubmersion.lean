/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.OrbitSubmersion
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism

import TauCeti.Geometry.Manifold.GroupAction.NormalSubgroup
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitSubmersion
import TauCeti.Geometry.Symplectic.Manifold.Descent

/-!
# Changing the group of a toric orbifold presentation

A symplectic toric orbifold for a torus `T` is presented as `P / ker π` by a manifold `P` with a
closed two-form `σ`, an action of a Lie group `G`, a surjective homomorphism `π : G → T` and a
moment map `μ` (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). The same orbifold has
presentations by different groups `G`, on manifolds of different dimensions. This file relates
presentations by two groups `G'` and `G`, acting on `M` and `P`, along an orbit submersion
`F : M → P` over a homomorphism `χ : G' → G` (`TauCeti.IsOrbitSubmersion`): `F` is an equivariant
submersion whose fibres are the orbits of the kernel of `χ`, which acts freely and properly on `M`.

* The pullback `(F^* σ, π ∘ χ, μ ∘ F)` of a presentation is a presentation of the open part
  `F(M) / ker π` of the orbifold, if `T` acts effectively on this part and the kernel of `π ∘ χ`
  acts properly on `M`. Effectiveness is automatic if the orbifold is connected and `T` is compact.
* If `F` is surjective, every presentation on `M` by `π ∘ χ` with moment map `μ ∘ F` is the pullback
  of a presentation on `P` by `π`.

In both cases `F` induces a map of toric orbifolds
(`TauCeti.SmoothTwoForm.IsToricOrbifoldMap`), which is an isomorphism if `F` is surjective.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.mem_ker_of_eventually`: the torus acts
  effectively on every nonempty open subset of a connected toric orbifold.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.mpullback`: presentations pull back along orbit
  submersions.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.of_mpullback`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_mpullback_eq`: presentations descend
  along surjective orbit submersions.
* `TauCeti.SmoothTwoForm.isToricOrbifoldMap_quotientMap`,
  `TauCeti.SmoothTwoForm.isToricOrbifoldIso_quotientHomeomorph`: the induced maps of toric
  orbifolds.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalence of
  Lie groupoids).
-/

public section

noncomputable section

open Function Module MulAction Set Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

namespace IsToricOrbifoldPresentation

/-- **The torus acts effectively on every nonempty open subset of the orbifold.** If `P / K` is
connected and `T` is compact, an element of `G` that preserves the orbits of `K` near one point of
`P` lies in `K`. -/
theorem mem_ker_of_eventually [I.Boundaryless] [IP.Boundaryless] [CompactSpace T]
    [PreconnectedSpace (orbitRel.Quotient π.ker P)] (h : σ.IsToricOrbifoldPresentation I π μ)
    {g : G} {x : P} (hg : ∀ᶠ y in 𝓝 x, ∃ k ∈ π.ker, k • y = g • y) : g ∈ π.ker := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h.properSMul
  have := h.properSMul_ker
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  have := d.finiteDimensional
  refine h.mem_ker_of_forall_exists_smul_eq g fun y ↦ ?_
  obtain ⟨k, hk⟩ := smul_mem_orbit_of_normal_of_eventually (I' := IP) d
    (fun y ↦ ProperSMul.isCompact_stabilizer y)
    (fun y ↦ have := h.finite_stabilizer_ker y; toFinite _)
    (hg.mono fun y ⟨k, hk, hky⟩ ↦ ⟨⟨k, hk⟩, hky⟩) y
  exact ⟨k, k.property, hk⟩

end IsToricOrbifoldPresentation

section Transfer

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G' M] [ContMDiffSMul I' IM ∞ G' M]
  {χ : G' →* G} {F : M → P}

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ ET] [LieGroup IT ∞ T]
  [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [LieGroup I' ∞ G'] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [IsManifold IM ∞ M] [ContMDiffSMul I' IM ∞ G' M] in
/-- The chain rule for the differential of `π ∘ χ` at the identity. -/
private theorem groupLieAlgebraMap_comp_of_isOrbitSubmersion
    (hF : IsOrbitSubmersion I' I IM IP χ F) (hπ : ContMDiff I IT ∞ π) :
    (π.comp χ).groupLieAlgebraMap I' IT =
      (π.groupLieAlgebraMap I IT).comp (χ.groupLieAlgebraMap I' I) :=
  MonoidHom.groupLieAlgebraMap_comp _ _ (hπ.mdifferentiableAt (by simp))
    (hF.contMDiff_hom.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **The null directions of a form and of its pullback along an orbit submersion.** The null
vectors of `F^* σ` at `q` are orbit directions of the kernel of `π ∘ χ` exactly when those of `σ` at
`F q` are orbit directions of the kernel of `π`. -/
private theorem ker_bilinFormAt_mpullback_le_iff (hF : IsOrbitSubmersion I' I IM IP χ F)
    (hπ : ContMDiff I IT ∞ π) (q : M) :
    LinearMap.ker ((SmoothForm.mpullback F hF.isSubmersion.contMDiff σ).bilinFormAt q) ≤
        (LinearMap.ker ((π.comp χ).groupLieAlgebraMap I' IT).toLinearMap).map
          ((InfinitesimalAction.fundamental I' G' IM M).eval q) ↔
      LinearMap.ker (σ.bilinFormAt (F q)) ≤
        (LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap).map
          ((InfinitesimalAction.fundamental I G IP P).eval (F q)) := by
  have hd := hF.isSubmersion.surjective_mfderiv (by simp) q
  rw [groupLieAlgebraMap_comp_of_isOrbitSubmersion hF hπ, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.ker_comp, ← hF.comap_mfderiv_map_eval, ker_bilinFormAt_mpullback _ _ hd,
    Submodule.comap_le_comap_iff_of_surjective hd]

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **Toric orbifold presentations pull back along orbit submersions.** Let `(σ, π, μ)` present a
toric orbifold on `P` and let `F : M → P` be an orbit submersion along `χ`. If the kernel of `π ∘ χ`
acts properly on `M` and `T` acts effectively on the image of `F(M)` in the orbifold, then
`(F^* σ, π ∘ χ, μ ∘ F)` is a toric orbifold presentation on `M`. -/
theorem IsToricOrbifoldPresentation.mpullback [Nonempty M]
    (h : σ.IsToricOrbifoldPresentation I π μ) (hF : IsOrbitSubmersion I' I IM IP χ F)
    (hproper : ProperSMul (π.comp χ).ker M)
    (heff : ∀ g : G, (∀ q : M, ∃ k ∈ π.ker, k • F q = g • F q) → g ∈ π.ker) :
    IsToricOrbifoldPresentation I' (SmoothForm.mpullback F hF.isSubmersion.contMDiff σ)
      (π.comp χ) (μ ∘ F) := by
  have hFs := hF.isSubmersion.contMDiff
  have hd := groupLieAlgebraMap_comp_of_isOrbitSubmersion hF h.contMDiff_hom
  have hker := π.comap_ker χ
  exact
  { contMDiff_hom := h.contMDiff_hom.comp hF.contMDiff_hom
    surjective_hom := h.surjective_hom.comp hF.surjective_hom
    surjective_groupLieAlgebraMap := by
      rw [hd]
      exact h.surjective_groupLieAlgebraMap.comp hF.surjective_groupLieAlgebraMap
    isClosed := h.isClosed.mpullback F hFs
    mpullback_smul := fun g ↦ by
      rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hFs hFs
        (ContMDiffSMul.contMDiff_const_smul (I := I) (χ g)) (funext (hF.map_smul g)),
        h.mpullback_smul]
    isEquivariantMomentMap := by
      rw [hd]
      exact h.isEquivariantMomentMap.mpullback_of_isOrbitSubmersion hF
    ker_bilinFormAt_le := fun q ↦
      (ker_bilinFormAt_mpullback_le_iff hF h.contMDiff_hom q).2 (h.ker_bilinFormAt_le (F q))
    properSMul_ker := hproper
    finite_stabilizer_ker := fun q ↦
      have := h.finite_stabilizer_ker (F q)
      .of_equiv _ (hF.stabilizerEquiv hker q).symm.toEquiv
    dense_setOf_stabilizer_ker_eq_bot :=
      (h.dense_setOf_stabilizer_ker_eq_bot.preimage hF.isSubmersion.isOpenMap).mono
        fun q hq ↦ (hF.stabilizer_eq_bot_iff hker q).1 hq
    mem_ker_of_forall_exists_smul_eq := fun g hg ↦ heff (χ g) fun q ↦ by
      rw [← hF.map_smul, hF.exists_mem_smul_eq_iff, hker]
      exact hg q
    finrank_eq := by
      have h₁ := hF.finrank_add_finrank
      have h₂ := h.finrank_eq
      omega }

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **Toric orbifold presentations descend along surjective orbit submersions.** Let `F : M → P` be
a surjective orbit submersion along `χ`, let `π` be smooth and let its kernel act properly on `P`.
If `(F^* σ, π ∘ χ, μ ∘ F)` is a toric orbifold presentation on `M`, then `(σ, π, μ)` is one on `P`.
-/
theorem IsToricOrbifoldPresentation.of_mpullback [Nonempty M]
    (hF : IsOrbitSubmersion I' I IM IP χ F)
    (h : IsToricOrbifoldPresentation I' (SmoothForm.mpullback F hF.isSubmersion.contMDiff σ)
      (π.comp χ) (μ ∘ F))
    (hsurj : Surjective F) (hπ : ContMDiff I IT ∞ π) (hproper : ProperSMul π.ker P) :
    σ.IsToricOrbifoldPresentation I π μ := by
  have hFs := hF.isSubmersion.contMDiff
  have hd := groupLieAlgebraMap_comp_of_isOrbitSubmersion hF hπ
  have hker := π.comap_ker χ
  exact
  { contMDiff_hom := hπ
    surjective_hom := .of_comp (g := χ) h.surjective_hom
    surjective_groupLieAlgebraMap := .of_comp (g := χ.groupLieAlgebraMap I' I) <| by
      rw [← ContinuousLinearMap.coe_comp, ← hd]
      exact h.surjective_groupLieAlgebraMap
    isClosed := (hF.isSubmersion.isClosed_mpullback_iff hsurj).1 h.isClosed
    mpullback_smul := fun g ↦ by
      obtain ⟨g, rfl⟩ := hF.surjective_hom g
      refine hF.isSubmersion.mpullback_injective hsurj ?_
      rw [← SmoothForm.mpullback_mpullback_of_comp_eq
        (ContMDiffSMul.contMDiff_const_smul (I := I') g) hFs hFs _ (funext (hF.map_smul g)),
        h.mpullback_smul]
    isEquivariantMomentMap := by
      have hμ := h.isEquivariantMomentMap
      rw [hd] at hμ
      exact (isEquivariantMomentMap_mpullback_iff_of_isOrbitSubmersion hF hsurj).1 hμ
    ker_bilinFormAt_le := hsurj.forall.2 fun q ↦
      (ker_bilinFormAt_mpullback_le_iff hF hπ q).1 (h.ker_bilinFormAt_le q)
    properSMul_ker := hproper
    finite_stabilizer_ker := hsurj.forall.2 fun q ↦
      have := h.finite_stabilizer_ker q
      .of_equiv _ (hF.stabilizerEquiv hker q).toEquiv
    dense_setOf_stabilizer_ker_eq_bot :=
      (hsurj.denseRange.dense_image hFs.continuous h.dense_setOf_stabilizer_ker_eq_bot).mono <|
        image_subset_iff.2 fun q hq ↦ (hF.stabilizer_eq_bot_iff hker q).2 hq
    mem_ker_of_forall_exists_smul_eq := hF.surjective_hom.forall.2 fun g hg ↦
      h.mem_ker_of_forall_exists_smul_eq g fun q ↦ by
        have hq := hg (F q)
        rwa [← hF.map_smul, hF.exists_mem_smul_eq_iff, hker] at hq
    finrank_eq := by
      have h₁ := hF.finrank_add_finrank
      have h₂ := h.finrank_eq
      omega }

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **The form of a toric orbifold presentation descends along surjective orbit submersions.** Let
`F : M → P` be a surjective orbit submersion along `χ`, let `π` be smooth and let its kernel act
properly on `P`. A toric orbifold presentation `(σ', π ∘ χ, μ ∘ F)` on `M` is the pullback along `F`
of a toric orbifold presentation `(σ, π, μ)` on `P`. -/
theorem IsToricOrbifoldPresentation.exists_mpullback_eq [Nonempty M]
    (hF : IsOrbitSubmersion I' I IM IP χ F) {σ' : SmoothTwoForm IM M}
    (h : σ'.IsToricOrbifoldPresentation I' (π.comp χ) (μ ∘ F))
    (hsurj : Surjective F) (hπ : ContMDiff I IT ∞ π) (hproper : ProperSMul π.ker P) :
    ∃ σ : SmoothTwoForm IP P, SmoothForm.mpullback F hF.isSubmersion.contMDiff σ = σ' ∧
      σ.IsToricOrbifoldPresentation I π μ := by
  have hker (q : M) : (mfderiv IM IP F q).ker ≤ LinearMap.ker (σ'.bilinFormAt q) := by
    rw [hF.ker_mfderiv, h.ker_bilinFormAt]
    refine Submodule.map_mono fun ξ hξ ↦ LinearMap.mem_ker.2 ?_
    rw [groupLieAlgebraMap_comp_of_isOrbitSubmersion hF hπ, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    exact (congrArg _ (LinearMap.mem_ker.1 hξ)).trans (map_zero _)
  -- `σ'` is invariant under the kernel of `χ`, whose orbits are the fibres of `F`.
  have hbasic : RoughForm.IsBasic (V := ℝ) IP F σ'.val :=
    isBasic_of_mpullback_eq_of_ker_mfderiv_le (τ := fun (l : χ.ker) (q : M) ↦ (l : G') • q)
      (hF.isSubmersion.contMDiff.mdifferentiable (by simp))
      (fun l ↦ (ContMDiffSMul.contMDiff_const_smul (I := I') (n := ∞)
        (l : G')).mdifferentiable (by simp))
      (fun l ↦ funext fun q ↦ (hF.apply_eq_apply_iff.2 ⟨l, l.property, rfl⟩).symm)
      (fun q q' hq ↦ .inr (by
        obtain ⟨l, hl, hlq⟩ := hF.exists_smul_eq hq
        exact ⟨⟨l, hl⟩, hlq⟩)) hker
      fun l ↦ (SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I') (l : G'))
        σ').symm.trans (congrArg Subtype.val (h.mpullback_smul (l : G')))
  have hσ : SmoothForm.mpullback F hF.isSubmersion.contMDiff
      (SmoothForm.descendedForm hF.isSubmersion hsurj σ' hbasic) = σ' :=
    SmoothForm.mpullback_descendedForm
  exact ⟨_, hσ, .of_mpullback hF (hσ.symm ▸ h) hsurj hπ hproper⟩

omit [FiniteDimensional ℝ ET] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [LieGroup IT ∞ T]
  [FiniteDimensional ℝ EP] [ContMDiffSMul I IP ∞ G P] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [LieGroup I' ∞ G'] [FiniteDimensional ℝ EM] [IM.Boundaryless] [ContMDiffSMul I' IM ∞ G' M] in
/-- **Orbit submersions induce maps of toric orbifolds.** Let `μ` be invariant under `G`. An orbit
submersion `F : M → P` along `χ` induces a map `[q] ↦ [F q]` of toric orbifolds from
`(F^* σ, π ∘ χ, μ ∘ F)` to `(σ, π, μ)`. The composite `π ∘ χ` is allowed to be given in another form
`π'`. -/
theorem isToricOrbifoldMap_quotientMap (hF : IsOrbitSubmersion I' I IM IP χ F)
    {π' : G' →* T} (hπ' : π.comp χ = π')
    (hμ : ∀ (g : G) x, μ (g • x) = μ x) :
    IsToricOrbifoldMap (SmoothForm.mpullback F hF.isSubmersion.contMDiff σ) π' (μ ∘ F)
      σ π μ (hF.quotientMap ((π.comap_ker χ).trans (congrArg _ hπ'))) :=
  .of_isSymplecticMap hμ hF.isSubmersion.contMDiff
    (isSymplecticMap_mpullback σ hF.isSubmersion.contMDiff) χ
    (DFunLike.congr_fun hπ') hF.map_smul
    (fun _ ↦ rfl) (hF.quotientMap_mk ((π.comap_ker χ).trans (congrArg _ hπ')))

omit [FiniteDimensional ℝ ET] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [LieGroup IT ∞ T]
  [FiniteDimensional ℝ EP] [ContMDiffSMul I IP ∞ G P] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [LieGroup I' ∞ G'] [FiniteDimensional ℝ EM] [ContMDiffSMul I' IM ∞ G' M] in
/-- **Surjective orbit submersions induce isomorphisms of toric orbifolds.** Let `μ` be invariant
under `G`. A surjective orbit submersion `F : M → P` along `χ` induces an isomorphism `[q] ↦ [F q]`
of toric orbifolds from `(F^* σ, π ∘ χ, μ ∘ F)` to `(σ, π, μ)`. -/
theorem isToricOrbifoldIso_quotientHomeomorph [ContinuousConstSMul G P]
    (hF : IsOrbitSubmersion I' I IM IP χ F) {π' : G' →* T} (hπ' : π.comp χ = π')
    (hμ : ∀ (g : G) x, μ (g • x) = μ x) (hsurj : Surjective F) :
    IsToricOrbifoldIso (SmoothForm.mpullback F hF.isSubmersion.contMDiff σ) π' (μ ∘ F)
      σ π μ (hF.quotientHomeomorph ((π.comap_ker χ).trans (congrArg _ hπ')) hsurj).toEquiv :=
  ⟨by
    rw [Homeomorph.coe_toEquiv, hF.coe_quotientHomeomorph]
    exact isToricOrbifoldMap_quotientMap hF hπ' hμ⟩

end Transfer

end TauCeti.SmoothTwoForm
