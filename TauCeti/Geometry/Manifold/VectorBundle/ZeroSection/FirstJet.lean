/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Topology.VectorBundle.FiberNorm
import TauCeti.Analysis.Calculus.FDeriv.Normal.FirstJet
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Topology.Instances.Real.SupremumRatio
import TauCeti.Topology.VectorBundle.FiberNorm.ZeroSection
import TauCeti.Topology.VectorBundle.Radius

/-!
# Tubes with the same first jet along the zero section

Let `Φ` and `Ψ` be `C¹` maps from the total space of a real vector bundle `V → B` to a manifold `X`,
for instance two tubes around a submanifold parametrized by its normal bundle. Suppose that they
have the same first jet along the zero section: they agree on it, and at each zero vector their
differentials agree in the fibre directions. If `Ψ` is a local diffeomorphism there, a point
`Φ v = Ψ w` near the zero section has two normal coordinates `v` and `w`. This file shows that they
differ by `o(‖v‖)`, for `C¹` maps and any continuous fibre norm `ν` on `V`
(`TauCeti.IsContinuousFiberNorm`). In particular `ν w / ν v → 1`, uniformly over compact sets of
base points, and the largest normal distances of sets shrinking to the zero section have ratio
tending to one.

The base has no boundary; the model fibre may be infinite-dimensional.

## Main results

* `ContMDiffAt.eventually_norm_extChartAt_sub_le_of_firstJet_eq`: the coordinates of `v` and `w` in
  the chart at a zero vector differ by at most `ε` times the norm of the fibre coordinate of `v`.
* `TauCeti.IsContinuousFiberNorm.eventually_abs_sub_le_of_firstJet_eq`: the lengths satisfy
  `|ν w - ν v| ≤ ε * ν v` near a zero vector.
* `TauCeti.IsContinuousFiberNorm.exists_pos_forall_exists_apply_eq_of_firstJet_eq`: over a compact
  set of base points, every short vector `v` has such a `w`, with one bound on the length of `v`.
* `TauCeti.IsContinuousFiberNorm.tendsto_sSup_div_sSup_of_firstJet_eq`: the largest lengths of the
  preimages under `Ψ` and under `Φ` of sets shrinking to the zero section have ratio tending to one.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle Filter Set Topology
open scoped Manifold

namespace TauCeti

variable {EB HB B F EX HX X : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [I.Boundaryless] [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {Φ Ψ : TotalSpace F V → X}

section Local

variable {b : B}
  (hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) IX 1 Φ (zeroSection F V b))
  (hΨ : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) IX 1 Ψ (zeroSection F V b))
  (h₀ : ∀ᶠ y in 𝓝 b, Φ (zeroSection F V y) = Ψ (zeroSection F V y))
  (h₁ : ∀ v : V b,
    (mfderiv (I.prod 𝓘(ℝ, F)) IX Φ (zeroSection F V b)
      ((Bundle.zeroSectionTangentEquiv (I := I) b).symm (0, v)) : EX) =
    mfderiv (I.prod 𝓘(ℝ, F)) IX Ψ (zeroSection F V b)
      ((Bundle.zeroSectionTangentEquiv (I := I) b).symm (0, v)))
include hΦ hΨ h₀ h₁

/-- **Coordinates in two tubes with the same first jet.** Let `Φ` be `C¹` and `Ψ` a `C¹` local
diffeomorphism at the zero vector over `b`, let them agree on the zero section near `b`, and let
their differentials at the zero vector over `b` agree on fibre vectors. Then for every `ε > 0`,
vectors `v` and `w` near this zero vector with `Φ v = Ψ w` have coordinates in the chart there that
differ by at most `ε` times the norm of the fibre coordinate of `v`. -/
theorem _root_.ContMDiffAt.eventually_norm_extChartAt_sub_le_of_firstJet_eq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : TotalSpace F V × TotalSpace F V in 𝓝 (zeroSection F V b, zeroSection F V b),
      Φ p.1 = Ψ p.2 →
        ‖extChartAt (I.prod 𝓘(ℝ, F)) (zeroSection F V b) p.2 -
            extChartAt (I.prod 𝓘(ℝ, F)) (zeroSection F V b) p.1‖ ≤
          ε * ‖(trivializationAt F V b p.1).2‖ := by
  set c := extChartAt (I.prod 𝓘(ℝ, F)) (zeroSection F V b) with hc
  set e := trivializationAt F V b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  have hx : Φ (zeroSection F V b) = Ψ (zeroSection F V b) := h₀.self_of_nhds
  have hc0 : c (zeroSection F V b) = (extChartAt I b b, 0) := extChartAt_zeroSection_self b
  have hA := hΦ.hasStrictFDerivAt_extChartAt_conj
  have hB := hΨ.contMDiffAt.hasStrictFDerivAt_extChartAt_conj
  rw [← hc] at hA hB
  have hA' := (hΦ.mdifferentiableAt one_ne_zero).mfderiv
  have hB' := (hΨ.contMDiffAt.mdifferentiableAt one_ne_zero).mfderiv
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
    writtenInExtChartAt] at hA' hB'
  -- The differential of `Ψ` is invertible.
  let L : (EB × F) ≃L[ℝ] EX := hΨ.mfderivToContinuousLinearEquiv one_ne_zero
  have hLΨ := hΨ.mfderivToContinuousLinearEquiv_coe one_ne_zero
  have hL : (L : (EB × F) →L[ℝ] EX) = fderiv ℝ (extChartAt IX (Ψ (zeroSection F V b)) ∘ Ψ ∘ c.symm)
      (c (zeroSection F V b)) := hLΨ.trans hB'
  -- In the chart, a fibre coordinate `ξ` is the tangent vector of the fibre vector `e.symmL b ξ`.
  have h' (ξ : F) : fderiv ℝ (extChartAt IX (Φ (zeroSection F V b)) ∘ Φ ∘ c.symm)
      (c (zeroSection F V b)) (0, ξ) = L (0, ξ) := by
    have h := h₁ (e.symmL ℝ b ξ)
    rw [Bundle.zeroSectionTangentEquiv_symm_apply, e.continuousLinearMapAt_symmL hb] at h
    exact (DFunLike.congr_fun hA' ((0 : EB), ξ)).symm.trans
      (h.trans (DFunLike.congr_fun hLΨ ((0 : EB), ξ)).symm)
  rw [← hL] at hB
  rw [hx] at hA h'
  rw [hc0] at hA hB h'
  have hz : ∀ᶠ z in 𝓝 (extChartAt I b b),
      (extChartAt IX (Ψ (zeroSection F V b)) ∘ Φ ∘ c.symm) (z, 0) =
        (extChartAt IX (Ψ (zeroSection F V b)) ∘ Ψ ∘ c.symm) (z, 0) := by
    have ht : Tendsto (extChartAt I b).symm (𝓝 (extChartAt I b b)) (𝓝 b) := by
      simpa only [ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := I) b
    filter_upwards [ht.eventually h₀, ht.eventually (e.open_baseSet.mem_nhds hb)] with z hz hze
    have hcz : c.symm (z, 0) = zeroSection F V ((extChartAt I b).symm z) := by
      rw [hc, extChartAt_symm_apply_of_mem_baseSet _ hze]
      exact congrArg (TotalSpace.mk _) ((e.symmL_apply (R := ℝ) hze 0).symm.trans (map_zero _))
    simp only [Function.comp_apply, hcz, hz]
  have key := hA.eventually_norm_sub_le_of_apply_eq hB h' hz L.toHomeomorph.isInducing hε
  have hct : Tendsto c (𝓝 (zeroSection F V b)) (𝓝 (extChartAt I b b, 0)) :=
    hc0 ▸ continuousAt_extChartAt (I := I.prod 𝓘(ℝ, F)) (zeroSection F V b)
  have hs := extChartAt_source_mem_nhds (I := I.prod 𝓘(ℝ, F)) (zeroSection F V b)
  have hbase : ∀ᶠ v : TotalSpace F V in 𝓝 (zeroSection F V b), v.proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj F V).continuousAt.eventually_mem (e.open_baseSet.mem_nhds hb)
  rw [nhds_prod_eq] at key ⊢
  filter_upwards [(hct.prodMap hct).eventually key, prod_mem_prod hs hs, hbase.prod_inl _]
    with p hp hps hpb hΦΨ
  have h := hp (by simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd,
    c.left_inv hps.1, c.left_inv hps.2, hΦΨ])
  have hc2 : (c p.1).2 = (e p.1).2 := congrArg Prod.snd (extChartAt_apply_of_mem_baseSet _ hpb)
  rwa [Prod.map_fst, Prod.map_snd, hc2] at h

variable {ν : ∀ b, Seminorm ℝ (V b)} (hν : IsContinuousFiberNorm F V ν)
include hν

/-- **Lengths in two tubes with the same first jet.** Let `Φ` be `C¹` and `Ψ` a `C¹` local
diffeomorphism at the zero vector over `b`, with the same first jet there. Then for every `ε > 0`,
vectors `v` and `w` near this zero vector with `Φ v = Ψ w` satisfy `|ν w - ν v| ≤ ε * ν v`. -/
theorem IsContinuousFiberNorm.eventually_abs_sub_le_of_firstJet_eq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : TotalSpace F V × TotalSpace F V in 𝓝 (zeroSection F V b, zeroSection F V b),
      Φ p.1 = Ψ p.2 →
        |ν p.2.proj p.2.snd - ν p.1.proj p.1.snd| ≤ ε * ν p.1.proj p.1.snd := by
  have hb : b ∈ (trivializationAt F V b).baseSet := mem_baseSet_trivializationAt F V b
  obtain ⟨η, hη, h⟩ := hν.exists_pos_eventually_abs_sub_le (trivializationAt F V b) hb hε
  have hproj : Continuous fun p : TotalSpace F V × TotalSpace F V ↦ (p.1.proj, p.2.proj) :=
    ((FiberBundle.continuous_proj F V).comp continuous_fst).prodMk
      ((FiberBundle.continuous_proj F V).comp continuous_snd)
  have hbase := (hproj.tendsto (zeroSection F V b, zeroSection F V b)).eventually
    (((trivializationAt F V b).open_baseSet.prod (trivializationAt F V b).open_baseSet).mem_nhds
      (mk_mem_prod hb hb))
  filter_upwards [hΦ.eventually_norm_extChartAt_sub_le_of_firstJet_eq hΨ h₀ h₁ hη, hbase,
    (hproj.tendsto (zeroSection F V b, zeroSection F V b)).eventually h] with p hp hpb hpν hΦΨ
  refine hpν p.1.snd p.2.snd ?_
  have h := hp hΦΨ
  rw [extChartAt_apply_of_mem_baseSet _ hpb.2, extChartAt_apply_of_mem_baseSet _ hpb.1] at h
  exact (norm_snd_le _).trans h

end Local

section Compact

variable {ν : ∀ b, Seminorm ℝ (V b)} (hν : IsContinuousFiberNorm F V ν)
  {K : Set B} (hK : IsCompact K)
  (hΦ : ∀ b ∈ K, ContMDiffAt (I.prod 𝓘(ℝ, F)) IX 1 Φ (zeroSection F V b))
  (hΨ : ∀ b ∈ K, IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) IX 1 Ψ (zeroSection F V b))
  (h₀ : ∀ b ∈ K, ∀ᶠ y in 𝓝 b, Φ (zeroSection F V y) = Ψ (zeroSection F V y))
  (h₁ : ∀ b ∈ K, ∀ v : V b,
    (mfderiv (I.prod 𝓘(ℝ, F)) IX Φ (zeroSection F V b)
      ((Bundle.zeroSectionTangentEquiv (I := I) b).symm (0, v)) : EX) =
    mfderiv (I.prod 𝓘(ℝ, F)) IX Ψ (zeroSection F V b)
      ((Bundle.zeroSectionTangentEquiv (I := I) b).symm (0, v)))
include hν hK hΦ hΨ h₀ h₁

/-- **Tubes with the same first jet, over a compact set.** Let `Φ` be `C¹` and `Ψ` a `C¹` local
diffeomorphism at the zero vectors over a compact set `K`, with the same first jet there, and let
`U` be a neighbourhood of these zero vectors. For every `ε > 0` there is `δ > 0` such that for each
vector `v` over `K` of length at most `δ` the point `Φ v` is `Ψ w` for some `w ∈ U` whose length
satisfies `|ν w - ν v| ≤ ε * ν v`. -/
theorem IsContinuousFiberNorm.exists_pos_forall_exists_apply_eq_of_firstJet_eq
    {U : Set (TotalSpace F V)} (hU : ∀ b ∈ K, U ∈ 𝓝 (zeroSection F V b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : TotalSpace F V, v.proj ∈ K → ν v.proj v.snd ≤ δ →
      ∃ w ∈ U, Ψ w = Φ v ∧ |ν w.proj w.snd - ν v.proj v.snd| ≤ ε * ν v.proj v.snd := by
  suffices h : ∀ b ∈ K, ∀ᶠ v in 𝓝 (zeroSection F V b), ∃ w ∈ U, Ψ w = Φ v ∧
      |ν w.proj w.snd - ν v.proj v.snd| ≤ ε * ν v.proj v.snd by
    obtain ⟨δ, hδ, h⟩ := hν.exists_pos_forall_le_mem_of_isCompact hK h
    exact ⟨δ, hδ, fun v hv ↦ h v.proj hv v.snd⟩
  intro b hb
  have hx : Φ (zeroSection F V b) = Ψ (zeroSection F V b) := (h₀ b hb).self_of_nhds
  -- `w` is the image of `Φ v` under a local inverse of `Ψ`.
  have hinv : Tendsto (fun v ↦ (hΨ b hb).localInverse (Φ v)) (𝓝 (zeroSection F V b))
      (𝓝 (zeroSection F V b)) := by
    have h := (hΨ b hb).continuousAt_localInverse.tendsto
    rw [(hΨ b hb).localInverse_left_inv (hΨ b hb).localInverse_mem_target, ← hx] at h
    exact h.comp (hΦ b hb).continuousAt
  have hright := (hx ▸ (hΦ b hb).continuousAt.tendsto).eventually
    (hΨ b hb).localInverse_eventuallyEq_right
  filter_upwards [hinv.eventually_mem (hU b hb), hright, (tendsto_id.prodMk_nhds hinv).eventually
    (hν.eventually_abs_sub_le_of_firstJet_eq (hΦ b hb) (hΨ b hb) (h₀ b hb) (h₁ b hb) hε)]
    with v hvU hv hvν
  exact ⟨_, hvU, hv, hvν hv.symm⟩

/-- **The largest lengths in two tubes with the same first jet have ratio tending to one.** Let `Φ`
be `C¹` and `Ψ` a `C¹` local diffeomorphism at the zero vectors over a compact set `K`, with the
same first jet there. Let `Ψ` be injective on a neighbourhood `D'` of these zero vectors, let `D` be
a set of vectors over `K`, and let the sets `Z i` eventually lie in `Φ '' D`. If the supremum `a i`
of the lengths of the `v ∈ D` with `Φ v ∈ Z i` is eventually positive and tends to zero, then the
supremum of the lengths of the `w ∈ D'` with `Ψ w ∈ Z i`, divided by `a i`, tends to one. -/
theorem IsContinuousFiberNorm.tendsto_sSup_div_sSup_of_firstJet_eq
    {D D' : Set (TotalSpace F V)} (hD : ∀ v ∈ D, v.proj ∈ K)
    (hD' : ∀ b ∈ K, D' ∈ 𝓝 (zeroSection F V b)) (hinj : InjOn Ψ D')
    {ι : Type*} {l : Filter ι} {Z : ι → Set X} (hZ : ∀ᶠ i in l, Z i ⊆ Φ '' D)
    (h : Tendsto (fun i ↦ sSup ((fun v ↦ ν v.proj v.snd) '' (D ∩ Φ ⁻¹' Z i))) l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < sSup ((fun v ↦ ν v.proj v.snd) '' (D ∩ Φ ⁻¹' Z i))) :
    Tendsto (fun i ↦ sSup ((fun v ↦ ν v.proj v.snd) '' (D' ∩ Ψ ⁻¹' Z i)) /
      sSup ((fun v ↦ ν v.proj v.snd) '' (D ∩ Φ ⁻¹' Z i))) l (𝓝 1) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hne : Nonempty (TotalSpace F V) := by
    obtain ⟨i, hi⟩ := hpos.exists
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp [Set.eq_empty_of_isEmpty] at hi
  -- `u v` is the length in the tube `Ψ` of the point `Φ v`.
  let u : TotalSpace F V → ℝ := fun v ↦
    ν (Function.invFunOn Ψ D' (Φ v)).proj (Function.invFunOn Ψ D' (Φ v)).snd
  have hu {v w : TotalSpace F V} (hw : w ∈ D') (hvw : Ψ w = Φ v) : u v = ν w.proj w.snd := by
    have h := hinj.leftInvOn_invFunOn hw
    rw [hvw] at h
    exact congrArg (fun x : TotalSpace F V ↦ ν x.proj x.snd) h
  have hlim : Tendsto (fun i ↦ sSup (u '' (D ∩ Φ ⁻¹' Z i)) /
      sSup ((fun v ↦ ν v.proj v.snd) '' (D ∩ Φ ⁻¹' Z i))) l (𝓝 1) := by
    refine tendsto_sSup_image_div_sSup_image (fun ε hε ↦ ?_) h hpos
    obtain ⟨δ, hδ, hw⟩ :=
      hν.exists_pos_forall_exists_apply_eq_of_firstJet_eq hK hΦ hΨ h₀ h₁ hD' hε
    refine ⟨δ, hδ, fun i v hv hvδ ↦ ?_⟩
    obtain ⟨w, hwD, hwv, hle⟩ := hw v (hD v hv.1) hvδ.le
    rwa [hu hwD hwv]
  refine hlim.congr' ?_
  obtain ⟨δ, hδ, hw⟩ :=
    hν.exists_pos_forall_exists_apply_eq_of_firstJet_eq hK hΦ hΨ h₀ h₁ hD' one_pos
  filter_upwards [hZ, hpos, h.eventually (gt_mem_nhds hδ)] with i hZi hi hiδ
  have hbdd : BddAbove ((fun v ↦ ν v.proj v.snd) '' (D ∩ Φ ⁻¹' Z i)) := by
    by_contra hb
    exact hi.ne' (Real.sSup_of_not_bddAbove hb)
  congr 2
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hwD, hwv, -⟩ :=
      hw v (hD v hv.1) ((le_csSup hbdd (mem_image_of_mem _ hv)).trans hiδ.le)
    exact ⟨w, ⟨hwD, by simpa only [mem_preimage, hwv] using hv.2⟩, (hu hwD hwv).symm⟩
  · rintro _ ⟨w, ⟨hwD, hwZ⟩, rfl⟩
    obtain ⟨v, hv, hvw⟩ := hZi hwZ
    exact ⟨v, ⟨hv, by simpa only [mem_preimage, hvw] using hwZ⟩, hu hwD hvw.symm⟩

end Compact

end TauCeti
