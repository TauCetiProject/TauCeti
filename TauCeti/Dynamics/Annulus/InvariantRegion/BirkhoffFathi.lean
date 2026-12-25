/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.InvariantRegion.Verticals
public import TauCeti.Dynamics.NonwanderingSet
public import TauCeti.Topology.Instances.AddCircle.Annulus
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Algebra.AddCircle
import TauCeti.Dynamics.Annulus.InvariantRegion.HalfOpenAnnulus
import TauCeti.Dynamics.Annulus.InvariantRegion.Twist
import TauCeti.Topology.Order.OrderEmbedding

/-!
# The Birkhoff–Fathi theorem on invariant regions

Let `H` be a homeomorphism of the half-open annulus `AddCircle ℓ × [a, b)` with a lift `F`, a
homeomorphism of the strip `ℝ × [a, b)` commuting with the deck translation `(x, y) ↦ (x + ℓ, y)`,
that deviates the verticals: the first coordinate of `F` is
strictly increasing on every vertical, or strictly decreasing on every vertical. Let `U` be a
relatively compact open subset, homeomorphic to `AddCircle ℓ × [0, 1)`, with `H(U) = U`, all of
whose points are non-wandering for `H`. Then `U` is the region below the graph of a continuous
function `ψ : AddCircle ℓ → (a, b)`, and its frontier is that graph
(`TauCeti.exists_continuousMap_frontier_eq_graph`). This is Birkhoff's theorem on invariant regions
of twist maps, with A. Fathi's proof.

The proof has three steps. The preimage of `U` in the strip is a region with separating verticals
(`TauCeti.isVerticalRegion_of_homeomorph_halfOpenAnnulus`). Its right part is mapped into its own
interior by `F`, and its left part by `F⁻¹`; if one of them were nonempty, the points of its
interior outside its image would project to wandering points, so both are empty
(`TauCeti.rightPart_eq_empty`, `TauCeti.leftPart_eq_empty`). Hence `U` is the region below the graph
of a function, which is lower semicontinuous because `U` is open and upper semicontinuous because of
the twist condition (`TauCeti.DeviatesRight.eventually_notMem`).

The hypothesis that `U` is a half-open annulus is used only in the first step. The last two are
proved for every region whose preimage has separating verticals
(`TauCeti.IsVerticalRegion.exists_continuousMap_eq_setOfPred_lt`).

As in `TauCeti.Dynamics.Annulus.Sides`, the interval is a linear order `Y` with an order embedding
`j : Y ↪o ℝ` with order-connected range; here it has a least element and no greatest element, so it
is a half-open interval `[a, b)` or `[a, ∞)`.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Appendice au Chapitre I (A. Fathi), Théorème de Birkhoff.
-/

public section

open Function Set Filter Topology

namespace TauCeti

section Graph

variable {X Y : Type*} [TopologicalSpace X] [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
  [DenselyOrdered Y] [OrderBot Y]

/-- The frontier of the region strictly below the graph of a continuous function with values above
the least element is the graph. -/
theorem frontier_setOfPred_snd_lt_of_bot_lt {ψ : X → Y} (hψ : Continuous ψ) (h : ∀ x, ⊥ < ψ x) :
    frontier {z : X × Y | z.2 < ψ z.1} = {z | z.2 = ψ z.1} := by
  have hsub : frontier {z : X × Y | z.2 < ψ z.1} ⊆ {z | z.2 = ψ z.1} :=
    frontier_lt_subset_eq continuous_snd (hψ.comp continuous_fst)
  refine hsub.antisymm ?_
  rintro ⟨x, y⟩ (rfl : y = ψ x)
  have hopen : IsOpen {z : X × Y | z.2 < ψ z.1} :=
    isOpen_lt continuous_snd (hψ.comp continuous_fst)
  rw [hopen.frontier_eq]
  have : (𝓝[<] ψ x).NeBot := nhdsLT_neBot_of_exists_lt ⟨⊥, h x⟩
  have ht : Tendsto (fun y ↦ (x, y)) (𝓝[<] ψ x) (𝓝 (x, ψ x)) :=
    ((by fun_prop : Continuous fun y : Y ↦ (x, y)).tendsto _).mono_left nhdsWithin_le_nhds
  exact ⟨mem_closure_of_tendsto ht self_mem_nhdsWithin, lt_irrefl (ψ x)⟩

end Graph

variable {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderBot Y] {j : Y ↪o ℝ} {ℓ : ℝ}
  {F : ℝ × Y ≃ₜ ℝ × Y} {U : Set (AddCircle ℓ × Y)}

omit [LinearOrder Y] [OrderBot Y] [TopologicalSpace Y] in
/-- A subset of the strip preserved by the deck translation contains, with a point, all the points
of the strip with the same class in the annulus. -/
private theorem mem_of_map_eq_map {P : Set (ℝ × Y)}
    (hPd : ∀ p : ℝ × Y, (p.1 + ℓ, p.2) ∈ P ↔ p ∈ P) {p p' : ℝ × Y}
    (h : Prod.map ((↑) : ℝ → AddCircle ℓ) id p = Prod.map (↑) id p') (hp : p ∈ P) : p' ∈ P := by
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_coe_iff_exists_zsmul.1 (congrArg Prod.fst h).symm
  have hper : Periodic (fun x ↦ (x, p.2) ∈ P) ℓ := fun x ↦ propext (hPd (x, p.2))
  have h2 : p' = (p.1 + n • ℓ, p.2) :=
    Prod.ext (by simp only [hn, add_sub_cancel]) (congrArg Prod.snd h).symm
  rw [h2]
  exact (hper.zsmul n p.1).symm ▸ hp

omit [LinearOrder Y] [OrderBot Y] in
/-- **Wandering points.** Let `P` be a subset of the strip preserved by the deck translation and
mapped by `F` into itself. An open subset `O` of `P` which does not meet the image of `P` and
whose points project to non-wandering points of the annulus is empty. -/
private theorem eq_empty_of_disjoint_image
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {P O : Set (ℝ × Y)}
    (hPd : ∀ p : ℝ × Y, (p.1 + ℓ, p.2) ∈ P ↔ p ∈ P) (hFP : MapsTo F P P) (hO : IsOpen O)
    (hOP : O ⊆ P) (hOF : ∀ p ∈ P, F p ∉ O)
    (hnw : ∀ p ∈ O, Prod.map ((↑) : ℝ → AddCircle ℓ) id p ∈
      nonwanderingSet (F.annulusHomeomorphOfLift hd)) : O = ∅ := by
  set π : ℝ × Y → AddCircle ℓ × Y := Prod.map (↑) id
  set H := F.annulusHomeomorphOfLift hd
  have hπo : IsOpenMap π := QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id
  have hsemi : Semiconj π F H := fun p ↦ (F.annulusHomeomorphOfLift_coe hd p.1 p.2).symm
  have hsymm : Semiconj π F.symm H.symm := fun p ↦ by
    rw [eq_comm, Homeomorph.symm_apply_eq, ← hsemi.eq, F.apply_symm_apply]
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨n, hn, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, y', hy', h⟩ :=
    mem_nonwanderingSet_iff_forall_isOpen.1 (hnw z hz) (π '' O) (hπo O hO) ⟨z, hz, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- A translate `y'` of `F (F^m y)` is in `O`, and `F⁻¹ y'` is a translate of `F^m y`.
  rw [← (hsemi.iterate_right _).eq, iterate_succ_apply'] at h
  have hπy' : π (F^[m] y) = π (F.symm y') := by
    rw [hsymm.eq, h, ← hsymm.eq, F.symm_apply_apply]
  have hy'P : F.symm y' ∈ P := mem_of_map_eq_map hPd hπy' (hFP.iterate m (hOP hy))
  exact hOF _ hy'P (by rwa [F.apply_symm_apply])

omit [LinearOrder Y] [OrderBot Y] in
/-- Let `U` be a set of non-wandering points whose preimage in the strip is preconnected, and `P` a
relatively closed subset of this preimage, preserved by the deck translation and mapped by `F` into
its own interior. Then `P` is empty, unless it is the whole preimage: the points of the interior of
`P` outside the image of `P` would project to wandering points, so there are none and `P` is
open. -/
private theorem eq_empty_of_mapsTo_interior
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hnw : U ⊆ nonwanderingSet (F.annulusHomeomorphOfLift hd))
    (hU : IsPreconnected (Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U))
    (hFU : ∀ p : ℝ × Y, F p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U ↔
      p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U) {P : Set (ℝ × Y)}
    (hPU : P ⊆ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U)
    (hP : IsOpen (Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U \ P))
    (hPd : ∀ p : ℝ × Y, (p.1 + ℓ, p.2) ∈ P ↔ p ∈ P) (hFP : MapsTo F P (interior P))
    {q : ℝ × Y} (hq : q ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U) (hqP : q ∉ P) : P = ∅ := by
  set π : ℝ × Y → AddCircle ℓ × Y := Prod.map (↑) id
  have hO := eq_empty_of_disjoint_image hd hPd (hFP.mono_right interior_subset)
    (O := interior P ∩ F.symm ⁻¹' (π ⁻¹' U \ P))
    (isOpen_interior.inter (hP.preimage F.symm.continuous))
    (inter_subset_left.trans interior_subset)
    (fun p hp h ↦ h.2.2 (by rwa [F.symm_apply_apply]))
    fun p hp ↦ hnw (hPU (interior_subset hp.1))
  have hPo : IsOpen P := by
    have : P = F ⁻¹' interior P := by
      refine Subset.antisymm hFP fun p hp ↦ of_not_not fun hpP ↦ notMem_empty (F p) (hO ▸ ⟨hp, ?_⟩)
      rw [mem_preimage, F.symm_apply_apply]
      exact ⟨(hFU p).1 (hPU (interior_subset hp)), hpP⟩
    rw [this]
    exact isOpen_interior.preimage F.continuous
  by_contra hne
  obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.1 hne
  exact hqP (hU.subset_left_of_subset_union hPo hP disjoint_sdiff_right
    (fun r hr ↦ (em (r ∈ P)).imp id fun h ↦ ⟨hr, h⟩) ⟨p, hPU hp, hp⟩ hq)

variable [OrderTopology Y] [NoMaxOrder Y]

section

variable (hF : DeviatesRight F) (hj : (range j).OrdConnected)
  (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
  (hU : IsVerticalRegion (Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U))
  (hHU : ∀ z, F.annulusHomeomorphOfLift hd z ∈ U ↔ z ∈ U)
  (hnw : U ⊆ nonwanderingSet (F.annulusHomeomorphOfLift hd))

omit [LinearOrder Y] [OrderBot Y] [OrderTopology Y] [NoMaxOrder Y] in
private theorem apply_mem_preimage_iff
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hHU : ∀ z, F.annulusHomeomorphOfLift hd z ∈ U ↔ z ∈ U) (p : ℝ × Y) :
    F p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U ↔
      p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U := by
  have := hHU (p.1, p.2)
  rwa [F.annulusHomeomorphOfLift_coe] at this

omit [LinearOrder Y] [OrderBot Y] [OrderTopology Y] [NoMaxOrder Y] [TopologicalSpace Y] in
private theorem mk_add_mem_preimage_iff (p : ℝ × Y) :
    (p.1 + ℓ, p.2) ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U ↔
      p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U := by
  simp [Prod.map]

include hF hj hU hHU hnw

/-- **There is no right part.** Let `H` be a homeomorphism of the annulus with a lift that deviates
the verticals to the right, and `U` an invariant set of non-wandering points whose preimage in the
strip has separating verticals. Then the right part of the preimage of `U` is empty. -/
theorem rightPart_eq_empty : rightPart (Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U) = ∅ :=
  eq_empty_of_mapsTo_interior hd hnw hU.isPreconnected (apply_mem_preimage_iff hd hHU)
    rightPart_subset (hU.isOpen_diff_rightPart hj)
    (fun _ ↦ mk_add_mem_rightPart_iff mk_add_mem_preimage_iff)
    (hF.mapsTo_rightPart_interior hU hj (apply_mem_preimage_iff hd hHU)) (hU.mk_bot_mem 0)
    fun h ↦ (mem_rightPart_iff.1 h).2.1 (hU.mk_bot_mem_verticalPart 0)

/-- **There is no left part.** Let `H` be a homeomorphism of the annulus with a lift that deviates
the verticals to the right, and `U` an invariant set of non-wandering points whose preimage in the
strip has separating verticals. Then the left part of the preimage of `U` is empty. -/
theorem leftPart_eq_empty : leftPart (Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U) = ∅ := by
  have hd' := symm_apply_add_of_apply_add hd
  have hnw' : U ⊆ nonwanderingSet (F.symm.annulusHomeomorphOfLift hd') := by
    rwa [← F.annulusHomeomorphOfLift_symm hd, Homeomorph.nonwanderingSet_symm]
  have hHU' (z : AddCircle ℓ × Y) : F.symm.annulusHomeomorphOfLift hd' z ∈ U ↔ z ∈ U := by
    rw [← F.annulusHomeomorphOfLift_symm hd, ← hHU, Homeomorph.apply_symm_apply]
  exact eq_empty_of_mapsTo_interior hd' hnw' hU.isPreconnected (apply_mem_preimage_iff hd' hHU')
    leftPart_subset (hU.isOpen_diff_leftPart hj)
    (fun _ ↦ mk_add_mem_leftPart_iff mk_add_mem_preimage_iff)
    (hF.mapsTo_symm_leftPart_interior hU hj (apply_mem_preimage_iff hd hHU)) (hU.mk_bot_mem 0)
    fun h ↦ (mem_leftPart_iff.1 h).2.1 (hU.mk_bot_mem_verticalPart 0)

/-- **Invariant regions are regions below graphs.** Let `H` be a homeomorphism of the annulus with a
lift that deviates the verticals to the right, and let `U` be an invariant set of non-wandering
points, containing no whole vertical, whose preimage in the strip has separating verticals. Then `U`
is the region below the graph of a continuous function. -/
theorem IsVerticalRegion.exists_continuousMap_eq_setOfPred_lt (hne : ∀ θ, ∃ y, (θ, y) ∉ U) :
    ∃ ψ : C(AddCircle ℓ, Y), (∀ θ, ⊥ < ψ θ) ∧ U = {z | z.2 < ψ z.1} := by
  set π : ℝ × Y → AddCircle ℓ × Y := Prod.map (↑) id
  have hUV : π ⁻¹' U ⊆ verticalPart (π ⁻¹' U) := by
    have h := hU.eq_union hj
    rw [rightPart_eq_empty hF hj hd hU hHU hnw, leftPart_eq_empty hF hj hd hU hHU hnw, union_empty,
      union_empty] at h
    exact h.subset
  -- The lowest point outside `U` on each vertical.
  have hmin (θ : AddCircle ℓ) : ∃ y₀, ∀ y, (θ, y) ∈ U ↔ y < y₀ := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨y₁, hy₁⟩ := hne x
    have hcl : IsClosed {y | (x, y) ∉ π ⁻¹' U} :=
      (hU.isOpen.preimage (by fun_prop : Continuous fun y : Y ↦ (x, y))).isClosed_compl
    obtain ⟨y₀, ⟨hy₀₁, hy₀⟩, h⟩ := ((j.isCompact_Icc_of_ordConnected hj ⊥ y₁).inter_right
      hcl).exists_isLeast ⟨y₁, ⟨bot_le, le_rfl⟩, hy₁⟩
    refine ⟨y₀, fun y ↦ ⟨fun hy ↦ lt_of_not_ge fun hle ↦
      hy₀ (mem_verticalPart_iff.1 (hUV (a := (x, y)) hy) y₀ hle),
      fun hy ↦ of_not_not fun hyU ↦ hy.not_ge (h ⟨⟨bot_le, hy.le.trans hy₀₁.2⟩, hyU⟩)⟩⟩
  choose ψ hψ using hmin
  have hcont : Continuous ψ := by
    have := j.denselyOrdered_of_ordConnected hj
    refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
      (OrderTopology.continuous_iff.2 fun y ↦ ⟨?_, isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_⟩)
    · convert hU.isOpen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, y)) using 1
      exact ext fun x ↦ (hψ x y).symm
    · obtain ⟨y', hy', hy'y⟩ := exists_between (mem_preimage.1 hx₀ : ψ x₀ < y)
      filter_upwards [hF.eventually_notMem hj (apply_mem_preimage_iff hd hHU) hUV
        (fun h ↦ lt_irrefl _ ((hψ x₀ _).1 h)) hy'] with x hx
      exact (le_of_not_gt fun h ↦ hx ((hψ x y').2 h)).trans_lt hy'y
  refine ⟨⟨ψ, hcont⟩, fun θ ↦ ?_, ext fun z ↦ hψ z.1 z.2⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (hψ x ⊥).1 (hU.mk_bot_mem x)

end

/-- **The Birkhoff–Fathi theorem on invariant regions.** Let `H` be a homeomorphism of the annulus
`AddCircle ℓ × Y`, where `ℓ ≠ 0` and `Y` is a half-open interval with a least element and no
greatest element. Suppose that `H` has a lift `F`, a homeomorphism of the strip `ℝ × Y` commuting
with the deck translation, which deviates the verticals: the first
coordinate of `F` is strictly increasing on every vertical, or strictly decreasing on every
vertical. Let `U` be an open relatively compact set, homeomorphic to the half-open annulus
`AddCircle ℓ × [0, 1)`, with `H(U) = U`, all of whose points are non-wandering for `H`. Then the
frontier of `U` is the graph of a continuous function with values above the least element, and `U`
is the region below this graph. -/
theorem exists_continuousMap_frontier_eq_graph (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    {H : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y}
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hHF : ∀ (x : ℝ) (y : Y), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hF : (∀ x, StrictMono fun y ↦ (F (x, y)).1) ∨ ∀ x, StrictAnti fun y ↦ (F (x, y)).1)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1)
    (hHU : H '' U = U) (hnw : U ⊆ nonwanderingSet H) :
    ∃ ψ : C(AddCircle ℓ, Y), (∀ θ, ⊥ < ψ θ) ∧ U = {z | z.2 < ψ z.1} ∧
      frontier U = {z | z.2 = ψ z.1} := by
  obtain rfl := F.eq_annulusHomeomorphOfLift hd hHF
  have := j.denselyOrdered_of_ordConnected hj
  have hne (θ : AddCircle ℓ) : ∃ y, (θ, y) ∉ U := by
    obtain ⟨b, hb⟩ := (hUc.image continuous_snd).bddAbove
    obtain ⟨y, hy⟩ := exists_gt b
    exact ⟨y, fun h ↦ hy.not_ge (hb ⟨_, subset_closure h, rfl⟩)⟩
  have hbot (x : ℝ) : (F (x, ⊥)).2 = ⊥ := by
    have h := snd_apply_bot_of_homeomorph_halfOpenAnnulus hj hℓ hU e hHU x
    rwa [F.annulusHomeomorphOfLift_coe] at h
  have hreg := isVerticalRegion_of_homeomorph_halfOpenAnnulus hj hℓ hU e hne
  have hHU' (z : AddCircle ℓ × Y) : F.annulusHomeomorphOfLift hd z ∈ U ↔ z ∈ U := by
    conv_lhs => rw [← hHU]
    exact (F.annulusHomeomorphOfLift hd).injective.mem_set_image
  suffices h : ∃ ψ : C(AddCircle ℓ, Y), (∀ θ, ⊥ < ψ θ) ∧ U = {z | z.2 < ψ z.1} by
    obtain ⟨ψ, hψ, rfl⟩ := h
    exact ⟨ψ, hψ, rfl, frontier_setOfPred_snd_lt_of_bot_lt ψ.continuous hψ⟩
  rcases hF with hF | hF
  · exact hreg.exists_continuousMap_eq_setOfPred_lt
      (deviatesRight_of_strictMono hj hℓ hd hbot hF) hj hd hHU' hnw hne
  · -- Otherwise the inverse deviates the verticals to the right.
    refine hreg.exists_continuousMap_eq_setOfPred_lt (deviatesRight_symm_of_strictAnti hj hℓ hd
      hbot hF) hj (symm_apply_add_of_apply_add hd) (fun z ↦ ?_) ?_ hne
    · rw [← F.annulusHomeomorphOfLift_symm hd, ← hHU', Homeomorph.apply_symm_apply]
    · rwa [← F.annulusHomeomorphOfLift_symm hd, Homeomorph.nonwanderingSet_symm]

/-- **The Birkhoff–Fathi theorem on invariant regions** of the half-open annulus
`AddCircle ℓ × [a, b)`: the case `Y = [a, b)` of
`TauCeti.exists_continuousMap_frontier_eq_graph`, with a function with values in `(a, b)`. -/
theorem exists_continuousMap_Ioo_frontier_eq_graph {a b : ℝ} (hℓ : ℓ ≠ 0)
    {F : ℝ × Ico a b ≃ₜ ℝ × Ico a b} {H : AddCircle ℓ × Ico a b ≃ₜ AddCircle ℓ × Ico a b}
    {U : Set (AddCircle ℓ × Ico a b)}
    (hd : ∀ p : ℝ × Ico a b, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hHF : ∀ (x : ℝ) (y : Ico a b), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hF : (∀ x, StrictMono fun y ↦ (F (x, y)).1) ∨ ∀ x, StrictAnti fun y ↦ (F (x, y)).1)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1)
    (hHU : H '' U = U) (hnw : U ⊆ nonwanderingSet H) :
    ∃ ψ : C(AddCircle ℓ, Ioo a b), U = {z | (z.2 : ℝ) < ψ z.1} ∧
      frontier U = {z | (z.2 : ℝ) = ψ z.1} := by
  have hab : a < b := nonempty_Ico.1
    ⟨_, (e.symm (0, ⟨0, le_rfl, one_pos⟩) : AddCircle ℓ × Ico a b).2.property⟩
  have : Fact (a < b) := ⟨hab⟩
  obtain ⟨ψ, hψ, hUψ, hfr⟩ := exists_continuousMap_frontier_eq_graph
    (j := OrderEmbedding.subtype _)
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact ordConnected_Ico) hℓ hd hHF
    hF hU hUc e hHU hnw
  refine ⟨⟨fun θ ↦ ⟨ψ θ, Subtype.coe_lt_coe.2 (hψ θ), (ψ θ).property.2⟩, by fun_prop⟩, hUψ,
    hfr.trans ?_⟩
  ext z
  exact Subtype.ext_iff

end TauCeti
