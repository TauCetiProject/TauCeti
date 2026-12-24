/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Period
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import Mathlib.Topology.Covering.Deck
public import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Components of the covering space of local primitives

For a closed one-form, a path in the space of local primitives changes its value by the
integral along its projection. Consequently two points of the same fibre belong to the same
connected component precisely when their value difference is a period. This describes the
fibres within a component even when the period group is dense.

The subgroup recovered by the projection on fundamental groups is exactly the period kernel.
Translation by a constant preserves a connected component exactly when the constant is a
period. Such translations give all homeomorphisms of the component over the base: its deck
group is isomorphic to the group of periods, with the value function changing by that period.

Since translations preserve or move whole components, the period group is the same at the
projections of all points of one component
(`TauCeti.PrimitiveSpace.range_periodHom_eq_of_mem_connectedComponent`). Each component covers a
connected manifold, so there the periods do not depend on the base point
(`TauCeti.range_periodHom_eq`).

A covering local diffeomorphism `p : X → M` on which the pulled-back form has a global primitive
`h` maps to the space of local primitives by `x ↦ (p x, h x)`; this map is continuous
(`TauCeti.PrimitiveSpace.continuous_graph_of_isPrimitiveOn_mpullback`) and a covering map
(`TauCeti.PrimitiveSpace.isCoveringMap_graph_of_isPrimitiveOn_mpullback`).

## References

* M. Farber, *Topology of Closed One-Forms*, Section 1.1.
* A. Hatcher, *Algebraic Topology*, Section 1.3.
-/

public section
noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti.PrimitiveSpace

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  {φ : RoughForm I M F 1}

/-- A lifted path ends at a prescribed point of the target fibre exactly when its integral
is the value difference. -/
theorem monodromy_eq_iff (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    {x y : M} (γ : Path.Homotopic.Quotient x y)
    (e : proj φ ⁻¹' {x}) (e' : proj φ ⁻¹' {y}) :
    ((isCoveringMap_proj le_rfl hφ hclosed).monodromy γ e : PrimitiveSpace φ) = e' ↔
      pathClassIntegral φ γ = value φ e' - value φ e := by
  constructor
  · intro h
    have hv := value_monodromy hφ hclosed γ e
    rw [h] at hv
    exact eq_sub_of_add_eq' hv.symm
  · intro h
    apply ext
    · exact ((isCoveringMap_proj le_rfl hφ hclosed).monodromy γ e).property.trans e'.property.symm
    · rw [value_monodromy hφ hclosed, h, add_sub_cancel]

/-- The space of local primitives of a closed `C¹` `1`-form is locally path-connected, as it
covers the manifold. -/
theorem locallyPathConnectedSpace (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0) :
    LocallyPathConnectedSpace (PrimitiveSpace φ) :=
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  (isCoveringMap_proj le_rfl hφ hclosed).isLocalHomeomorph.locallyPathConnectedSpace

/-- The projection from each connected component of the space of local primitives is a
covering map, including when the group of periods is dense. -/
theorem isCoveringMap_proj_connectedComponent (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (e : PrimitiveSpace φ) :
    IsCoveringMap (fun y : connectedComponent e ↦ proj φ y) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have := locallyPathConnectedSpace hφ hclosed
  exact (isCoveringMap_proj le_rfl hφ hclosed).domRestrict_of_isClopen_of_locallyConnectedSpace
    isClopen_connectedComponent

/-- Two points in the space of local primitives can be joined exactly when some path downstairs
has integral equal to their value difference. -/
theorem joined_iff_exists_pathClassIntegral (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (e e' : PrimitiveSpace φ) :
    Joined e e' ↔ ∃ γ : Path.Homotopic.Quotient (proj φ e) (proj φ e'),
      pathClassIntegral φ γ = value φ e' - value φ e := by
  have hp := isCoveringMap_proj le_rfl hφ hclosed
  constructor
  · rintro ⟨Γ⟩
    refine ⟨.mk (Γ.map hp.continuous), ?_⟩
    simpa only [Γ.source, Γ.target] using pathClassIntegral_mk_eq_sub hφ hclosed
      (γ := Γ.map hp.continuous) Γ.continuous (fun _ ↦ rfl)
  · rintro ⟨γ, hγ⟩
    let a : proj φ ⁻¹' {proj φ e} := ⟨e, rfl⟩
    have he : (hp.monodromy γ a : PrimitiveSpace φ) = e' :=
      (monodromy_eq_iff hφ hclosed γ a ⟨e', rfl⟩).2 hγ
    rw [← he]
    exact ⟨(hp.liftPathQuotient γ a).out⟩

/-- On a fibre, being joined is equivalent to the value difference being a period. -/
theorem joined_iff_sub_mem_range_periodHom (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {x : M} (e e' : proj φ ⁻¹' {x}) :
    Joined (e : PrimitiveSpace φ) e' ↔ value φ e' - value φ e ∈ (periodHom φ x).range := by
  have hp := isCoveringMap_proj le_rfl hφ hclosed
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq_of_joined h
    refine ⟨Additive.ofMul γ, ?_⟩
    simpa only [periodHom_apply, toMul_ofMul] using
      (monodromy_eq_iff hφ hclosed γ.toPath e e').1 (congrArg Subtype.val hγ)
  · rintro ⟨γ, hγ⟩
    rw [periodHom_apply] at hγ
    have he := (monodromy_eq_iff hφ hclosed (Additive.toMul γ).toPath e e').2 hγ
    rw [← he]
    exact hp.joined_monodromy (Additive.toMul γ).toPath e

/-- On a fibre, membership in a connected component is measured by the period group. -/
theorem mem_connectedComponent_iff_sub_mem_range_periodHom (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {x : M} (e e' : proj φ ⁻¹' {x}) :
    (e' : PrimitiveSpace φ) ∈ connectedComponent (e : PrimitiveSpace φ) ↔
      value φ e' - value φ e ∈ (periodHom φ x).range := by
  have := locallyPathConnectedSpace hφ hclosed
  rw [← pathComponent_eq_connectedComponent, mem_pathComponent_iff]
  exact joined_iff_sub_mem_range_periodHom hφ hclosed e e'

/-- A loop lifts to a loop in the space of local primitives exactly when its period vanishes. -/
theorem monodromy_eq_self_iff_periodHom_eq_zero (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {x : M} (e : proj φ ⁻¹' {x})
    (γ : FundamentalGroup M x) :
    (isCoveringMap_proj le_rfl hφ hclosed).monodromy γ.toPath e = e ↔
      periodHom φ x (Additive.ofMul γ) = 0 := by
  rw [Subtype.ext_iff, monodromy_eq_iff hφ hclosed, sub_self, periodHom_apply,
    toMul_ofMul]

/-- The subgroup of the fundamental group recovered from a pointed primitive-space projection
is the kernel of the period homomorphism. The total space need not be connected. -/
theorem range_mapOfEq_proj (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    {x : M} (e : proj φ ⁻¹' {x}) :
    (FundamentalGroup.mapOfEq ⟨proj φ, (isCoveringMap_proj le_rfl hφ hclosed).continuous⟩
      e.property).range = (periodHom φ x).toMultiplicativeRight.ker := by
  ext γ
  rw [← (isCoveringMap_proj le_rfl hφ hclosed).monodromy_eq_self_iff_mem_range e γ,
    monodromy_eq_self_iff_periodHom_eq_zero hφ hclosed]
  simp

/-- A value translation takes the component of a point to itself precisely when the translating
constant is a period at its projection. -/
theorem connectedComponent_translate_eq_iff (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (e : PrimitiveSpace φ) (c : F) :
    connectedComponent (translate φ c e) = connectedComponent e ↔
      c ∈ (periodHom φ (proj φ e)).range := by
  rw [connectedComponent_eq_iff_mem]
  simpa only [value_translate, add_sub_cancel_left] using
    mem_connectedComponent_iff_sub_mem_range_periodHom hφ hclosed
      (⟨e, rfl⟩ : proj φ ⁻¹' {proj φ e}) ⟨translate φ c e, proj_translate c e⟩

/-- Translation by a period at the projection of `e` maps the connected component of `e`
into itself. -/
theorem translate_mem_connectedComponent (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (e : PrimitiveSpace φ)
    {c : F} (hc : c ∈ (periodHom φ (proj φ e)).range)
    {y : PrimitiveSpace φ} (hy : y ∈ connectedComponent e) :
    translate φ c y ∈ connectedComponent e := by
  rw [← (connectedComponent_translate_eq_iff hφ hclosed e c).2 hc]
  exact (continuous_translate c).mapsTo_connectedComponent e hy

/-- **Periods are constant along a component.** The period group at the projection of any point
of the connected component of `e` is the period group at the projection of `e`. -/
theorem range_periodHom_eq_of_mem_connectedComponent (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {e e' : PrimitiveSpace φ} (he' : e' ∈ connectedComponent e) :
    (periodHom φ (proj φ e')).range = (periodHom φ (proj φ e)).range := by
  -- translation by a period at one of the two points keeps the component, so is a period at the
  -- other
  have key {a b : PrimitiveSpace φ} (hb : b ∈ connectedComponent a) :
      (periodHom φ (proj φ b)).range ≤ (periodHom φ (proj φ a)).range := by
    intro c hc
    have hab := connectedComponent_eq hb
    rw [← connectedComponent_translate_eq_iff hφ hclosed a c, connectedComponent_eq_iff_mem, hab,
      connectedComponent_eq (translate_mem_connectedComponent hφ hclosed b hc
        mem_connectedComponent)]
    exact (continuous_translate c).mapsTo_connectedComponent b (hab ▸ mem_connectedComponent)
  exact le_antisymm (key he') (key (connectedComponent_eq he' ▸ mem_connectedComponent))

private def componentTranslate (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) (c : (periodHom φ (proj φ e)).range) :
    connectedComponent e ≃ₜ connectedComponent e where
  toFun y := ⟨translate φ c y, translate_mem_connectedComponent hφ hclosed e c.property y.property⟩
  invFun y := ⟨translate φ (-c : F) y,
    translate_mem_connectedComponent hφ hclosed e ((periodHom φ (proj φ e)).range.neg_mem
      c.property) y.property⟩
  left_inv y := by
    apply Subtype.ext
    apply ext <;> simp
  right_inv y := by
    apply Subtype.ext
    apply ext <;> simp
  continuous_toFun := ((continuous_translate _).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_translate _).comp continuous_subtypeVal).subtype_mk _

@[simp]
private theorem value_componentTranslate (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) (c : (periodHom φ (proj φ e)).range) (y : connectedComponent e) :
    value φ (componentTranslate hφ hclosed e c y) = value φ y + c :=
  value_translate (φ := φ) (c : F) (y : PrimitiveSpace φ)

@[simp]
private theorem proj_componentTranslate (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) (c : (periodHom φ (proj φ e)).range) (y : connectedComponent e) :
    proj φ (componentTranslate hφ hclosed e c y) = proj φ y :=
  proj_translate (φ := φ) (c : F) (y : PrimitiveSpace φ)

private def componentTranslation (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) : Multiplicative (periodHom φ (proj φ e)).range →*
      deck (fun y : connectedComponent e ↦ proj φ y) where
  toFun c := ⟨componentTranslate hφ hclosed e c.toAdd, by ext y; simp⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro y
    apply Subtype.ext
    apply ext <;> simp
  map_mul' c d := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro y
    apply Subtype.ext
    apply ext <;> simp [add_comm, add_left_comm]

private theorem componentTranslation_bijective (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (e : PrimitiveSpace φ) :
    Function.Bijective (componentTranslation hφ hclosed e) := by
  let a : connectedComponent e := ⟨e, mem_connectedComponent⟩
  constructor
  · intro c d h
    have hv := congrArg (fun f ↦ value φ ((f : connectedComponent e ≃ₜ connectedComponent e) a))
      (congrArg Subtype.val h)
    simp only [componentTranslation, MonoidHom.coe_mk, OneHom.coe_mk,
      value_componentTranslate] at hv
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact add_left_cancel hv
  · intro d
    have hd : proj φ (d.val a) = proj φ e := congrFun d.property a
    let c : (periodHom φ (proj φ e)).range :=
      ⟨value φ (d.val a) - value φ e,
        (mem_connectedComponent_iff_sub_mem_range_periodHom hφ hclosed
          (⟨e, rfl⟩ : proj φ ⁻¹' {proj φ e}) ⟨d.val a, hd⟩).1 (d.val a).property⟩
    refine ⟨Multiplicative.ofAdd c, ?_⟩
    let : PreconnectedSpace (connectedComponent e) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    have he : (componentTranslate hφ hclosed e c a : PrimitiveSpace φ) = d.val a := by
      apply ext
      · exact (proj_componentTranslate hφ hclosed e c a).trans hd.symm
      · simp only [value_componentTranslate, c]
        dsimp only [a]
        abel
    have h := (isCoveringMap_proj le_rfl hφ hclosed).eq_of_comp_eq
      (g₁ := fun y : connectedComponent e ↦
        (componentTranslate hφ hclosed e c y : PrimitiveSpace φ))
      (g₂ := fun y : connectedComponent e ↦ (d.val y : PrimitiveSpace φ))
      (by fun_prop) (by fun_prop) (by
        ext y
        exact (proj_componentTranslate hφ hclosed e c y).trans (congrFun d.property y).symm) a he
    apply Subtype.ext
    apply Homeomorph.ext
    intro y
    exact Subtype.ext (congrFun h y)

/-- The deck group of a connected component of the space of local primitives is the group of
periods. A period acts by adding itself to the value, with no sign reversal. -/
def componentDeckEquiv (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) : Multiplicative (periodHom φ (proj φ e)).range ≃*
      deck (fun y : connectedComponent e ↦ proj φ y) :=
  MulEquiv.ofBijective (componentTranslation hφ hclosed e)
    (componentTranslation_bijective hφ hclosed e)

/-- The deck transformation associated to a period is its value translation. -/
@[simp]
theorem coe_componentDeckEquiv_apply (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) (c : Multiplicative (periodHom φ (proj φ e)).range)
    (y : connectedComponent e) :
    ((componentDeckEquiv hφ hclosed e c).val y : PrimitiveSpace φ) =
      translate φ (c.toAdd : F) y :=
  (rfl)

/-- Every deck transformation changes the value function by its period label. -/
theorem value_deck_apply_eq_add_componentDeckEquiv_symm (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0)
    (e : PrimitiveSpace φ) (d : deck (fun y : connectedComponent e ↦ proj φ y))
    (y : connectedComponent e) :
    value φ (d.val y) = value φ y + ((componentDeckEquiv hφ hclosed e).symm d).toAdd := by
  obtain ⟨c, rfl⟩ := (componentDeckEquiv hφ hclosed e).surjective d
  simp

/-- The inverse deck-group identification reads the value increment at the chosen point. -/
@[simp]
theorem coe_componentDeckEquiv_symm_apply (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (e : PrimitiveSpace φ)
    (d : deck (fun y : connectedComponent e ↦ proj φ y)) :
    (((componentDeckEquiv hφ hclosed e).symm d).toAdd : F) =
      value φ (d.val ⟨e, mem_connectedComponent⟩) - value φ e := by
  exact eq_sub_of_add_eq' (value_deck_apply_eq_add_componentDeckEquiv_symm hφ hclosed e d
    ⟨e, mem_connectedComponent⟩).symm

end TauCeti.PrimitiveSpace

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  {φ : RoughForm I M F 1}

/-- **Periods do not depend on the base point.** On a connected manifold, the periods of a closed
`C¹` `1`-form at any two points form the same subgroup. -/
theorem range_periodHom_eq [ConnectedSpace M] (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (x y : M) : (periodHom φ x).range = (periodHom φ y).range := by
  -- a point over `x` in the component of a point over `y`
  have : Nonempty (connectedComponent (PrimitiveSpace.graph φ 0 y)) :=
    ⟨⟨_, mem_connectedComponent⟩⟩
  obtain ⟨a, rfl⟩ := (PrimitiveSpace.isCoveringMap_proj_connectedComponent hφ hclosed
    (PrimitiveSpace.graph φ 0 y)).surjective x
  have h := PrimitiveSpace.range_periodHom_eq_of_mem_connectedComponent hφ hclosed a.property
  rwa [PrimitiveSpace.proj_graph] at h

end TauCeti

/-! ### Maps from covers carrying a global primitive -/

namespace TauCeti.PrimitiveSpace

variable {E H M F E' H' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 1}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace X] [ChartedSpace H' X] {n : WithTop ℕ∞} {p : X → M} {h : X → F}

/-- **A global primitive upstairs maps into the space of local primitives.** If `p : X → M` is a
`C^n` local diffeomorphism (`n ≠ 0`) and `h` is a primitive of the pullback `p^* φ` on all of `X`,
then `x ↦ (p x, h x)` is a continuous map into `PrimitiveSpace φ`: near each point it runs along
the graph of the primitive of `φ` obtained from `h` through a local inverse of `p`. -/
theorem continuous_graph_of_isPrimitiveOn_mpullback [IsManifold I 1 M]
    (hp : IsLocalDiffeomorph I' I n p) (hn : n ≠ 0)
    (hh : IsPrimitiveOn (mpullback I' I p φ) h univ) :
    Continuous fun x ↦ graph φ (fun _ ↦ h x) (p x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hx := hp x
  refine continuousAt_of_eventually_value_eq (by simpa using hx.contMDiffAt.continuousAt)
    (hx.isPrimitiveOn_comp_localInverse hn hh) (by simp [hx.localInverse_mem_source]) ?_
  filter_upwards [hx.localInverse.open_target.mem_nhds hx.localInverse_mem_target] with y hy
  simp [hx.localInverse_left_inv hy]

/-- **A cover carrying a global primitive covers the space of local primitives.** If `p : X → M`
is a covering map and a `C^n` local diffeomorphism (`n ≠ 0`), and `h` is a primitive of the
pullback `p^* φ` of a closed `C¹` `1`-form `φ` on all of `X`, then `x ↦ (p x, h x)` is a covering
map onto its image in `PrimitiveSpace φ`. -/
theorem isCoveringMap_graph_of_isPrimitiveOn_mpullback [CompleteSpace F] [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (hpc : IsCoveringMap p) (hp : IsLocalDiffeomorph I' I n p) (hn : n ≠ 0)
    (hh : IsPrimitiveOn (mpullback I' I p φ) h univ) :
    IsCoveringMap fun x ↦ graph φ (fun _ ↦ h x) (p x) :=
  have := locallyPathConnectedSpace hφ hclosed
  hpc.of_comp_eq (isCoveringMap_proj le_rfl hφ hclosed)
    (continuous_graph_of_isPrimitiveOn_mpullback hp hn hh) (funext fun _ ↦ proj_graph _)

end TauCeti.PrimitiveSpace
