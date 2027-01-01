/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.CrossedCocycle.CentralTwist
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.CrossedCocycle.Twist
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Module.TransferInstance
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Separation
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Continuity of crossed cocycles

The continuous crossed cocycles are the subtype cut out by continuity of the underlying map. For the
trivial action they are the continuous homomorphisms
(`TauCeti.CrossedCocycle.equivContinuousMonoidHom`).
Restriction along a continuous homomorphism, continuous equivariant change of coefficients and
twists by continuous crossed cocycles, central or not, preserve this subtype. When every action
orbit map on the coefficient group is continuous, the subtype is stable under gauge and inherits the
gauge action. If the action factors through a discrete group, gauge also preserves the crossed
cocycles that are trivial on an open subgroup. If the action factors through a homomorphism with
open kernel, a crossed cocycle is continuous exactly when its restriction to this kernel is
(`TauCeti.CrossedCocycle.continuous_kerHom_iff`).

Let `c` be a continuous crossed cocycle on a group. If multiplication and inversion of the
coefficient group are continuous, the isomorphism `(x, γ) ↦ (x * (c γ)⁻¹, γ)` from the semidirect
product to the semidirect product for the action twisted by `c` is a homeomorphism
(`TauCeti.CrossedCocycle.semidirectProductTwistContinuousMulEquiv`). One of the two semidirect
products is a topological group exactly when the other is
(`TauCeti.CrossedCocycle.isTopologicalGroup_semidirectProduct_iff_of_twistAction`).

Without a topology on the coefficient group, a crossed cocycle on a topological group is locally
constant if and only if its kernel is open
(`TauCeti.CrossedCocycle.isLocallyConstant_iff_isOpen_ker`). If the action has open kernel, gauge
preserves and reflects local constancy (`TauCeti.CrossedCocycle.isLocallyConstant_smul_iff`). If the
action factors through a homomorphism `η : Γ →* Q`, then the homomorphism `γ ↦ (c γ, η γ)` to the
semidirect product is locally constant if and only if `c` and `η` are
(`TauCeti.CrossedCocycle.isLocallyConstant_toSemidirectHom_iff`).

If the kernel of the action is a neighbourhood of `1` and the coefficient group has no small
subgroups, then a crossed cocycle that is continuous at `1` is trivial on all sufficiently small
subgroups
(`TauCeti.CrossedCocycle.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups`).

Let `c` be a continuous crossed cocycle on a nonarchimedean group, with coefficients that have no
small subgroups. If `c` is multiplicative on an open subgroup, for example because the action has
open kernel, then `c` is locally constant
(`TauCeti.CrossedCocycle.isLocallyConstant_of_isOpen_of_hasNoSmallSubgroups`; for restrictions to
subgroups see `TauCeti.CrossedCocycle.isLocallyConstant_domRestrict_of_hasNoSmallSubgroups`). On a
compact subgroup it then has finite image
(`TauCeti.CrossedCocycle.finite_image_of_hasNoSmallSubgroups`). If the coefficients form a
topological group, it is enough that the group acts through a finite quotient
(`TauCeti.CrossedCocycle.isLocallyConstant_of_hasNoSmallSubgroups`).
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] [TopologicalSpace Γ] [TopologicalSpace H]
  {α : Γ →* MulAut H} {c : CrossedCocycle α}

/-- Restriction along a continuous homomorphism preserves continuity. -/
theorem continuous_comap {Δ : Type*} [Monoid Δ] [TopologicalSpace Δ] {f : Δ →* Γ}
    (hc : Continuous c) (hf : Continuous f) : Continuous (c.comap f) := by
  convert hc.comp hf using 1
  exact funext (comap_apply c f)

/-- Continuous equivariant change of coefficients preserves continuity. -/
theorem continuous_map {K : Type*} [Group K] [TopologicalSpace K] {β : Γ →* MulAut K}
    {u : H →* K} (hu : ∀ γ x, u (α γ x) = β γ (u x))
    (hc : Continuous c) (hu' : Continuous u) : Continuous (c.map u hu) := by
  convert hu'.comp hc using 1
  exact funext (map_apply u hu c)

/-- Change of coefficients along an equivariant isomorphism that is a homeomorphism preserves and
reflects continuity. -/
theorem continuous_mapEquiv_iff {K : Type*} [Group K] [TopologicalSpace K] {β : Γ →* MulAut K}
    {e : H ≃* K} (he : ∀ γ x, e (α γ x) = β γ (e x))
    (h : Continuous e) (h' : Continuous e.symm) :
    Continuous (mapEquiv e he c) ↔ Continuous c := by
  rw [funext (mapEquiv_apply e he c)]
  exact ⟨fun hc ↦ by simpa [Function.comp_def] using h'.comp hc, h.comp⟩

/-- A continuous central twist of a continuous crossed cocycle is continuous. -/
theorem continuous_centralTwist [ContinuousMul H] {a : CrossedCocycle α.centerAction}
    (hc : Continuous c) (ha : Continuous a) : Continuous (c.centralTwist a) := by
  rw [funext (centralTwist_apply c a)]
  exact (continuous_subtypeVal.comp ha).mul hc

/-- If `c` is a continuous crossed cocycle and `d` is one for the action twisted by `c`, then the
crossed cocycle `γ ↦ d γ * c γ` is continuous. -/
theorem continuous_twistEquiv [ContinuousMul H] {d : CrossedCocycle c.twistAction}
    (hc : Continuous c) (hd : Continuous d) : Continuous (c.twistEquiv d) := by
  rw [funext (twistEquiv_apply c d)]
  exact hd.mul hc

/-- For the trivial action, the continuous crossed cocycles are the continuous homomorphisms. -/
def equivContinuousMonoidHom :
    {c : CrossedCocycle (1 : Γ →* MulAut H) // Continuous c} ≃ (Γ →ₜ* H) where
  toFun c := ⟨equivMonoidHom c.val, c.property.congr fun _ ↦ (equivMonoidHom_apply ..).symm⟩
  invFun f :=
    ⟨equivMonoidHom.symm f, f.continuous.congr fun _ ↦ (equivMonoidHom_symm_apply ..).symm⟩
  left_inv _ := Subtype.ext (equivMonoidHom.symm_apply_apply _)
  right_inv _ := ContinuousMonoidHom.toMonoidHom_injective (equivMonoidHom.apply_symm_apply _)

@[simp]
theorem equivContinuousMonoidHom_apply
    (c : {c : CrossedCocycle (1 : Γ →* MulAut H) // Continuous c}) (γ : Γ) :
    equivContinuousMonoidHom c γ = c.val γ := by
  simp [equivContinuousMonoidHom]

@[simp]
theorem equivContinuousMonoidHom_symm_apply (f : Γ →ₜ* H) (γ : Γ) :
    (equivContinuousMonoidHom.symm f).val γ = f γ := by
  simp [equivContinuousMonoidHom]

section Gauge

variable [ContinuousMul H]

/-- Gauge by `h` preserves continuity when the action orbit map of `h⁻¹` is continuous. -/
theorem continuous_smul {h : H} (hc : Continuous c) (hh : Continuous fun γ ↦ α γ h⁻¹) :
    Continuous (h • c) := by
  rw [funext (smul_apply h c)]
  simp only [← map_inv]
  exact (hc.const_mul h).mul hh

/-- Continuous crossed cocycles as a subaction for gauge, with the inherited gauge action. -/
def continuousSubMulAction (α : Γ →* MulAut H)
    (hα : ∀ h : H, Continuous fun γ ↦ α γ h) : SubMulAction H (CrossedCocycle α) where
  carrier := {c | Continuous c}
  smul_mem' h _ hc := continuous_smul hc (hα h⁻¹)

@[simp]
theorem mem_continuousSubMulAction (hα : ∀ h : H, Continuous fun γ ↦ α γ h) :
    c ∈ continuousSubMulAction α hα ↔ Continuous c :=
  Iff.rfl

end Gauge

section SemidirectProduct

open scoped SemidirectProduct

variable {Γ H : Type*} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H]
  {α ψ : Γ →* MulAut H} (c : CrossedCocycle α) (hψ : ∀ γ, ψ γ = c.twistAction γ)
  (hc : Continuous c)

section Equiv

variable [ContinuousMul H] [ContinuousInv H]

/-- **The semidirect product of a twisted action, with its topology.** For a continuous crossed
cocycle `c` and an action `ψ` equal to the action twisted by `c`, the isomorphism
`(x, γ) ↦ (x * (c γ)⁻¹, γ)` from `H ⋊[α] Γ` to `H ⋊[ψ] Γ` is a homeomorphism. The underlying group
isomorphism is `TauCeti.CrossedCocycle.semidirectProductTwistEquiv`. -/
noncomputable def semidirectProductTwistContinuousMulEquiv : H ⋊[α] Γ ≃ₜ* H ⋊[ψ] Γ where
  toMulEquiv := c.semidirectProductTwistEquiv hψ
  continuous_toFun := SemidirectProduct.continuous_iff.mpr
    ⟨(SemidirectProduct.continuous_left.mul (hc.comp SemidirectProduct.continuous_right).inv).congr
      fun x ↦ (c.semidirectProductTwistEquiv_left hψ x).symm,
    SemidirectProduct.continuous_right.congr fun x ↦
      (c.semidirectProductTwistEquiv_right hψ x).symm⟩
  continuous_invFun := SemidirectProduct.continuous_iff.mpr
    ⟨(SemidirectProduct.continuous_left.mul (hc.comp SemidirectProduct.continuous_right)).congr
      fun x ↦ (c.semidirectProductTwistEquiv_symm_left hψ x).symm,
    SemidirectProduct.continuous_right.congr fun x ↦
      (c.semidirectProductTwistEquiv_symm_right hψ x).symm⟩

/-- The underlying group isomorphism is `semidirectProductTwistEquiv`. -/
@[simp]
theorem coe_semidirectProductTwistContinuousMulEquiv :
    (c.semidirectProductTwistContinuousMulEquiv hψ hc : H ⋊[α] Γ ≃* H ⋊[ψ] Γ) =
      c.semidirectProductTwistEquiv hψ :=
  (rfl)

/-- The forward map is `semidirectProductTwistEquiv`. -/
@[simp]
theorem semidirectProductTwistContinuousMulEquiv_apply (x : H ⋊[α] Γ) :
    c.semidirectProductTwistContinuousMulEquiv hψ hc x = c.semidirectProductTwistEquiv hψ x :=
  (rfl)

/-- The inverse map is the inverse of `semidirectProductTwistEquiv`. -/
@[simp]
theorem semidirectProductTwistContinuousMulEquiv_symm_apply (x : H ⋊[ψ] Γ) :
    (c.semidirectProductTwistContinuousMulEquiv hψ hc).symm x =
      (c.semidirectProductTwistEquiv hψ).symm x :=
  (rfl)

end Equiv

include hψ hc in
/-- The semidirect product for the action twisted by a continuous crossed cocycle is a topological
group exactly when the semidirect product for the original action is. -/
theorem isTopologicalGroup_semidirectProduct_iff_of_twistAction :
    IsTopologicalGroup (H ⋊[ψ] Γ) ↔ IsTopologicalGroup (H ⋊[α] Γ) :=
  -- The coefficient group is a subgroup of both semidirect products, so it is a topological group.
  ⟨fun _ ↦
    have := SemidirectProduct.isEmbedding_inl.isInducing.isTopologicalGroup
      (SemidirectProduct.inl : H →* H ⋊[ψ] Γ)
    (c.semidirectProductTwistContinuousMulEquiv hψ hc).isTopologicalGroup,
  fun _ ↦
    have := SemidirectProduct.isEmbedding_inl.isInducing.isTopologicalGroup
      (SemidirectProduct.inl : H →* H ⋊[α] Γ)
    (c.semidirectProductTwistContinuousMulEquiv hψ hc).symm.isTopologicalGroup⟩

end SemidirectProduct

section OpenSubgroup

variable {W K Q : Type*} [Group W] [TopologicalSpace W] [Group K] [Monoid Q] [TopologicalSpace Q]
  [DiscreteTopology Q] {β : Q →* MulAut K}

/-- Let `W` act on `K` through a continuous homomorphism to a discrete monoid. If a crossed cocycle
is trivial on an open subgroup, then so is each of its gauge transforms. -/
theorem exists_openSubgroup_smul {η : W →ₜ* Q} (h : K) {c : CrossedCocycle (β.comp η.toMonoidHom)}
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) :
    ∃ U : OpenSubgroup W, ∀ w ∈ U, (h • c) w = 1 := by
  obtain ⟨U, hU⟩ := hc
  obtain ⟨V, hV⟩ := η.exists_openSubgroup_map_eq_one
  refine ⟨U ⊓ V, fun w hw ↦ ?_⟩
  simp [hU w hw.1, hV w hw.2]

end OpenSubgroup

section KerHom

variable {Γ Q H : Type*} [Group Γ] [MulOneClass Q] [Group H] {β : Q →* MulAut H} {η : Γ →* Q}

/-- If the kernel of `η` is open, a crossed cocycle is continuous exactly when its restriction to
the kernel is continuous. -/
theorem continuous_kerHom_iff [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [TopologicalSpace H]
    [SeparatelyContinuousMul H] (hη : IsOpen (η.ker : Set Γ))
    {c : CrossedCocycle (β.comp η)} : Continuous c.kerHom ↔ Continuous c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦
    (hc.comp continuous_subtypeVal).congr fun n ↦ (c.kerHom_apply n).symm⟩
  rw [η.ker.continuous_iff_forall_continuous_mul_of_isOpen hη]
  intro x
  refine (hc.mul_const (c x)).congr fun n ↦ ?_
  simp [c.apply_mul, MonoidHom.mem_ker.mp n.property]

end KerHom

section LocallyConstant

variable {Θ N : Type*} [Group Θ] [TopologicalSpace Θ] [SeparatelyContinuousMul Θ] [Group N]
  {β : Θ →* MulAut N} {c : CrossedCocycle β}

/-- A crossed cocycle on a topological group is locally constant if and only if its kernel is
open. -/
theorem isLocallyConstant_iff_isOpen_ker : IsLocallyConstant c ↔ IsOpen (c.ker : Set Θ) := by
  have hker : (c.ker : Set Θ) = {θ | c θ = 1} := Set.ext fun _ ↦ mem_ker
  refine ⟨fun h ↦ hker ▸ h.isOpen_fiber 1, fun h ↦
    isLocallyConstant_of_isOpen_rightTranslationStabilizer (Subgroup.isOpen_mono ?_ h)⟩
  exact fun θ hθ ↦ mem_rightTranslationStabilizer.2 fun δ ↦ by
    rw [c.apply_mul, mem_ker.1 hθ, _root_.map_one, mul_one]

/-- If the action has open kernel, the gauge transforms of a locally constant crossed cocycle are
locally constant. -/
theorem isLocallyConstant_smul (hc : IsLocallyConstant c) (hβ : IsOpen (β.ker : Set Θ)) (h : N) :
    IsLocallyConstant (h • c) := by
  rw [isLocallyConstant_iff_isOpen_ker] at hc ⊢
  refine Subgroup.isOpen_mono (H₁ := c.ker ⊓ β.ker) (fun θ hθ ↦ ?_) (hc.inter hβ)
  simp [mem_ker, mem_ker.1 hθ.1, MonoidHom.mem_ker.1 hθ.2]

/-- If the action has open kernel, a crossed cocycle is locally constant if and only if one of its
gauge transforms is. -/
theorem isLocallyConstant_smul_iff (hβ : IsOpen (β.ker : Set Θ)) (h : N) :
    IsLocallyConstant (h • c) ↔ IsLocallyConstant c :=
  ⟨fun hc ↦ by simpa using isLocallyConstant_smul hc hβ h⁻¹,
    fun hc ↦ isLocallyConstant_smul hc hβ h⟩

end LocallyConstant

section NoSmallSubgroups

open Filter
open scoped Topology

variable {Γ H : Type*} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H]
  {α : Γ →* MulAut H} {c : CrossedCocycle α}

/-- **A crossed cocycle with values in a group with no small subgroups kills every small subgroup.**
If the kernel of the action is a neighbourhood of `1` and `c` is continuous at `1`, then there is a
neighbourhood of `1` such that the action and `c` are trivial on every subgroup contained in it. -/
theorem exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups (hc : ContinuousAt c 1)
    (hα : (α.ker : Set Γ) ∈ 𝓝 1) (hH : HasNoSmallSubgroups H) :
    ∃ N ∈ 𝓝 (1 : Γ), ∀ I : Subgroup Γ, (I : Set Γ) ⊆ N → I ≤ α.ker ⊓ c.ker := by
  -- On the kernel of the action `c` restricts to a homomorphism.
  let f : α.ker →* H := equivMonoidHom <| c.comapOfEq α.ker.subtype <|
    MonoidHom.ext fun γ ↦ MonoidHom.mem_ker.mp γ.property
  have hf (γ : α.ker) : f γ = c γ := by simp [f]
  have hf' : ContinuousAt f 1 := (hc.comp_of_eq continuous_subtypeVal.continuousAt rfl).congr
    (.of_forall fun γ ↦ (hf γ).symm)
  obtain ⟨N, hN, h⟩ := f.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups hf' hH
  refine ⟨Subtype.val '' N, ?_, fun I hI ↦ ?_⟩
  · rw [← map_nhds_subtypeVal_eq_nhds (one_mem α.ker) hα]
    exact image_mem_map hN
  have hIα : I ≤ α.ker := fun γ hγ ↦ Subtype.coe_image_subset _ N (hI hγ)
  have hIN : (I.subgroupOf α.ker : Set α.ker) ⊆ N :=
    Set.preimage_subset_of_surjOn Subtype.val_injective hI
  exact le_inf hIα fun γ hγ ↦ mem_ker.mpr <| (hf ⟨γ, hIα hγ⟩).symm.trans <|
    MonoidHom.mem_ker.mp (h _ hIN (Subgroup.mem_subgroupOf.mpr hγ))

end NoSmallSubgroups

/-- The homomorphism `γ ↦ (c γ, η γ)` to the semidirect product is locally constant if and only if
the crossed cocycle `c` and the homomorphism `η` are locally constant. -/
theorem isLocallyConstant_toSemidirectHom_iff {Γ H Q : Type*} [Monoid Γ] [TopologicalSpace Γ]
    [Group H] [Group Q] {β : Q →* MulAut H} {η : Γ →* Q} (c : CrossedCocycle (β.comp η)) :
    IsLocallyConstant c.toSemidirectHom ↔ IsLocallyConstant c ∧ IsLocallyConstant η := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using h.comp SemidirectProduct.left
  · simpa [Function.comp_def] using h.comp SemidirectProduct.right
  · convert (h.1.prodMk h.2).comp (SemidirectProduct.equivProd (φ := β)).symm using 1
    exact funext fun γ ↦
      SemidirectProduct.ext (c.left_toSemidirectHom γ) (c.right_toSemidirectHom γ)

/-- Let `c` be a continuous crossed cocycle on a nonarchimedean group with values in a group with no
small subgroups. If `c` is multiplicative on an open subgroup `M`, for example on an open subgroup
that acts trivially, then `c` is locally constant. The multiplication of the coefficient group need
not be continuous. -/
theorem isLocallyConstant_of_isOpen_of_hasNoSmallSubgroups {Γ H : Type*} [Group Γ]
    [TopologicalSpace Γ] [NonarchimedeanGroup Γ] [Group H] [TopologicalSpace H]
    {α : Γ →* MulAut H} {c : CrossedCocycle α} (hc : Continuous c) (hH : HasNoSmallSubgroups H)
    {M : Subgroup Γ} (hM : IsOpen (M : Set Γ)) (hmul : ∀ γ ∈ M, ∀ δ ∈ M, c (γ * δ) = c γ * c δ) :
    IsLocallyConstant c := by
  -- On `M` the cocycle is a continuous homomorphism, so its kernel there is open.
  let f : M →ₜ* H :=
    { toFun γ := c γ
      map_one' := c.apply_one
      map_mul' γ δ := hmul γ γ.property δ δ.property
      continuous_toFun := hc.comp continuous_subtypeVal }
  have hf : IsOpen (f.ker.map M.subtype : Set Γ) :=
    Subgroup.isOpen_map_subtype hM (f.isOpen_ker_of_nonarchimedean hH)
  refine isLocallyConstant_iff_isOpen_ker.2 (Subgroup.isOpen_mono ?_ hf)
  rintro _ ⟨γ, hγ, rfl⟩
  simpa [f] using MonoidHom.mem_ker.1 hγ

/-- If a crossed cocycle with values in a group with no small subgroups is continuous on a
nonarchimedean subgroup `P`, and the action has open kernel in `P`, then the crossed cocycle is
locally constant on `P`. -/
theorem isLocallyConstant_domRestrict_of_hasNoSmallSubgroups {Γ H : Type*} [Group Γ]
    [TopologicalSpace Γ] [Group H] [TopologicalSpace H] {α : Γ →* MulAut H} {c : CrossedCocycle α}
    {P : Subgroup Γ} [NonarchimedeanGroup P] (hc : ContinuousOn c P)
    (hα : IsOpen (α.ker.subgroupOf P : Set P)) (hH : HasNoSmallSubgroups H) :
    IsLocallyConstant ((P : Set Γ).domRestrict c) := by
  have hcomap : ⇑(c.comap P.subtype) = (P : Set Γ).domRestrict c := funext fun p ↦ by simp
  rw [← hcomap]
  refine isLocallyConstant_of_isOpen_of_hasNoSmallSubgroups (hcomap ▸ hc.domRestrict) hH hα
    fun γ hγ δ _ ↦ ?_
  simp [c.apply_mul, MonoidHom.mem_ker.1 (Subgroup.mem_subgroupOf.1 hγ)]

/-- A continuous cocycle on a compact nonarchimedean subgroup, for example a profinite subgroup, has
finite image when its coefficients have no small subgroups and the action has open kernel there. In
particular the action may factor through a discrete group via a homomorphism continuous on the
subgroup. -/
theorem finite_image_of_hasNoSmallSubgroups {Γ H : Type*} [Group Γ] [TopologicalSpace Γ] [Group H]
    [TopologicalSpace H] {α : Γ →* MulAut H} {c : CrossedCocycle α} {P : Subgroup Γ}
    [NonarchimedeanGroup P] (hP : IsCompact (P : Set Γ)) (hc : ContinuousOn c P)
    (hα : IsOpen (α.ker.subgroupOf P : Set P)) (hH : HasNoSmallSubgroups H) :
    (c '' P).Finite := by
  have := isCompact_iff_compactSpace.mp hP
  rw [← Set.range_domRestrict]
  exact (isLocallyConstant_domRestrict_of_hasNoSmallSubgroups hc hα hH).range_finite

/-- **Continuous crossed cocycles with values in a group with no small subgroups are locally
constant.** Here `Γ` is a nonarchimedean group, for example a profinite group, that acts on `H`
through a finite quotient. The action itself need not be continuous. If `Γ` is compact, it follows
that the crossed cocycle takes finitely many values. -/
theorem isLocallyConstant_of_hasNoSmallSubgroups {Γ H : Type*} [Group Γ] [TopologicalSpace Γ]
    [NonarchimedeanGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {α : Γ →* MulAut H} [α.ker.FiniteIndex] {c : CrossedCocycle α} (hc : Continuous c)
    (hH : HasNoSmallSubgroups H) : IsLocallyConstant c := by
  have := hH.t2Space
  -- The elements of `Γ` that fix all values of `c` form a closed subgroup `M` of finite index.
  let M : Subgroup Γ := (fixingSubgroup (MulAut H) (Set.range c)).comap α
  have hM {γ : Γ} : γ ∈ M ↔ ∀ δ, c (γ * δ) = c γ * c δ := by
    simp [M, mem_fixingSubgroup_iff, c.apply_mul]
  have hker : α.ker ≤ M := fun γ hγ ↦ by
    simp [M, MonoidHom.mem_ker.1 hγ]
  have : M.FiniteIndex := Subgroup.finiteIndex_of_le hker
  have hclosed : IsClosed (M : Set Γ) := by
    have : (M : Set Γ) = ⋂ δ, {γ | c (γ * δ) = c γ * c δ} := by
      ext γ
      simp only [SetLike.mem_coe, hM, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    exact isClosed_iInter fun δ ↦
      isClosed_eq (hc.comp (continuous_mul_const δ)) (hc.mul_const (c δ))
  exact isLocallyConstant_of_isOpen_of_hasNoSmallSubgroups hc hH
    (M.isOpen_of_isClosed_of_finiteIndex hclosed) fun γ hγ δ _ ↦ hM.1 hγ δ

end TauCeti.CrossedCocycle
