/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Comparing homomorphisms modulo subgroups and evaluating the first isomorphism theorem

Two homomorphisms agree modulo a normal subgroup exactly when their pointwise ratios
belong to it. For the kernel of a homomorphism, this is equivalent to equality after
composition with that homomorphism.

Mathlib packages the first isomorphism theorem for a surjective homomorphism `φ : G →* M` as
`QuotientGroup.quotientKerEquivOfSurjective φ hφ : G ⧸ φ.ker ≃* M`. It is defined through
`QuotientGroup.quotientKerEquivOfRightInverse` applied to a right inverse extracted from `hφ`
by choice, so evaluating it on a class otherwise means unfolding that noncomputable
implementation. Likewise, `QuotientGroup.quotientKerEquivRange φ : G ⧸ φ.ker ≃* φ.range` is
built with `MulEquiv.ofBijective` from `QuotientGroup.rangeKerLift`, and Mathlib states no
evaluation rule for it.

This file records these computation rules on classes, together with the evaluation rule of the
underlying kernel lift `QuotientGroup.rangeKerLift` and the factorization of
`QuotientGroup.kerLift` through the quotient map, so that users never have to unfold the
definitions. The first two are the group-theoretic counterparts of Mathlib's
`RingHom.quotientKerEquivOfSurjective_apply_mk` and
`RingHom.quotientKerEquivOfSurjective_symm_apply`; all of them belong beside their definitions in
Mathlib.

## Main statements

* `Subgroup.mk'_comp_eq_mk'_comp_iff` compares homomorphisms modulo a normal subgroup.
* `MonoidHom.mk'_ker_comp_eq_iff` specializes the comparison to a kernel.

* `TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk`: the isomorphism
  `G ⧸ φ.ker ≃* M` sends the class of `g` to `φ g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk`.
* `TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply`: the inverse sends
  `φ g` back to the class of `g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply`.
* `TauCeti.QuotientGroup.rangeKerLift_mk`: the kernel lift `G ⧸ φ.ker →* φ.range` sends the
  class of `g` to `φ.rangeRestrict g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.rangeKerLift_mk`.
* `TauCeti.QuotientGroup.kerLift_comp_mk`: the kernel lift `G ⧸ φ.ker →* M` composed with the
  quotient map is `φ`, so that it has the same range as `φ`
  (`TauCeti.QuotientGroup.range_kerLift`); the additive counterparts are
  `TauCeti.QuotientAddGroup.kerLift_comp_mk` and `TauCeti.QuotientAddGroup.range_kerLift`.
* `TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk`: the isomorphism
  `G ⧸ φ.ker ≃* φ.range` sends the class of `g` to `φ g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivRange_apply_mk`.
* `TauCeti.QuotientGroup.quotientKerEquivRange_symm_apply`: the inverse sends `φ g` back to the
  class of `g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivRange_symm_apply`.
* `TauCeti.QuotientGroup.quotientInfEquivProdNormalQuotient_apply_mk`: the isomorphism
  `H ⧸ N.subgroupOf H ≃* (H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)` of Noether's second isomorphism theorem
  sends the class of `h` to the class of `h`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientInfEquivSumNormalQuotient_apply_mk`.
* `TauCeti.QuotientGroup.le_ker_of_forall_eq`: a homomorphism `φ : G →* M` that factors through
  `G ⧸ N` contains `N` in its kernel; its additive counterpart is
  `TauCeti.QuotientAddGroup.le_ker_of_forall_eq`.

For a normal subgroup `N` of `G`, the first isomorphism theorem for the composite
`H → G → G ⧸ N` of the inclusion of a subgroup and the quotient map identifies
`H ⧸ N.subgroupOf H` with the image of `H` in `G ⧸ N`; this is
`Subgroup.quotientSubgroupOfMulEquivMap`, with evaluation rule
`Subgroup.coe_quotientSubgroupOfMulEquivMap_mk`. When `H ⊔ N = ⊤` that image is all of `G ⧸ N`,
and `Subgroup.quotientSubgroupOfMulEquivOfSupEqTop` identifies `H ⧸ N.subgroupOf H` with `G ⧸ N`.
This is the case `H ⊔ N = ⊤` of Noether's second isomorphism theorem, which Mathlib states as
`QuotientGroup.quotientInfEquivProdNormalQuotient` with target the quotient of `H ⊔ N`. Its
evaluation rules are `Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_apply_mk` and
`Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk`.

As consequences, when `H ⊔ N = ⊤` the restriction of `QuotientGroup.mk' N` to `H` is surjective
(`TauCeti.QuotientGroup.mk'_comp_subtype_surjective_of_sup_eq_top`), and a homomorphism on `H`
vanishing on `H ⊓ N` extends uniquely to a homomorphism on `G` killing `N`
(`MonoidHom.existsUnique_extend_of_sup_eq_top`).
-/

public section

namespace TauCeti

namespace QuotientGroup

variable {G M : Type*} [Group G] [Group M] (φ : G →* M) (hφ : Function.Surjective φ)

/-- The first isomorphism theorem for a surjective homomorphism sends the class of `g` to
`φ g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk
  /-- The first isomorphism theorem for a surjective additive homomorphism sends the class of
  `g` to `φ g`. -/]
theorem quotientKerEquivOfSurjective_apply_mk (g : G) :
    QuotientGroup.quotientKerEquivOfSurjective φ hφ g = φ g :=
  rfl

/-- The inverse of the first isomorphism theorem sends `φ g` to the class of `g`. -/
@[to_additive (attr := simp)
  TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply
  /-- The inverse of the additive first isomorphism theorem sends `φ g` to the class of `g`. -/]
theorem quotientKerEquivOfSurjective_symm_apply (g : G) :
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ g) = (g : G ⧸ φ.ker) :=
  (MulEquiv.symm_apply_eq _).2 (quotientKerEquivOfSurjective_apply_mk φ hφ g).symm

/-- The kernel lift onto the range sends the class of `g` to `φ.rangeRestrict g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.rangeKerLift_mk
  /-- The kernel lift onto the range of an additive homomorphism sends the class of `g` to
  `φ.rangeRestrict g`. -/]
theorem rangeKerLift_mk (g : G) : QuotientGroup.rangeKerLift φ g = φ.rangeRestrict g :=
  rfl

/-- The kernel lift `G ⧸ φ.ker →* M` composed with the quotient map `G → G ⧸ φ.ker` is `φ`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.kerLift_comp_mk
  /-- The kernel lift `G ⧸ φ.ker →+ M` composed with the quotient map `G → G ⧸ φ.ker` is
  `φ`. -/]
theorem kerLift_comp_mk : ⇑(QuotientGroup.kerLift φ) ∘ ((↑) : G → G ⧸ φ.ker) = φ :=
  funext (QuotientGroup.kerLift_mk φ)

/-- The kernel lift `G ⧸ φ.ker →* M` has the same range as `φ`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.range_kerLift
  /-- The kernel lift `G ⧸ φ.ker →+ M` has the same range as `φ`. -/]
theorem range_kerLift : Set.range (QuotientGroup.kerLift φ) = Set.range φ := by
  rw [← QuotientGroup.mk_surjective.range_comp, kerLift_comp_mk]

/-- The first isomorphism theorem onto the range sends the class of `g` to `φ g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivRange_apply_mk
  /-- The first isomorphism theorem onto the range of an additive homomorphism sends the class
  of `g` to `φ g`. -/]
theorem quotientKerEquivRange_apply_mk (g : G) :
    QuotientGroup.quotientKerEquivRange φ g = ⟨φ g, g, rfl⟩ :=
  rfl

/-- The inverse of the first isomorphism theorem onto the range sends `φ g` to the class of
`g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivRange_symm_apply
  /-- The inverse of the first isomorphism theorem onto the range of an additive homomorphism
  sends `φ g` to the class of `g`. -/]
theorem quotientKerEquivRange_symm_apply (g : G) :
    (QuotientGroup.quotientKerEquivRange φ).symm (φ.rangeRestrict g) = (g : G ⧸ φ.ker) :=
  (MulEquiv.symm_apply_eq _).2 (quotientKerEquivRange_apply_mk φ g).symm

/-- Noether's second isomorphism theorem `H ⧸ (H ⊓ N) ≃* (H ⊔ N) ⧸ N` sends the class of `h` to the
class of `h`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientInfEquivSumNormalQuotient_apply_mk
  /-- Noether's second isomorphism theorem `H ⧸ (H ⊓ N) ≃+ (H ⊔ N) ⧸ N` sends the class of `h` to
  the class of `h`. -/]
theorem quotientInfEquivProdNormalQuotient_apply_mk (H N : Subgroup G) [N.Normal] (h : H) :
    QuotientGroup.quotientInfEquivProdNormalQuotient H N h =
      QuotientGroup.mk (Subgroup.inclusion le_sup_left h) :=
  rfl

/-- A homomorphism `φ : G →* M` that factors through `G ⧸ N`, as `ψ g = φ g` for some
`ψ : G ⧸ N →* M`, is trivial on `N`. -/
@[to_additive TauCeti.QuotientAddGroup.le_ker_of_forall_eq
  /-- An additive homomorphism `φ : G →+ M` that factors through `G ⧸ N`, as `ψ g = φ g` for
  some `ψ : G ⧸ N →+ M`, is trivial on `N`. -/]
theorem le_ker_of_forall_eq {M : Type*} [MulOneClass M] {N : Subgroup G} [N.Normal]
    {φ : G →* M} {ψ : G ⧸ N →* M} (h : ∀ g : G, ψ g = φ g) : N ≤ φ.ker := fun n hn ↦ by
  rw [MonoidHom.mem_ker, ← h, (QuotientGroup.eq_one_iff n).mpr hn, map_one]

/-- If `U ⊔ V = ⊤` with `V` normal, the restriction of `QuotientGroup.mk' V` to `U` is
surjective. -/
theorem mk'_comp_subtype_surjective_of_sup_eq_top {G : Type*} [Group G] {U V : Subgroup G}
    [V.Normal] (h : U ⊔ V = ⊤) :
    Function.Surjective ((QuotientGroup.mk' V).comp U.subtype) :=
  MonoidHom.range_eq_top.mp <| by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, QuotientGroup.map_mk'_eq_top, sup_comm]
    exact h

end QuotientGroup

end TauCeti

namespace Subgroup

/-- For a normal subgroup `N` and any subgroup `H` of `G`, the quotient `H ⧸ N.subgroupOf H` is
isomorphic to the image `H.map (mk' N)` of `H` in `G ⧸ N`: this is the first isomorphism theorem
for the composite `H → G → G ⧸ N`, whose kernel is `N.subgroupOf H`. -/
noncomputable def quotientSubgroupOfMulEquivMap {G : Type*} [Group G] (N H : Subgroup G)
    [N.Normal] : H ⧸ N.subgroupOf H ≃* H.map (QuotientGroup.mk' N) :=
  QuotientGroup.liftEquiv (N.subgroupOf H) ((QuotientGroup.mk' N).subgroupMap_surjective H)
    (by rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk'])

/-- `quotientSubgroupOfMulEquivMap` sends the class of `h : H` to the class of `h` in `G ⧸ N`. -/
@[simp]
theorem coe_quotientSubgroupOfMulEquivMap_mk {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (h : H) :
    (quotientSubgroupOfMulEquivMap N H (h : H ⧸ N.subgroupOf H) : G ⧸ N) = (h : G) :=
  (rfl)

/-- Inclusion induces an isomorphism from the quotient of `U` by its intersection with `V` to the
quotient of `G` by `V`, when `U` and `V` generate `G` and `V` is normal. This is the case
`U ⊔ V = ⊤` of Noether's second isomorphism theorem. -/
noncomputable def quotientSubgroupOfMulEquivOfSupEqTop {G : Type*} [Group G] (U V : Subgroup G)
    [V.Normal] (h : U ⊔ V = ⊤) : U ⧸ V.subgroupOf U ≃* G ⧸ V :=
  (quotientSubgroupOfMulEquivMap V U).trans
    ((MulEquiv.subgroupCongr (QuotientGroup.map_mk'_eq_top.mpr (sup_comm U V ▸ h))).trans
      Subgroup.topEquiv)

/-- `quotientSubgroupOfMulEquivOfSupEqTop` sends the class of `u : U` to the class of its image in
`G` modulo `V`. -/
@[simp]
theorem quotientSubgroupOfMulEquivOfSupEqTop_apply_mk {G : Type*} [Group G] (U V : Subgroup G)
    [V.Normal] (h : U ⊔ V = ⊤) (u : U) :
    quotientSubgroupOfMulEquivOfSupEqTop U V h (u : U ⧸ V.subgroupOf U) = ((u : G) : G ⧸ V) := by
  simp only [quotientSubgroupOfMulEquivOfSupEqTop, MulEquiv.trans_apply, Subgroup.topEquiv_apply,
    MulEquiv.subgroupCongr_apply, coe_quotientSubgroupOfMulEquivMap_mk]

/-- The inverse of `quotientSubgroupOfMulEquivOfSupEqTop` sends the class modulo `V` of the image
in `G` of `u : U` to the class of `u`. -/
@[simp]
theorem quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk {G : Type*} [Group G] (U V : Subgroup G)
    [V.Normal] (h : U ⊔ V = ⊤) (u : U) :
    (quotientSubgroupOfMulEquivOfSupEqTop U V h).symm ((u : G) : G ⧸ V) =
      (u : U ⧸ V.subgroupOf U) :=
  (MulEquiv.symm_apply_eq _).2 (quotientSubgroupOfMulEquivOfSupEqTop_apply_mk U V h u).symm

end Subgroup

namespace MonoidHom

/-- If `N₀` and a normal subgroup `K` of `G` satisfy `N₀ ⊔ K = ⊤`, then any homomorphism
`ρ₀ : N₀ →* M` into a monoid `M` vanishing on `N₀ ⊓ K` extends uniquely to a homomorphism
`R : G →* M` with `R.comp N₀.subtype = ρ₀` and `K ≤ R.ker`. -/
theorem existsUnique_extend_of_sup_eq_top {G M : Type*} [Group G] [Monoid M]
    {N₀ K : Subgroup G} [K.Normal] (ρ₀ : N₀ →* M) (h_sup : N₀ ⊔ K = ⊤)
    (h_ker : ∀ y : N₀, (y : G) ∈ K → ρ₀ y = 1) :
    ∃! R : G →* M, R.comp N₀.subtype = ρ₀ ∧ K ≤ R.ker := by
  let e : G ⧸ K ≃* N₀ ⧸ K.subgroupOf N₀ :=
    (Subgroup.quotientSubgroupOfMulEquivOfSupEqTop N₀ K h_sup).symm
  let R : G →* M := (QuotientGroup.lift (K.subgroupOf N₀) ρ₀ fun y hy ↦ h_ker y hy).comp
    (e.toMonoidHom.comp (QuotientGroup.mk' K))
  have hR_comp : R.comp N₀.subtype = ρ₀ := by
    ext x
    simp only [comp_apply, Subgroup.coe_subtype, R, e, MulEquiv.coe_toMonoidHom,
      QuotientGroup.mk'_apply, Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk]
    exact QuotientGroup.lift_mk _ _ x
  have hR_ker : K ≤ R.ker := fun k hk ↦ by
    simp [R, (QuotientGroup.eq_one_iff k).mpr hk]
  refine ⟨R, ⟨hR_comp, hR_ker⟩, ?_⟩
  rintro R' ⟨hR'_comp, hR'_ker⟩
  ext g
  obtain ⟨x, hx, k, hk, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (h_sup.symm ▸ Subgroup.mem_top g)
  rw [R'.map_mul, R.map_mul, mem_ker.mp (hR'_ker hk), mem_ker.mp (hR_ker hk), mul_one, mul_one]
  exact (DFunLike.congr_fun hR'_comp ⟨x, hx⟩).trans (DFunLike.congr_fun hR_comp ⟨x, hx⟩).symm

end MonoidHom

namespace Subgroup

variable {Γ E : Type*} [MulOne Γ] [Group E] (K : Subgroup E) [K.Normal]

/-- Two homomorphisms `ψ, φ : Γ →* E` have the same composite with the quotient map `E → E ⧸ K`
exactly when `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`. -/
theorem mk'_comp_eq_mk'_comp_iff {φ ψ : Γ →* E} :
    (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ ↔ ∀ γ, ψ γ * (φ γ)⁻¹ ∈ K := by
  simp only [DFunLike.ext_iff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

end Subgroup

/-- Two homomorphisms agree modulo a kernel exactly when their composites agree. -/
theorem MonoidHom.mk'_ker_comp_eq_iff {Γ E Q : Type*} [MulOne Γ] [Group E] [MulOneClass Q]
    (α : E →* Q) {φ ψ : Γ →* E} :
    (QuotientGroup.mk' α.ker).comp ψ = (QuotientGroup.mk' α.ker).comp φ ↔
      α.comp ψ = α.comp φ := by
  simp only [DFunLike.ext_iff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, MonoidHom.div_mem_ker_iff]
