/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Reye.ParabolicLongest
public import TauCeti.GroupTheory.Coxeter.Reye.SymplecticImage

/-!
# The image of the T246 reflection group modulo two

The T246 Coxeter group `W` (`TauCeti.reyeDiagram`) acts on `H = R / 2R = F₂¹⁰`
(`TauCeti.reyeReductionAction`) through the group `O_rad` of isometries of the quadratic form
`q = TauCeti.reyeQuadratic` fixing the radical `⟨u, z⟩` of its polar form `b` pointwise
(`TauCeti.reyeRadicalFixingAction`). By `TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing`, `O_rad`
is a split extension of the symplectic group of `V = H / rad(b)` by the shears
`T_ℓ(x) = x + ℓ([x]) u`, `ℓ ∈ V*`, and a subgroup of `O_rad` containing every shear and mapping onto
`Sp(V)` is all of `O_rad`.

This file proves that the image of `W` contains every shear
(`TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`). The simple reflection `sᵢ` acts on
`V` as a symplectic transvection, so a nonzero subspace of `V*` stable under precomposition with
the `[sᵢ]` is all of `V*` (`TauCeti.eq_top_of_comp_reyeSymplecticAction_simple_mem`, in
`TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing`).

Conjugating a shear `T_ℓ` by an element `w` of `W` gives the shear of `ℓ ∘ [w]⁻¹`, so the linear
forms `ℓ` with `T_ℓ` in the image form such a stable subspace. It is nonzero: the element
`G = K' s₉` acts as the shear of the coordinate form `x ↦ x₈`
(`TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_apply`), so it acts trivially on `V` but
not on `H` (`TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_ne_one`).

Consequently:

* the image of `W` in `O(q)` is all of `O_rad` exactly when `W` maps onto `Sp(V)`
  (`TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`). Since it does
  (`TauCeti.reyeSymplecticAction_surjective`), **the image of `W` is exactly `O_rad`**
  (`TauCeti.range_reyeReductionAction`), and `W / W(2) ≃ O_rad`
  (`TauCeti.reyeReductionQuotientEquiv`);
* the elements of `W` acting trivially on `V` map onto the shears
  (`TauCeti.map_ker_reyeSymplecticAction_reyeRadicalFixingAction`), so that, writing `Wbar(2)` for
  them and `W(2)` for the kernel of the action on `H`, the quotient `Wbar(2) / W(2)` is identified
  with `V*` (`TauCeti.reyeSymplecticKerQuotientEquiv`); in particular `W(2) < Wbar(2)`
  (`TauCeti.ker_reyeReductionAction_lt_ker_reyeSymplecticAction`).

## Main definitions

* `TauCeti.reyeSymplecticKerQuotientEquiv`: the isomorphism `Wbar(2) / W(2) ≃ V*`.
* `TauCeti.reyeReductionQuotientEquiv`: the isomorphism `W / W(2) ≃ O_rad`.

## Main results

* `TauCeti.reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction`: `G = K' s₉` acts trivially on
  `V`.
* `TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`: every shear is the action of an
  element of `W`.
* `TauCeti.ker_reyeReductionAction_lt_ker_reyeSymplecticAction`: `W(2) < Wbar(2)`.
* `TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`: the image of `W` is `O_rad`
  if and only if `W` maps onto `Sp(V)`.
* `TauCeti.map_ker_reyeSymplecticAction_reyeRadicalFixingAction`: `Wbar(2)` maps onto the shears.
* `TauCeti.range_reyeReductionAction`: the image of `W` is `O_rad`.

## References

* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2 and Proposition 1.
-/

public section

open QuadraticMap
open TauCeti.QuadraticMap (orthogonalGroup)

namespace TauCeti

/-- `G = K' s₉` acts trivially on the symplectic quotient: it moves every vector by a multiple of
`u`. -/
theorem reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction :
    reyeLongestE7' * reyeDiagram.simple 9 ∈ reyeSymplecticAction.ker :=
  mem_ker_reyeSymplecticAction_iff.mpr fun x ↦ by
    rw [reyeReductionAction_reyeLongestE7'_mul_simple_apply, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ reyeRadicalU_mem_ker_polarBilin

/-! ### Every shear lies in the image -/

/-- The linear forms `ℓ` on `H / rad(b)` whose shear `T_ℓ` is the action of an element of `W`, as an
`F₂`-subspace of the dual. -/
private noncomputable def shearForms :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) ReyeSymplecticQuotient) :=
  AddSubgroup.toZModSubmodule 2 (reyeRadicalFixingAction.range.comap reyeShear).toAddSubgroup'

private theorem mem_shearForms_iff {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient} :
    ℓ ∈ shearForms ↔ reyeShear (Multiplicative.ofAdd ℓ) ∈ reyeRadicalFixingAction.range := by
  simp [shearForms]

/-- The forms of `shearForms` are stable under the action of `W` on the dual. -/
private theorem comp_mem_shearForms {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient}
    (hℓ : ℓ ∈ shearForms) (w : reyeDiagram.Group) :
    ℓ ∘ₗ ((reyeSymplecticAction w : (polarQuotientBilin reyeQuadratic).isometryGroup) :
      ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap ∈ shearForms := by
  rw [mem_shearForms_iff] at hℓ ⊢
  have h := mul_reyeShear_mul_inv (reyeRadicalFixingAction w⁻¹) ℓ
  simp only [map_inv, inv_inv] at h
  rw [reyeSymplecticAction_def, MonoidHom.comp_apply, ← h]
  exact mul_mem (mul_mem (inv_mem ⟨w, rfl⟩) hℓ) ⟨w, rfl⟩

/-- `shearForms` is nonzero: `G = K' s₉` acts trivially on `H / rad(b)`, so it acts as a shear,
whose linear form is nonzero because `G` acts nontrivially on `H`. -/
private theorem shearForms_ne_bot : shearForms ≠ ⊥ := by
  have hG : reyeRadicalFixingAction (reyeLongestE7' * reyeDiagram.simple 9) ∈ reyeShear.range := by
    rw [range_reyeShear, ← Subgroup.mem_comap, MonoidHom.comap_ker, ← reyeSymplecticAction_def]
    exact reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction
  obtain ⟨ℓ, hℓ⟩ := hG
  refine (Submodule.ne_bot_iff _).mpr
    ⟨ℓ.toAdd, mem_shearForms_iff.mpr (by rw [ofAdd_toAdd]; exact ⟨_, hℓ.symm⟩), fun h ↦ ?_⟩
  rw [toAdd_eq_zero] at h
  rw [h, map_one] at hℓ
  apply reyeReductionAction_reyeLongestE7'_mul_simple_ne_one
  simp [← coe_reyeRadicalFixingAction, ← hℓ]

/-- **Every shear is the action of an element of the T246 Coxeter group**: the image of `W` in the
isometries of `reyeQuadratic` fixing the polar radical pointwise contains the whole kernel of the
symplectic reduction. -/
theorem range_reyeShear_le_range_reyeRadicalFixingAction :
    reyeShear.range ≤ reyeRadicalFixingAction.range := by
  have htop : shearForms = ⊤ := eq_top_of_comp_reyeSymplecticAction_simple_mem
    (fun i _ hℓ ↦ comp_mem_shearForms hℓ _) shearForms_ne_bot
  rintro _ ⟨ℓ, rfl⟩
  rw [← ofAdd_toAdd ℓ, ← mem_shearForms_iff, htop]
  exact Submodule.mem_top

/-! ### Consequences -/

/-- **The image of `W` modulo two is everything exactly when `W` maps onto the symplectic group**:
the image of the T246 Coxeter group in `O(q)` is the group of isometries fixing the polar radical
pointwise if and only if its action on `H / rad(b)` is onto the symplectic group. -/
theorem range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff :
    reyeReductionAction.range = reyeRadicalFixingSubgroup ↔
      Function.Surjective reyeSymplecticAction := by
  have hle := range_reyeReductionAction_le_reyeRadicalFixingSubgroup
  have hsub : reyeReductionAction.range.subgroupOf reyeRadicalFixingSubgroup =
      reyeRadicalFixingAction.range :=
    (MonoidHom.subgroupOf_range_eq_of_le _ hle).trans <| congrArg MonoidHom.range <|
      MonoidHom.ext fun w ↦ Subtype.ext (coe_reyeRadicalFixingAction w).symm
  rw [le_antisymm_iff, and_iff_right hle, ← Subgroup.subgroupOf_eq_top, hsub,
    MonoidHom.range_eq_top]
  refine ⟨fun hs ↦ ?_, fun hs ↦ MonoidHom.range_eq_top.mp <|
    eq_top_of_range_reyeShear_le range_reyeShear_le_range_reyeRadicalFixingAction ?_⟩
  · rw [reyeSymplecticAction_def, MonoidHom.coe_comp]
    exact reyeSymplecticReduction_surjective.comp hs
  · rwa [← MonoidHom.range_comp, ← reyeSymplecticAction_def, MonoidHom.range_eq_top]

/-- **`W(2) < Wbar(2)`**: the kernel of the action of the T246 Coxeter group on `H` is strictly
contained in the kernel of its action on `H / rad(b)`, as `G = K' s₉` lies in the latter only. -/
theorem ker_reyeReductionAction_lt_ker_reyeSymplecticAction :
    reyeReductionAction.ker < reyeSymplecticAction.ker :=
  lt_iff_le_and_exists_mem_notMem.mpr ⟨ker_reyeReductionAction_le_ker_reyeSymplecticAction, _,
    reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction,
    reyeReductionAction_reyeLongestE7'_mul_simple_ne_one ∘ MonoidHom.mem_ker.mp⟩

/-- **The kernel `Wbar(2)` of the symplectic action maps onto the shears**: the elements of `W`
acting trivially on `H / rad(b)` act on `H` exactly by the shears `x ↦ x + ℓ([x]) u`. -/
theorem map_ker_reyeSymplecticAction_reyeRadicalFixingAction :
    reyeSymplecticAction.ker.map reyeRadicalFixingAction = reyeShear.range := by
  rw [reyeSymplecticAction_def, ← MonoidHom.comap_ker, ← range_reyeShear,
    Subgroup.map_comap_eq_self range_reyeShear_le_range_reyeRadicalFixingAction]

/-- **`Wbar(2) / W(2) ≃ V*`**: the quotient of the kernel `Wbar(2)` of the symplectic action by
the kernel `W(2)` of the action on `H` is isomorphic to the dual of the symplectic quotient
`V = H / rad(b)`, by sending `w` to the linear form `ℓ` such that `w` acts as the shear `T_ℓ`. -/
noncomputable def reyeSymplecticKerQuotientEquiv :
    reyeSymplecticAction.ker ⧸ reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker ≃*
      Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient) :=
  (QuotientGroup.liftEquiv _ (MonoidHom.subgroupMap_surjective _ _)
      (by rw [Subgroup.ker_subgroupMap, ker_reyeRadicalFixingAction])).trans <|
    (MulEquiv.subgroupCongr map_ker_reyeSymplecticAction_reyeRadicalFixingAction).trans
      (MonoidHom.ofInjective reyeShear_injective).symm

/-- An element `w` of `Wbar(2)` acts on `H` as the shear of the linear form
`reyeSymplecticKerQuotientEquiv [w]`. -/
@[simp]
theorem reyeShear_reyeSymplecticKerQuotientEquiv_mk (w : reyeSymplecticAction.ker) :
    reyeShear (reyeSymplecticKerQuotientEquiv (w : reyeSymplecticAction.ker ⧸
        reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker)) =
      reyeRadicalFixingAction w := by
  simp [reyeSymplecticKerQuotientEquiv, QuotientGroup.liftEquiv_coe,
    MonoidHom.apply_ofInjective_symm]

/-- The linear form `reyeSymplecticKerQuotientEquiv [w]` of an element `w` of `Wbar(2)`, evaluated
at a class `[x]`, is the `u`-coordinate `(w x - x)₀` of the displacement of `x` under `w`. -/
@[simp]
theorem reyeSymplecticKerQuotientEquiv_mk_apply_mk (w : reyeSymplecticAction.ker)
    (x : ReyeReduction) :
    (reyeSymplecticKerQuotientEquiv (w : reyeSymplecticAction.ker ⧸
        reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker)).toAdd
        (Submodule.Quotient.mk x) =
      ((reyeReductionAction (w : reyeDiagram.Group) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x -
        x) 0 := by
  rw [← coe_reyeRadicalFixingAction, ← reyeShear_reyeSymplecticKerQuotientEquiv_mk,
    reyeShear_apply, add_sub_cancel_left]
  simp [reyeRadicalU]

/-! ### The full image -/

/-- **The image of the T246 Coxeter group modulo two** (Cossec–Dolgachev): the image of `W` in the
isometries of `reyeQuadratic` is exactly the group of isometries fixing the radical of the polar
form pointwise, the split extension of `Sp₈(F₂)` by the `2⁸` shears. -/
theorem range_reyeReductionAction : reyeReductionAction.range = reyeRadicalFixingSubgroup :=
  range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff.mpr reyeSymplecticAction_surjective

/-- Every isometry of `reyeQuadratic` fixing the polar radical pointwise is the action of an
element of the T246 Coxeter group. -/
theorem reyeRadicalFixingAction_surjective : Function.Surjective reyeRadicalFixingAction := by
  rintro ⟨g, hg⟩
  rw [← range_reyeReductionAction] at hg
  obtain ⟨w, rfl⟩ := hg
  exact ⟨w, Subtype.ext (coe_reyeRadicalFixingAction w)⟩

/-- **`W / W(2) ≃ O_rad`**: the quotient of the T246 Coxeter group by the kernel `W(2)` of its
action on `H = F₂¹⁰` is isomorphic to the group of isometries of `reyeQuadratic` fixing the polar
radical pointwise. -/
noncomputable def reyeReductionQuotientEquiv :
    reyeDiagram.Group ⧸ reyeReductionAction.ker ≃* reyeRadicalFixingSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq ker_reyeRadicalFixingAction.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ reyeRadicalFixingAction_surjective)

/-- The class of `w` in `W / W(2)` corresponds to the action of `w`. -/
@[simp]
theorem reyeReductionQuotientEquiv_mk (w : reyeDiagram.Group) :
    reyeReductionQuotientEquiv (w : reyeDiagram.Group ⧸ reyeReductionAction.ker) =
      reyeRadicalFixingAction w :=
  (rfl)

end TauCeti
