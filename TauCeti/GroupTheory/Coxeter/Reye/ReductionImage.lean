/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Reye.ParabolicLongest
public import TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing
import Mathlib.Algebra.Field.ZMod

/-!
# The image of the T246 reflection group modulo two contains every shear

The T246 Coxeter group `W` (`TauCeti.reyeDiagram`) acts on `H = R / 2R = F₂¹⁰`
(`TauCeti.reyeReductionAction`) through the group `O_rad` of isometries of the quadratic form
`q = TauCeti.reyeQuadratic` fixing the radical `⟨u, z⟩` of its polar form `b`. By
`TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing`, `O_rad` is a split extension of the symplectic
group of `V = H / rad(b)` by the shears `T_ℓ(x) = x + ℓ([x]) u`, `ℓ ∈ V*`, and a subgroup of `O_rad`
containing every shear and mapping onto `Sp(V)` is all of `O_rad`.

This file proves that the image of `W` contains every shear
(`TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`). The element `G = K' s₉` acts as the
shear of the coordinate form `x ↦ x₈`
(`TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_apply`).
Conjugating a shear `T_ℓ` by an element `w` of `W` gives the shear of `ℓ ∘ [w]⁻¹`, so the linear
forms `ℓ` with `T_ℓ` in the image form a subspace of `V*` stable under the action of `W`. The
simple reflection `sᵢ` acts on `V` as the symplectic transvection `y ↦ y + b([eᵢ], y) [eᵢ]`
(`TauCeti.reyeSymplecticAction_simple_apply`), so `ℓ ∘ [sᵢ] - ℓ = ℓ([eᵢ]) b([eᵢ], ·)`: whenever the
subspace contains a form `ℓ` with `ℓ([eᵢ]) = 1`, it contains `b([eᵢ], ·)`. Starting from
`ℓ = x₈`, with `x₈(e₈) = 1`, and walking along the edges of the connected T246 diagram, where
`b(eᵢ, eⱼ) = 1`, the subspace contains `b([eᵢ], ·)` for every `i`. These forms span `V*` because
the form induced by `b` on `V` is nondegenerate.

Consequently:

* the image of `W` in `O(q)` is all of `O_rad` exactly when `W` maps onto `Sp(V)`
  (`TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`);
* the elements of `W` acting trivially on `V` map onto the shears
  (`TauCeti.map_ker_reyeSymplecticAction`), so that, writing `Wbar(2)` for them and `W(2)` for the
  kernel of the action on `H`, the quotient `Wbar(2) / W(2)` is identified with `V*`
  (`TauCeti.reyeSymplecticKerQuotientEquiv`).

## Main definitions

* `TauCeti.reyeRadicalFixingAction`: the action of `W` on `H`, as a homomorphism to `O_rad`.
* `TauCeti.reyeSymplecticAction`: the induced action of `W` on the symplectic space `V`.
* `TauCeti.reyeSymplecticKerQuotientEquiv`: the isomorphism `Wbar(2) / W(2) ≃ V*`.

## Main results

* `TauCeti.reyeSymplecticAction_simple_apply`: `sᵢ` acts on `V` as the symplectic transvection
  along `[eᵢ]`.
* `TauCeti.mem_ker_reyeSymplecticAction_iff`: `w` acts trivially on `V` exactly when every
  displacement `w x - x` lies in the polar radical; in particular `G = K' s₉` does
  (`TauCeti.reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction`).
* `TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`: every shear is the action of an
  element of `W`.
* `TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`: the image of `W` is `O_rad`
  if and only if `W` maps onto `Sp(V)`.
* `TauCeti.map_ker_reyeSymplecticAction`: `Wbar(2)` maps onto the shears.

## References

* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2 and Proposition 1.
-/

public section

open QuadraticMap
open TauCeti.QuadraticMap (orthogonalGroup)

namespace TauCeti

/-! ### The actions on `H` and on the symplectic quotient -/

/-- **The action of the T246 Coxeter group on `F₂¹⁰`** (`TauCeti.reyeReductionAction`), as a
homomorphism to the group of isometries of `reyeQuadratic` fixing the polar radical. -/
noncomputable def reyeRadicalFixingAction : reyeDiagram.Group →* reyeRadicalFixingSubgroup :=
  reyeReductionAction.codRestrict _ fun w ↦
    range_reyeReductionAction_le_reyeRadicalFixingSubgroup ⟨w, rfl⟩

/-- `reyeRadicalFixingAction w` is `reyeReductionAction w`. -/
@[simp]
theorem coe_reyeRadicalFixingAction (w : reyeDiagram.Group) :
    (reyeRadicalFixingAction w : orthogonalGroup reyeQuadratic) = reyeReductionAction w :=
  (rfl)

/-- The kernel of `reyeRadicalFixingAction` is the kernel `W(2)` of the action on `F₂¹⁰`. -/
theorem ker_reyeRadicalFixingAction : reyeRadicalFixingAction.ker = reyeReductionAction.ker :=
  MonoidHom.ker_codRestrict _ _ _

/-- **The action of the T246 Coxeter group on the symplectic quotient** `H / rad(b)`, by isometries
of the alternating form induced by the polar form. -/
noncomputable def reyeSymplecticAction :
    reyeDiagram.Group →* (polarQuotientBilin reyeQuadratic).isometryGroup :=
  reyeSymplecticReduction.comp reyeRadicalFixingAction

/-- The symplectic action of `w` sends the class of `x` to the class of `w x`. -/
@[simp]
theorem reyeSymplecticAction_apply_mk (w : reyeDiagram.Group) (x : ReyeReduction) :
    ((reyeSymplecticAction w : (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((reyeReductionAction w : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x) :=
  reyeSymplecticReduction_apply_mk _ x

/-- **The simple generators act on the symplectic quotient by transvections**: `sᵢ` acts as the
symplectic transvection `y ↦ y + b([eᵢ], y) [eᵢ]` of the induced alternating form `b`. -/
@[simp]
theorem reyeSymplecticAction_simple_apply (i : Fin 10) (y : ReyeSymplecticQuotient) :
    ((reyeSymplecticAction (reyeDiagram.simple i) :
        (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) y =
      y + polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) y •
        Submodule.Quotient.mk (Pi.single i 1) := by
  induction y using Submodule.Quotient.induction_on with | H x => ?_
  rw [reyeSymplecticAction_apply_mk, reyeReductionAction_simple_apply, polarQuotientBilin_mk,
    polar_comm, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]

/-- **The kernel `Wbar(2)` of the symplectic action**: `w` acts trivially on `H / rad(b)` exactly
when every displacement `w x - x` lies in the polar radical. -/
theorem mem_ker_reyeSymplecticAction_iff {w : reyeDiagram.Group} :
    w ∈ reyeSymplecticAction.ker ↔ ∀ x : ReyeReduction,
      (reyeReductionAction w : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x - x ∈
        LinearMap.ker (polarBilin reyeQuadratic) := by
  rw [reyeSymplecticAction, ← MonoidHom.comap_ker, Subgroup.mem_comap,
    mem_ker_reyeSymplecticReduction_iff, coe_reyeRadicalFixingAction]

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
  rw [shearForms, AddSubgroup.mem_toZModSubmodule, Subgroup.mem_toAddSubgroup',
    Subgroup.mem_comap]

/-- The forms of `shearForms` are stable under the action of `W` on the dual. -/
private theorem comp_mem_shearForms {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient}
    (hℓ : ℓ ∈ shearForms) (w : reyeDiagram.Group) :
    ℓ ∘ₗ ((reyeSymplecticAction w : (polarQuotientBilin reyeQuadratic).isometryGroup) :
      ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap ∈ shearForms := by
  rw [mem_shearForms_iff] at hℓ ⊢
  have h := mul_reyeShear_mul_inv (reyeRadicalFixingAction w⁻¹) ℓ
  simp only [map_inv, inv_inv] at h
  rw [reyeSymplecticAction, MonoidHom.comp_apply, ← h]
  exact mul_mem (mul_mem (inv_mem ⟨w, rfl⟩) hℓ) ⟨w, rfl⟩

/-- If `shearForms` contains a form `ℓ` with `ℓ([eᵢ]) = 1`, then it contains `b([eᵢ], ·)`, which is
`ℓ ∘ [sᵢ] - ℓ`. -/
private theorem polarQuotientBilin_mem_shearForms {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient}
    (hℓ : ℓ ∈ shearForms) {i : Fin 10} (hi : ℓ (Submodule.Quotient.mk (Pi.single i 1)) = 1) :
    polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ shearForms := by
  have h : polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) =
      ℓ ∘ₗ ((reyeSymplecticAction (reyeDiagram.simple i) :
        (polarQuotientBilin reyeQuadratic).isometryGroup) :
          ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap - ℓ :=
    LinearMap.ext fun y ↦ by simp [hi]
  rw [h]
  exact sub_mem (comp_mem_shearForms hℓ _) hℓ

/-- Propagation of `shearForms` along an edge `{i, j}` of the T246 diagram, where
`b(eᵢ, eⱼ) = 1`. -/
private theorem polarQuotientBilin_mem_shearForms_of_polar {i j : Fin 10}
    (hi : polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ shearForms)
    (hij : polar reyeQuadratic (Pi.single i 1) (Pi.single j 1) = 1) :
    polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single j 1)) ∈ shearForms :=
  polarQuotientBilin_mem_shearForms hi (by rwa [polarQuotientBilin_mk])

/-- The shear `G = K' s₉` of the coordinate `x₈` provides a form of `shearForms` taking the value
`1` at `[e₈]`. -/
private theorem exists_mem_shearForms_apply_eq_one :
    ∃ ℓ ∈ shearForms, ℓ (Submodule.Quotient.mk (Pi.single 8 1)) = 1 := by
  have h8 : LinearMap.ker (polarBilin reyeQuadratic) ≤
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 10 ↦ ZMod 2) 8) := by
    rw [ker_polarBilin_reyeQuadratic, Submodule.span_le]
    simp [Set.insert_subset_iff, reyeRadicalU, reyeRadicalZ]
  refine ⟨(LinearMap.ker (polarBilin reyeQuadratic)).liftQ (LinearMap.proj 8) h8, ?_, by simp⟩
  refine mem_shearForms_iff.mpr ⟨reyeLongestE7' * reyeDiagram.simple 9, ?_⟩
  refine Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
  rw [coe_reyeRadicalFixingAction, reyeReductionAction_reyeLongestE7'_mul_simple_apply,
    reyeShear_apply, toAdd_ofAdd, Submodule.liftQ_apply, LinearMap.proj_apply]

/-- Every linear form on `H / rad(b)` lies in `shearForms`. -/
private theorem mem_shearForms (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient) :
    ℓ ∈ shearForms := by
  -- Walk along the T246 diagram from the node `8` to obtain every `b([eᵢ], ·)`.
  obtain ⟨ℓ₈, hℓ₈, hℓ₈e⟩ := exists_mem_shearForms_apply_eq_one
  have h8 := polarQuotientBilin_mem_shearForms hℓ₈ hℓ₈e
  have step := @polarQuotientBilin_mem_shearForms_of_polar
  have h9 := step (j := 9) h8 (by rw [polar_reyeQuadratic]; decide)
  have h7 := step (j := 7) h8 (by rw [polar_reyeQuadratic]; decide)
  have h6 := step (j := 6) h7 (by rw [polar_reyeQuadratic]; decide)
  have h5 := step (j := 5) h6 (by rw [polar_reyeQuadratic]; decide)
  have h4 := step (j := 4) h5 (by rw [polar_reyeQuadratic]; decide)
  have h3 := step (j := 3) h4 (by rw [polar_reyeQuadratic]; decide)
  have h0 := step (j := 0) h4 (by rw [polar_reyeQuadratic]; decide)
  have h2 := step (j := 2) h3 (by rw [polar_reyeQuadratic]; decide)
  have h1 := step (j := 1) h2 (by rw [polar_reyeQuadratic]; decide)
  have hall (i : Fin 10) :
      polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ shearForms := by
    fin_cases i <;> assumption
  -- These forms span the dual, since the induced polar form is nondegenerate.
  have htop : ⊤ ≤ shearForms.comap (polarQuotientBilin reyeQuadratic ∘ₗ
      (LinearMap.ker (polarBilin reyeQuadratic)).mkQ) := by
    rw [← (Pi.basisFun (ZMod 2) (Fin 10)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using hall i
  obtain ⟨v, rfl⟩ := (LinearMap.BilinForm.toDual _
    (nondegenerate_polarQuotientBilin reyeQuadratic)).surjective ℓ
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hx := Submodule.mem_comap.mp (htop (Submodule.mem_top (x := x)))
  convert hx using 1
  exact LinearMap.ext fun y ↦ by simp [LinearMap.BilinForm.toDual_def]

/-- **Every shear is the action of an element of the T246 Coxeter group**: the image of `W` in the
isometries of `reyeQuadratic` fixing the polar radical contains the whole kernel of the symplectic
reduction. -/
theorem range_reyeShear_le_range_reyeRadicalFixingAction :
    reyeShear.range ≤ reyeRadicalFixingAction.range := by
  rintro _ ⟨ℓ, rfl⟩
  exact mem_shearForms_iff.mp (mem_shearForms ℓ.toAdd)

/-! ### Consequences -/

/-- **The image of `W` modulo two is everything exactly when `W` maps onto the symplectic group**:
the image of the T246 Coxeter group in `O(q)` is the group of isometries fixing the polar radical
if and only if its action on `H / rad(b)` is onto the symplectic group. -/
theorem range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff :
    reyeReductionAction.range = reyeRadicalFixingSubgroup ↔
      Function.Surjective reyeSymplecticAction := by
  refine ⟨fun h g ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := reyeSymplecticReduction_surjective g
    obtain ⟨w, hw⟩ : (k : orthogonalGroup reyeQuadratic) ∈ reyeReductionAction.range :=
      by rw [h]; exact k.property
    have hk : reyeRadicalFixingAction w = k :=
      Subtype.ext ((coe_reyeRadicalFixingAction w).trans hw)
    exact ⟨w, by rw [reyeSymplecticAction, MonoidHom.comp_apply, hk]⟩
  · have htop : reyeRadicalFixingAction.range = ⊤ :=
      eq_top_of_range_reyeShear_le range_reyeShear_le_range_reyeRadicalFixingAction
        (by rw [MonoidHom.map_range]; exact MonoidHom.range_eq_top.mpr h)
    refine le_antisymm range_reyeReductionAction_le_reyeRadicalFixingSubgroup fun g hg ↦ ?_
    obtain ⟨w, hw⟩ : (⟨g, hg⟩ : reyeRadicalFixingSubgroup) ∈ reyeRadicalFixingAction.range :=
      by rw [htop]; exact Subgroup.mem_top _
    exact ⟨w, congr_arg Subtype.val hw⟩

/-- **The kernel `Wbar(2)` of the symplectic action maps onto the shears**: the elements of `W`
acting trivially on `H / rad(b)` act on `H` exactly by the shears `x ↦ x + ℓ([x]) u`. -/
theorem map_ker_reyeSymplecticAction :
    reyeSymplecticAction.ker.map reyeRadicalFixingAction = reyeShear.range := by
  rw [reyeSymplecticAction, ← MonoidHom.comap_ker, Subgroup.map_comap_eq, ← range_reyeShear,
    inf_eq_right]
  exact range_reyeShear_le_range_reyeRadicalFixingAction

/-- **`Wbar(2) / W(2) ≃ V*`**: the quotient of the kernel `Wbar(2)` of the symplectic action by
the kernel `W(2)` of the action on `H` is isomorphic to the dual of the symplectic quotient
`V = H / rad(b)`, by sending `w` to the linear form `ℓ` such that `w` acts as the shear `T_ℓ`. -/
noncomputable def reyeSymplecticKerQuotientEquiv :
    reyeSymplecticAction.ker ⧸ reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker ≃*
      Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient) :=
  (QuotientGroup.liftEquiv _ (MonoidHom.subgroupMap_surjective _ _)
      (by rw [Subgroup.ker_subgroupMap, ker_reyeRadicalFixingAction])).trans <|
    (MulEquiv.subgroupCongr map_ker_reyeSymplecticAction).trans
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

end TauCeti
