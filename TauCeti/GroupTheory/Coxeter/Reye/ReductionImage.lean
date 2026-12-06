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
`q = TauCeti.reyeQuadratic` fixing the radical `⟨u, z⟩` of its polar form `b` pointwise
(`TauCeti.reyeRadicalFixingAction`). By `TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing`, `O_rad`
is a split extension of the symplectic group of `V = H / rad(b)` by the shears
`T_ℓ(x) = x + ℓ([x]) u`, `ℓ ∈ V*`, and a subgroup of `O_rad` containing every shear and mapping onto
`Sp(V)` is all of `O_rad`.

This file proves that the image of `W` contains every shear
(`TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`). The simple reflection `sᵢ` acts on
`V` as the symplectic transvection `y ↦ y + b(y, [eᵢ]) [eᵢ]`
(`TauCeti.reyeSymplecticAction_simple_apply`), so `ℓ ∘ [sᵢ] - ℓ = ℓ([eᵢ]) b([eᵢ], ·)`: a subspace
of `V*` stable under precomposition with the `[sᵢ]` and containing a form `ℓ` with `ℓ([eᵢ]) = 1`
contains `b([eᵢ], ·)`. Walking along the edges of the connected T246 diagram, where
`b(eᵢ, eⱼ) = 1`, it then contains `b([eᵢ], ·)` for every `i`, and these forms span `V*` because the
form induced by `b` on `V` is nondegenerate. Hence every nonzero stable subspace is all of `V*`
(`TauCeti.eq_top_of_comp_reyeSymplecticAction_simple_mem`).

Conjugating a shear `T_ℓ` by an element `w` of `W` gives the shear of `ℓ ∘ [w]⁻¹`, so the linear
forms `ℓ` with `T_ℓ` in the image form such a stable subspace. It is nonzero: the element
`G = K' s₉` acts as the shear of the coordinate form `x ↦ x₈`
(`TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_apply`).

Consequently:

* the image of `W` in `O(q)` is all of `O_rad` exactly when `W` maps onto `Sp(V)`
  (`TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`);
* the elements of `W` acting trivially on `V` map onto the shears
  (`TauCeti.map_ker_reyeSymplecticAction_reyeRadicalFixingAction`), so that, writing `Wbar(2)` for
  them and `W(2)` for the kernel of the action on `H`, the quotient `Wbar(2) / W(2)` is identified
  with `V*` (`TauCeti.reyeSymplecticKerQuotientEquiv`).

## Main definitions

* `TauCeti.reyeSymplecticKerQuotientEquiv`: the isomorphism `Wbar(2) / W(2) ≃ V*`.

## Main results

* `TauCeti.reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction`: `G = K' s₉` acts trivially on
  `V`.
* `TauCeti.eq_top_of_comp_reyeSymplecticAction_simple_mem`: a nonzero subspace of `V*` stable
  under precomposition with the action of the simple generators is all of `V*`.
* `TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`: every shear is the action of an
  element of `W`.
* `TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`: the image of `W` is `O_rad`
  if and only if `W` maps onto `Sp(V)`.
* `TauCeti.map_ker_reyeSymplecticAction_reyeRadicalFixingAction`: `Wbar(2)` maps onto the shears.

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

/-! ### Subspaces of the dual stable under the simple generators -/

section Stable

variable {S : Submodule (ZMod 2) (Module.Dual (ZMod 2) ReyeSymplecticQuotient)}
  (hS : ∀ (i : Fin 10), ∀ ℓ ∈ S, ℓ ∘ₗ ((reyeSymplecticAction (reyeDiagram.simple i) :
    (polarQuotientBilin reyeQuadratic).isometryGroup) :
      ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap ∈ S)
include hS

/-- If `S` contains a form `ℓ` with `ℓ([eᵢ]) = 1`, then it contains `b([eᵢ], ·)`, which is
`ℓ ∘ [sᵢ] - ℓ`. -/
private theorem polarQuotientBilin_mem_of_apply_eq_one
    {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient} (hℓ : ℓ ∈ S) {i : Fin 10}
    (hi : ℓ (Submodule.Quotient.mk (Pi.single i 1)) = 1) :
    polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ S := by
  have h : polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) =
      ℓ ∘ₗ ((reyeSymplecticAction (reyeDiagram.simple i) :
        (polarQuotientBilin reyeQuadratic).isometryGroup) :
          ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap - ℓ :=
    LinearMap.ext fun y ↦ by
      induction y using Submodule.Quotient.induction_on with | H x => ?_
      simp [hi, polarQuotientBilin_mk, polar_comm _ (Pi.single i 1) x]
  rw [h]
  exact sub_mem (hS i ℓ hℓ) hℓ

/-- Propagation of `S` along an edge `{i, j}` of the T246 diagram, where `b(eᵢ, eⱼ) = 1`. -/
private theorem polarQuotientBilin_mem_iff_of_mem_reyeEdges {i j : Fin 10}
    (hij : (i, j) ∈ reyeEdges) :
    polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ S ↔
      polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single j 1)) ∈ S := by
  have h : polar reyeQuadratic (Pi.single i 1) (Pi.single j 1) = 1 := by
    rw [polar_reyeQuadratic_single_single, CoxeterMatrix.integralGramMatrix_apply]
    revert i j
    decide
  exact ⟨fun hi ↦ polarQuotientBilin_mem_of_apply_eq_one hS hi (by rwa [polarQuotientBilin_mk]),
    fun hj ↦ polarQuotientBilin_mem_of_apply_eq_one hS hj
      (by rwa [polarQuotientBilin_mk, polar_comm])⟩

/-- **A nonzero subspace of the dual of `H / rad(b)` stable under the simple generators is
everything**: if `S` is stable under precomposition with the action of every simple generator on
`H / rad(b)` and contains a nonzero form, then `S` is the whole dual. -/
theorem eq_top_of_comp_reyeSymplecticAction_simple_mem (hne : S ≠ ⊥) : S = ⊤ := by
  -- Some form of `S` takes the value `1` at a class `[eᵢ₀]`.
  obtain ⟨ℓ, hℓ, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 10, ℓ (Submodule.Quotient.mk (Pi.single i 1)) = 1 := by
    by_contra! h
    refine hℓ0 (Submodule.linearMap_qext _ ((Pi.basisFun (ZMod 2) (Fin 10)).ext fun i ↦ ?_))
    have hz : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
    simpa using hz _ (h i)
  -- Walk along the T246 diagram to obtain every `b([eᵢ], ·)`.
  have e := fun i j h ↦ polarQuotientBilin_mem_iff_of_mem_reyeEdges hS (i := i) (j := j) h
  have key (i : Fin 10) :
      polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ S ↔
        polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single 8 1)) ∈ S := by
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Fin.isValue, ← e 8 9 (by decide), e 7 8 (by decide),
        e 6 7 (by decide), e 5 6 (by decide), e 4 5 (by decide), e 3 4 (by decide),
        e 0 4 (by decide), e 2 3 (by decide), e 1 2 (by decide)]
  have hall (i : Fin 10) :=
    (key i).mpr ((key i₀).mp (polarQuotientBilin_mem_of_apply_eq_one hS hℓ hi₀))
  -- These forms span the dual, since the induced polar form is nondegenerate.
  have hrange : LinearMap.range ((LinearMap.BilinForm.toDual _
      (nondegenerate_polarQuotientBilin reyeQuadratic)).toLinearMap ∘ₗ
        (LinearMap.ker (polarBilin reyeQuadratic)).mkQ) = ⊤ := by
    rw [LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _), LinearEquiv.range]
  rw [eq_top_iff, ← hrange, LinearMap.range_le_iff_comap, ← top_le_iff,
    ← (Pi.basisFun (ZMod 2) (Fin 10)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h : LinearMap.BilinForm.toDual _ (nondegenerate_polarQuotientBilin reyeQuadratic)
      (Submodule.Quotient.mk (Pi.single i 1)) =
        polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) :=
    LinearMap.ext fun _ ↦ LinearMap.BilinForm.toDual_def _
  simpa [h] using hall i

end Stable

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

/-- The shear `G = K' s₉` of the coordinate `x₈` is a nonzero form of `shearForms`. -/
private theorem shearForms_ne_bot : shearForms ≠ ⊥ := by
  have h8 : LinearMap.ker (polarBilin reyeQuadratic) ≤
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 10 ↦ ZMod 2) 8) := by
    rw [ker_polarBilin_reyeQuadratic, Submodule.span_le]
    simp [Set.insert_subset_iff, reyeRadicalU, reyeRadicalZ]
  refine (Submodule.ne_bot_iff _).mpr
    ⟨(LinearMap.ker (polarBilin reyeQuadratic)).liftQ (LinearMap.proj 8) h8, ?_, fun h ↦ ?_⟩
  · refine mem_shearForms_iff.mpr ⟨reyeLongestE7' * reyeDiagram.simple 9, ?_⟩
    refine Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
    rw [coe_reyeRadicalFixingAction, reyeReductionAction_reyeLongestE7'_mul_simple_apply]
    simp
  · simpa using LinearMap.congr_fun h (Submodule.Quotient.mk (Pi.single 8 1))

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
  have h : reyeReductionAction.range = reyeRadicalFixingSubgroup ↔
      reyeRadicalFixingAction.range = ⊤ := by
    rw [← Subgroup.map_subtype_inj (H := reyeRadicalFixingSubgroup), ← MonoidHom.range_comp,
      subtype_comp_reyeRadicalFixingAction, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [h, MonoidHom.range_eq_top]
  refine ⟨fun hs ↦ ?_, fun hs ↦ MonoidHom.range_eq_top.mp <|
    eq_top_of_range_reyeShear_le range_reyeShear_le_range_reyeRadicalFixingAction ?_⟩
  · rw [reyeSymplecticAction_def, MonoidHom.coe_comp]
    exact reyeSymplecticReduction_surjective.comp hs
  · rwa [← MonoidHom.range_comp, ← reyeSymplecticAction_def, MonoidHom.range_eq_top]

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

end TauCeti
