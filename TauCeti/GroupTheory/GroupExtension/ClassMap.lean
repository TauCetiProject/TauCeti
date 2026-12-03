/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Commutator
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomologicalCommutator
import TauCeti.GroupTheory.GroupExtension.Gauge

/-!
# Commutators of lifts and the class map of a central extension

Let `S : 1 → A → E → G → 1` be a central extension with commutative kernel `A`. For commuting
`x, y ∈ G` the commutator of lifts of `x` and `y` is the image of an element `κ_E(x, y) ∈ A` that
does not depend on the lifts, the *lift commutator* `GroupExtension.liftCommutator`
(`TauCeti.GroupTheory.GroupExtension.Commutator`).

A central extension also has a *class map* `τ_E : H₂(G, ℤ) → A`, `GroupExtension.classMap`. A
set-theoretic section `σ` of `E → G` has the factor set `f(g, h) = σ g σ h σ(gh)⁻¹ ∈ A`
(`TauCeti.GroupExtension.factorSetFun`), and `τ_E` sends the class of a `2`-cycle
`∑ nᵢ [gᵢ | hᵢ]` with trivial integer coefficients to `∑ nᵢ f(gᵢ, hᵢ)`, written additively. For a
central extension the factor set is a `2`-cocycle for the trivial action, so this kills the
`2`-boundaries; and changing the section changes the factor set by a coboundary, which vanishes on
`2`-cycles. So `τ_E` is well defined and independent of the section.

The two are related through the homological commutator `⟨x, y⟩ ∈ H₂(G, ℤ)`, the class of the cycle
`[x | y] - [y | x]` (`TauCeti.groupHomology.homologicalCommutator`): `τ_E⟨x, y⟩ = κ_E(x, y)`.
This is how a central extension detects the classes `⟨x, y⟩`, which Wood's reduced Schur
multiplier `M(G, c)` divides out for commuting `x, y` with `x` in the marked set `c`
(`TauCeti.groupHomology.ReducedH2`): in a quotient of a Schur cover by the image of these classes
under `τ`, lifts of commuting `x` and `y` commute whenever `x` or `y` lies in `c`.

## Main definitions

* `GroupExtension.evalFactorSet S σ`: the factor set of a section, extended linearly to integral
  `2`-chains.
* `GroupExtension.classMap S hS`: the class map `τ_E : H₂(G, ℤ) →ₗ[ℤ] Additive A` of a central
  extension.

## Main results

* `GroupExtension.classMap_H2π`: `τ_E` is computed by the factor set of an arbitrary section.
* `GroupExtension.classMap_homologicalCommutator`: `τ_E⟨x, y⟩ = κ_E(x, y)`.
* `GroupExtension.classMap_eq_zero_of_splitting`: a split central extension has zero class map.

## References

* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §2.1 and the proof of Theorem 2.5.
-/

public section

noncomputable section

open Finsupp groupHomology TauCeti.groupHomology TauCeti.GroupExtension

namespace GroupExtension

variable {A E G : Type*} [CommGroup A] [Group E] [Group G] (S : GroupExtension A E G)

section ClassMap

/-- The factor set `f(g, h) = σ g σ h σ(gh)⁻¹` of a section `σ`, extended linearly to integral
`2`-chains: `∑ nᵢ [gᵢ | hᵢ] ↦ ∑ nᵢ f(gᵢ, hᵢ)`, with values written additively. -/
def evalFactorSet (σ : S.Section) : (G × G →₀ ℤ) →ₗ[ℤ] Additive A :=
  linearCombination ℤ fun p ↦ Additive.ofMul (factorSetFun σ p)

theorem evalFactorSet_eq_linearCombination (σ : S.Section) :
    S.evalFactorSet σ = linearCombination ℤ fun p ↦ Additive.ofMul (factorSetFun σ p) :=
  (rfl)

@[simp]
theorem evalFactorSet_single (σ : S.Section) (g h : G) (n : ℤ) :
    S.evalFactorSet σ (single (g, h) n) = n • Additive.ofMul (factorSetFun σ (g, h)) := by
  simp [evalFactorSet_eq_linearCombination]

variable {G : Type} [Group G] (S : GroupExtension A E G)

/-- For a central extension, the factor set of a section kills the `2`-boundaries: this is the
cocycle identity `f(h, j) - f(gh, j) + f(g, hj) - f(g, h) = 0` for the trivial action. -/
@[simp]
theorem evalFactorSet_comp_d₃₂ (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section) :
    S.evalFactorSet σ ∘ₗ (d₃₂ (Rep.trivial ℤ G ℤ)).hom = 0 := by
  refine lhom_ext fun ⟨g₁, g₂, g₃⟩ n ↦ ?_
  have key := congrArg (fun a ↦ n • Additive.ofMul a)
    (σ.factorSetFun_mul_of_le_center hS g₁ g₂ g₃)
  simp only [ofMul_mul, smul_add] at key
  rw [LinearMap.comp_apply, LinearMap.zero_apply, d₃₂_single]
  simp only [map_sub, map_add, evalFactorSet_single, Representation.trivial_apply]
  linear_combination (norm := module) -key

@[simp]
theorem evalFactorSet_d₃₂ (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    (c : G × G × G →₀ ℤ) : S.evalFactorSet σ (d₃₂ (Rep.trivial ℤ G ℤ) c) = 0 :=
  LinearMap.congr_fun (S.evalFactorSet_comp_d₃₂ hS σ) c

/-- For a central extension, the factor sets of two sections differ by the coboundary of their
difference `g ↦ σ g (σ' g)⁻¹` for the trivial action. -/
theorem evalFactorSet_sub_evalFactorSet (hS : S.inl.range ≤ Subgroup.center E)
    (σ σ' : S.Section) :
    S.evalFactorSet σ - S.evalFactorSet σ' =
      linearCombination ℤ (fun g ↦ Additive.ofMul (sectionDiff σ σ' g)) ∘ₗ
        (d₂₁ (Rep.trivial ℤ G ℤ)).hom := by
  refine lhom_ext fun ⟨g, h⟩ n ↦ ?_
  have key := congrArg (fun a ↦ n • Additive.ofMul a)
    (σ.factorSetFun_div_factorSetFun_of_le_center σ' hS g h)
  simp only [ofMul_mul, ofMul_div, smul_add, smul_sub] at key
  rw [LinearMap.sub_apply, LinearMap.comp_apply, d₂₁_single]
  simp only [map_sub, map_add, evalFactorSet_single, Representation.trivial_apply,
    linearCombination_single]
  linear_combination (norm := module) key

/-- For a central extension, the factor sets of all sections agree on `2`-cycles. -/
theorem evalFactorSet_eq_of_mem_cycles₂ (hS : S.inl.range ≤ Subgroup.center E)
    (σ σ' : S.Section) {z : G × G →₀ ℤ} (hz : z ∈ cycles₂ (Rep.trivial ℤ G ℤ)) :
    S.evalFactorSet σ z = S.evalFactorSet σ' z := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, S.evalFactorSet_sub_evalFactorSet hS,
    LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero]

/-- The **class map** `τ_E : H₂(G, ℤ) → A` of a central extension: the class of a `2`-cycle
`∑ nᵢ [gᵢ | hᵢ]` goes to `∑ nᵢ f(gᵢ, hᵢ)`, where `f` is the factor set of a section. It does not
depend on the section (`GroupExtension.classMap_H2π`). -/
def classMap (hS : S.inl.range ≤ Subgroup.center E) :
    H2 (Rep.trivial ℤ G ℤ) →ₗ[ℤ] Additive A :=
  (LinearMap.range (shortComplexH2 (Rep.trivial ℤ G ℤ)).moduleCatToCycles).liftQ
      (S.evalFactorSet S.surjInvRightHom ∘ₗ
        (LinearMap.ker (shortComplexH2 (Rep.trivial ℤ G ℤ)).g.hom).subtype)
      (by
        rintro _ ⟨c, rfl⟩
        exact S.evalFactorSet_d₃₂ hS _ c) ∘ₗ
    (H2Iso (Rep.trivial ℤ G ℤ)).hom.hom

/-- **The class map is computed by any section**: it sends the class of a `2`-cycle `z` to the
value on `z` of the factor set of an arbitrary section. -/
theorem classMap_H2π (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    (z : cycles₂ (Rep.trivial ℤ G ℤ)) :
    S.classMap hS (H2π (Rep.trivial ℤ G ℤ) z) = S.evalFactorSet σ z := by
  have hz : (H2Iso (Rep.trivial ℤ G ℤ)).hom (H2π (Rep.trivial ℤ G ℤ) z) =
      Submodule.Quotient.mk z := by
    rw [← π_comp_H2Iso_inv_apply, CategoryTheory.Iso.inv_hom_id_apply]
  rw [classMap, LinearMap.comp_apply, hz, Submodule.liftQ_apply, LinearMap.comp_apply]
  exact S.evalFactorSet_eq_of_mem_cycles₂ hS _ σ z.property

/-- **The class map evaluates homological commutators to lift commutators**:
`τ_E⟨x, y⟩ = κ_E(x, y)`. -/
@[simp]
theorem classMap_homologicalCommutator (hS : S.inl.range ≤ Subgroup.center E) {x y : G}
    (h : Commute x y) :
    S.classMap hS (homologicalCommutator ℤ h) = Additive.ofMul (S.liftCommutator h) := by
  rw [← H2π_eq_homologicalCommutator h ⟨_, single_sub_single_mem_cycles₂ h 1⟩ rfl,
    S.classMap_H2π hS S.surjInvRightHom]
  simp only [map_sub, evalFactorSet_single, one_smul]
  rw [← ofMul_div]
  congr 1
  apply S.inl_injective
  rw [map_div, div_eq_mul_inv, inl_factorSetFun, inl_factorSetFun,
    inl_liftCommutator_surjInvRightHom, ← h.eq, commutatorElement_def]
  group

/-- A split central extension has zero class map: a splitting is a section with trivial factor
set. -/
theorem classMap_eq_zero_of_splitting (hS : S.inl.range ≤ Subgroup.center E) (s : S.Splitting) :
    S.classMap hS = 0 := by
  refine LinearMap.ext fun z ↦ H2_induction_on z fun z ↦ ?_
  rw [S.classMap_H2π hS s.toSection, LinearMap.zero_apply]
  have hf (p : G × G) : factorSetFun s.toSection p = 1 :=
    s.toSection.factorSetFun_eq_one_iff.2 (fun g h ↦ map_mul s g h) p.1 p.2
  simp [evalFactorSet_eq_linearCombination, hf, linearCombination_apply]

end ClassMap

end GroupExtension
