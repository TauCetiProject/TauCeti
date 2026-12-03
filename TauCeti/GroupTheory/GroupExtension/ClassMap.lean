/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomologicalCommutator
import TauCeti.GroupTheory.Commutator

/-!
# Commutators of lifts and the class map of a central extension

Let `S : 1 → A → E → G → 1` be a group extension with commutative kernel `A`. For commuting
`x, y ∈ G` and lifts `X, Y ∈ E`, the commutator `⁅X, Y⁆ = X Y X⁻¹ Y⁻¹` lies over `⁅x, y⁆ = 1`, so
it lies in `A`. When the extension is central it does not depend on the lifts: changing `X` or `Y`
by an element of `A` changes nothing. This element is the *lift commutator* `κ_E(x, y) ∈ A`,
`GroupExtension.liftCommutator`. It is antisymmetric, trivial for split central extensions, and
natural for maps of central extensions.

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
multiplier `M(G, c)` divides out (`TauCeti.groupHomology.ReducedH2`): in a quotient of a Schur
cover by the image of these classes under `τ`, lifts of commuting elements commute.

## Main definitions

* `GroupExtension.liftCommutator S h`: the lift commutator `κ_E(x, y) ∈ A` of commuting `x, y`.
* `GroupExtension.evalFactorSet S σ`: the factor set of a section, extended linearly to integral
  `2`-chains.
* `GroupExtension.classMap S hS`: the class map `τ_E : H₂(G, ℤ) →ₗ[ℤ] Additive A` of a central
  extension.

## Main results

* `GroupExtension.inl_liftCommutator`: in a central extension, the commutator of *any* lifts of
  `x` and `y` is the image of `κ_E(x, y)`.
* `GroupExtension.liftCommutator_symm`: `κ_E(y, x) = κ_E(x, y)⁻¹`.
* `GroupExtension.map_liftCommutator`: naturality of `κ` for maps of central extensions.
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

open scoped commutatorElement

namespace GroupExtension

variable {A E G : Type*} [CommGroup A] [Group E] [Group G] (S : GroupExtension A E G)

section LiftCommutator

variable {x y : G}

/-- The **lift commutator** `κ_E(x, y) ∈ A` of commuting elements `x, y` of the quotient: the
preimage in `A` of the commutator `X Y X⁻¹ Y⁻¹` of lifts `X, Y` of `x, y`. Here the lifts are
those of `GroupExtension.surjInvRightHom`; for a central extension every choice of lifts gives the
same element (`GroupExtension.inl_liftCommutator`). -/
def liftCommutator (h : Commute x y) : A :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨⁅S.surjInvRightHom x, S.surjInvRightHom y⁆, by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.commutatorElement_mem_ker_iff]
      simpa using h⟩

/-- The defining property of the lift commutator, for the chosen lifts. -/
theorem inl_liftCommutator_surjInvRightHom (h : Commute x y) :
    S.inl (S.liftCommutator h) = ⁅S.surjInvRightHom x, S.surjInvRightHom y⁆ :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

/-- **The commutator of any lifts.** In a central extension, the commutator of arbitrary lifts
`X, Y` of commuting `x, y` is the image of `κ_E(x, y)`; in particular it does not change when a
lift is multiplied by an element of the kernel. -/
theorem inl_liftCommutator (hS : S.inl.range ≤ Subgroup.center E) (h : Commute x y) {X Y : E}
    (hX : S.rightHom X = x) (hY : S.rightHom Y = y) :
    S.inl (S.liftCommutator h) = ⁅X, Y⁆ := by
  rw [inl_liftCommutator_surjInvRightHom]
  exact MonoidHom.commutatorElement_eq_of_ker_le_center (S.range_inl_eq_ker_rightHom ▸ hS)
    (by simp [hX]) (by simp [hY])

/-- In a central extension, `κ_E(x, y) = a` exactly when the commutator of some, equivalently
every, pair of lifts of `x` and `y` is the image of `a`. -/
theorem liftCommutator_eq_iff (hS : S.inl.range ≤ Subgroup.center E) (h : Commute x y) {X Y : E}
    (hX : S.rightHom X = x) (hY : S.rightHom Y = y) {a : A} :
    S.liftCommutator h = a ↔ ⁅X, Y⁆ = S.inl a := by
  rw [← S.inl_liftCommutator hS h hX hY, S.inl_injective.eq_iff]

/-- `κ_E(y, x) = κ_E(x, y)⁻¹`. -/
theorem liftCommutator_symm (h : Commute x y) :
    S.liftCommutator h.symm = (S.liftCommutator h)⁻¹ := by
  apply S.inl_injective
  rw [map_inv, inl_liftCommutator_surjInvRightHom, inl_liftCommutator_surjInvRightHom,
    commutatorElement_inv]

/-- `κ_E(x, x) = 1`. -/
@[simp]
theorem liftCommutator_self (x : G) : S.liftCommutator (Commute.refl x) = 1 := by
  apply S.inl_injective
  rw [inl_liftCommutator_surjInvRightHom, commutatorElement_self, map_one]

/-- In a central extension, `κ_E(1, y) = 1`. Centrality is needed: the chosen lift of `1` is an
element of the kernel, which in general need not commute with the lift of `y`. -/
theorem liftCommutator_one_left (hS : S.inl.range ≤ Subgroup.center E) (y : G) :
    S.liftCommutator (Commute.one_left y) = 1 := by
  rw [S.liftCommutator_eq_iff hS _ (map_one S.rightHom) (S.surjInvRightHom.rightHom_section y),
    commutatorElement_one_left, map_one]

/-- In a central extension, `κ_E(x, 1) = 1`. -/
theorem liftCommutator_one_right (hS : S.inl.range ≤ Subgroup.center E) (x : G) :
    S.liftCommutator (Commute.one_right x) = 1 := by
  rw [S.liftCommutator_eq_iff hS _ (S.surjInvRightHom.rightHom_section x) (map_one S.rightHom),
    commutatorElement_one_right, map_one]

/-- In a split central extension every lift commutator is trivial: the values of a splitting at
commuting elements are commuting lifts. -/
theorem liftCommutator_eq_one_of_splitting (hS : S.inl.range ≤ Subgroup.center E)
    (s : S.Splitting) (h : Commute x y) : S.liftCommutator h = 1 := by
  rw [S.liftCommutator_eq_iff hS h (s.rightHom_splitting x) (s.rightHom_splitting y),
    ← map_commutatorElement, commutatorElement_eq_one_iff_commute.2 h, map_one, map_one]

/-- **Naturality of the lift commutator.** Let `φ : E →* E'` be a map of extensions restricting to
`α : A →* A'` on the kernels and inducing `β : G →* G'` on the quotients. If the target extension
is central, then `κ_{E'}(β x, β y) = α (κ_E(x, y))`. -/
theorem map_liftCommutator {A' E' G' : Type*} [CommGroup A'] [Group E'] [Group G']
    {S' : GroupExtension A' E' G'} (hS' : S'.inl.range ≤ Subgroup.center E') (φ : E →* E')
    (α : A →* A') (β : G →* G') (hinl : φ.comp S.inl = S'.inl.comp α)
    (hright : S'.rightHom.comp φ = β.comp S.rightHom) (h : Commute x y) :
    S'.liftCommutator (h.map β) = α (S.liftCommutator h) := by
  have hφ (z : G) : S'.rightHom (φ (S.surjInvRightHom z)) = β z := by
    rw [← MonoidHom.comp_apply, hright, MonoidHom.comp_apply, Section.rightHom_section]
  rw [S'.liftCommutator_eq_iff hS' _ (hφ x) (hφ y), ← MonoidHom.comp_apply S'.inl, ← hinl,
    MonoidHom.comp_apply, inl_liftCommutator_surjInvRightHom, map_commutatorElement]

end LiftCommutator

section ClassMap

variable {G : Type} [Group G] (S : GroupExtension A E G)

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

/-- For a central extension, the factor set of a section kills the `2`-boundaries: this is the
cocycle identity `f(h, j) - f(gh, j) + f(g, hj) - f(g, h) = 0` for the trivial action. -/
theorem evalFactorSet_comp_d₃₂ (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section) :
    S.evalFactorSet σ ∘ₗ (d₃₂ (Rep.trivial ℤ G ℤ)).hom = 0 := by
  refine lhom_ext fun ⟨g₁, g₂, g₃⟩ n ↦ ?_
  have key := congrArg (fun a ↦ n • Additive.ofMul a)
    (σ.factorSetFun_mul_of_le_center hS g₁ g₂ g₃)
  simp only [ofMul_mul, smul_add] at key
  rw [LinearMap.comp_apply, LinearMap.zero_apply, d₃₂_single]
  simp only [map_sub, map_add, evalFactorSet_single, Representation.trivial_apply]
  linear_combination (norm := module) -key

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
  have hf (p : G × G) : factorSetFun s.toSection p = 1 := by
    apply S.inl_injective
    rw [inl_factorSetFun, map_one]
    simp
  simp [evalFactorSet_eq_linearCombination, hf, linearCombination_apply]

end ClassMap

end GroupExtension
