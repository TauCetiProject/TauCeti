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

A central extension also has a *class map* `τ_E : H₂(G, k) → A`, `GroupExtension.classMap`, for a
coefficient ring `k` acting on `A` (written additively); for `k = ℤ` this is the class map
`H₂(G, ℤ) → A` out of the Schur multiplier. Since Mathlib's representations `Rep k G` take `k` and
`G` in the same universe, `k` lives in the universe of `G`; `A` and `E` are unrestricted. A
set-theoretic section `σ` of `E → G` has the factor set `f(g, h) ∈ A`, the preimage of
`σ g σ h σ(gh)⁻¹` under `A → E` (`TauCeti.GroupExtension.factorSetFun`), and `τ_E` sends the class
of a `2`-cycle `∑ nᵢ [gᵢ | hᵢ]` with trivial coefficients to `∑ nᵢ f(gᵢ, hᵢ)`
(`GroupExtension.evalFactorSet`). For a central extension the factor set is a `2`-cocycle for the
trivial action, so this kills the `2`-boundaries; and changing the section changes the factor set
by a coboundary, which vanishes on `2`-cycles. So `τ_E` is well defined and independent of the
section.

The two are related through the homological commutator `⟨x, y⟩ ∈ H₂(G, k)`, the class of the cycle
`[x | y] - [y | x]` (`TauCeti.groupHomology.homologicalCommutator`): `τ_E⟨x, y⟩ = κ_E(x, y)`.
This is how a central extension detects the classes `⟨x, y⟩`, which Wood's reduced Schur
multiplier `M(G, c)` divides out for commuting `x, y` with `x` in the marked set `c`
(`TauCeti.groupHomology.ReducedH2`): in a quotient of a Schur cover by the image of these classes
under `τ`, lifts of commuting `x` and `y` commute whenever `x` or `y` lies in `c`.

## Main definitions

* `GroupExtension.classMap S k hS`: the class map `τ_E : H₂(G, k) →ₗ[k] Additive A` of a central
  extension.

## Main results

* `GroupExtension.classMap_H2π`: `τ_E` is computed by the factor set of an arbitrary section.
* `GroupExtension.eq_classMap_iff`: a linear map out of `H₂(G, k)` is `τ_E` exactly when it is
  computed on `2`-cycles by the factor set of a section.
* `GroupExtension.classMap_homologicalCommutator`: `τ_E⟨x, y⟩ = κ_E(x, y)`.
* `GroupExtension.classMap_map`: naturality of `τ` for maps of central extensions.
* `GroupExtension.classMap_eq_zero_of_splitting`: a split central extension has zero class map.

## References

* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §2.1 and the proof of Theorem 2.5.
-/

public section

noncomputable section

universe u

open Finsupp groupHomology TauCeti.groupHomology TauCeti.GroupExtension

namespace GroupExtension

variable {A E : Type*} [CommGroup A] [Group E] {k G : Type u} [CommRing k] [Group G]
  [Module k (Additive A)] (S : GroupExtension A E G)

section ClassMap

variable (k) in
/-- For a central extension, the factor set of a section kills the `2`-boundaries: this is the
cocycle identity `f(h, j) - f(gh, j) + f(g, hj) - f(g, h) = 0` for the trivial action. -/
@[simp]
theorem evalFactorSet_comp_d₃₂ (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section) :
    S.evalFactorSet k σ ∘ₗ (d₃₂ (Rep.trivial k G k)).hom = 0 := by
  refine lhom_ext fun ⟨g₁, g₂, g₃⟩ n ↦ ?_
  have key := congrArg (fun a ↦ n • Additive.ofMul a)
    (σ.factorSetFun_mul_of_le_center hS g₁ g₂ g₃)
  simp only [ofMul_mul, smul_add] at key
  rw [LinearMap.comp_apply, LinearMap.zero_apply, d₃₂_single]
  simp only [map_sub, map_add, evalFactorSet_single, Representation.trivial_apply]
  linear_combination (norm := module) -key

@[simp]
theorem evalFactorSet_d₃₂ (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    (c : G × G × G →₀ k) : S.evalFactorSet k σ (d₃₂ (Rep.trivial k G k) c) = 0 :=
  LinearMap.congr_fun (S.evalFactorSet_comp_d₃₂ k hS σ) c

variable (k) in
/-- For a central extension, the factor sets of two sections differ by the coboundary of their
difference `d(g) ∈ A`, the preimage of `σ g (σ' g)⁻¹` under `A → E`, for the trivial action. -/
theorem evalFactorSet_sub_evalFactorSet (hS : S.inl.range ≤ Subgroup.center E)
    (σ σ' : S.Section) :
    S.evalFactorSet k σ - S.evalFactorSet k σ' =
      linearCombination k (fun g ↦ Additive.ofMul (sectionDiff σ σ' g)) ∘ₗ
        (d₂₁ (Rep.trivial k G k)).hom := by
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
    (σ σ' : S.Section) {z : G × G →₀ k} (hz : z ∈ cycles₂ (Rep.trivial k G k)) :
    S.evalFactorSet k σ z = S.evalFactorSet k σ' z := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, S.evalFactorSet_sub_evalFactorSet k hS,
    LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero]

variable (k) in
/-- The **class map** `τ_E : H₂(G, k) → A` of a central extension: the class of a `2`-cycle
`∑ nᵢ [gᵢ | hᵢ]` goes to `∑ nᵢ f(gᵢ, hᵢ)`, where `f` is the factor set of a section. It does not
depend on the section (`GroupExtension.classMap_H2π`). The coefficient ring `k` lies in the
universe of `G`, as Mathlib's `Rep k G` requires. -/
def classMap (hS : S.inl.range ≤ Subgroup.center E) :
    H2 (Rep.trivial k G k) →ₗ[k] Additive A :=
  (H2π (Rep.trivial k G k)).hom.liftOfSurjective
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    ⟨S.evalFactorSet k S.surjInvRightHom ∘ₗ (cycles₂ (Rep.trivial k G k)).subtype, fun z hz ↦ by
      obtain ⟨c, hc⟩ := (H2π_eq_zero_iff z).1 hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hc]
      exact S.evalFactorSet_d₃₂ hS _ c⟩

/-- **The class map is computed by any section**: it sends the class of a `2`-cycle `z` to the
value on `z` of the factor set of an arbitrary section. -/
theorem classMap_H2π (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    (z : cycles₂ (Rep.trivial k G k)) :
    S.classMap k hS (H2π (Rep.trivial k G k) z) = S.evalFactorSet k σ z := by
  rw [← S.evalFactorSet_eq_of_mem_cycles₂ hS S.surjInvRightHom σ z.property]
  exact LinearMap.equivOfSurjective_apply _ _

variable (k) in
/-- A linear map out of `H₂(G, k)` is the class map exactly when, on `2`-cycles, it is computed by
the factor set of a section `σ`. -/
theorem eq_classMap_iff (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    {f : H2 (Rep.trivial k G k) →ₗ[k] Additive A} :
    f = S.classMap k hS ↔
      f ∘ₗ (H2π (Rep.trivial k G k)).hom =
        S.evalFactorSet k σ ∘ₗ (cycles₂ (Rep.trivial k G k)).subtype := by
  refine ⟨fun hf ↦ LinearMap.ext fun z ↦ hf ▸ S.classMap_H2π hS σ z, fun hf ↦ ?_⟩
  refine LinearMap.ext fun x ↦ H2_induction_on x fun z ↦ ?_
  rw [S.classMap_H2π hS σ]
  exact LinearMap.congr_fun hf z

variable (k) in
/-- **The class map evaluates homological commutators to lift commutators**:
`τ_E⟨x, y⟩ = κ_E(x, y)`. -/
@[simp]
theorem classMap_homologicalCommutator (hS : S.inl.range ≤ Subgroup.center E) {x y : G}
    (h : Commute x y) :
    S.classMap k hS (homologicalCommutator k h) = Additive.ofMul (S.liftCommutator h) := by
  rw [← H2π_eq_homologicalCommutator h ⟨_, single_sub_single_mem_cycles₂ h 1⟩ rfl,
    S.classMap_H2π hS S.surjInvRightHom]
  simp only [map_sub, evalFactorSet_single, one_smul]
  rw [← ofMul_div]
  congr 1
  apply S.inl_injective
  rw [map_div, div_eq_mul_inv, inl_factorSetFun, inl_factorSetFun,
    inl_liftCommutator_surjInvRightHom, ← h.eq, commutatorElement_def]
  group

/-- **Naturality of the class map.** Let `φ : E →* E'` be a map from `S` to a central extension
`S'`, restricting to a `k`-linear map `α` on the kernels and inducing `β : G →* G'` on the
quotients. Then for a map `ψ` of trivial coefficients, `τ_{E'}(β_* z) = ψ(1) • α(τ_E z)`. For the
identity of coefficients this is `τ_{E'} ∘ β_* = α ∘ τ_E`. -/
theorem classMap_map {A' E' : Type*} {G' : Type u} [CommGroup A'] [Group E'] [Group G']
    [Module k (Additive A')] {S' : GroupExtension A' E' G'} (hS : S.inl.range ≤ Subgroup.center E)
    (hS' : S'.inl.range ≤ Subgroup.center E') (φ : E →* E') (α : Additive A →ₗ[k] Additive A')
    (β : G →* G') (hinl : ∀ a, φ (S.inl a) = S'.inl (Additive.toMul (α (Additive.ofMul a))))
    (hright : S'.rightHom.comp φ = β.comp S.rightHom)
    (ψ : Rep.trivial k G k ⟶ Rep.res β (Rep.trivial k G' k)) (x : H2 (Rep.trivial k G k)) :
    S'.classMap k hS' (map β ψ 2 x) = ψ.hom 1 • α (S.classMap k hS x) := by
  have hφ (u : G) : S'.rightHom (φ (S.surjInvRightHom u)) = β u := by
    rw [← MonoidHom.comp_apply, hright, MonoidHom.comp_apply, Section.rightHom_section]
  have hd (u : G) :
      ∃ a, S'.inl a = φ (S.surjInvRightHom u) * (S'.surjInvRightHom (β u))⁻¹ := by
    rw [← MonoidHom.mem_range, S'.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      hφ, Section.rightHom_section, mul_inv_cancel]
  choose d hd using hd
  have hc (a : A') (e : E') : e * S'.inl a = S'.inl a * e :=
    Subgroup.mem_center_iff.mp (hS' ⟨a, rfl⟩) e
  -- the factor sets of `S` and `S'` correspond up to the coboundary of `d`
  have key (g h : G) : α (Additive.ofMul (factorSetFun S.surjInvRightHom (g, h))) =
      Additive.ofMul (d g) + Additive.ofMul (d h) +
        Additive.ofMul (factorSetFun S'.surjInvRightHom (β g, β h)) -
          Additive.ofMul (d (g * h)) := by
    apply Additive.toMul.injective
    apply S'.inl_injective
    have hτ (u : G) : φ (S.surjInvRightHom u) = S'.inl (d u) * S'.surjInvRightHom (β u) := by
      rw [hd, inv_mul_cancel_right]
    rw [← hinl, inl_factorSetFun, map_mul φ, map_mul φ, map_inv φ, hτ, hτ, hτ, map_mul β,
      toMul_sub, toMul_add, toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul, toMul_ofMul,
      map_div, map_mul S'.inl, map_mul S'.inl, inl_factorSetFun, mul_assoc (S'.inl (d g)),
      ← mul_assoc (S'.surjInvRightHom (β g)), hc (d h) (S'.surjInvRightHom (β g)), div_eq_mul_inv]
    group
  have hchain : S'.evalFactorSet k S'.surjInvRightHom ∘ₗ (chainsMap₂ β ψ).hom =
      ψ.hom 1 • (α ∘ₗ S.evalFactorSet k S.surjInvRightHom -
        linearCombination k (fun g ↦ Additive.ofMul (d g)) ∘ₗ (d₂₁ (Rep.trivial k G k)).hom) := by
    refine lhom_ext fun ⟨g, h⟩ n ↦ ?_
    have hψ : ψ.hom.toLinearMap n = n * ψ.hom 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      rfl
    simp only [LinearMap.comp_apply, ModuleCat.hom_ofHom, lmapDomain_apply, mapDomain_single,
      Prod.map_apply, mapRange.linearMap_apply, mapRange_single, LinearMap.smul_apply,
      LinearMap.sub_apply]
    rw [d₂₁_single]
    simp only [map_sub, map_add, map_smul, evalFactorSet_single, linearCombination_single, key,
      Representation.trivial_apply, hψ]
    module
  refine H2_induction_on x fun z ↦ ?_
  rw [H2π_comp_map_apply, S'.classMap_H2π hS' S'.surjInvRightHom,
    S.classMap_H2π hS S.surjInvRightHom, coe_mapCycles₂]
  have := LinearMap.congr_fun hchain z
  simpa [LinearMap.mem_ker.1 z.property] using this

variable (k) in
/-- A split central extension has zero class map: a splitting is a section with trivial factor
set. -/
theorem classMap_eq_zero_of_splitting (hS : S.inl.range ≤ Subgroup.center E) (s : S.Splitting) :
    S.classMap k hS = 0 := by
  refine LinearMap.ext fun z ↦ H2_induction_on z fun z ↦ ?_
  rw [S.classMap_H2π hS s.toSection, LinearMap.zero_apply]
  have hf (p : G × G) : factorSetFun s.toSection p = 1 :=
    s.toSection.factorSetFun_eq_one_iff.2 (fun g h ↦ map_mul s g h) p.1 p.2
  simp [evalFactorSet_eq_linearCombination, hf, linearCombination_apply]

end ClassMap

end GroupExtension
