/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.RingTheory.AdjoinRoot.Automorphism

/-!
# Hilbert's Theorem 90 for a finite faithful action

Noether's form of Hilbert 90 holds for every finite group `G` that acts faithfully on a field `E`
by ring automorphisms, since `G` is then the Galois group of `E` over its fixed field. Mathlib
proves it for the group `E ≃ₐ[K] E` of a finite Galois extension,
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`, and this file transports it
along `FixedPoints.toAlgAutMulEquiv`.

A consequence is that a character `χ` of a finite group with values fixed by the action has an
eigenvector `x`: `π h • x = χ h * x`.

## Main results

* `groupCohomology.IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul`: Noether's form of Hilbert 90
  for a finite group acting faithfully on a field.
* `IsOfFinOrder.exists_smul_div_eq_of_prod_range_eq_one`: if `g` has finite order `n` and
  `x · g x ⋯ g^{n-1} x = 1`, then `x = g y / y`.
* `TauCeti.exists_algEquiv_mul_root_eq_of_irreducible`: for `σ` of order `d = [E : F]` and a root
  `β` of an irreducible `X ^ d - N(u)`, an extension `τ` of `σ` to `E(β)` that fixes `β`, and a unit
  `y` with `τ y * β = u * y`.
* `MonoidHom.exists_smul_eq_mul_of_injective`: a character `χ` of a finite group `H`, embedded
  by `π` in such a group, with fixed values has an eigenvector: `π h • x = χ h * x`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
-/

public section

open groupCohomology

namespace TauCeti

/- A group acting on a field acts on its units through Mathlib's
`Units.mulDistribMulActionRight`, which is not a global instance. -/
attribute [local instance] Units.mulDistribMulActionRight

variable {G E : Type*} [Field E]

/-- **Noether's form of Hilbert's Theorem 90 for a faithful action.** Let a finite group `G` act
faithfully on a field `E` by ring automorphisms. Every multiplicative `1`-cocycle `f : G → Eˣ`,
that is `f (g * h) = g • f h * f g`, is a coboundary: `f g = g • x / x` for some `x : Eˣ`. -/
theorem _root_.groupCohomology.IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul [Group G] [Finite G]
    [MulSemiringAction G E] [FaithfulSMul G E] {f : G → Eˣ} (hf : IsMulCocycle₁ f) :
    IsMulCoboundary₁ f := by
  -- The transport argument follows
  -- `TauCeti.IsProfiniteGaloisGroup.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`.
  -- `G` is the Galois group of `E` over its fixed field.
  let e := FixedPoints.toAlgAutMulEquiv G E
  have he (g : G) (y : Eˣ) : (e g : E ≃ₐ[FixedPoints.subfield G E] E) • y = g • y :=
    Units.ext (by simp [e, AlgEquiv.smul_units_def, FixedPoints.toAlgAutMulEquiv])
  have hf' : IsMulCocycle₁ (f ∘ e.symm) := fun σ τ ↦ by
    simp only [Function.comp_apply, map_mul]
    rw [hf, ← he (e.symm σ), MulEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hf'
  exact ⟨x, fun g ↦ by simpa [he] using hx (e g)⟩

/-- **Hilbert's Theorem 90 for an element of finite order.** Let `g` be an element of finite order
`n` in a group acting faithfully on a field `E` by ring automorphisms. If
`x · g x ⋯ g^{n-1} x = 1`, then `x = g y / y` for a unit `y`. -/
theorem _root_.IsOfFinOrder.exists_smul_div_eq_of_prod_range_eq_one [Group G]
    [MulSemiringAction G E] [FaithfulSMul G E] {g : G} (hg : IsOfFinOrder g) {x : E}
    (hx : ∏ i ∈ Finset.range (orderOf g), g ^ i • x = 1) : ∃ y : Eˣ, g • (y : E) / y = x := by
  classical
  -- `⟨g⟩` is the Galois group of `E` over its fixed field.
  have := hg.finite_zpowers
  have := Fintype.ofFinite (Subgroup.zpowers g)
  let e := FixedPoints.toAlgAutMulEquiv (Subgroup.zpowers g) E
  have he (h : Subgroup.zpowers g) (y : E) : e h y = (h : G) • y := by
    simp [e, FixedPoints.toAlgAutMulEquiv, Subgroup.smul_def]
  let γ : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  have hγ (τ) : τ ∈ Subgroup.zpowers (e γ) := by
    obtain ⟨⟨_, k, rfl⟩, rfl⟩ := e.surjective τ
    exact ⟨k, (map_zpow e γ k).symm.trans (congrArg e (Subtype.ext (by simp [γ])))⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hg.orderOf_pos.ne'] at hx
  obtain ⟨y, hy⟩ := (exists_smul_div_eq_iff_norm_eq_one hγ (x := Units.mk0 x hx0)).2 (by
    apply (algebraMap (FixedPoints.subfield (Subgroup.zpowers g) E) E).injective
    rw [Algebra.norm_eq_prod_automorphisms, map_one, ← hx, ← e.toEquiv.prod_comp,
      Finset.prod_range, ← (finEquivZPowers hg).prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [he, finEquivZPowers_apply])
  refine ⟨y, ?_⟩
  simpa [AlgEquiv.smul_units_def, he] using congrArg Units.val hy

open Polynomial in
/-- **Hilbert's Theorem 90 after adjoining a root of the norm.** Let `σ` be an automorphism of
`E / F` of order `d = [E : F]`. Suppose that `X ^ d - N(u)` is irreducible over `E`, and let `β` be
a root. Then `σ` extends to an automorphism `τ` of `E(β)` that fixes `β`, and `τ y * β = u * y` for
some unit `y`. -/
theorem exists_algEquiv_mul_root_eq_of_irreducible {F : Type*} [Field F] [Algebra F E]
    {σ : E ≃ₐ[F] E} (hσ : orderOf σ = Module.finrank F E) {u : E}
    (hirr : Irreducible (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u)))) :
    ∃ (τ : AdjoinRoot (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u))) ≃ₐ[F]
        AdjoinRoot (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u))))
      (y : (AdjoinRoot (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u))))ˣ),
      (∀ x, τ (AdjoinRoot.of _ x) = AdjoinRoot.of _ (σ x)) ∧
        τ (AdjoinRoot.root _) = AdjoinRoot.root _ ∧
          τ y * AdjoinRoot.root _ = AdjoinRoot.of _ u * (y : AdjoinRoot _) := by
  have hfin : FiniteDimensional F E := by
    by_contra h
    simp [Module.finrank_of_not_finite h, Algebra.norm_eq_one_of_not_module_finite h] at hirr
  have hβ := root_X_pow_sub_C_pow (Module.finrank F E) (algebraMap F E (Algebra.norm F u))
  generalize hf : X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u)) = f at *
  have := Fact.mk hirr
  have hass : Associated (f.map (σ : E →+* E)) f := .of_eq (by simp [← hf])
  let τ := AdjoinRoot.mapAlgEquiv σ f f hass
  have hτof := AdjoinRoot.semiconj_mapAlgEquiv σ hass
  have hτβ : τ (AdjoinRoot.root f) = AdjoinRoot.root f := by
    simp [τ, AdjoinRoot.coe_mapAlgEquiv]
  rcases eq_or_ne u 0 with rfl | hu
  · have hβ0 : AdjoinRoot.root f = 0 :=
      eq_zero_of_pow_eq_zero (hβ.trans (by rw [Algebra.norm_zero, map_zero, map_zero]))
    exact ⟨τ, 1, fun x ↦ (hτof x).symm, hτβ, by simp [hβ0]⟩
  have hNu : AdjoinRoot.of f (algebraMap F E (Algebra.norm F u)) ≠ 0 := by simpa using hu
  have hβ0 : AdjoinRoot.root f ≠ 0 := fun h ↦ hNu <| by
    rw [← hβ, h, zero_pow Module.finrank_pos.ne']
  have hord : orderOf τ = Module.finrank F E :=
    (AdjoinRoot.orderOf_mapAlgEquiv (AdjoinRoot.of f).injective σ hass).trans hσ
  -- The product of the conjugates of `u / β` is `N(u) / β ^ d = 1`.
  have hτfin : IsOfFinOrder τ := orderOf_pos_iff.1 (hord ▸ Module.finrank_pos)
  obtain ⟨y, hy⟩ := hτfin.exists_smul_div_eq_of_prod_range_eq_one
    (x := AdjoinRoot.of f u / AdjoinRoot.root f) (by
      have hpow (i : ℕ) : τ ^ i • (AdjoinRoot.of f u / AdjoinRoot.root f) =
          AdjoinRoot.of f ((σ ^ i) u) / AdjoinRoot.root f := by
        rw [AlgEquiv.smul_def, map_div₀, AdjoinRoot.algEquiv_pow_apply_of hτof, AlgEquiv.coe_pow τ,
          Function.iterate_fixed hτβ]
      simp_rw [hpow]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, hord, hβ, ← map_prod,
        ← σ.algebraMap_norm_eq_prod_pow_of_orderOf_eq_finrank hσ, div_self hNu])
  exact ⟨τ, y, fun x ↦ (hτof x).symm, hτβ, (div_eq_div_iff y.ne_zero hβ0).1 hy⟩

/-- **Eigenvectors of a character.** Let `π : H →* G` be an injective homomorphism from a finite
group `H` to a monoid `G` that acts faithfully on a field `E`. Let `χ : H →* Eˣ` be a character
whose values are fixed by the elements `π g`. Then some unit `x` satisfies `π h • x = χ h * x`
for every `h`. -/
theorem _root_.MonoidHom.exists_smul_eq_mul_of_injective [Monoid G] [MulSemiringAction G E]
    [FaithfulSMul G E] {H : Type*} [Group H] [Finite H]
    (π : H →* G) (hπ : Function.Injective π) (χ : H →* Eˣ) (hχ : ∀ g h : H, π g • χ h = χ h) :
    ∃ x : Eˣ, ∀ h, π h • x = χ h * x := by
  let _ : MulSemiringAction H E := MulSemiringAction.compHom E π
  have : FaithfulSMul H E := ⟨fun h ↦ hπ (eq_of_smul_eq_smul h)⟩
  -- `H` acts on `E` through `π` by the definition of `MulSemiringAction.compHom`, so `h` and `π h`
  -- act in the same way on the units of `E`.
  have hsmul (h : H) (y : Eˣ) : h • y = π h • y := Units.ext rfl
  -- A character with fixed values is a cocycle.
  obtain ⟨x, hx⟩ := IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul (f := χ) fun g h ↦ by
    rw [map_mul, hsmul, hχ, mul_comm]
  exact ⟨x, fun h ↦ by rw [← hsmul, ← div_eq_iff_eq_mul, hx h]⟩

end TauCeti
