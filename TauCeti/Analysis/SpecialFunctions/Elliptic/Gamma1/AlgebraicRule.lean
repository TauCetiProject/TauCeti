/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.BaseChange
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm.WeakForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.XOne.FunctionField.Scheme
import TauCeti.NumberTheory.ModularForms.WeakForm.FunctionField

/-!
# Modular forms for `Γ₁(N)` are algebraic

Let `N ≥ 4`. A rule of weight `k` assigns to every complex elliptic curve `E`, given by a
Weierstrass equation, with a point `P` of exact order `N` a complex number `s(E, P)`, such that a
change of variables with scale `u` multiplies it by `u⁻ᵏ`. Such a rule is the same as a function
`(E, P) ↦ s(E, P) ω_E ^ k` with values in the `k`-th power of the line of invariant differentials,
compatible with isomorphisms, for `ω_E = dx / (2y + a₁x + a₃)` the differential of the equation. It
is **algebraic** when it is given by a regular function on the moduli scheme `Y₁(N)_ℂ`: every pair
`(E, P)` has a unique Tate normal form `Y² + aXY + bY = X³ + bX²` with `P = (0, 0)`, and
`s` is algebraic when its value there is a regular function of the point `(a, b)` of `Y₁(N)_ℂ`
(`TauCeti.complexYOneAlgebraicRules`). As the differential of the Tate normal form generates the
line of invariant differentials over all of `Y₁(N)_ℂ`, these rules are the sections of its `k`-th
power; the comparison with sections of that line bundle is not formalised here.

This file proves that evaluation at `(E_z, 1 / N)`, for `E_z = ℂ / (ℤ z + ℤ)` and `z ∈ ℍ`, is an
isomorphism from the algebraic rules of weight `k` to the weak forms of weight `k` for `Γ₁(N)`,
the holomorphic functions on `ℍ` of weight `k` which are meromorphic at every cusp
(`TauCeti.complexYOneAlgebraicRulesEquivWeakForm`). In particular every modular form of weight `k`
for `Γ₁(N)` is given by exactly one algebraic rule
(`ModularFormClass.existsUnique_mem_complexYOneAlgebraicRules`).

The proof divides by a form without zeros. The unit `u(z)` of the change of variables from
`(E_z, 1 / N)` to its Tate normal form is a weak form of weight `1` for `Γ₁(N)` without zeros on `ℍ`
(`UpperHalfPlane.isWeakForm_tateNormalFormScale_pointedWeierstrassCurve`). So if `f` is a weak form
of weight `k`, then `f / u ^ k` is a meromorphic function on the compact Riemann surface `X₁(N)`
without poles on the image of `ℍ`, and such functions are the regular functions on `Y₁(N)_ℂ`
(`TauCeti.complexYOneEquivHolomorphic`).

The equation of `E_z` is `y² = x³ - (g₂ / 4) x - g₃ / 4`, with `x = ℘(v)` and `y = ℘'(v) / 2` for
the coordinate `v` on `ℂ`, so `s(E_z, 1 / N)` is the value of the rule at the differential `dv`. Its
value at `2πi dv`, the differential `dt / t` for `t = exp(2πi v)`, is `(2πi)⁻ᵏ` times this. No
condition at the cusps is imposed on the rules, and no families over other `ℂ`-algebras are
considered.

## Main definitions

* `TauCeti.complexYOneAlgebraicRules`: the space of algebraic rules of weight `k`.
* `TauCeti.complexYOneAlgebraicRulesEquivWeakForm`: its isomorphism with the weak forms of weight
  `k` for `Γ₁(N)`.

## Main results

* `TauCeti.mem_complexYOneAlgebraicRules_iff_exists_eq_mul`: the algebraic rules of weight `k` are
  the products of a regular function on `Y₁(N)_ℂ` with the `k`-th power of the scale of the Tate
  normal form.
* `TauCeti.IsWeakForm.exists_eq_tateNormalFormScale_zpow_mul_sectionValue`: a weak form of weight
  `k` is `u(z) ^ k` times a regular function on `Y₁(N)_ℂ`.
* `TauCeti.mem_complexYOneAlgebraicRules_iff_isWeakForm`: a rule of weight `k` is algebraic exactly
  when its values at the pairs `(E_z, 1 / N)` form a weak form.
* `TauCeti.inv_mem_complexYOneAlgebraicRules`: the inverse of an algebraic rule of weight `k`
  without zeros is an algebraic rule of weight `-k`.
* `ModularFormClass.existsUnique_mem_complexYOneAlgebraicRules`: a modular form is given by exactly
  one algebraic rule.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5 and 7.5–7.7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry CongruenceSubgroup UpperHalfPlane
open TauCeti.AlgebraicGeometry.UniversalTate TauCeti.PointedWeierstrassCurve
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface.MeromorphicFunction
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-! ### Algebraic rules of weight `k` -/

/-- The **algebraic rules of weight `k`** on complex elliptic curves with a point of exact order
`N`, for `N ≥ 4`: the functions `s` of weight `k`, that is, `s(C • (E, P)) = u⁻ᵏ s(E, P)` for every
change of variables `C` with scale `u`, such that the value of `s` at the Tate normal form
`Y² + aXY + bY = X³ + bX²` with the point `(0, 0)` is a regular function of the point `(a, b)` of
the scheme `Y₁(N)_ℂ`. -/
def complexYOneAlgebraicRules (hN : 4 ≤ N) (k : ℤ) : Submodule ℂ (exactOrder ℂ N → ℂ) where
  carrier := {s | WeierstrassCurve.HasWeight k s ∧ ∃ t : Γ(complexYOne N, ⊤),
    ∀ p : tateNormalFormExactOrder ℂ N, s (exactOrderOfTateNormalForm p) =
      (exactOrderToComplexYOne hN (exactOrderOfTateNormalForm p)).sectionValue t}
  zero_mem' := ⟨WeierstrassCurve.hasWeight_zero k, 0, fun p ↦ by simp⟩
  add_mem' := by
    rintro s s' ⟨hs, t, ht⟩ ⟨hs', t', ht'⟩
    exact ⟨hs.add hs', t + t', fun p ↦ by
      rw [Pi.add_apply, ht, ht', Scheme.Hom.sectionValue_add]⟩
  smul_mem' := by
    rintro c s ⟨hs, t, ht⟩
    exact ⟨hs.smul c, Scheme.Modules.baseRingToGlobalSections ℂ (complexYOne N) c * t, fun p ↦ by
      rw [Pi.smul_apply, ht, Scheme.Hom.sectionValue_mul, smul_eq_mul,
        Scheme.Hom.sectionValue_baseRingToGlobalSections (exactOrderToComplexYOne_fst hN _)]⟩

variable {k l : ℤ} {s s' : exactOrder ℂ N → ℂ}

theorem mem_complexYOneAlgebraicRules_iff (hN : 4 ≤ N) : s ∈ complexYOneAlgebraicRules hN k ↔
    WeierstrassCurve.HasWeight k s ∧ ∃ t : Γ(complexYOne N, ⊤),
      ∀ p : tateNormalFormExactOrder ℂ N, s (exactOrderOfTateNormalForm p) =
        (exactOrderToComplexYOne hN (exactOrderOfTateNormalForm p)).sectionValue t :=
  Iff.rfl

/-- **Algebraic rules in terms of the scale.** The algebraic rules of weight `k` are the functions
`u(X) ^ k * t(X)`, for `u(X)` the unit of the change of variables from `X` to its Tate normal form
and `t` a regular function on `Y₁(N)_ℂ`, evaluated at the point given by `X`. -/
theorem mem_complexYOneAlgebraicRules_iff_exists_eq_mul (hN : 4 ≤ N) :
    s ∈ complexYOneAlgebraicRules hN k ↔ ∃ t : Γ(complexYOne N, ⊤), ∀ X, s X =
      X.val.tateNormalFormScale ^ k * (exactOrderToComplexYOne hN X).sectionValue t := by
  have hp (X : exactOrder ℂ N) : exactOrderToComplexYOne hN (exactOrderOfTateNormalForm
      ⟨X.val.tateNormalFormCoeffs, tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN
        X.property⟩) = exactOrderToComplexYOne hN X := by
    simp [exactOrderToComplexYOne_eq_iff]
  refine ⟨fun ⟨hs, t, ht⟩ ↦ ⟨t, fun X ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨?_, t, fun p ↦ ?_⟩⟩
  · rw [hs.eq_tateNormalFormScale_zpow_mul hN X, ht, hp]
  · exact (hasWeight_iff_exists_eq_tateNormalFormScale_zpow_mul hN).mpr
      ⟨fun p ↦ (exactOrderToComplexYOne hN (exactOrderOfTateNormalForm p)).sectionValue t,
        fun X ↦ by simp only [ht, hp]⟩
  · rw [ht]
    simp

/-- The rule with constant value `1` is algebraic of weight zero. -/
theorem one_mem_complexYOneAlgebraicRules (hN : 4 ≤ N) : 1 ∈ complexYOneAlgebraicRules hN 0 :=
  (mem_complexYOneAlgebraicRules_iff_exists_eq_mul hN).mpr ⟨1, fun X ↦ by
    rw [Scheme.Hom.sectionValue_one _ (Scheme.Hom.preimage_top _), Pi.one_apply, zpow_zero,
      one_mul]⟩

/-- The product of algebraic rules of weights `k` and `l` is algebraic of weight `k + l`. -/
theorem mul_mem_complexYOneAlgebraicRules (hN : 4 ≤ N) (hs : s ∈ complexYOneAlgebraicRules hN k)
    (hs' : s' ∈ complexYOneAlgebraicRules hN l) :
    s * s' ∈ complexYOneAlgebraicRules hN (k + l) := by
  obtain ⟨hs, t, ht⟩ := hs
  obtain ⟨hs', t', ht'⟩ := hs'
  exact ⟨hs.mul hs', t * t', fun p ↦ by
    rw [Pi.mul_apply, ht, ht', Scheme.Hom.sectionValue_mul]⟩

/-- For every integer `k`, the `k`-th power of the scale of the Tate normal form is an algebraic
rule of weight `k`. It takes the value `1` at every Tate normal form. -/
theorem tateNormalFormScale_zpow_mem_complexYOneAlgebraicRules (hN : 4 ≤ N) (k : ℤ) :
    (fun X : exactOrder ℂ N ↦ X.val.tateNormalFormScale ^ k) ∈ complexYOneAlgebraicRules hN k :=
  (mem_complexYOneAlgebraicRules_iff_exists_eq_mul hN).mpr ⟨1, fun X ↦ by
    rw [Scheme.Hom.sectionValue_one _ (Scheme.Hom.preimage_top _), mul_one]⟩

/-! ### Comparison with weak forms and modular forms -/

/-- **Weak forms are algebraic.** For `N ≥ 4`, every weak form `f` of weight `k` for `Γ₁(N)` is
`f(z) = u(z) ^ k * t(u₁(z))` for a regular function `t` on the scheme `Y₁(N)_ℂ`, where `u(z)` is
the unit of the change of variables from `(E_z, 1 / N)` to its Tate normal form and `u₁(z)` is the
point of `Y₁(N)_ℂ` given by `(E_z, 1 / N)`. -/
theorem IsWeakForm.exists_eq_tateNormalFormScale_zpow_mul_sectionValue (hN : 4 ≤ N) {f : ℍ → ℂ}
    (hf : IsWeakForm (Gamma1 N) k f) :
    ∃ t : Γ(complexYOne N, ⊤), ∀ z, f z =
      (z.pointedWeierstrassCurve N).tateNormalFormScale ^ k *
        (complexYOnePoint hN z).sectionValue t := by
  have : NeZero N := ⟨by omega⟩
  have hu (z : ℍ) := tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN z
  -- the scale has no zeros, so dividing by its `k`-th power gives a weak form of weight zero
  have hg := hf.div (isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow k)
    fun z ↦ zpow_ne_zero k (hu z)
  rw [sub_self] at hg
  refine ⟨(complexYOneEquivHolomorphic hN).symm
    ⟨_, hg.meromorphicFunction_mem_holomorphicSubalgebra⟩, fun z ↦ ?_⟩
  rw [sectionValue_complexYOneEquivHolomorphic_symm,
    hg.finitePart_meromorphicFunction_ofQuotient_mk, Pi.div_apply,
    mul_div_cancel₀ _ (zpow_ne_zero k (hu z))]

/-- The function `z ↦ t(u₁(z))` of a regular function `t` on `Y₁(N)_ℂ` is a weak form of weight
zero for `Γ₁(N)`. -/
theorem isWeakForm_sectionValue_complexYOnePoint (hN : 4 ≤ N) (t : Γ(complexYOne N, ⊤)) :
    IsWeakForm (Gamma1 N) 0 fun z ↦ (complexYOnePoint hN z).sectionValue t := by
  have : NeZero N := ⟨by omega⟩
  simpa using isWeakForm_finitePart_ofQuotient_mk
    (mem_holomorphicSubalgebra_range_ofQuotient_iff.1 (complexYOneToHolomorphic hN t).property)

/-- The value `z ↦ s(E_z, 1 / N)` of an algebraic rule `s` of weight `k` is a weak form of weight
`k` for `Γ₁(N)`. -/
theorem isWeakForm_of_mem_complexYOneAlgebraicRules [NeZero N] (hN : 4 ≤ N)
    (hs : s ∈ complexYOneAlgebraicRules hN k) :
    IsWeakForm (Gamma1 N) k fun z ↦
      s ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ := by
  obtain ⟨t, ht⟩ := (mem_complexYOneAlgebraicRules_iff_exists_eq_mul hN).mp hs
  convert (isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow k).mul
    (isWeakForm_sectionValue_complexYOnePoint hN t) using 1
  · ring
  · ext z
    simp [ht]

/-- **Algebraic rules and weak forms.** For `N ≥ 4` and every integer `k`, evaluation at the pairs
`(E_z, 1 / N)` is an isomorphism from the algebraic rules of weight `k` on complex elliptic curves
with a point of exact order `N` to the weak forms of weight `k` for `Γ₁(N)`. -/
noncomputable def complexYOneAlgebraicRulesEquivWeakForm [NeZero N] (hN : 4 ≤ N) (k : ℤ) :
    complexYOneAlgebraicRules hN k ≃ₗ[ℂ] weakFormCarrier (Gamma1 N) k :=
  .ofBijective
    { toFun s := ⟨fun z ↦
        s.val ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩,
          (mem_weakFormCarrier_iff _ _ _).2
            (isWeakForm_of_mem_complexYOneAlgebraicRules hN s.property)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    ⟨(injective_iff_map_eq_zero _).2 fun s h ↦ Subtype.ext <|
      s.property.1.eq_zero_of_pointedWeierstrassCurve (congrFun (congrArg Subtype.val h)),
      fun f ↦ by
      obtain ⟨t, ht⟩ := ((mem_weakFormCarrier_iff _ _ _).1
        f.property).exists_eq_tateNormalFormScale_zpow_mul_sectionValue hN
      refine ⟨⟨fun X ↦ X.val.tateNormalFormScale ^ k *
        (exactOrderToComplexYOne hN X).sectionValue t,
          (mem_complexYOneAlgebraicRules_iff_exists_eq_mul hN).mpr ⟨t, fun _ ↦ rfl⟩⟩,
        Subtype.ext ?_⟩
      ext z
      simp [ht]⟩

@[simp]
theorem complexYOneAlgebraicRulesEquivWeakForm_apply [NeZero N] (hN : 4 ≤ N)
    (s : complexYOneAlgebraicRules hN k) (z : ℍ) :
    (complexYOneAlgebraicRulesEquivWeakForm hN k s : ℍ → ℂ) z =
      s.val ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ :=
  (rfl)

/-- The algebraic rule of a weak form `f` takes the value `f z` at `(E_z, 1 / N)`. -/
@[simp]
theorem complexYOneAlgebraicRulesEquivWeakForm_symm_apply_pointedWeierstrassCurve [NeZero N]
    (hN : 4 ≤ N) (f : weakFormCarrier (Gamma1 N) k) (z : ℍ) :
    ((complexYOneAlgebraicRulesEquivWeakForm hN k).symm f).val
      ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ = f.val z := by
  rw [← complexYOneAlgebraicRulesEquivWeakForm_apply, LinearEquiv.apply_symm_apply]

/-- **Algebraicity is tested on `ℍ`.** For `N ≥ 4`, a rule of weight `k` is algebraic exactly when
its values `z ↦ s(E_z, 1 / N)` form a weak form of weight `k` for `Γ₁(N)`. -/
theorem mem_complexYOneAlgebraicRules_iff_isWeakForm [NeZero N] (hN : 4 ≤ N) :
    s ∈ complexYOneAlgebraicRules hN k ↔ WeierstrassCurve.HasWeight k s ∧
      IsWeakForm (Gamma1 N) k fun z ↦
        s ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ := by
  refine ⟨fun hs ↦ ⟨((mem_complexYOneAlgebraicRules_iff hN).mp hs).1,
    isWeakForm_of_mem_complexYOneAlgebraicRules hN hs⟩, fun ⟨hs, hf⟩ ↦ ?_⟩
  let f : weakFormCarrier (Gamma1 N) k := ⟨_, (mem_weakFormCarrier_iff _ _ _).mpr hf⟩
  have h := ((complexYOneAlgebraicRulesEquivWeakForm hN k).symm f).property
  convert h using 1
  exact sub_eq_zero.mp ((hs.sub ((mem_complexYOneAlgebraicRules_iff hN).mp h).1
    |>.eq_zero_of_pointedWeierstrassCurve fun z ↦ by simp [f]))

/-- **Inverses of algebraic rules.** The inverse of an algebraic rule of weight `k` without zeros is
an algebraic rule of weight `-k`. -/
theorem inv_mem_complexYOneAlgebraicRules (hN : 4 ≤ N) (hs : s ∈ complexYOneAlgebraicRules hN k)
    (hs₀ : ∀ X, s X ≠ 0) : s⁻¹ ∈ complexYOneAlgebraicRules hN (-k) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hs, hf⟩ := (mem_complexYOneAlgebraicRules_iff_isWeakForm hN).mp hs
  refine (mem_complexYOneAlgebraicRules_iff_isWeakForm hN).mpr ⟨?_, hf.inv fun z ↦ hs₀ _⟩
  simpa using hs.zpow (-1)

/-- **Modular forms are algebraic.** For `N ≥ 4` and every integer `k`, a modular form `f` of weight
`k` for `Γ₁(N)` is given by exactly one algebraic rule `s` of weight `k`, by
`f(z) = s(E_z, 1 / N)`. -/
theorem _root_.ModularFormClass.existsUnique_mem_complexYOneAlgebraicRules [NeZero N] {F : Type*}
    [FunLike F ℍ ℂ] [ModularFormClass F ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k]
    (hN : 4 ≤ N) (f : F) : ∃! s, s ∈ complexYOneAlgebraicRules hN k ∧ ∀ z : ℍ,
      s ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ = f z := by
  let e := complexYOneAlgebraicRulesEquivWeakForm hN k
  let f' : weakFormCarrier (Gamma1 N) k :=
    ⟨f, (mem_weakFormCarrier_iff _ _ _).2 (ModularFormClass.isWeakForm f)⟩
  refine ⟨e.symm f', ⟨(e.symm f').property, fun z ↦ ?_⟩, fun s ⟨hs, h⟩ ↦ ?_⟩
  · simp [e, f']
  · refine congrArg Subtype.val (e.eq_symm_apply.2 (Subtype.ext (funext fun z ↦ ?_)) :
      (⟨s, hs⟩ : complexYOneAlgebraicRules hN k) = e.symm f')
    simp [e, f', h]

end TauCeti
