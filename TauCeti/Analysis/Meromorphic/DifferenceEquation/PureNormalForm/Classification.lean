/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Basic
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.CategoryTheory.Simple.Biproduct

/-!
# Classification of pure q-difference normal forms

This file classifies the ramified rank-one models `ramifiedRankOne r p a c` and the pure
rational-slope normal forms `E(r, a, c)` constructed in `PureNormalForm.Basic`.

## Main results

* `TauCeti.meromorphicGerms.subsingleton_hom_ramifiedRankOne_of_ne`,
  `TauCeti.meromorphicGerms.subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers`,
  `TauCeti.meromorphicGerms.nonempty_iso_ramifiedRankOne_iff`,
  `TauCeti.meromorphicGerms.ramifiedRankOneHomEquiv`,
  `TauCeti.meromorphicGerms.endRamifiedRankOneRingEquiv`, and
  `TauCeti.meromorphicGerms.simple_ramifiedRankOne`: Hom, End, isomorphism, and simplicity theory
  for the rank-one ramified models.
* `TauCeti.meromorphicGerms.pureNormalFormHomEquivPi`,
  `TauCeti.meromorphicGerms.subsingleton_hom_pureNormalForm_of_ne`,
  `TauCeti.meromorphicGerms.subsingleton_hom_pureNormalForm_of_not_mem_zpowers`,
  `TauCeti.meromorphicGerms.nonempty_iso_pureNormalForm_iff`,
  `TauCeti.meromorphicGerms.nonempty_iso_pureNormalForm_iff_quotientGroup`,
  `TauCeti.meromorphicGerms.pureNormalFormHomEquiv`,
  `TauCeti.meromorphicGerms.endPureNormalFormRingEquiv`,
  `TauCeti.meromorphicGerms.simple_pureNormalForm`, and
  `TauCeti.meromorphicGerms.exists_equiv_iso_of_biproduct_iso_pureNormalForm`: classification of
  `E(r, a, c)` by `c^r mod q^ℤ`, simplicity and `End ≃+* 𝕜` for `gcd(a, r) = 1` and
  infinite-order `q`, and Krull–Schmidt uniqueness for finite direct sums.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §2.2.2.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), Proposition 1.3 and Corollaries 1.5–1.7.
-/

public noncomputable section

open CategoryTheory Limits TauCeti.FrobeniusModuleCat
open scoped ChangeOfRings

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.meromorphicGerms

private theorem eq_zero_of_zpow_eq_one {G : Type*} [DivisionMonoid G] {g : G}
    (hg : ¬ IsOfFinOrder g) {k : ℤ} (hk : g ^ k = 1) : k = 0 :=
  by_contra fun hne ↦ hg (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, hne, hk⟩)

private theorem coprime_bezout {a : ℤ} {r : ℕ} (hcop : Nat.Coprime a.natAbs r) :
    (1 : ℤ) = a * Int.gcdA a r + (r : ℤ) * Int.gcdB a r := by
  have := Int.gcd_eq_gcd_ab a r
  have : Int.gcd a r = 1 := by simpa [Int.gcd] using hcop
  omega

private theorem rootsOfUnity_zpow_pow_eq_one {𝕜 : Type*} [CommRing 𝕜] {r : ℕ+}
    (η : rootsOfUnity (r : ℕ) 𝕜) (a : ℤ) : ((η : 𝕜ˣ) ^ a) ^ (r : ℕ) = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    (mem_rootsOfUnity (r : ℕ) _).mp η.property, one_zpow]

section RamifiedRankOne

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
local notation "K" => meromorphicGerms 𝕜 0

private def rroHomVal {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ : ℤ} {c₁ c₂ : 𝕜ˣ}
    (f : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂) : Ramified 𝕜 r :=
  f.hom.f (1 : Ramified 𝕜 r)

private theorem rroHom_apply {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ : ℤ} {c₁ c₂ : 𝕜ˣ}
    (f : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂) (x : Ramified 𝕜 r) :
    (f.hom.f x : Ramified 𝕜 r) = x * rroHomVal f := by
  let g : Ramified 𝕜 r →ₗ[Ramified 𝕜 r] Ramified 𝕜 r := f.hom.f.hom
  have h : g x = x • g 1 := by simpa only [smul_eq_mul, mul_one] using g.map_smul x 1
  exact h.trans (smul_eq_mul x (g 1))

private theorem rroHom_ext {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ : ℤ} {c₁ c₂ : 𝕜ˣ}
    {f g : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂}
    (h : rroHomVal f = rroHomVal g) : f = g :=
  hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    rw [rroHom_apply f x, rroHom_apply g x, h]))

private theorem rro_comp_val {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ a₃ : ℤ} {c₁ c₂ c₃ : 𝕜ˣ}
    (f : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂)
    (g : ramifiedRankOne r p a₂ c₂ ⟶ ramifiedRankOne r p a₃ c₃) :
    rroHomVal (f ≫ g) = rroHomVal f * rroHomVal g := by
  have h : (f ≫ g).hom.f (1 : Ramified 𝕜 r) = g.hom.f (rroHomVal f) := by
    rw [comp_hom_f]; rfl
  exact h.trans (rroHom_apply g (rroHomVal f))

private theorem rroHom_eq {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ : ℤ} {c₁ c₂ : 𝕜ˣ}
    (f : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂) :
    rescale p (Ramified.ringEquivGerm 𝕜 r (rroHomVal f)) =
      ((c₂ * c₁⁻¹ : 𝕜ˣ) : 𝕜) • (coordinate (0 : 𝕜) ^ (a₁ - a₂) *
        Ramified.ringEquivGerm 𝕜 r (rroHomVal f)) := by
  let u₁ : Ramified 𝕜 r := (ramifiedRankOne r p a₁ c₁).frobenius (1 : Ramified 𝕜 r)
  have hf : u₁ * rroHomVal f = (ramifiedRankOne r p a₂ c₂).frobenius (rroHomVal f) :=
    (rroHom_apply f u₁).symm.trans (map_frobenius f (1 : Ramified 𝕜 r))
  dsimp only [u₁] at hf
  rw [ramifiedRankOne_frobenius, ramifiedRankOne_frobenius, map_one, mul_one] at hf
  have hgerm := congrArg (Ramified.ringEquivGerm 𝕜 r) hf
  simp only [map_mul, map_zpow₀, Ramified.ringEquivGerm_rescale,
    Ramified.ringEquivGerm_algebraMap, Ramified.ringEquivGerm_parameter, AlgHom.commutes] at hgerm
  set g := Ramified.ringEquivGerm 𝕜 r (rroHomVal f)
  have hc₂_ne : algebraMap 𝕜 K (c₂ : 𝕜) ≠ 0 := (map_ne_zero _).mpr c₂.ne_zero
  have hz_ne : coordinate (0 : 𝕜) ^ a₂ ≠ 0 := zpow_ne_zero _ (coordinate_ne_zero 0)
  rw [Algebra.smul_def, Units.val_mul, map_mul, zpow_sub₀ (coordinate_ne_zero 0)]
  simp only [Units.val_inv_eq_inv_val, map_inv₀] at hgerm ⊢
  field_simp [hc₂_ne, hz_ne] at hgerm ⊢
  linear_combination -hgerm

/-- There are no nonzero morphisms between ramified rank-one modules of different slopes. -/
theorem subsingleton_hom_ramifiedRankOne_of_ne (r : ℕ+) (p : 𝕜ˣ) {a₁ a₂ : ℤ} (ha : a₁ ≠ a₂)
    (c₁ c₂ : 𝕜ˣ) :
    Subsingleton (ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂) := by
  refine ⟨fun f g ↦ rroHom_ext ?_⟩
  suffices h0 : ∀ h : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂,
      rroHomVal h = 0 by rw [h0 f, h0 g]
  intro h; by_contra hne
  set g := Ramified.ringEquivGerm 𝕜 r (rroHomVal h)
  have hg_ne : g ≠ 0 := fun hg ↦ hne ((Ramified.ringEquivGerm 𝕜 r).map_eq_zero_iff.mp hg)
  have hord := congrArg order (rroHom_eq h)
  rw [order_rescale, order_smul_of_ne_zero (Units.ne_zero _), order_mul,
    order_coordinate_zpow] at hord
  cases hg_ord : order g with
  | top => exact hg_ne ((order_eq_top_iff g).mp hg_ord)
  | coe n => rw [hg_ord] at hord; norm_cast at hord; omega

/-- If `c₂ * c₁⁻¹ ∉ ⟨p⟩`, there are no nonzero morphisms between `ramifiedRankOne r p a c₁` and
`ramifiedRankOne r p a c₂`. -/
theorem subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers (r : ℕ+) (p : 𝕜ˣ) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (hc : c₂ * c₁⁻¹ ∉ Subgroup.zpowers p) :
    Subsingleton (ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂) := by
  refine ⟨fun f g ↦ rroHom_ext ?_⟩
  suffices h0 : ∀ h : ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂,
      rroHomVal h = 0 by rw [h0 f, h0 g]
  intro h
  set g := Ramified.ringEquivGerm 𝕜 r (rroHomVal h)
  have heq := rroHom_eq h
  rw [sub_self, zpow_zero, one_mul] at heq
  have hl : laurentSeries (0 : 𝕜) g = 0 := by
    ext k
    have hk := congrArg (fun x ↦ (laurentSeries (0 : 𝕜) x).coeff k) heq
    rw [laurentSeries_rescale, LaurentSeries.coeff_rescale, coeff_laurentSeries_smul] at hk
    have hcoeff_ne : ((p ^ k : 𝕜ˣ) : 𝕜) ≠ ((c₂ * c₁⁻¹ : 𝕜ˣ) : 𝕜) := fun h ↦ hc ⟨k, Units.ext h⟩
    have hzero : (((p ^ k : 𝕜ˣ) : 𝕜) - ((c₂ * c₁⁻¹ : 𝕜ˣ) : 𝕜)) *
        (laurentSeries (0 : 𝕜) g).coeff k = 0 := by rw [sub_mul, hk, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcoeff_ne)
  exact (Ramified.ringEquivGerm 𝕜 r).map_eq_zero_iff.mp
    (laurentSeries_injective (a := 0) (hl.trans (map_zero _).symm))

private theorem rroMulHom_frobenius (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (k : ℤ)
    (hc : c₂ = c₁ * p ^ k) (s : 𝕜) (x : (ramifiedRankOne r p a c₁).carrier) :
    let g : Ramified 𝕜 r :=
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k
    (ModuleCat.ofHom (LinearMap.mulLeft (Ramified 𝕜 r) g) :
        (ramifiedRankOne r p a c₁).carrier ⟶ (ramifiedRankOne r p a c₂).carrier)
        ((ramifiedRankOne r p a c₁).frobenius x) =
      (ramifiedRankOne r p a c₂).frobenius
        ((ModuleCat.ofHom (LinearMap.mulLeft (Ramified 𝕜 r) g) :
            (ramifiedRankOne r p a c₁).carrier ⟶ (ramifiedRankOne r p a c₂).carrier) x) := by
  intro g
  let x' : Ramified 𝕜 r := x
  let y₁ : Ramified 𝕜 r := (ramifiedRankOne r p a c₁).frobenius x'
  have hmul : g * y₁ = (ramifiedRankOne r p a c₂).frobenius (g * x') := by
    dsimp only [y₁]
    rw [ramifiedRankOne_frobenius, ramifiedRankOne_frobenius]
    have hfix : Ramified.rescale 𝕜 r p (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s)) =
        algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) := by
      rw [Ramified.rescale_algebraMap]
      exact congrArg (algebraMap K (Ramified 𝕜 r)) (by simp)
    have hc' : (c₂⁻¹ : 𝕜ˣ) = c₁⁻¹ * (p⁻¹ : 𝕜ˣ) ^ k := by rw [hc, mul_inv, inv_zpow]
    rw [hc', map_mul (Ramified.rescale 𝕜 r p), map_mul (Ramified.rescale 𝕜 r p),
      Ramified.rescale_parameter_zpow, hfix]
    simp only [g, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
      map_mul, map_inv₀, map_zpow₀]
    have hp_ne : algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (p : 𝕜)) ≠ 0 :=
      (map_ne_zero _).mpr ((map_ne_zero _).mpr p.ne_zero)
    field_simp [hp_ne]
    rw [one_div, inv_zpow, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hp_ne), mul_one]
  exact hmul

private def rroMulHom (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k)
    (s : 𝕜) : ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂ :=
  let g : Ramified 𝕜 r :=
    algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k
  homMkOfFrobenius (ModuleCat.ofHom (LinearMap.mulLeft (Ramified 𝕜 r) g))
    (rroMulHom_frobenius r p a k hc s)

private theorem rroHomVal_rroMulHom (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (k : ℤ)
    (hc : c₂ = c₁ * p ^ k) (s : 𝕜) :
    rroHomVal (rroMulHom r p a k hc s) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k := by
  let g : Ramified 𝕜 r :=
    algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k
  have h := congrArg (fun f : (ramifiedRankOne r p a c₁).carrier ⟶
      (ramifiedRankOne r p a c₂).carrier ↦ (f (1 : Ramified 𝕜 r) : Ramified 𝕜 r))
    (homMkOfFrobenius_hom_f (M := ramifiedRankOne r p a c₁) (N := ramifiedRankOne r p a c₂)
      (ModuleCat.ofHom (LinearMap.mulLeft (Ramified 𝕜 r) g))
      (rroMulHom_frobenius r p a k hc s))
  exact h.trans (mul_one g)

/-- Multiplication by `u^k` gives an isomorphism
`ramifiedRankOne r p a c₁ ≅ ramifiedRankOne r p a c₂` when `c₂ = c₁ * p^k`. -/
def ramifiedRankOneIsoOfEqMul (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (k : ℤ)
    (hc : c₂ = c₁ * p ^ k) :
    ramifiedRankOne r p a c₁ ≅ ramifiedRankOne r p a c₂ :=
  let hc' : c₁ = c₂ * p ^ (-k) := by
    rw [hc, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  { hom := rroMulHom r p a k hc 1
    inv := rroMulHom r p a (-k) hc' 1
    hom_inv_id := rroHom_ext <| by
      rw [rro_comp_val, rroHomVal_rroMulHom, rroHomVal_rroMulHom,
        show rroHomVal (𝟙 (ramifiedRankOne r p a c₁)) = 1 from rfl]
      simp only [map_one, one_mul, zpow_neg]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (Ramified.parameter_ne_zero 𝕜 r))
    inv_hom_id := rroHom_ext <| by
      rw [rro_comp_val, rroHomVal_rroMulHom, rroHomVal_rroMulHom,
        show rroHomVal (𝟙 (ramifiedRankOne r p a c₂)) = 1 from rfl]
      simp only [map_one, one_mul, zpow_neg]
      exact inv_mul_cancel₀ (zpow_ne_zero _ (Ramified.parameter_ne_zero 𝕜 r)) }

/-- Two ramified rank-one modules are isomorphic if and only if they have the same slope `a` and
their constants differ by an integral power of `p`. -/
theorem nonempty_iso_ramifiedRankOne_iff (r : ℕ+) (p : 𝕜ˣ) (a₁ a₂ : ℤ) (c₁ c₂ : 𝕜ˣ) :
    Nonempty (ramifiedRankOne r p a₁ c₁ ≅ ramifiedRankOne r p a₂ c₂) ↔
      a₁ = a₂ ∧ c₂ * c₁⁻¹ ∈ Subgroup.zpowers p := by
  constructor
  · rintro ⟨e⟩
    have hne : e.hom ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : Ramified 𝕜 r) ≠ 0) <|
      congrArg rroHomVal (by rw [← e.hom_inv_id, h0, zero_comp] :
        (𝟙 (ramifiedRankOne r p a₁ c₁) : _ ⟶ _) = 0)
    have ha : a₁ = a₂ := by
      by_contra h
      exact hne ((subsingleton_hom_ramifiedRankOne_of_ne r p h c₁ c₂).elim e.hom 0)
    subst ha
    refine ⟨rfl, ?_⟩
    by_contra hmem
    exact hne ((subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers r p a₁ hmem).elim e.hom 0)
  · rintro ⟨rfl, ⟨k, hk⟩⟩
    exact ⟨ramifiedRankOneIsoOfEqMul r p a₁ k (by rw [show p ^ k = c₂ * c₁⁻¹ from hk]; simp)⟩

/-- When `p` has infinite order and `c₂ = c₁ * p^k`, morphisms from `ramifiedRankOne r p a c₁`
to `ramifiedRankOne r p a c₂` are identified with `𝕜` via the degree-`k` Laurent coefficient. -/
def ramifiedRankOneHomEquiv (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) :
    (ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂) ≃+ 𝕜 where
  toFun f := (laurentSeries (0 : 𝕜) (Ramified.ringEquivGerm 𝕜 r (rroHomVal f))).coeff k
  invFun s := rroMulHom r p a k hc s
  left_inv f := rroHom_ext <| by
    set g := Ramified.ringEquivGerm 𝕜 r (rroHomVal f)
    have heq := rroHom_eq f
    have hc_mul : c₂ * c₁⁻¹ = p ^ k := by rw [hc]; simp [mul_assoc]
    rw [sub_self, zpow_zero, one_mul, hc_mul] at heq
    set s := (laurentSeries (0 : 𝕜) g).coeff k
    have hl : laurentSeries (0 : 𝕜) g =
        laurentSeries (0 : 𝕜) (algebraMap 𝕜 K s * coordinate 0 ^ k) := by
      ext m
      have hm := congrArg (fun x ↦ (laurentSeries (0 : 𝕜) x).coeff m) heq
      rw [laurentSeries_rescale, LaurentSeries.coeff_rescale, coeff_laurentSeries_smul] at hm
      by_cases hmk : m = k
      · subst hmk
        simp [s, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, laurentSeries_coordinate_zpow]
      · have hne : ((p ^ m : 𝕜ˣ) : 𝕜) ≠ ((p ^ k : 𝕜ˣ) : 𝕜) := fun h ↦
          hmk (sub_eq_zero.mp (eq_zero_of_zpow_eq_one hp
            (by rw [zpow_sub, Units.ext h, mul_inv_cancel])))
        have hzero : (((p ^ m : 𝕜ˣ) : 𝕜) - ((p ^ k : 𝕜ˣ) : 𝕜)) *
            (laurentSeries (0 : 𝕜) g).coeff m = 0 := by rw [sub_mul, hm, sub_self]
        rw [(mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)]
        simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
          laurentSeries_coordinate_zpow, hmk]
    apply (Ramified.ringEquivGerm 𝕜 r).injective
    rw [rroHomVal_rroMulHom]
    simpa [g, s, Ramified.ringEquivGerm_algebraMap, Ramified.ringEquivGerm_parameter] using
      (laurentSeries_injective (a := 0) hl).symm
  right_inv s := by
    dsimp only; rw [rroHomVal_rroMulHom]
    simp [Ramified.ringEquivGerm_algebraMap, Ramified.ringEquivGerm_parameter,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, laurentSeries_coordinate_zpow]
  map_add' f g := by
    have hadd : rroHomVal (f + g) = rroHomVal f + rroHomVal g := by rw [rroHomVal, add_hom_f]; rfl
    rw [hadd, map_add, map_add, HahnSeries.coeff_add]

private theorem rroHomVal_homEquiv_symm (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) (s : 𝕜) :
    rroHomVal ((ramifiedRankOneHomEquiv r p hp a k hc).symm s) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k :=
  rroHomVal_rroMulHom r p a k hc s

@[simp]
theorem ramifiedRankOneHomEquiv_symm_hom_f (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) (s : 𝕜) (x : Ramified 𝕜 r) :
    ((ramifiedRankOneHomEquiv r p hp a k hc).symm s).hom.f x =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k * x :=
  (rroHom_apply _ x).trans (by rw [rroHomVal_homEquiv_symm, mul_comm])

/-- When `p` has infinite order, the endomorphism ring of `ramifiedRankOne r p a c` is isomorphic
to `𝕜`. -/
def endRamifiedRankOneRingEquiv (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ) (c : 𝕜ˣ) :
    End (ramifiedRankOne r p a c) ≃+* 𝕜 :=
  let hc : c = c * p ^ (0 : ℤ) := by simp
  let e := ramifiedRankOneHomEquiv r p hp a 0 hc
  { toFun := fun f ↦ e f.asHom
    invFun := fun s ↦ End.of (e.symm s)
    left_inv := fun f ↦ congrArg End.of (e.symm_apply_apply f.asHom)
    right_inv := fun s ↦ e.apply_symm_apply s
    map_add' := fun f g ↦ e.map_add f.asHom g.asHom
    map_mul' := fun f g ↦ by
      have hmul : (f * g).asHom = e.symm (e f.asHom * e g.asHom) := by
        refine rroHom_ext ?_
        have hfg : (f * g).asHom = e.symm (e g.asHom) ≫ e.symm (e f.asHom) := by
          rw [e.symm_apply_apply, e.symm_apply_apply]; rfl
        have hval (s : 𝕜) :
            rroHomVal (e.symm s) = algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) := by
          simpa using rroHomVal_homEquiv_symm r p hp a 0 hc s
        rw [hfg, rro_comp_val, hval, hval, hval, map_mul, map_mul, mul_comm]
      rw [hmul, e.apply_symm_apply] }

/-- Every ramified rank-one module is simple. -/
theorem simple_ramifiedRankOne (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) :
    Simple (ramifiedRankOne r p a c) where
  mono_isIso_iff_nonzero {M} f _ := by
    constructor
    · intro hI h0
      exact (one_ne_zero : (1 : Ramified 𝕜 r) ≠ 0) <|
        congrArg rroHomVal (by simpa [IsIso.inv_hom_id] using congrArg (inv f ≫ ·) h0 :
          (𝟙 (ramifiedRankOne r p a c) : _ ⟶ _) = 0)
    · intro hf_ne
      have : Mono ((FrobeniusModuleCat.forget _).map f) := Functor.map_mono _ f
      have hinj : Function.Injective f.hom.f.hom :=
        (ModuleCat.mono_iff_injective ((FrobeniusModuleCat.forget _).map f)).mp this
      have : Module.Finite (Ramified 𝕜 r) (ramifiedRankOne r p a c).carrier :=
        Module.Finite.self (Ramified 𝕜 r)
      have : Module.Finite (Ramified 𝕜 r) M.carrier := Module.Finite.of_injective f.hom.f.hom hinj
      have hL : Module.finrank (Ramified 𝕜 r) (ramifiedRankOne r p a c).carrier = 1 :=
        Module.finrank_self (Ramified 𝕜 r)
      have hfin_le : Module.finrank (Ramified 𝕜 r) M.carrier ≤ 1 :=
        hL ▸ LinearMap.finrank_le_finrank_of_injective hinj
      have hfin_ne : Module.finrank (Ramified 𝕜 r) M.carrier ≠ 0 := fun h0 ↦ hf_ne <| by
        have hsub : Subsingleton M.carrier := Module.finrank_zero_iff.mp h0
        exact hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
          rw [hsub.elim x 0, map_zero]; rfl))
      have hfin_eq : Module.finrank (Ramified 𝕜 r) M.carrier =
          Module.finrank (Ramified 𝕜 r) (ramifiedRankOne r p a c).carrier := by omega
      have : IsIso ((FrobeniusModuleCat.forget _).map f) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
      exact isIso_of_reflects_iso f (FrobeniusModuleCat.forget _)

end RamifiedRankOne

section PureNormalFormClassification

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
local notation "K" => meromorphicGerms 𝕜 0

private theorem exists_rootsOfUnity_zpow_of_pow_mem_zpowers (r : ℕ+) {q p : 𝕜ˣ}
    (hp : p ^ (r : ℕ) = q) {a : ℤ} (hcop : Nat.Coprime a.natAbs (r : ℕ))
    {c₁ c₂ : 𝕜ˣ} (hc : c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∈ Subgroup.zpowers q) :
    ∃ (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ), c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a := by
  obtain ⟨k, hk⟩ := hc
  dsimp only at hk
  let ζ : rootsOfUnity (r : ℕ) 𝕜 :=
    ⟨c₂ * c₁⁻¹ * p ^ (-k), (mem_rootsOfUnity (r : ℕ) _).mpr <| by
      rw [mul_pow, mul_pow, inv_pow, ← zpow_natCast (p ^ (-k)), ← zpow_mul, mul_comm (-k),
        zpow_mul, zpow_natCast, hp, zpow_neg, hk]
      simp [mul_assoc, mul_left_comm]⟩
  have hgcd := coprime_bezout hcop
  refine ⟨ζ ^ Int.gcdA a (r : ℕ), k, ?_⟩
  have hηa : ((ζ ^ Int.gcdA a (r : ℕ) : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = (ζ : 𝕜ˣ) := by
    have hζr : (ζ : 𝕜ˣ) ^ (r : ℕ) = 1 := (mem_rootsOfUnity (r : ℕ) _).mp ζ.property
    calc ((ζ : 𝕜ˣ) ^ Int.gcdA a (r : ℕ)) ^ a
        = (ζ : 𝕜ˣ) ^ (a * Int.gcdA a (r : ℕ)) := by rw [← zpow_mul, mul_comm]
      _ = (ζ : 𝕜ˣ) ^ (a * Int.gcdA a (r : ℕ)) * ((ζ : 𝕜ˣ) ^ (r : ℕ)) ^ Int.gcdB a (r : ℕ) := by
            simp [hζr]
      _ = (ζ : 𝕜ˣ) ^ (a * Int.gcdA a (r : ℕ) + (r : ℤ) * Int.gcdB a (r : ℕ)) := by
            rw [← zpow_natCast (ζ : 𝕜ˣ), ← zpow_mul, ← zpow_add]
      _ = (ζ : 𝕜ˣ) := by rw [← hgcd, zpow_one]
  rw [hηa]; dsimp only [ζ]
  rw [zpow_neg, mul_comm c₂ c₁⁻¹, mul_assoc, mul_left_comm (p ^ k), ← mul_assoc c₁,
    mul_inv_cancel]
  simp

private theorem eq_of_mem_zpowers_of_coprime (r : ℕ+) {q p : 𝕜ˣ} (hp : p ^ (r : ℕ) = q)
    (hq : ¬ IsOfFinOrder q) {a : ℤ} (hcop : Nat.Coprime a.natAbs (r : ℕ))
    {c₁ c₂ : 𝕜ˣ} {η₁ η₂ : rootsOfUnity (r : ℕ) 𝕜}
    (h₁ : c₂ * (c₁ * (η₁ : 𝕜ˣ) ^ a)⁻¹ ∈ Subgroup.zpowers p)
    (h₂ : c₂ * (c₁ * (η₂ : 𝕜ˣ) ^ a)⁻¹ ∈ Subgroup.zpowers p) : η₁ = η₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  dsimp only at hk₁ hk₂
  have hrel : (η₂ : 𝕜ˣ) ^ a * ((η₁ : 𝕜ˣ) ^ a)⁻¹ = p ^ (k₁ - k₂) := by
    rw [zpow_sub, hk₁, hk₂]
    simp only [mul_inv, inv_inv]
    calc (η₂ : 𝕜ˣ) ^ a * ((η₁ : 𝕜ˣ) ^ a)⁻¹
        = (c₂ * c₂⁻¹) * (c₁ * c₁⁻¹) * ((η₂ : 𝕜ˣ) ^ a * ((η₁ : 𝕜ˣ) ^ a)⁻¹) := by simp
      _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have hpowr : q ^ (k₁ - k₂) = 1 := by
    have h1 := congrArg (· ^ (r : ℕ)) hrel
    rw [mul_pow, inv_pow, ← zpow_natCast (p ^ (k₁ - k₂)), ← zpow_mul, mul_comm (k₁ - k₂),
      zpow_mul, zpow_natCast, hp, rootsOfUnity_zpow_pow_eq_one η₁ a,
      rootsOfUnity_zpow_pow_eq_one η₂ a, inv_one, mul_one] at h1
    exact h1.symm
  rw [eq_zero_of_zpow_eq_one hq hpowr, zpow_zero] at hrel
  let δ : 𝕜ˣ := (η₂ : 𝕜ˣ) * (η₁ : 𝕜ˣ)⁻¹
  have hδa : δ ^ a = 1 := by simpa [δ, mul_zpow, inv_zpow] using hrel
  have hδr : δ ^ (r : ℤ) = 1 := by
    rw [zpow_natCast]; dsimp only [δ]
    rw [mul_pow, inv_pow, (mem_rootsOfUnity (r : ℕ) _).mp η₁.property,
      (mem_rootsOfUnity (r : ℕ) _).mp η₂.property, inv_one, mul_one]
  have hδ1 : δ = 1 := calc
    δ = δ ^ (a * Int.gcdA a (r : ℕ) + (r : ℤ) * Int.gcdB a (r : ℕ)) := by
          rw [← coprime_bezout hcop, zpow_one]
    _ = (δ ^ a) ^ Int.gcdA a (r : ℕ) * (δ ^ (r : ℤ)) ^ Int.gcdB a (r : ℕ) := by
          rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by simp [hδa, hδr]
  exact Subtype.ext (eq_of_mul_inv_eq_one hδ1).symm

/-- Hom-space decomposition of `E(r, a₁, c₁) ⟶ E(r, a₂, c₂)` into ramified rank-one Hom spaces
over `Ramified 𝕜 r`. -/
def pureNormalFormHomEquivPi (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (a₁ a₂ : ℤ) (c₁ c₂ : 𝕜ˣ) :
    (pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q r p hp a₂ c₂) ≃+
      ∀ η : rootsOfUnity (r : ℕ) 𝕜,
        ramifiedRankOne r p a₁ (c₁ * (η : 𝕜ˣ) ^ a₁) ⟶ ramifiedRankOne r p a₂ c₂ :=
  let adj := extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp)
  let e := extendScalarsPureNormalFormIso q r p hp a₁ c₁
  let L₁ : rootsOfUnity (r : ℕ) 𝕜 → _ := fun η ↦ ramifiedRankOne r p a₁ (c₁ * (η : 𝕜ˣ) ^ a₁)
  let eqv : _ ≃ (pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q r p hp a₂ c₂) :=
    adj.homEquiv (pureNormalForm q r p hp a₁ c₁) (ramifiedRankOne r p a₂ c₂)
  { toFun := fun f η ↦ biproduct.ι L₁ η ≫ e.inv ≫ eqv.symm f
    invFun := fun g ↦ eqv (e.hom ≫ biproduct.desc g)
    left_inv := fun f ↦ by
      dsimp only
      have hdesc : biproduct.desc (fun η ↦ biproduct.ι L₁ η ≫ e.inv ≫ eqv.symm f) =
          e.inv ≫ eqv.symm f := biproduct.hom_ext' _ _ fun η ↦ biproduct.ι_desc _ η
      rw [hdesc, Iso.hom_inv_id_assoc]
      exact eqv.apply_symm_apply f
    right_inv := fun g ↦ funext fun η ↦ by
      dsimp only; rw [eqv.symm_apply_apply, Iso.inv_hom_id_assoc, biproduct.ι_desc]
    map_add' := fun f g ↦ funext fun η ↦ by
      have hadd : eqv.symm (f + g) = eqv.symm f + eqv.symm g := eqv.injective <| by
        rw [eqv.apply_symm_apply]
        refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m ↦
          (pureNormalFormCarrierEquiv q r p hp a₂ c₂).injective ?_))
        have h1 (φ : (extendScalars (algebraMap K (Ramified 𝕜 r))
            (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a₁ c₁) ⟶
            ramifiedRankOne r p a₂ c₂) :
            pureNormalFormCarrierEquiv q r p hp a₂ c₂ ((eqv φ).hom.f m) =
              φ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) := by
          rw [pureNormalFormCarrierEquiv_apply_eq]
          exact extendRestrictScalarsAdj_homEquiv_apply (algebraMap K (Ramified 𝕜 r))
            (Ramified.algebraMap_comp_rescale 𝕜 r p hp) (pureNormalForm q r p hp a₁ c₁)
            (ramifiedRankOne r p a₂ c₂) φ m
        have hsum_r : ((eqv.symm f + eqv.symm g).hom.f
            ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) : Ramified 𝕜 r) =
            (eqv.symm f).hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) +
            (eqv.symm g).hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) := by
          rw [add_hom_f]; rfl
        rw [h1, hsum_r, add_hom_f,
          show (f.hom.f + g.hom.f) m = f.hom.f m + g.hom.f m from rfl,
          map_add, ← h1 (eqv.symm f), ← h1 (eqv.symm g), eqv.apply_symm_apply, eqv.apply_symm_apply]
        rfl
      -- Match the codomain of `biproduct.ι` with the componentwise addition on the right.
      change biproduct.ι L₁ η ≫ e.inv ≫ eqv.symm (f + g) = _
      rw [hadd, Preadditive.comp_add, Preadditive.comp_add]; rfl }

/-- There are no nonzero morphisms between pure normal forms with different numerator slopes. -/
theorem subsingleton_hom_pureNormalForm_of_ne (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] {a₁ a₂ : ℤ} (ha : a₁ ≠ a₂) (c₁ c₂ : 𝕜ˣ) :
    Subsingleton (pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q r p hp a₂ c₂) :=
  (pureNormalFormHomEquivPi q r p hp a₁ a₂ c₁ c₂).toEquiv.subsingleton_congr.mpr
    ⟨fun f g ↦ funext fun η ↦
      (subsingleton_hom_ramifiedRankOne_of_ne r p ha _ _).elim (f η) (g η)⟩

/-- If `c₂^r * (c₁^r)⁻¹ ∉ ⟨q⟩`, there are no nonzero morphisms between `E(r, a, c₁)` and
`E(r, a, c₂)`. -/
theorem subsingleton_hom_pureNormalForm_of_not_mem_zpowers (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (hc : c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∉ Subgroup.zpowers q) :
    Subsingleton (pureNormalForm q r p hp a c₁ ⟶ pureNormalForm q r p hp a c₂) :=
  (pureNormalFormHomEquivPi q r p hp a a c₁ c₂).toEquiv.subsingleton_congr.mpr
    ⟨fun f g ↦ funext fun η ↦
      (subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers r p a fun ⟨k, hk⟩ ↦ hc ⟨k, by
        have := congrArg (· ^ (r : ℕ)) hk
        rw [← zpow_natCast (p ^ k), ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hp,
          mul_pow, inv_pow, mul_pow, rootsOfUnity_zpow_pow_eq_one η a, mul_one] at this
        exact this⟩).elim (f η) (g η)⟩

/-- For coprime `(a, r)`, two pure normal forms `E(r, a, c₁)` and `E(r, a, c₂)` are isomorphic if
and only if `c₂^r * (c₁^r)⁻¹ ∈ ⟨q⟩`. -/
theorem nonempty_iso_pureNormalForm_iff (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c₁ c₂ : 𝕜ˣ) :
    Nonempty (pureNormalForm q r p hp a c₁ ≅ pureNormalForm q r p hp a c₂) ↔
      c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∈ Subgroup.zpowers q := by
  constructor
  · rintro ⟨e⟩; by_contra hmem
    have h0 : e.hom = 0 :=
      (subsingleton_hom_pureNormalForm_of_not_mem_zpowers q r p hp a hmem).elim e.hom 0
    have hid : (𝟙 (pureNormalForm q r p hp a c₁) : _ ⟶ _) = 0 := by
      rw [← e.hom_inv_id, h0, zero_comp]
    exact (pureNormalFormBasis q r p hp a c₁).ne_zero 0
      (congrArg (fun f ↦ f.hom.f (pureNormalFormBasis q r p hp a c₁ 0)) hid)
  · intro hc
    obtain ⟨η, k, hk⟩ := exists_rootsOfUnity_zpow_of_pow_mem_zpowers r hp hcop hc
    exact ⟨pureNormalFormIsoOfEqMul q r p hp a η k hk⟩

/-- Quotient-group formulation of `nonempty_iso_pureNormalForm_iff`. -/
theorem nonempty_iso_pureNormalForm_iff_quotientGroup (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c₁ c₂ : 𝕜ˣ) :
    Nonempty (pureNormalForm q r p hp a c₁ ≅ pureNormalForm q r p hp a c₂) ↔
      (QuotientGroup.mk (c₁ ^ (r : ℕ)) : 𝕜ˣ ⧸ Subgroup.zpowers q) =
        QuotientGroup.mk (c₂ ^ (r : ℕ)) := by
  rw [nonempty_iso_pureNormalForm_iff q r p hp hcop, QuotientGroup.eq, mul_comm]

/-- When `gcd(a, r) = 1`, `q` has infinite order, and `c₂ = c₁ * p^k * η^a`, morphisms from
`E(r, a, c₁)` to `E(r, a, c₂)` form a one-dimensional space identified with `𝕜`. -/
def pureNormalFormHomEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) :
    (pureNormalForm q r p hp a c₁ ⟶ pureNormalForm q r p hp a c₂) ≃+ 𝕜 := by
  classical
  have hp_inf : ¬ IsOfFinOrder p := fun h ↦ hq (hp ▸ h.pow)
  have hc' : c₂ = c₁ * (η : 𝕜ˣ) ^ a * p ^ k := by rw [hc, mul_right_comm]
  exact (pureNormalFormHomEquivPi q r p hp a a c₁ c₂).trans
    { toFun := fun g ↦ ramifiedRankOneHomEquiv r p hp_inf a k hc' (g η)
      invFun := fun s η' ↦
        if h : η' = η then h ▸ (ramifiedRankOneHomEquiv r p hp_inf a k hc').symm s else 0
      left_inv := fun g ↦ funext fun η' ↦ by
        dsimp only
        by_cases h : η' = η
        · subst h; simp
        · rw [dite_eq_right h]
          exact (subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers r p a fun hmem ↦ h
            (eq_of_mem_zpowers_of_coprime r hp hq hcop hmem
              ⟨k, by rw [hc', mul_inv_cancel_comm]⟩)).elim _ _
      right_inv := fun s ↦ by simp
      map_add' := fun f g ↦ map_add _ (f η) (g η) }

private def biproductEndProj {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {X : C} {ι : Type*} [Finite ι] (L : ι → D) (e : F.obj X ≅ ⨁ L)
    (i₀ : ι) (horth : ∀ i, i ≠ i₀ → Subsingleton (L i₀ ⟶ L i)) :
    End X →+* End (L i₀) where
  toFun f := End.of (biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀)
  map_one' := End.ext <| by
    -- Unfold `End.of` and `1` to the underlying composite morphism.
    change biproduct.ι L i₀ ≫ e.inv ≫ F.map (𝟙 X) ≫ e.hom ≫ biproduct.π L i₀ = 𝟙 (L i₀)
    rw [F.map_id, Category.id_comp, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  map_zero' := End.ext <| by
    -- Unfold `End.of` and `0` to the underlying composite morphism.
    change biproduct.ι L i₀ ≫ e.inv ≫ F.map 0 ≫ e.hom ≫ biproduct.π L i₀ = 0
    rw [F.map_zero, zero_comp, comp_zero, comp_zero]
  map_add' f g := End.ext <| by
    -- Unfold `End.of` and `+` to the underlying composite morphism.
    change biproduct.ι L i₀ ≫ e.inv ≫ F.map (f.asHom + g.asHom) ≫ e.hom ≫ biproduct.π L i₀ =
      (biproduct.ι L i₀ ≫ e.inv ≫ F.map f.asHom ≫ e.hom ≫ biproduct.π L i₀) +
      (biproduct.ι L i₀ ≫ e.inv ≫ F.map g.asHom ≫ e.hom ≫ biproduct.π L i₀)
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
  map_mul' f g := End.ext <| by
    let : Fintype ι := Fintype.ofFinite ι
    let u := e.inv ≫ F.map g.asHom ≫ e.hom
    let v := e.inv ≫ F.map f.asHom ≫ e.hom
    have hcomp : biproduct.ι L i₀ ≫ e.inv ≫ F.map (g.asHom ≫ f.asHom) ≫
        e.hom ≫ biproduct.π L i₀ = biproduct.ι L i₀ ≫ u ≫ v ≫ biproduct.π L i₀ := by
      rw [F.map_comp]
      calc _ = biproduct.ι L i₀ ≫ e.inv ≫ (F.map g.asHom ≫ 𝟙 _ ≫ F.map f.asHom) ≫
            e.hom ≫ biproduct.π L i₀ := by rw [Category.id_comp]
        _ = _ := by rw [← e.hom_inv_id]; simp only [u, v, Category.assoc]
    simp only [End.mul_asHom]
    rw [hcomp]
    conv_lhs =>
      rw [← Category.id_comp v, ← biproduct.total (f := L), Preadditive.sum_comp,
        Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp only [u, v, Category.assoc])
    have hzero : biproduct.ι L i₀ ≫ u ≫ biproduct.π L i = 0 := (horth i hi).elim _ _
    have hzero' : (biproduct.ι L i₀ ≫ u ≫ biproduct.π L i) ≫
        (biproduct.ι L i ≫ v ≫ biproduct.π L i₀) = 0 := by rw [hzero, zero_comp]
    simpa only [Category.assoc] using hzero'

private def endPureNormalFormProj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) :
    End (pureNormalForm q r p hp a c) →+*
      End (ramifiedRankOne r p a (c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a)) :=
  biproductEndProj
    (extendScalars (algebraMap K (Ramified 𝕜 r)) (Ramified.algebraMap_comp_rescale 𝕜 r p hp))
    (fun η : rootsOfUnity (r : ℕ) 𝕜 ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a))
    (extendScalarsPureNormalFormIso q r p hp a c) 1 fun η hη ↦
      subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers r p a fun hmem ↦
        hη (eq_of_mem_zpowers_of_coprime r hp hq hcop (c₁ := c) (c₂ := c * (η : 𝕜ˣ) ^ a)
          (η₁ := 1) (η₂ := η) hmem ⟨0, by simp⟩).symm

private theorem endPureNormalFormProj_eq (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ)
    (f : End (pureNormalForm q r p hp a c)) :
    (endPureNormalFormProj q r p hp hq hcop c f).asHom ≫
      (eqToIso (congrArg (ramifiedRankOne r p a)
        (by simp : c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = c))).hom =
      pureNormalFormHomEquivPi q r p hp a a c c f.asHom 1 := by
  let F := extendScalars (algebraMap K (Ramified 𝕜 r)) (Ramified.algebraMap_comp_rescale 𝕜 r p hp)
  let adj := extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp)
  let e := extendScalarsPureNormalFormIso q r p hp a c
  let L : rootsOfUnity (r : ℕ) 𝕜 → _ := fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
  let eqv : _ ≃ (pureNormalForm q r p hp a c ⟶ pureNormalForm q r p hp a c) :=
    adj.homEquiv (pureNormalForm q r p hp a c) (ramifiedRankOne r p a c)
  have h1 : c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = c := by simp
  let iso1 : L 1 ≅ ramifiedRankOne r p a c := eqToIso (congrArg (ramifiedRankOne r p a) h1)
  have hcomp_eq : ∀ {c₁ c₂ : 𝕜ˣ} (h : c₁ = c₂) (x)
      (g : F.obj (pureNormalForm q r p hp a c) ⟶ ramifiedRankOne r p a c₁),
      ((g ≫ (eqToIso (congrArg (ramifiedRankOne r p a) h)).hom).hom.f x : Ramified 𝕜 r) =
        (g.hom.f x : Ramified 𝕜 r) := by rintro _ _ rfl _ _; simp
  have hε : e.hom ≫ biproduct.π L 1 ≫ iso1.hom = eqv.symm (𝟙 _) := by
    rw [← Category.assoc, extendScalarsPureNormalFormIso_hom_π]
    refine hom_ext (ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_)
    have h1_rhs : ((eqv.symm (𝟙 _)).hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) : Ramified 𝕜 r) =
        pureNormalFormCarrierEquiv q r p hp a c m :=
      (extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp) (pureNormalForm q r p hp a c)
        (ramifiedRankOne r p a c) (𝟙 _) m).trans (by
          rw [id_hom_f, pureNormalFormCarrierEquiv_apply_eq]; rfl)
    refine (hcomp_eq h1 _ _).trans <|
      (extendScalarsPureNormalFormProj_apply_one_tmul q r p hp a c 1 m).trans ?_
    rw [inv_one, map_one]
    exact h1_rhs.symm
  have hfac : F.map f.asHom ≫ e.hom ≫ biproduct.π L 1 ≫ iso1.hom = eqv.symm f.asHom := by
    rw [hε]
    exact (adj.homEquiv_naturality_left_symm f.asHom (𝟙 _)).symm.trans
      (congrArg eqv.symm (Category.comp_id f.asHom))
  have := congrArg (fun g ↦ biproduct.ι L 1 ≫ e.inv ≫ g) hfac
  dsimp only [endPureNormalFormProj, biproductEndProj, pureNormalFormHomEquivPi,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  simpa only [Category.assoc] using this

/-- When `gcd(a, r) = 1` and `q` has infinite order, the endomorphism ring of `E(r, a, c)` is
isomorphic to `𝕜`. -/
def endPureNormalFormRingEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) :
    End (pureNormalForm q r p hp a c) ≃+* 𝕜 :=
  let hp_inf : ¬ IsOfFinOrder p := fun h ↦ hq (hp ▸ h.pow)
  let L1 := ramifiedRankOne r p a (c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a)
  let iso1 : L1 ≅ ramifiedRankOne r p a c :=
    eqToIso (congrArg (ramifiedRankOne r p a) (by simp))
  let conj1 : End L1 ≃+* End (ramifiedRankOne r p a c) :=
    { toFun := fun g ↦ End.of (iso1.inv ≫ g.asHom ≫ iso1.hom)
      invFun := fun g ↦ End.of (iso1.hom ≫ g.asHom ≫ iso1.inv)
      left_inv := fun g ↦ End.ext (by simp [Category.assoc])
      right_inv := fun g ↦ End.ext (by simp [Category.assoc])
      map_add' := fun f g ↦ End.ext (by simp [Preadditive.comp_add, Preadditive.add_comp])
      map_mul' := fun f g ↦ End.ext (by simp [Category.assoc]) }
  let proj := endPureNormalFormProj q r p hp hq hcop c
  let rEnd : End L1 ≃+* 𝕜 := conj1.trans (endRamifiedRankOneRingEquiv r p hp_inf a c)
  let eHom := pureNormalFormHomEquiv q r p hp hq hcop 1 0 (by simp)
  have hval (f : End (pureNormalForm q r p hp a c)) : rEnd (proj f) = eHom f.asHom := by
    have hproj := endPureNormalFormProj_eq q r p hp hq hcop c f
    have hiso_val : ∀ {c₁ c₂ : 𝕜ˣ} (h : c₁ = c₂)
        (g : ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂),
        rroHomVal ((eqToIso (congrArg (ramifiedRankOne r p a) h)).inv ≫ g) = rroHomVal g := by
      rintro _ _ rfl g; simp
    -- Expose the degree-0 Laurent coefficient formula for both `rEnd` and `eHom`.
    change (laurentSeries (0 : 𝕜) (Ramified.ringEquivGerm 𝕜 r
        (rroHomVal (iso1.inv ≫ (proj f).asHom ≫ iso1.hom)))).coeff 0 =
      (laurentSeries (0 : 𝕜) (Ramified.ringEquivGerm 𝕜 r
        (rroHomVal (pureNormalFormHomEquivPi q r p hp a a c c f.asHom 1)))).coeff 0
    rw [hiso_val (by simp : c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = c) _, hproj]
  { toFun := fun f ↦ rEnd (proj f)
    invFun := fun s ↦ End.of (eHom.symm s)
    map_add' := fun f g ↦ by rw [map_add, map_add]
    map_mul' := fun f g ↦ by rw [map_mul, map_mul]
    left_inv := fun f ↦ by dsimp only; rw [hval f, eHom.symm_apply_apply]
    right_inv := fun s ↦ by dsimp only; rw [hval (End.of (eHom.symm s)), eHom.apply_symm_apply] }

private theorem extendScalars_map_comp_proj_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (a : ℤ) (c : 𝕜ˣ)
    {M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)}
    (f : M ⟶ pureNormalForm q r p hp a c) (β : rootsOfUnity (r : ℕ) 𝕜) (m : M.carrier) :
    (((extendScalars (algebraMap K (Ramified 𝕜 r))
          (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).map f ≫
        (extendScalarsPureNormalFormIso q r p hp a c).hom) ≫
      biproduct.π (fun η : rootsOfUnity (r : ℕ) 𝕜 ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a))
        β).hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) =
      Ramified.kummer 𝕜 r β⁻¹ (pureNormalFormCarrierEquiv q r p hp a c (f.hom.f m)) := by
  let F := extendScalars (algebraMap K (Ramified 𝕜 r)) (Ramified.algebraMap_comp_rescale 𝕜 r p hp)
  rw [Category.assoc, extendScalarsPureNormalFormIso_hom_π, comp_hom_f]
  have hcomp : ((F.map f).hom.f ≫ (extendScalarsPureNormalFormProj q r p hp a c β).hom.f)
      ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) =
      (extendScalarsPureNormalFormProj q r p hp a c β).hom.f
        ((F.map f).hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m)) := rfl
  rw [hcomp, extendScalars_map_hom_f_tmul]
  exact extendScalarsPureNormalFormProj_apply_one_tmul q r p hp a c β (f.hom.f m)

/-- For coprime `(a, r)` and infinite-order `q`, the pure normal form `E(r, a, c)` is simple. -/
theorem simple_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) :
    Simple (pureNormalForm q r p hp a c) := by
  let E := pureNormalForm q r p hp a c
  let F := extendScalars (algebraMap K (Ramified 𝕜 r)) (Ramified.algebraMap_comp_rescale 𝕜 r p hp)
  let e := extendScalarsPureNormalFormIso q r p hp a c
  let L : rootsOfUnity (r : ℕ) 𝕜 → _ := fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
  have : ∀ η, Simple (L η) := fun η ↦ simple_ramifiedRankOne r p a _
  have hL_orth : ∀ η₁ η₂ : rootsOfUnity (r : ℕ) 𝕜, η₁ ≠ η₂ → Subsingleton (L η₁ ⟶ L η₂) :=
    fun η₁ η₂ hne ↦ subsingleton_hom_ramifiedRankOne_of_not_mem_zpowers r p a fun hmem ↦
      hne (eq_of_mem_zpowers_of_coprime r hp hq hcop ⟨0, by simp⟩ hmem).symm
  have : PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap K (Ramified 𝕜 r))) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  refine ⟨fun {M} f _ ↦ ⟨fun _ h0 ↦ ?_, fun hf_ne ↦ ?_⟩⟩
  · have hid : (𝟙 E : E ⟶ E) = 0 := by
      have := congrArg (inv f ≫ ·) h0; rwa [IsIso.inv_hom_id, comp_zero] at this
    exact (pureNormalFormBasis q r p hp a c).ne_zero 0
      (congrArg (fun g : E ⟶ E ↦ g.hom.f (pureNormalFormBasis q r p hp a c 0)) hid)
  · have hg_ne : F.map f ≫ e.hom ≠ 0 := fun h0 ↦ hf_ne <| F.map_injective <| by
      have h1 : (F.map f ≫ e.hom) ≫ e.inv = 0 := by rw [h0, zero_comp]
      rw [Category.assoc, e.hom_inv_id, Category.comp_id] at h1
      exact h1.trans (Functor.map_zero F M E).symm
    obtain ⟨η₀, hη₀⟩ : ∃ η₀ : rootsOfUnity (r : ℕ) 𝕜,
        (F.map f ≫ e.hom) ≫ biproduct.π L η₀ ≠ 0 := by
      by_contra! hall; exact hg_ne (biproduct.hom_ext _ _ fun η ↦ by simpa using hall η)
    have hall_ne : ∀ η, (F.map f ≫ e.hom) ≫ biproduct.π L η ≠ 0 := fun η hη ↦ hη₀ <|
      hom_ext (ModuleCat.ExtendScalars.hom_ext fun m ↦ by
        have hη_m : Ramified.kummer 𝕜 r η⁻¹
            (pureNormalFormCarrierEquiv q r p hp a c (f.hom.f m)) = 0 :=
          (extendScalars_map_comp_proj_one_tmul q r p hp a c f η m).symm.trans (by rw [hη]; rfl)
        have h0_m := (Ramified.kummer 𝕜 r η⁻¹).injective (hη_m.trans (map_zero _).symm)
        -- Match the `ModuleCat.extendScalars` domain exposed by `hom_ext` with `(F.obj M).carrier`.
        change ((F.map f ≫ e.hom) ≫ biproduct.π L η₀).hom.f
            ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) = 0
        rw [extendScalars_map_comp_proj_one_tmul, h0_m, map_zero]; rfl)
    have : Epi (F.map f ≫ e.hom) := epi_of_forall_comp_π_ne_zero L hL_orth _ hall_ne
    have : IsIso (F.map f ≫ e.hom) := isIso_of_mono_of_epi _
    have : IsIso (F.map f) := by
      rw [show F.map f = (F.map f ≫ e.hom) ≫ e.inv by
        rw [Category.assoc, e.hom_inv_id, Category.comp_id]]
      infer_instance
    exact isIso_of_reflects_iso f F

/-- **Krull–Schmidt uniqueness for pure normal forms.** If `q` has infinite order and every slope
`aᵢ / r` is in lowest terms, then two finite direct sums of pure normal forms `E(r, aᵢ, cᵢ)` are
isomorphic only if their summands match up to permutation with the same `aᵢ` and the same class
of `cᵢ^r` in `𝕜ˣ ⧸ ⟨q⟩`. -/
theorem exists_equiv_iso_of_biproduct_iso_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)]
    (hq : ¬ IsOfFinOrder q) {ι κ : Type*} [Finite ι] [Finite κ]
    (a₁ : ι → ℤ) (a₂ : κ → ℤ) (c₁ : ι → 𝕜ˣ) (c₂ : κ → 𝕜ˣ)
    (hcop₁ : ∀ i, Nat.Coprime (a₁ i).natAbs (r : ℕ))
    (hcop₂ : ∀ j, Nat.Coprime (a₂ j).natAbs (r : ℕ))
    (e : (⨁ fun i ↦ pureNormalForm q r p hp (a₁ i) (c₁ i)) ≅
      (⨁ fun j ↦ pureNormalForm q r p hp (a₂ j) (c₂ j))) :
    ∃ σ : ι ≃ κ, ∀ i, a₁ i = a₂ (σ i) ∧
      (c₂ (σ i)) ^ (r : ℕ) * (c₁ i ^ (r : ℕ))⁻¹ ∈ Subgroup.zpowers q := by
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (fun i ↦ pureNormalForm q r p hp (a₁ i) (c₁ i))
    (fun j ↦ pureNormalForm q r p hp (a₂ j) (c₂ j))
    (fun i ↦ (endPureNormalFormRingEquiv q r p hp hq (hcop₁ i) (c₁ i)).symm.isLocalRing)
    (fun j ↦ (endPureNormalFormRingEquiv q r p hp hq (hcop₂ j) (c₂ j)).symm.isLocalRing) e
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨ei⟩ := hσ i
  have ha : a₁ i = a₂ (σ i) := by
    by_contra hne
    have h0 : ei.hom = 0 :=
      (subsingleton_hom_pureNormalForm_of_ne q r p hp hne (c₁ i) (c₂ (σ i))).elim ei.hom 0
    have hid : (𝟙 (pureNormalForm q r p hp (a₁ i) (c₁ i)) : _ ⟶ _) = 0 := by
      rw [← ei.hom_inv_id, h0, zero_comp]
    exact (pureNormalFormBasis q r p hp (a₁ i) (c₁ i)).ne_zero 0
      (congrArg (fun g ↦ g.hom.f (pureNormalFormBasis q r p hp (a₁ i) (c₁ i) 0)) hid)
  exact ⟨ha, (nonempty_iso_pureNormalForm_iff q r p hp (hcop₁ i) (c₁ i) (c₂ (σ i))).mp
    ⟨ei ≪≫ eqToIso (by rw [ha])⟩⟩

end PureNormalFormClassification

end TauCeti.meromorphicGerms
