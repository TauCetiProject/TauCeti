/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Basic
import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Iterate
public import Mathlib.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Linear.Biproduct
import Mathlib.Algebra.Category.ModuleCat.Simple
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Preadditive.BiproductEnd
import TauCeti.RingTheory.RootsOfUnity.ZPowers
import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Classification of pure q-difference normal forms

This file classifies the ramified rank-one models `ramifiedRankOne r p a c` and the pure
rational-slope normal forms `E(r, a, c)` constructed in `PureNormalForm.Basic`.

For pure normal forms over a complete coefficient field, neither the Hom vanishing
tests nor the isomorphism criterion for coprime `(a, r)` requires splitting of roots
of unity or infinite order of `q`. For ranks `r` and `s`, both systems return to their
respective basis lines after `r * s` steps. Comparing orders in a nonzero matrix entry
forces the two slopes to agree. For equal ranks, `r` steps suffice, and any nonzero
Laurent coefficient then detects the class of `c^r` modulo powers of `q`.

## Main results

* `TauCeti.meromorphicGerms.subsingleton_hom_ramifiedRankOne_of_ne`,
  `TauCeti.meromorphicGerms.subsingleton_hom_ramifiedRankOne_of_notMem_zpowers`,
  `TauCeti.meromorphicGerms.nonempty_iso_ramifiedRankOne_iff`,
  `TauCeti.meromorphicGerms.ramifiedRankOneHomAddEquiv`,
  `TauCeti.meromorphicGerms.endRamifiedRankOneRingEquiv`, and
  `TauCeti.meromorphicGerms.simple_ramifiedRankOne`: Hom, End, isomorphism, and simplicity theory
  for the rank-one ramified models.
* `TauCeti.meromorphicGerms.subsingleton_hom_pureNormalForm_of_slope_ne`: every morphism
  vanishes when `a₁/r ≠ a₂/s`, allowing different ranks and different roots of `q`.
* `TauCeti.meromorphicGerms.subsingleton_hom_pureNormalForm_of_ne` and
  `TauCeti.meromorphicGerms.subsingleton_hom_pureNormalForm_of_notMem_zpowers`:
  for fixed rank, Hom vanishes for different exponents or different classes of
  `c^r mod q^ℤ`, without a coprimality assumption.
* `TauCeti.meromorphicGerms.nonempty_iso_pureNormalForm_iff` and
  `TauCeti.meromorphicGerms.nonempty_iso_pureNormalForm_iff_quotientGroup`:
  for fixed `a` and `r` with `gcd(a, r) = 1`, the class of `c^r mod q^ℤ`
  classifies `E(r, a, c)` up to isomorphism.
* `TauCeti.meromorphicGerms.pureNormalFormHomAddEquivPi`: if the `r`-th roots of
  unity split, Hom decomposes into rank-one Hom groups indexed by those roots.
* `TauCeti.meromorphicGerms.pureNormalFormHomAddEquiv` and
  `TauCeti.meromorphicGerms.endPureNormalFormRingEquiv`: if `gcd(a, r) = 1`,
  `q` has infinite order and the `r`-th roots of unity split, an explicit parameter
  identification gives `Hom ≃+ 𝕜`, and `End ≃+* 𝕜`.
* `exists_equiv_eq_and_mem_zpowers_of_biproduct_pureNormalForm_iso`:
  Krull–Schmidt uniqueness for finite direct sums with infinite-order `q`, a common
  choice of root of `q` for each rank, and coprimality and splitting for every summand.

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
  exact (Dual.apply_one_mul_eq g x).symm.trans (mul_comm _ _)

private theorem rroHom_ext {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ : ℤ} {c₁ c₂ : 𝕜ˣ}
    {f g : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂}
    (h : rroHomVal f = rroHomVal g) : f = g :=
  hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring h))

@[simp] private theorem rroHomVal_add {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ : ℤ} {c₁ c₂ : 𝕜ˣ}
    (f g : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂) :
    rroHomVal (f + g) = rroHomVal f + rroHomVal g := by
  rw [rroHomVal, add_hom_f]
  -- The carrier of the rank-one module is definitionally the ramified coefficient ring.
  rfl

@[simp] private theorem rro_comp_val {r : ℕ+} {p : 𝕜ˣ} {a₁ a₂ a₃ : ℤ} {c₁ c₂ c₃ : 𝕜ˣ}
    (f : ramifiedRankOne r p a₁ c₁ ⟶ ramifiedRankOne r p a₂ c₂)
    (g : ramifiedRankOne r p a₂ c₂ ⟶ ramifiedRankOne r p a₃ c₃) :
    rroHomVal (f ≫ g) = rroHomVal f * rroHomVal g := by
  have h : (f ≫ g).hom.f (1 : Ramified 𝕜 r) = g.hom.f (rroHomVal f) := by
    rw [comp_hom_f]
    exact ModuleCat.comp_apply f.hom.f g.hom.f (1 : Ramified 𝕜 r)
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
theorem subsingleton_hom_ramifiedRankOne_of_notMem_zpowers (r : ℕ+) (p : 𝕜ˣ) (a : ℤ)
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
    exact coeff_eq_zero_of_rescale_eq_smul heq fun h ↦ hc ⟨k, Units.ext h⟩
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
    simp only [inv_zpow]
    field_simp [hp_ne]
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

/-- Multiplication by `Ramified.parameter 𝕜 r ^ k` gives an isomorphism
`ramifiedRankOne r p a c₁ ≅ ramifiedRankOne r p a c₂` when `c₂ = c₁ * p^k`. -/
def ramifiedRankOneIsoOfEqMul (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (k : ℤ)
    (hc : c₂ = c₁ * p ^ k) :
    ramifiedRankOne r p a c₁ ≅ ramifiedRankOne r p a c₂ :=
  isoMkOfFrobenius
    (LinearEquiv.smulOfNeZero _ _ (Ramified.parameter 𝕜 r ^ k)
      (zpow_ne_zero _ (Ramified.parameter_ne_zero 𝕜 r))).toModuleIso fun x ↦ by
    have h := rroMulHom_frobenius r p a k hc 1 x
    simp only [map_one, one_mul] at h
    exact h

@[simp] theorem ramifiedRankOneIsoOfEqMul_hom_hom_f (r : ℕ+) (p : 𝕜ˣ) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) (x : Ramified 𝕜 r) :
    (ramifiedRankOneIsoOfEqMul r p a k hc).hom.hom.f x = x * Ramified.parameter 𝕜 r ^ k := by
  -- The isomorphism acts on the ramified ring, definitionally the rank-one carrier.
  erw [ramifiedRankOneIsoOfEqMul, isoMkOfFrobenius_hom_hom_f, mul_comm]
  rfl

@[simp] theorem ramifiedRankOneIsoOfEqMul_inv_hom_f (r : ℕ+) (p : 𝕜ˣ) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) (x : Ramified 𝕜 r) :
    (ramifiedRankOneIsoOfEqMul r p a k hc).inv.hom.f x = x * Ramified.parameter 𝕜 r ^ (-k) := by
  -- The inverse has the same underlying carrier identification.
  erw [ramifiedRankOneIsoOfEqMul, isoMkOfFrobenius_inv_hom_f, zpow_neg, mul_comm]
  rfl

/-- Every ramified rank-one module is simple. -/
instance simple_ramifiedRankOne (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) :
    Simple (ramifiedRankOne r p a c) := by
  have : Simple ((FrobeniusModuleCat.forget _).obj (ramifiedRankOne r p a c)) :=
    simple_of_finrank_eq_one (k := Ramified 𝕜 r) (Module.finrank_self _)
  exact (FrobeniusModuleCat.forget _).simple_of_simple_obj _

/-- Two ramified rank-one modules are isomorphic if and only if they have the same slope `a` and
their constants differ by an integral power of `p`. -/
theorem nonempty_iso_ramifiedRankOne_iff (r : ℕ+) (p : 𝕜ˣ) (a₁ a₂ : ℤ) (c₁ c₂ : 𝕜ˣ) :
    Nonempty (ramifiedRankOne r p a₁ c₁ ≅ ramifiedRankOne r p a₂ c₂) ↔
      a₁ = a₂ ∧ c₂ * c₁⁻¹ ∈ Subgroup.zpowers p := by
  constructor
  · rintro ⟨e⟩
    have hne : e.hom ≠ 0 := fun h ↦ Simple.not_isZero _ (IsZero.of_mono_eq_zero e.hom h)
    have ha : a₁ = a₂ := by
      by_contra h
      exact hne ((subsingleton_hom_ramifiedRankOne_of_ne r p h c₁ c₂).elim e.hom 0)
    subst ha
    refine ⟨rfl, ?_⟩
    by_contra hmem
    exact hne ((subsingleton_hom_ramifiedRankOne_of_notMem_zpowers r p a₁ hmem).elim e.hom 0)
  · rintro ⟨rfl, ⟨k, hk⟩⟩
    exact ⟨ramifiedRankOneIsoOfEqMul r p a₁ k (by rw [show p ^ k = c₂ * c₁⁻¹ from hk]; simp)⟩

/-- When `p` has infinite order and `c₂ = c₁ * p^k`, morphisms from `ramifiedRankOne r p a c₁`
to `ramifiedRankOne r p a c₂` are identified with `𝕜` via the degree-`k` Laurent coefficient. -/
def ramifiedRankOneHomAddEquiv (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ)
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
      by_cases hmk : m = k
      · subst hmk
        simp [s, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, laurentSeries_coordinate_zpow]
      · rw [coeff_eq_zero_of_rescale_eq_smul (k := m) heq
          (fun h ↦ hmk (injective_zpow_iff_not_isOfFinOrder.mpr hp (Units.ext h)))]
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
    rw [rroHomVal_add, map_add, map_add, HahnSeries.coeff_add]

@[simp] theorem ramifiedRankOneHomAddEquiv_apply (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p)
    (a : ℤ) {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k)
    (f : ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂) :
    ramifiedRankOneHomAddEquiv r p hp a k hc f =
      (laurentSeries (0 : 𝕜) (Ramified.ringEquivGerm 𝕜 r (f.hom.f (1 : Ramified 𝕜 r)))).coeff k :=
  (rfl)

private theorem rroHomVal_homEquiv_symm (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) (s : 𝕜) :
    rroHomVal ((ramifiedRankOneHomAddEquiv r p hp a k hc).symm s) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k :=
  rroHomVal_rroMulHom r p a k hc s

@[simp]
theorem ramifiedRankOneHomAddEquiv_symm_hom_f (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (k : ℤ) (hc : c₂ = c₁ * p ^ k) (s : 𝕜) (x : Ramified 𝕜 r) :
    ((ramifiedRankOneHomAddEquiv r p hp a k hc).symm s).hom.f x =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k * x :=
  (rroHom_apply _ x).trans (by rw [rroHomVal_homEquiv_symm, mul_comm])

/-- When `p` has infinite order, the endomorphism ring of `ramifiedRankOne r p a c` is isomorphic
to `𝕜`. -/
def endRamifiedRankOneRingEquiv (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p) (a : ℤ) (c : 𝕜ˣ) :
    End (ramifiedRankOne r p a c) ≃+* 𝕜 :=
  let hc : c = c * p ^ (0 : ℤ) := by simp
  let e := ramifiedRankOneHomAddEquiv r p hp a 0 hc
  AddEquiv.toRingEquiv (End.addEquiv.trans e) fun f g ↦ by
      -- The composite additive equivalence first forgets the End wrapper.
      change e (f * g).asHom = e f.asHom * e g.asHom
      have hmul : (f * g).asHom = e.symm (e f.asHom * e g.asHom) := by
        refine rroHom_ext ?_
        have hfg : (f * g).asHom = e.symm (e g.asHom) ≫ e.symm (e f.asHom) := by
          rw [End.mul_asHom, e.symm_apply_apply, e.symm_apply_apply]
        have hval (s : 𝕜) :
            rroHomVal (e.symm s) = algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) := by
          simpa using rroHomVal_homEquiv_symm r p hp a 0 hc s
        rw [hfg, rro_comp_val, hval, hval, hval, map_mul, map_mul, mul_comm]
      rw [hmul, e.apply_symm_apply]

@[simp] theorem endRamifiedRankOneRingEquiv_apply (r : ℕ+) (p : 𝕜ˣ) (hp : ¬ IsOfFinOrder p)
    (a : ℤ) (c : 𝕜ˣ) (f : End (ramifiedRankOne r p a c)) :
    endRamifiedRankOneRingEquiv r p hp a c f =
      ramifiedRankOneHomAddEquiv r p hp a 0 (by simp : c = c * p ^ (0 : ℤ)) f.asHom := (rfl)

@[simp] theorem endRamifiedRankOneRingEquiv_symm_apply_asHom (r : ℕ+) (p : 𝕜ˣ)
    (hp : ¬ IsOfFinOrder p) (a : ℤ) (c : 𝕜ˣ) (s : 𝕜) :
    ((endRamifiedRankOneRingEquiv r p hp a c).symm s).asHom =
      (ramifiedRankOneHomAddEquiv r p hp a 0 (by simp : c = c * p ^ (0 : ℤ))).symm s := (rfl)

end RamifiedRankOne

section PureNormalFormClassification

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
local notation "K" => meromorphicGerms 𝕜 0

/-- Hom-space decomposition of `E(r, a₁, c₁) ⟶ E(r, a₂, c₂)` into ramified rank-one Hom spaces
over `Ramified 𝕜 r`. -/
def pureNormalFormHomAddEquivPi (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (a₁ a₂ : ℤ) (c₁ c₂ : 𝕜ˣ) :
    (pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q r p hp a₂ c₂) ≃+
      ∀ η : rootsOfUnity (r : ℕ) 𝕜,
        ramifiedRankOne r p a₁ (c₁ * (η : 𝕜ˣ) ^ a₁) ⟶ ramifiedRankOne r p a₂ c₂ :=
  let adj := extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp)
  let e := extendScalarsPureNormalFormIso q r p hp a₁ c₁
  let L₁ : rootsOfUnity (r : ℕ) 𝕜 → _ := fun η ↦ ramifiedRankOne r p a₁ (c₁ * (η : 𝕜ˣ) ^ a₁)
  (adj.homAddEquiv (pureNormalForm q r p hp a₁ c₁) (ramifiedRankOne r p a₂ c₂)).symm.trans
    ((Linear.homCongr ℤ e (Iso.refl _)).toAddEquiv.trans
      (TauCeti.homBiproductLinearEquiv ℤ L₁ _).toAddEquiv)

@[simp] theorem pureNormalFormHomAddEquivPi_apply
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (a₁ a₂ : ℤ) (c₁ c₂ : 𝕜ˣ)
    (f : pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q r p hp a₂ c₂)
    (η : rootsOfUnity (r : ℕ) 𝕜) :
    pureNormalFormHomAddEquivPi q r p hp a₁ a₂ c₁ c₂ f η =
      biproduct.ι (fun ζ : rootsOfUnity (r : ℕ) 𝕜 ↦
        ramifiedRankOne r p a₁ (c₁ * (ζ : 𝕜ˣ) ^ a₁)) η ≫
      (extendScalarsPureNormalFormIso q r p hp a₁ c₁).inv ≫
      ((extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv
        (pureNormalForm q r p hp a₁ c₁) (ramifiedRankOne r p a₂ c₂)).symm f := by
  unfold pureNormalFormHomAddEquivPi
  dsimp only
  -- The Frobenius module hom type uses the induced category instance.
  erw [AddEquiv.trans_apply, AddEquiv.trans_apply]
  simp only [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    homBiproductLinearEquiv_apply]
  -- The linear hom equivalence uses the underlying module category.
  erw [Linear.homCongr_apply, Adjunction.homAddEquiv_symm_apply, Iso.refl_hom, Category.comp_id]

@[simp] theorem pureNormalFormHomAddEquivPi_symm_apply
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (a₁ a₂ : ℤ) (c₁ c₂ : 𝕜ˣ)
    (g : ∀ η : rootsOfUnity (r : ℕ) 𝕜,
      ramifiedRankOne r p a₁ (c₁ * (η : 𝕜ˣ) ^ a₁) ⟶ ramifiedRankOne r p a₂ c₂) :
    (pureNormalFormHomAddEquivPi q r p hp a₁ a₂ c₁ c₂).symm g =
      ((extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv
        (pureNormalForm q r p hp a₁ c₁) (ramifiedRankOne r p a₂ c₂))
        ((extendScalarsPureNormalFormIso q r p hp a₁ c₁).hom ≫ biproduct.desc g) := by
  unfold pureNormalFormHomAddEquivPi
  dsimp only
  -- The Frobenius module hom type uses the induced category instance.
  erw [AddEquiv.symm_trans_apply, AddEquiv.symm_trans_apply]
  simp only [← LinearEquiv.coe_toAddEquiv_symm, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, homBiproductLinearEquiv_symm_apply]
  -- The Frobenius module hom type uses the induced category instance.
  erw [AddEquiv.symm_symm, Adjunction.homAddEquiv_apply, Linear.homCongr_symm_apply,
    Category.comp_id]

section Return
open Matrix
variable (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
local notation "E" => pureNormalForm q r p hp
local notation "b" => pureNormalFormBasis q r p hp

variable [CompleteSpace 𝕜]

private theorem pureNormalForm_return_entry (s : ℕ+) (t : 𝕜ˣ) (ht : t ^ (s : ℕ) = q)
    (k l : ℕ) (hkl : (r : ℕ) * k = (s : ℕ) * l) (a a' : ℤ) (c d : 𝕜ˣ)
    (f : E a c ⟶ pureNormalForm q s t ht a' d) (i : Fin s) (j : Fin r) :
    let X := (homEquivMatrix (b a c) (pureNormalFormBasis q s t ht a' d) f).val
    coordinate (0 : 𝕜) ^ ((l : ℤ) * a') *
        ((pureNormalFormIterateCoeff t d a' (s * l) i : 𝕜) • rescale (q ^ (r * k : ℕ)) (X i j)) =
      coordinate (0 : 𝕜) ^ ((k : ℤ) * a) *
        ((pureNormalFormIterateCoeff p c a (r * k) j : 𝕜) • X i j) := by
  intro X
  let D := pureNormalForm q s t ht a' d
  let e := pureNormalFormBasis q s t ht a' d
  have hh : ((D.systemMatrix e)⁻¹).val * X.map (rescale q).toRingEquiv.toRingHom =
      X * (((E a c).systemMatrix (b a c))⁻¹).val := by
    rw [coe_systemMatrix_inv_eq_toMatrix, coe_systemMatrix_inv_eq_toMatrix]
    dsimp only [X]
    rw [homEquivMatrix_apply]
    exact ((LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq
      (Φ := (E a c).frobenius) (Ψ := D.frobenius) (e := b a c) (f := e) f.hom.f.hom).mp
      (map_frobenius f)).symm
  have he := RingHom.twistedNorm_mul_map_iterate _ hh ((r : ℕ) * k)
  have hd := twistedNorm_pureNormalForm q s t ht a' d l
  rw [← hkl] at hd
  dsimp only [D, e] at he
  rw [hd, twistedNorm_pureNormalForm, Matrix.smul_mul, Matrix.mul_smul, hkl] at he
  have hij := congrArg (fun Z ↦ Z i j) he
  simp only [Matrix.smul_apply, smul_eq_mul, diagonal_map (map_zero _), diagonal_mul,
    mul_diagonal, Matrix.map_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv] at hij
  rw [map_pow, AlgEquiv.coe_pow, Algebra.smul_def, Algebra.smul_def,
    mul_comm (algebraMap 𝕜 K _) (X i j)]
  rw [hkl]
  exact hij

end Return

/-- There are no nonzero morphisms between pure normal forms of distinct rational slopes,
even when the two ranks and chosen roots of the dilation differ. -/
theorem subsingleton_hom_pureNormalForm_of_slope_ne (q : 𝕜ˣ) (r s : ℕ+) (p t : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (ht : t ^ (s : ℕ) = q) [CompleteSpace 𝕜]
    {a₁ a₂ : ℤ} (ha : (s : ℤ) * a₁ ≠ (r : ℤ) * a₂) (c₁ c₂ : 𝕜ˣ) :
    Subsingleton (pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q s t ht a₂ c₂) := by
  let e := homEquivMatrix (pureNormalFormBasis q r p hp a₁ c₁) (pureNormalFormBasis q s t ht a₂ c₂)
  have he (f : pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q s t ht a₂ c₂) :
      (e f).val = 0 := by
    ext i j : 1
    rw [Matrix.zero_apply]
    have h := congrArg order
      (pureNormalForm_return_entry q r p hp s t ht s r (Nat.mul_comm _ _) a₁ a₂ c₁ c₂
        f i j)
    rw [order_mul, order_mul, order_coordinate_zpow, order_coordinate_zpow,
      order_smul_of_ne_zero (Units.ne_zero _), order_smul_of_ne_zero (Units.ne_zero _),
      order_rescale] at h
    cases hz : order ((e f).val i j) with
    | top => exact (order_eq_top_iff _).mp hz
    | coe k => rw [hz] at h; norm_cast at h; omega
  exact ⟨fun f g ↦ e.injective (Subtype.ext ((he f).trans (he g).symm))⟩

/-- There are no nonzero morphisms between pure normal forms with different numerator slopes. -/
theorem subsingleton_hom_pureNormalForm_of_ne (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] {a₁ a₂ : ℤ} (ha : a₁ ≠ a₂) (c₁ c₂ : 𝕜ˣ) :
    Subsingleton (pureNormalForm q r p hp a₁ c₁ ⟶ pureNormalForm q r p hp a₂ c₂) :=
  subsingleton_hom_pureNormalForm_of_slope_ne q r r p p hp hp
    (fun h ↦ ha (mul_left_cancel₀ (by positivity : (r : ℤ) ≠ 0) h)) c₁ c₂

/-- If `c₂^r * (c₁^r)⁻¹ ∉ ⟨q⟩`, there are no nonzero morphisms between `E(r, a, c₁)` and
`E(r, a, c₂)`. -/
theorem subsingleton_hom_pureNormalForm_of_notMem_zpowers (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) [CompleteSpace 𝕜] (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (hc : c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∉ Subgroup.zpowers q) :
    Subsingleton (pureNormalForm q r p hp a c₁ ⟶ pureNormalForm q r p hp a c₂) := by
  let e := homEquivMatrix (pureNormalFormBasis q r p hp a c₁) (pureNormalFormBasis q r p hp a c₂)
  have he (f : pureNormalForm q r p hp a c₁ ⟶ pureNormalForm q r p hp a c₂) :
      (e f).val = 0 := by
    ext i j : 1
    rw [Matrix.zero_apply]
    have h := pureNormalForm_return_entry q r p hp r p hp 1 1 rfl a a c₁ c₂ f i j
    simp only [Nat.cast_one, one_mul, mul_one] at h
    have hh := mul_left_cancel₀ (zpow_ne_zero _ (coordinate_ne_zero (0 : 𝕜))) h
    have hs : rescale (q ^ (r : ℕ)) ((e f).val i j) =
        ((pureNormalFormIterateCoeff p c₁ a r j / pureNormalFormIterateCoeff p c₂ a r i : 𝕜ˣ) :
          𝕜) • (e f).val i j := by
      rw [Units.val_div_eq_div_val, div_eq_inv_mul, mul_smul, ← hh,
        inv_smul_smul₀ (Units.ne_zero _)]
    rw [pureNormalFormIterateCoeff_div_pureNormalFormIterateCoeff q r p hp a] at hs
    apply laurentSeries_injective (a := 0)
    rw [map_zero]
    ext k
    rw [HahnSeries.coeff_zero]
    apply coeff_eq_zero_of_rescale_eq_smul hs
    intro hk
    apply hc
    refine ((Subgroup.zpowers q).mul_mem_cancel_right (Subgroup.zpow_mem _
      (Subgroup.mem_zpowers q) ((j : ℤ) - (i : ℤ)))).mp ?_
    rw [← Units.ext hk]
    exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers q) _) _
  exact ⟨fun f g ↦ e.injective (Subtype.ext ((he f).trans (he g).symm))⟩

/-- For coprime `(a, r)`, two pure normal forms `E(r, a, c₁)` and `E(r, a, c₂)` are isomorphic if
and only if `c₂^r * (c₁^r)⁻¹ ∈ ⟨q⟩`. -/
theorem nonempty_iso_pureNormalForm_iff (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c₁ c₂ : 𝕜ˣ) :
    Nonempty (pureNormalForm q r p hp a c₁ ≅ pureNormalForm q r p hp a c₂) ↔
      c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∈ Subgroup.zpowers q := by
  constructor
  · rintro ⟨e⟩; by_contra hmem
    have h0 : e.hom = 0 :=
      (subsingleton_hom_pureNormalForm_of_notMem_zpowers q r p hp a hmem).elim e.hom 0
    exact not_isZero_pureNormalForm _ _ _ _ _ _ (IsZero.of_mono_eq_zero e.hom h0)
  · intro hc
    obtain ⟨η, k, hk⟩ := exists_rootsOfUnity_zpow_of_pow_mem_zpowers r hp hcop hc
    exact ⟨pureNormalFormIsoOfEqMul q r p hp a η k hk⟩

/-- Quotient-group formulation of `nonempty_iso_pureNormalForm_iff`. -/
theorem nonempty_iso_pureNormalForm_iff_quotientGroup (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) [CompleteSpace 𝕜] {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c₁ c₂ : 𝕜ˣ) :
    Nonempty (pureNormalForm q r p hp a c₁ ≅ pureNormalForm q r p hp a c₂) ↔
      (QuotientGroup.mk (c₁ ^ (r : ℕ)) : 𝕜ˣ ⧸ Subgroup.zpowers q) =
        QuotientGroup.mk (c₂ ^ (r : ℕ)) := by
  rw [nonempty_iso_pureNormalForm_iff q r p hp hcop, QuotientGroup.eq, mul_comm]

/-- When `gcd(a, r) = 1`, `q` has infinite order, and `c₂ = c₁ * p^k * η^a`, morphisms from
`E(r, a, c₁)` to `E(r, a, c₂)` are in additive bijection with `𝕜` via the degree-`k` coefficient. -/
def pureNormalFormHomAddEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) :
    (pureNormalForm q r p hp a c₁ ⟶ pureNormalForm q r p hp a c₂) ≃+ 𝕜 := by
  classical
  have hp_inf : ¬ IsOfFinOrder p := fun h ↦ hq (hp ▸ h.pow)
  have hc' : c₂ = c₁ * (η : 𝕜ˣ) ^ a * p ^ k := by rw [hc, mul_right_comm]
  exact (pureNormalFormHomAddEquivPi q r p hp a a c₁ c₂).trans
    { toFun := fun g ↦ ramifiedRankOneHomAddEquiv r p hp_inf a k hc' (g η)
      invFun := fun s ↦ Pi.single η ((ramifiedRankOneHomAddEquiv r p hp_inf a k hc').symm s)
      left_inv := fun g ↦ funext fun η' ↦ by
        dsimp only
        by_cases h : η' = η
        · subst h; simp only [Pi.single_eq_same, AddEquiv.symm_apply_apply]
        · rw [Pi.single_eq_of_ne h]
          exact (subsingleton_hom_ramifiedRankOne_of_notMem_zpowers r p a fun hmem ↦ h
            (rootsOfUnity_eq_of_coprime_of_mem_zpowers r hp hq hcop hmem
              ⟨k, by rw [hc', mul_inv_cancel_comm]⟩)).elim _ _
      right_inv := fun s ↦ by simp
      map_add' := fun f g ↦ map_add _ (f η) (g η) }

@[simp] theorem pureNormalFormHomAddEquiv_apply
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a)
    (f : pureNormalForm q r p hp a c₁ ⟶ pureNormalForm q r p hp a c₂) :
    pureNormalFormHomAddEquiv q r p hp hq hcop η k hc f =
      ramifiedRankOneHomAddEquiv r p (fun h ↦ hq (hp ▸ h.pow)) a k
        (by rw [hc, mul_right_comm] : c₂ = c₁ * (η : 𝕜ˣ) ^ a * p ^ k)
        (pureNormalFormHomAddEquivPi q r p hp a a c₁ c₂ f η) := (rfl)

open scoped Classical in
/-- The inverse inserts the scalar at the chosen root of unity and zero elsewhere. -/
@[simp] theorem pureNormalFormHomAddEquiv_symm_apply
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a)
    (s : 𝕜) :
    (pureNormalFormHomAddEquiv q r p hp hq hcop η k hc).symm s =
      (pureNormalFormHomAddEquivPi q r p hp a a c₁ c₂).symm
        (Pi.single η ((ramifiedRankOneHomAddEquiv r p (fun h ↦ hq (hp ▸ h.pow)) a k
          (by rw [hc, mul_right_comm] : c₂ = c₁ * (η : 𝕜ˣ) ^ a * p ^ k)).symm s)) := (rfl)

/-- On the ramified carrier, the inverse Hom equivalence applies the Kummer automorphism
`η⁻¹` and multiplies by the scalar `s * u ^ k`. -/
@[simp↓]
theorem pureNormalFormHomAddEquiv_symm_hom_f
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (s : 𝕜)
    (m : (pureNormalForm q r p hp a c₁).carrier) :
    pureNormalFormCarrierEquiv q r p hp a c₂
        (((pureNormalFormHomAddEquiv q r p hp hq hcop η k hc).symm s).hom.f m) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) * Ramified.parameter 𝕜 r ^ k *
        Ramified.kummer 𝕜 r η⁻¹ (pureNormalFormCarrierEquiv q r p hp a c₁ m) := by
  classical
  let L : rootsOfUnity (r : ℕ) 𝕜 → _ := fun ζ ↦ ramifiedRankOne r p a (c₁ * (ζ : 𝕜ˣ) ^ a)
  rw [pureNormalFormHomAddEquiv_symm_apply, pureNormalFormHomAddEquivPi_symm_apply]
  set g : L η ⟶ ramifiedRankOne r p a c₂ :=
    (ramifiedRankOneHomAddEquiv r p (fun h ↦ hq (hp ▸ h.pow)) a k
      (by rw [hc, mul_right_comm])).symm s
  rw [biproduct.desc_single, ← Category.assoc, extendScalarsPureNormalFormIso_hom_π]
  refine (pureNormalFormCarrierEquiv_apply_eq q r p hp a c₂ _).trans <|
    (extendRestrictScalarsAdj_homEquiv_apply (algebraMap K (Ramified 𝕜 r))
      (Ramified.algebraMap_comp_rescale 𝕜 r p hp) (pureNormalForm q r p hp a c₁)
      (ramifiedRankOne r p a c₂) (extendScalarsPureNormalFormProj q r p hp a c₁ η ≫ g) m).trans ?_
  rw [comp_hom_f]
  refine (ModuleCat.comp_apply (extendScalarsPureNormalFormProj q r p hp a c₁ η).hom.f g.hom.f
    ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m)).trans <|
    (congrArg (fun x : Ramified 𝕜 r ↦ (g.hom.f x : Ramified 𝕜 r))
      (extendScalarsPureNormalFormProj_apply_one_tmul q r p hp a c₁ η m)).trans ?_
  exact ramifiedRankOneHomAddEquiv_symm_hom_f r p _ a k _ s _

private theorem subsingleton_hom_ramifiedRankOne_rootsOfUnity {q p : 𝕜ˣ} {r : ℕ+}
    (hp : p ^ (r : ℕ) = q) (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) {η₁ η₂ : rootsOfUnity (r : ℕ) 𝕜}
    (hne : η₁ ≠ η₂) :
    Subsingleton (ramifiedRankOne r p a (c * (η₁ : 𝕜ˣ) ^ a) ⟶
      ramifiedRankOne r p a (c * (η₂ : 𝕜ˣ) ^ a)) :=
  subsingleton_hom_ramifiedRankOne_of_notMem_zpowers r p a fun hmem ↦
    hne (rootsOfUnity_eq_of_coprime_of_mem_zpowers r hp hq hcop hmem ⟨0, by simp⟩)

private def endPureNormalFormProj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) :
    End (pureNormalForm q r p hp a c) →+*
      End (ramifiedRankOne r p a (c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a)) :=
  Functor.biproductEndProj
    (extendScalars (algebraMap K (Ramified 𝕜 r)) (Ramified.algebraMap_comp_rescale 𝕜 r p hp))
    (fun η : rootsOfUnity (r : ℕ) 𝕜 ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a))
    (extendScalarsPureNormalFormIso q r p hp a c) 1 fun _ hη ↦
      subsingleton_hom_ramifiedRankOne_rootsOfUnity hp hq hcop c hη.symm

private theorem endPureNormalFormProj_eq (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ)
    (f : End (pureNormalForm q r p hp a c)) :
    (endPureNormalFormProj q r p hp hq hcop c f).asHom ≫
      (eqToIso (congrArg (ramifiedRankOne r p a)
        (by simp : c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = c))).hom =
      pureNormalFormHomAddEquivPi q r p hp a a c c f.asHom 1 := by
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
          rw [id_hom_f, pureNormalFormCarrierEquiv_apply_eq]
          -- The carrier is viewed through restriction of scalars.
          erw [ModuleCat.id_apply])
    refine (hcomp_eq h1 _ _).trans <|
      (extendScalarsPureNormalFormProj_apply_one_tmul q r p hp a c 1 m).trans ?_
    rw [inv_one, map_one]
    exact h1_rhs.symm
  have hfac : F.map f.asHom ≫ e.hom ≫ biproduct.π L 1 ≫ iso1.hom = eqv.symm f.asHom := by
    rw [hε]
    exact (adj.homEquiv_naturality_left_symm f.asHom (𝟙 _)).symm.trans
      (congrArg eqv.symm (Category.comp_id f.asHom))
  have := congrArg (fun g ↦ biproduct.ι L 1 ≫ e.inv ≫ g) hfac
  dsimp only [endPureNormalFormProj]
  -- The endomorphism is coerced to its underlying Frobenius module map.
  erw [pureNormalFormHomAddEquivPi_apply]
  -- Unfold the local functor F and decomposition e to identify the projected End map.
  erw [Functor.biproductEndProj_apply_asHom]
  -- The local summand L 1 unfolds to the ramified rank-one object in the goal.
  simpa only [Category.assoc] using! this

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
  let proj := endPureNormalFormProj q r p hp hq hcop c
  let rEnd : End L1 ≃+* 𝕜 :=
    iso1.endRingEquiv.trans (endRamifiedRankOneRingEquiv r p hp_inf a c)
  let eHom := pureNormalFormHomAddEquiv q r p hp hq hcop 1 0 (by simp)
  have hval (f : End (pureNormalForm q r p hp a c)) : rEnd (proj f) = eHom f.asHom := by
    have hproj := endPureNormalFormProj_eq q r p hp hq hcop c f
    have hiso_val : ∀ {c₁ c₂ : 𝕜ˣ} (h : c₁ = c₂)
        (g : ramifiedRankOne r p a c₁ ⟶ ramifiedRankOne r p a c₂),
        rroHomVal ((eqToIso (congrArg (ramifiedRankOne r p a) h)).inv ≫ g) = rroHomVal g := by
      rintro _ _ rfl g; simp
    dsimp only [rEnd, eHom]
    simp only [RingEquiv.trans_apply, endRamifiedRankOneRingEquiv_apply,
      pureNormalFormHomAddEquiv_apply, ramifiedRankOneHomAddEquiv_apply,
      Iso.endRingEquiv_apply_asHom]
    exact congrArg (fun x ↦ (laurentSeries (0 : 𝕜) (Ramified.ringEquivGerm 𝕜 r x)).coeff 0)
      ((hiso_val (by simp : c * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = c)
        ((proj f).asHom ≫ iso1.hom)).trans (congrArg rroHomVal hproj))
  AddEquiv.toRingEquiv (End.addEquiv.trans eHom) fun f g ↦ by
    -- The composite additive equivalence first forgets the End wrapper.
    change eHom (f * g).asHom = eHom f.asHom * eHom g.asHom
    rw [← hval, ← hval, ← hval, map_mul, map_mul]

@[simp] theorem endPureNormalFormRingEquiv_symm_apply_asHom
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) (s : 𝕜) :
    ((endPureNormalFormRingEquiv q r p hp hq hcop c).symm s).asHom =
      (pureNormalFormHomAddEquiv q r p hp hq hcop 1 0
        (by simp : c = c * p ^ (0 : ℤ) * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a)).symm s := (rfl)

/-- The inverse endomorphism-ring equivalence acts by scalar multiplication on the ramified
carrier. -/
@[simp↓]
theorem endPureNormalFormRingEquiv_symm_hom_f
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) (s : 𝕜)
    (m : (pureNormalForm q r p hp a c).carrier) :
    pureNormalFormCarrierEquiv q r p hp a c
        (((endPureNormalFormRingEquiv q r p hp hq hcop c).symm s).asHom.hom.f m) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K s) *
        pureNormalFormCarrierEquiv q r p hp a c m := by
  rw [endPureNormalFormRingEquiv_symm_apply_asHom]
  simpa only [zpow_zero, mul_one, inv_one, map_one, AlgEquiv.one_apply] using
    (pureNormalFormHomAddEquiv_symm_hom_f q r p hp hq hcop (c₁ := c) (c₂ := c) 1 0
      (by simp) s m)

@[simp] theorem endPureNormalFormRingEquiv_apply
    (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (hq : ¬ IsOfFinOrder q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) (f : End (pureNormalForm q r p hp a c)) :
    endPureNormalFormRingEquiv q r p hp hq hcop c f =
      pureNormalFormHomAddEquiv q r p hp hq hcop 1 0
        (by simp : c = c * p ^ (0 : ℤ) * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a) f.asHom := by
  apply (pureNormalFormHomAddEquiv q r p hp hq hcop 1 0
    (by simp : c = c * p ^ (0 : ℤ) * ((1 : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a)).symm.injective
  rw [← endPureNormalFormRingEquiv_symm_apply_asHom, RingEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]

/-- **Krull–Schmidt uniqueness for pure normal forms.** For infinite-order `q` and reduced
slopes, an isomorphism of finite direct sums matches the denominators, numerators and classes
of `cᵢ ^ rᵢ` modulo powers of `q`. Only denominators occurring in the sums need roots. -/
theorem exists_equiv_eq_and_mem_zpowers_of_biproduct_pureNormalForm_iso (q : 𝕜ˣ)
    [CompleteSpace 𝕜] (hq : ¬ IsOfFinOrder q) {ι κ : Type*} [Finite ι] [Finite κ]
    (r₁ : ι → ℕ+) (r₂ : κ → ℕ+) (p : ℕ+ → 𝕜ˣ)
    (hp₁ : ∀ i, p (r₁ i) ^ (r₁ i : ℕ) = q) (hp₂ : ∀ j, p (r₂ j) ^ (r₂ j : ℕ) = q)
    [∀ i, HasEnoughRootsOfUnity 𝕜 (r₁ i : ℕ)] [∀ j, HasEnoughRootsOfUnity 𝕜 (r₂ j : ℕ)]
    (a₁ : ι → ℤ) (a₂ : κ → ℤ) (c₁ : ι → 𝕜ˣ) (c₂ : κ → 𝕜ˣ)
    (hcop₁ : ∀ i, Nat.Coprime (a₁ i).natAbs (r₁ i : ℕ))
    (hcop₂ : ∀ j, Nat.Coprime (a₂ j).natAbs (r₂ j : ℕ))
    (e : (⨁ fun i ↦ pureNormalForm q (r₁ i) (p (r₁ i)) (hp₁ i) (a₁ i) (c₁ i)) ≅
      (⨁ fun j ↦ pureNormalForm q (r₂ j) (p (r₂ j)) (hp₂ j) (a₂ j) (c₂ j))) :
    ∃ σ : ι ≃ κ, ∀ i, r₁ i = r₂ (σ i) ∧ a₁ i = a₂ (σ i) ∧
      c₂ (σ i) ^ (r₁ i : ℕ) * (c₁ i ^ (r₁ i : ℕ))⁻¹ ∈ Subgroup.zpowers q := by
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (fun i ↦ pureNormalForm q (r₁ i) (p (r₁ i)) (hp₁ i) (a₁ i) (c₁ i))
    (fun j ↦ pureNormalForm q (r₂ j) (p (r₂ j)) (hp₂ j) (a₂ j) (c₂ j))
    (fun i ↦ (endPureNormalFormRingEquiv q (r₁ i) (p (r₁ i)) (hp₁ i) hq
      (hcop₁ i) (c₁ i)).symm.isLocalRing)
    (fun j ↦
      have := (endPureNormalFormRingEquiv q (r₂ j) (p (r₂ j)) (hp₂ j) hq
        (hcop₂ j) (c₂ j)).symm.isLocalRing
      indecomposable_of_isLocalRing_end) e
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨ei⟩ := hσ i
  have hr : r₁ i = r₂ (σ i) := by
    apply PNat.eq
    rw [← finrank_pureNormalForm q _ _ (hp₁ i) (a₁ i) (c₁ i),
      ← finrank_pureNormalForm q _ _ (hp₂ (σ i)) (a₂ (σ i)) (c₂ (σ i))]
    exact ((FrobeniusModuleCat.forget _).mapIso ei).toLinearEquiv.finrank_eq
  have er : pureNormalForm q (r₁ i) (p (r₁ i)) (hp₁ i) (a₁ i) (c₁ i) ≅
      pureNormalForm q (r₁ i) (p (r₁ i)) (hp₁ i) (a₂ (σ i)) (c₂ (σ i)) :=
    ei ≪≫ eqToIso (by congr 1 <;> simp [hr])
  have ha : a₁ i = a₂ (σ i) := by
    by_contra hne
    have h0 : er.hom = 0 :=
      (subsingleton_hom_pureNormalForm_of_ne q _ _ (hp₁ i) hne (c₁ i) (c₂ (σ i))).elim er.hom 0
    exact not_isZero_pureNormalForm _ _ _ _ _ _ (IsZero.of_mono_eq_zero er.hom h0)
  exact ⟨hr, ha, (nonempty_iso_pureNormalForm_iff q _ _ (hp₁ i) (hcop₁ i) (c₁ i) (c₂ (σ i))).mp
    ⟨er ≪≫ eqToIso (by rw [ha])⟩⟩

end PureNormalFormClassification

end TauCeti.meromorphicGerms
