/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.CrossedProduct.Cyclic
import TauCeti.Algebra.Group.Pow
import TauCeti.FieldTheory.AlgHom
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# The cup product of Kummer classes as a cyclic class

Let `K` be a field containing a primitive `n`-th root of unity `ζ`, for some `n > 0`, and let
`a, b ∈ Kˣ`. Through `ζ`, the cup product of the Kummer classes `(a), (b) ∈ H¹(G_K, μₙ)` along
`kummerCupPairing ζ` lies in `H²(G_K, μₙ)`, and its image in the Brauer group `Br K` is
`kummerBrauerClass ζ hζ a b`. This file identifies that image with minus a carry class.

Let `L/K` be a normal extension of degree `d ∣ n`, and let `s ∈ L` and an automorphism `g` of `L/K`
satisfy `sⁿ = b` and `g s = ζ ^ (n / d) • s`; then `g` generates `Aut(L/K)`. Along a `K`-embedding
`ι : L → Kˢ`, the image of `(a) ∪ (b)` is minus the class of any continuous `2`-cocycle of `G_K`
with the carry values of `a` at `g` (`kummerBrauerClass_eq_neg_unitsRepH2Equiv`), for `K` in any
universe. For `K : Type` and `L/K` finite, the inflation along `ι` of the cyclic cocycle
`TauCeti.TwoCocycle.cyclic` of `a` at `g` is such a cocycle, and it represents the cyclic class
`TauCeti.cyclicClass` of `a` at `g` (`TauCeti.TwoCocycle.cohomologyClass_cyclic`). So the image of
`(a) ∪ (b)` is minus the inflation to `Br K` of the cyclic class of `a` at `g`
(`kummerBrauerClass_eq_neg_relBrInfl_cyclicClass`), which is classically the class of the cyclic
algebra `(L/K, g, a)`. The cyclic class and its inflation `relBrInfl` are built on Mathlib's group
cohomology, which restricts this comparison to `K : Type`.

The comparison is made on explicit cocycles. If `αⁿ = a` and `κ_a(σ) = σ α / α`, and
`χ(σ) ∈ [0, n)` is the exponent of `σ (ⁿ√b) / ⁿ√b` with respect to `ζ`, then the cup cocycle is
`(σ, τ) ↦ κ_a(σ) ^ χ(τ)`, and the coboundary of the cochain `σ ↦ α ^ χ(σ)` is its product with
`(σ, τ) ↦ a ^ ⌊(χ(σ) + χ(τ)) / n⌋`. With `χ(g ^ i) = (n / d) i` for `0 ≤ i < d`, the latter has
the carry values of `a` at `g`. This generalizes to any `n`, and to the continuous-cohomology
`Br K` of class field theory, the quadratic (`n = 2`) cocycle computation
`TauCeti.TwoCocycle.inflateClass_quadratic_eq_h2MuToUnits_cup` in
`TauCeti.Algebra.CrossedProduct.CupProduct`, which this file follows as its template.

## Main results

* `TauCeti.ClassFieldTheory.kummerBrauerClass_eq_neg_unitsRepH2Equiv`: the image of `(a) ∪ (b)` in
  `Br K` is minus the class of any continuous cocycle with the carry values of `a`.
* `TauCeti.ClassFieldTheory.kummerBrauerClass_eq_neg_relBrInfl_cyclicClass`: the image of
  `(a) ∪ (b)` in `Br K` is minus the inflation of the cyclic class of `a`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §2.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.7.
* `TauCeti.TwoCocycle.inflateClass_quadratic_eq_h2MuToUnits_cup`
  (`TauCeti/Algebra/CrossedProduct/CupProduct.lean`): the `n = 2` cocycle computation that the
  comparison here generalizes.
-/

public section

noncomputable section

universe u

namespace TauCeti.ClassFieldTheory

open ContCohomology IntermediateField Module

section Carry

variable {K : Type u} [Field K] {n : ℕ}

/-- The image in `Br K` of the cup product of two Kummer classes along a coefficient pairing `P`
is represented by the explicit cup cocycle `(g, k) ↦ P (κ_α(g), g • κ_β(k))` of the Kummer
cocycles of chosen `n`-th roots `α` of `a` and `β` of `b`. -/
private theorem exists_h2MuToBr_cup_kummerClass
    (P : TopPairing (muNRep n K) (muNRep n K) (muNRep n K)) (hn : IsUnit (n : K)) {a b : Kˣ}
    {α β : (SeparableClosure K)ˣ}
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom b) :
    ∃ W : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K),
      h2MuToBr n K (P.cup 1 1 (kummerClass K hn a) (kummerClass K hn b)) =
        unitsRepH2Equiv K (H2pi _ _ W) ∧
      ∀ g k, (W : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (g, k) =
        kummerCoeffIncl K n (kummerCoeffPairing P (kummerCocycle hα g)
          (g • kummerCocycle hβ k)) := by
  rw [kummerClass_eq_galRepOfModuleH1Equiv_kummerCocycleClass K hn hα,
    kummerClass_eq_galRepOfModuleH1Equiv_kummerCocycleClass K hn hβ,
    cup_galRepOfModuleH1Equiv, h2MuToBr_galRepOfModuleH2Equiv,
    h2KummerToUnits_explicitH2AddEquivContinuousCohomology,
    AddEquiv.symm_apply_apply, kummerCocycleClass_def, kummerCocycleClass_def,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, explicitCup11_mk, explicitCoeff2_mk]
  refine ⟨_, rfl, fun g k ↦ ?_⟩
  -- `rw [cocyclesMap2_apply]` fails: the equivariance argument is not type-correct at
  -- `implicit` transparency without unfolding `kummerCoeffInclHom`.
  refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g k).trans ?_
  simp only [ContinuousMonoidHom.coe_id, id_eq, AddMonoidHom.coe_ofClass, kummerCoeffInclHom_apply]

/-! ### Exponents of roots of unity with respect to `ζ` -/

section Log

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- On the Kummer coefficients, the pairing of `ζ` is `(x, y) ↦ y ^ i` for `x = ζ ^ i`. -/
private theorem kummerCoeffPairing_kummerCupPairing (x y : KummerCoeff K n) :
    kummerCoeffPairing (kummerCupPairing ζ hζ) x y = kummerLog hζ x • y := by
  rw [kummerCoeffPairing_kummerCupPairing_of_eq_pow ζ hζ
    (i := (kummerLog hζ x : ℤ)) (by
      rw [zpow_natCast]
      exact coe_toMul_eq_pow_kummerLog hζ x), natCast_zsmul]

/-- The cup cocycle `V` of `(a) ∪ (b)` at `(σ, τ)`, read in `Kˢ`, is `κ_b(τ) ^ e`, where
`κ_b(τ) = ζ ^ χ(τ)` and `e` is the exponent of `κ_a(σ)` with respect to `ζ`. -/
private theorem coe_toMul_cup_eq {a b : Kˣ} {α β : (SeparableClosure K)ˣ}
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom b)
    {V : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K)}
    (hV : ∀ σ τ, (V : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (σ, τ) =
      kummerCoeffIncl K n (kummerCoeffPairing (kummerCupPairing ζ hζ) (kummerCocycle hα σ)
        (σ • kummerCocycle hβ τ))) (σ τ : AbsoluteGaloisGroup K) :
    ((Additive.toMul ((V : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K)
      (σ, τ)) : (SeparableClosure K)ˣ) : SeparableClosure K) =
      (algebraMap K (SeparableClosure K) ζ ^ kummerLog hζ (kummerCocycle hβ τ)) ^
        kummerLog hζ (kummerCocycle hα σ) := by
  rw [hV, kummerCoeffPairing_kummerCupPairing hζ, smul_kummerCoeff_eq_self hζ,
    toMul_kummerCoeffIncl, toMul_nsmul, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val,
    coe_toMul_eq_pow_kummerLog hζ]

/-- **The Kummer character of `b` on `G_K`.** Let `ι : L → Kˢ` send `s` to `β`, where `βⁿ = b` and
`g s = ζ ^ m • s` with `m = n / d` for `d = [L : K]` dividing `n`. Then `g` generates `Aut(L/K)`,
and every `σ ∈ G_K` restricts on `L` to `g ^ p` for some `p < d`; it moves `β` by `ζ ^ (m p)`, so
the exponent of `σ β / β` with respect to `ζ` is `m p`. -/
theorem exists_restrictNormalHom_eq_pow_kummerLog_eq {L : Type*} [Field L] [Algebra K L]
    [Normal K L] {g : L ≃ₐ[K] L} {s : L} (hd : finrank K L ∣ n)
    (hgs : g s = algebraMap K L (ζ ^ (n / finrank K L)) * s) (ι : L →ₐ[K] SeparableClosure K)
    {b : Kˣ} {β : (SeparableClosure K)ˣ} (hβs : (β : SeparableClosure K) = ι s)
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom b)
    (σ : AbsoluteGaloisGroup K) :
    ∃ p < finrank K L, ι.restrictNormalHom σ = g ^ p ∧
      kummerLog hζ (kummerCocycle hβ σ) = n / finrank K L * p := by
  have hd0 : 0 < finrank K L := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have : FiniteDimensional K L := Module.finite_of_finrank_pos hd0
  have hm0 : 0 < n / finrank K L := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) hd0
  -- `g` scales `s ≠ 0` by the primitive `d`-th root of unity `ζ ^ m`, so it generates
  have hζm : IsPrimitiveRoot (ζ ^ (n / finrank K L)) (finrank K L) := by
    simpa only [Nat.div_div_self hd (NeZero.ne n)] using
      hζ.pow_of_dvd hm0.ne' (Nat.div_dvd_of_dvd hd)
  obtain ⟨p, hp, hσ⟩ := AlgEquiv.mem_zpowers_iff_exists_lt_finrank_eq_pow.1 <|
    forall_mem_zpowers_of_apply_eq_mul hζm (fun h ↦ β.ne_zero (by rw [hβs, h, map_zero])) hgs
      (ι.restrictNormalHom σ)
  -- through `g ^ p`, `σ` moves `ι s` by `ζ ^ (m p)`; by definition, it moves it by `ζ ^ χ(σ)`
  have h : σ (ι s) = algebraMap K _ ζ ^ (n / finrank K L * p) * ι s := by
    rw [← AlgHom.restrictNormalHom_commutes, hσ, g.pow_apply_eq_mul_pow (g.commutes _)
      (hgs.trans (mul_comm _ _)) p, map_mul, map_pow, AlgHom.commutes, map_pow, ← pow_mul,
      mul_comm]
  have hχ := apply_eq_pow_kummerLog_mul hζ hβ σ
  rw [MonoidHom.coe_ofClass, hβs, h] at hχ
  exact ⟨p, hp, hσ, (hζ.map_of_injective (algebraMap K _).injective).pow_inj (kummerLog_lt hζ _)
    ((Nat.mul_lt_mul_of_pos_left hp hm0).trans_eq (Nat.div_mul_cancel hd))
    (mul_right_cancel₀ (hβs ▸ β.ne_zero) hχ).symm⟩

end Log

/-! ### The cup product of Kummer classes as a carry class -/

section Cocycle

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {L : Type*} [Field L] [Algebra K L]
  [Normal K L]

/-- The cup cocycle `V` of `(a) ∪ (b)`, plus a cocycle `W` with the carry values of `a` at `g`
along `ι`, is the coboundary of the cochain `σ ↦ α ^ χ(σ)`, where `αⁿ = a` and `χ(σ) ∈ [0, n)` is
the exponent of `σ β / β` with respect to `ζ`, for `β = ι s`. -/
private theorem coe_add_mem_B2 {a b : Kˣ} {s : L} {g : L ≃ₐ[K] L} (hd : finrank K L ∣ n)
    (hgs : g s = algebraMap K L (ζ ^ (n / finrank K L)) * s) (ι : L →ₐ[K] SeparableClosure K)
    {α β : (SeparableClosure K)ˣ}
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (hβs : (β : SeparableClosure K) = ι s)
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom b)
    (V W : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hV : ∀ σ τ, (V : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (σ, τ) =
      kummerCoeffIncl K n (kummerCoeffPairing (kummerCupPairing ζ hζ) (kummerCocycle hα σ)
        (σ • kummerCocycle hβ τ)))
    (hW : ∀ σ τ p q, p < finrank K L → q < finrank K L → ι.restrictNormalHom σ = g ^ p →
      ι.restrictNormalHom τ = g ^ q →
      ((Additive.toMul ((W : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K)
        (σ, τ)) : (SeparableClosure K)ˣ) : SeparableClosure K) =
        if finrank K L ≤ p + q then algebraMap K _ a else 1) :
    (V : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) + W ∈
      B2 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
  have hβc := mem_Z1_iff.1 (kummerCocycle_mem_Z1 hβ)
  refine mem_B2_iff'.2 ⟨fun σ ↦ kummerLog hζ (kummerCocycle hβ σ) • Additive.ofMul α,
    (continuous_of_discreteTopology (f := fun x : KummerCoeff K n ↦
      kummerLog hζ x • (Additive.ofMul α : UnitsCoeff K))).comp hβc.1, fun σ τ ↦ ?_⟩
  -- the restrictions of `σ` and `τ` to `L` are `g ^ p` and `g ^ q` with `p, q < d`, so that
  -- `χ(σ) = m p`, `χ(τ) = m q` and `χ(σ τ) = (m p + m q) % n`
  obtain ⟨p, hp, hpσ, hχσ⟩ := exists_restrictNormalHom_eq_pow_kummerLog_eq hζ hd hgs ι hβs hβ σ
  obtain ⟨q, hq, hqτ, hχτ⟩ := exists_restrictNormalHom_eq_pow_kummerLog_eq hζ hd hgs ι hβs hβ τ
  set d := finrank K L
  set m := n / d
  have hχστ : kummerLog hζ (kummerCocycle hβ (σ * τ)) = (m * p + m * q) % n := by
    rw [← hχσ, ← hχτ, ← kummerLog_add, hβc.2 σ τ, smul_kummerCoeff_eq_self hζ, add_comm]
  -- `σ α = ζ ^ e α`, and the cup cocycle at `(σ, τ)` is `κ_b(τ) ^ e = (ζ ^ (m q)) ^ e`
  have hσα := apply_eq_pow_kummerLog_mul hζ hα σ
  have hVστ := coe_toMul_cup_eq hζ hα hβ hV σ τ
  rw [hχτ] at hVστ
  set e := kummerLog hζ (kummerCocycle hα σ)
  -- `α ^ (m p) α ^ (m q) = α ^ χ(σ τ) a ^ c`, with `c` the carry of `p + q` modulo `d`
  have hαn : (α : SeparableClosure K) ^ n = algebraMap K _ a := by
    simpa using congrArg Units.val hα
  have key := pow_mul_mul_pow_mul_eq hαn (Nat.div_mul_cancel hd) hp hq
  simp only [Pi.add_apply]
  rw [hχστ, hχτ, hχσ]
  apply Additive.toMul.injective
  apply Units.ext
  -- the coboundary of `σ ↦ α ^ χ(σ)` at `(σ, τ)` is `(σ α) ^ (m q) α ^ (m p) / α ^ χ(σ τ)`
  calc
    _ = (algebraMap K (SeparableClosure K) ζ ^ e * α) ^ (m * q) /
        (α : SeparableClosure K) ^ ((m * p + m * q) % n) * α ^ (m * p) := by
      simp only [toMul_add, toMul_sub, toMul_nsmul, Units.val_mul, Units.val_div_eq_div_val,
        Units.val_pow_eq_pow_val, toMul_ofMul, Additive.toMul_smul, AlgEquiv.smul_units_def,
        Units.coe_map]
      rw [map_pow, hσα]
    _ = (algebraMap K (SeparableClosure K) ζ ^ (m * q)) ^ e *
        ((α : SeparableClosure K) ^ (m * p) * α ^ (m * q) / α ^ ((m * p + m * q) % n)) := by
      ring
    _ = _ := by
      rw [key, mul_div_cancel_left₀ _ (pow_ne_zero _ α.ne_zero), toMul_add, Units.val_mul, hVστ,
        hW σ τ p q hp hq hpσ hqτ]

/-- **The cup product of two Kummer classes is a carry class.** Let `ζ ∈ K` be a primitive `n`-th
root of unity, `L/K` a normal extension of degree `d ∣ n`, and `s ∈ L` and an automorphism `g` of
`L/K` with `sⁿ = b` and `g s = ζ ^ (n / d) • s`; then `g` generates `Aut(L/K)`. Let `W` be a
continuous `2`-cocycle of `G_K` with the carry values of `a` at `g` along a `K`-embedding
`ι : L → Kˢ`: when `σ` and `τ` restrict on `L` to `g ^ p` and `g ^ q` with `p, q < d`, `W(σ, τ)`
is `a` if `p + q ≥ d` and `1` otherwise. Then the image in `Br K` of the cup product `(a) ∪ (b)`
along `kummerCupPairing ζ hζ` is minus the class of `W`. -/
theorem kummerBrauerClass_eq_neg_unitsRepH2Equiv (a b : Kˣ) {s : L}
    (hs : s ^ n = algebraMap K L b) {g : L ≃ₐ[K] L} (hd : finrank K L ∣ n)
    (hgs : g s = algebraMap K L (ζ ^ (n / finrank K L)) * s)
    (ι : L →ₐ[K] SeparableClosure K) (W : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hW : ∀ σ τ p q, p < finrank K L → q < finrank K L → ι.restrictNormalHom σ = g ^ p →
      ι.restrictNormalHom τ = g ^ q →
      ((Additive.toMul ((W : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K)
        (σ, τ)) : (SeparableClosure K)ˣ) : SeparableClosure K) =
        if finrank K L ≤ p + q then algebraMap K _ a else 1) :
    kummerBrauerClass ζ hζ a b = -unitsRepH2Equiv K (H2pi _ _ W) := by
  have hn : IsUnit (n : K) := hζ.neZero'.out.isUnit
  -- choose `n`-th roots `α` of `a` and `β = ι s` of `b` in `Kˢ`, and represent `(a) ∪ (b)` by
  -- the explicit cup cocycle `V`; it remains to show that `V + W` is a coboundary
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hn a
  obtain ⟨β, hβs, hβ⟩ := ι.exists_unit_pow_eq_map b hs
  obtain ⟨V, hV, hVv⟩ := exists_h2MuToBr_cup_kummerClass (kummerCupPairing ζ hζ) hn hα hβ
  rw [kummerBrauerClass_def, hV, ← map_neg, ← map_neg (H2pi _ _) W]
  congr 1
  refine H2pi_eq_iff.2 ?_
  rw [AddSubgroup.coe_neg, sub_neg_eq_add]
  exact coe_add_mem_B2 hζ hd hgs ι hα hβs hβ V W hVv hW

end Cocycle

end Carry

/-! ### The cup product of Kummer classes as a cyclic class -/

variable {K : Type} [Field K] {n : ℕ}

section Cyclic

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
  {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]

omit [FiniteDimensional K L] [Normal K L] in
/-- The value of a cocycle with carry values, read in `Kˢ` through the embedding of units. -/
private lemma _root_.AlgHom.toMul_embeddedUnitsEquivInvariants_eq {g : L ≃ₐ[K] L} {a : Kˣ}
    (ι : L →ₐ[K] SeparableClosure K)
    (z : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ))
    {p q : ℕ} (hzpq : Additive.toMul (z (g ^ p, g ^ q)) =
      if finrank K L ≤ p + q then Units.map (algebraMap K L : K →* L) a else 1) :
    ((Additive.toMul (embeddedUnitsEquivInvariants K L ι
      (Rep.toAdditive (z (g ^ p, g ^ q))) : UnitsCoeff K) : (SeparableClosure K)ˣ) :
        SeparableClosure K) = if finrank K L ≤ p + q then algebraMap K _ a else 1 := by
  rw [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants]
  refine (congrArg (fun u : Lˣ ↦ ι (u : L)) hzpq).trans ?_
  split_ifs <;> simp

/-- **The cup product of two Kummer classes is a cyclic class.** Let `ζ ∈ K` be a primitive
`n`-th root of unity, `L/K` a finite normal extension of degree `d ∣ n` whose automorphism group is
generated by `g`, and `s ∈ L` with `sⁿ = b` and `g s = ζ ^ (n / d) • s`. Then the image in `Br K`
of the cup product `(a) ∪ (b)` along `kummerCupPairing ζ hζ` is minus the inflation, along any
`K`-embedding `ι : L → Kˢ`, of the cyclic class of `a` at `g`. -/
theorem kummerBrauerClass_eq_neg_relBrInfl_cyclicClass (a b : Kˣ) {s : L}
    (hs : s ^ n = algebraMap K L b)
    {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (hd : finrank K L ∣ n)
    (hgs : g s = algebraMap K L (ζ ^ (n / finrank K L)) * s)
    (ι : L →ₐ[K] SeparableClosure K) :
    kummerBrauerClass ζ hζ a b =
      -relBrInfl K L ι (cyclicClass hg (Additive.ofMul a)) := by
  -- `L` embeds into `Kˢ`, so it is separable, and Galois over `K`
  have := Algebra.IsSeparable.of_algHom K (SeparableClosure K) ι
  have : IsGalois K L := ⟨⟩
  have hord : orderOf g = finrank K L :=
    IsGalois.orderOf_eq_finrank_of_forall_mem_zpowers hg
  -- the cyclic class is the class of the cyclic cocycle, whose inflation has carry values
  rw [← TwoCocycle.cohomologyClass_cyclic hg a, TwoCocycle.cohomologyClass_def, relBrInfl_H2π]
  refine kummerBrauerClass_eq_neg_unitsRepH2Equiv hζ a b hs hd hgs ι _
    fun σ τ p q hp hq hpσ hqτ ↦ ?_
  have hzpq := TwoCocycle.cyclic_toFun_pow hg a (hord ▸ hp) (hord ▸ hq)
  rw [hord] at hzpq
  rw [relBrCocycle_apply, hpσ, hqτ]
  refine ι.toMul_embeddedUnitsEquivInvariants_eq (TwoCocycle.cyclic hg a).toCocycles₂ ?_
  rw [TwoCocycle.coe_toCocycles₂]
  -- the carrier of the representation is `Additive Lˣ` only up to unfolding
  -- `Rep.ofMulDistribMulAction`, so `toMul_ofMul` does not fire; the value is that of the cocycle
  exact hzpq

end Cyclic

end TauCeti.ClassFieldTheory
