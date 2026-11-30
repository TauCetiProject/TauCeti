/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import TauCeti.NumberTheory.MulChar.LiftNorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.GaussSum.HasseDavenport
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.MulChar.Real

/-!
# The Hasse–Davenport lifting relation for Jacobi sums

For a finite extension `E / F` of finite fields of degree `n = [E : F]` and multiplicative
characters `χ` and `ψ` of `F` with values in an integral domain `R` that are not both trivial, the
Hasse–Davenport lifting relation for Jacobi sums states that

`-J(χ ∘ N_{E/F}, ψ ∘ N_{E/F}) = (-J(χ, ψ)) ^ n`

(`TauCeti.jacobiSum_lift`). In particular, for nontrivial complex characters `χ` and `ψ`, the
lifted Jacobi sum has absolute value `1` when `χ * ψ = 1` and `√(#E)` when `χ * ψ ≠ 1`
(`TauCeti.norm_jacobiSum_lift`).

Over `ℂ` (`jacobiSum_lift_complex`), the case `χ * ψ ≠ 1` follows from the Gauss-sum factorization
`jacobiSum_mul_nontrivial` against the canonical additive character `FiniteField.stdAddChar` and
`TauCeti.hasseDavenport_lift` applied to `χ`, `ψ`, and `χ * ψ`; the case `χ * ψ = 1` reduces via
`jacobiSum_nontrivial_inv` to `N_{E/F}(-1) = (-1) ^ n`. The general statement over any integral
domain `R` transfers the identity from `ℂ` by lifting `χ` and `ψ` to characters valued in
`ℤ[X] / (Φ_d(X))`, where `d` is the order of a generator of the `#Fˣ`-th roots of unity in `R`.

## Main results

* `TauCeti.jacobiSum_lift`: `-J(χ.liftNorm E, ψ.liftNorm E) = (-J(χ, ψ)) ^ [E : F]` for characters
  valued in any integral domain `R` with `χ ≠ 1 ∨ ψ ≠ 1`.
* `TauCeti.norm_jacobiSum_of_mul_eq_one`, `TauCeti.norm_jacobiSum_of_mul_ne_one`,
  `TauCeti.norm_jacobiSum`: absolute value of a complex Jacobi sum `J(χ, ψ)` of nontrivial
  characters.
* `TauCeti.norm_jacobiSum_lift`: absolute value of the lifted complex Jacobi sum
  `J(χ.liftNorm E, ψ.liftNorm E)`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Chapter 11,
  §4, Corollary to Theorem 1.
* R. Lidl and H. Niederreiter, *Finite Fields*, Chapter 5, §5.2.
-/

public section

namespace TauCeti

section Lift

/-- The Hasse–Davenport lifting relation for complex Jacobi sums. -/
private theorem jacobiSum_lift_complex {F : Type*} [Field F] [Fintype F] (E : Type*) [Field E]
    [Fintype E] [Algebra F E] {χ ψ : MulChar F ℂ} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    -jacobiSum (χ.liftNorm E) (ψ.liftNorm E) = (-jacobiSum χ ψ) ^ Module.finrank F E := by
  by_cases hmul : χ * ψ = 1
  · have hχ : χ ≠ 1 := h.elim id fun hψ heq ↦ hψ (by simpa [heq] using hmul)
    have hψ : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hχ' : χ.liftNorm E ≠ 1 := MulChar.liftNorm_eq_one_iff.not.2 hχ
    rw [hψ, MulChar.liftNorm_inv, jacobiSum_nontrivial_inv hχ, jacobiSum_nontrivial_inv hχ',
      neg_neg, neg_neg, MulChar.liftNorm_apply, show (-1 : E) = algebraMap F E (-1) by simp,
      Algebra.norm_algebraMap, map_pow]
  · have hmul' : χ.liftNorm E * ψ.liftNorm E ≠ 1 := by
      rw [← MulChar.liftNorm_mul]
      exact MulChar.liftNorm_eq_one_iff.not.2 hmul
    let φF := FiniteField.stdAddChar F
    let φE := FiniteField.stdAddChar E
    have hJ := jacobiSum_mul_nontrivial hmul φF
    have hJ' := jacobiSum_mul_nontrivial hmul' φE
    have h1 := hasseDavenport_lift E χ φF (Or.inr (FiniteField.stdAddChar_ne_one F))
    have h2 := hasseDavenport_lift E ψ φF (Or.inr (FiniteField.stdAddChar_ne_one F))
    have h3 := hasseDavenport_lift E (χ * ψ) φF (Or.inr (FiniteField.stdAddChar_ne_one F))
    rw [FiniteField.liftTrace_stdAddChar (F := F) E] at h1 h2 h3
    have hprod : (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
          (-jacobiSum (χ.liftNorm E) (ψ.liftNorm E)) =
        (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
          (-jacobiSum χ ψ) ^ Module.finrank F E := by
      calc (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
              (-jacobiSum (χ.liftNorm E) (ψ.liftNorm E))
          = (-gaussSum ((χ * ψ).liftNorm E) φE) * (-jacobiSum (χ.liftNorm E) (ψ.liftNorm E)) := by
            rw [h3]
        _ = gaussSum (χ.liftNorm E * ψ.liftNorm E) φE *
              jacobiSum (χ.liftNorm E) (ψ.liftNorm E) := by
            rw [MulChar.liftNorm_mul]
            ring
        _ = (-gaussSum (χ.liftNorm E) φE) * (-gaussSum (ψ.liftNorm E) φE) := by
            rw [hJ']
            ring
        _ = (-gaussSum χ φF) ^ Module.finrank F E * (-gaussSum ψ φF) ^ Module.finrank F E := by
            rw [h1, h2]
        _ = (gaussSum χ φF * gaussSum ψ φF) ^ Module.finrank F E := by
            rw [← mul_pow, neg_mul_neg]
        _ = (gaussSum (χ * ψ) φF * jacobiSum χ ψ) ^ Module.finrank F E := by rw [← hJ]
        _ = (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
              (-jacobiSum χ ψ) ^ Module.finrank F E := by
            rw [← mul_pow, neg_mul_neg]
    have hne : (-gaussSum (χ * ψ) φF) ^ Module.finrank F E ≠ 0 := pow_ne_zero _ <|
      neg_ne_zero.2 <| gaussSum_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (χ * ψ)
        (FiniteField.isPrimitive_stdAddChar F)
    exact mul_left_cancel₀ hne hprod

/-- A root of unity `u` in an integral domain is annihilated by the cyclotomic polynomial
`Φ_{orderOf u}(X)` over `ℤ`. -/
private theorem eval_cyclotomic_orderOf_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : m ≠ 0) (u : rootsOfUnity m R) :
    Polynomial.aeval ((u : Rˣ) : R) (Polynomial.cyclotomic (orderOf (u : Rˣ)) ℤ) = 0 := by
  let d := orderOf (u : Rˣ)
  have hu_fin : IsOfFinOrder (u : Rˣ) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, (mem_rootsOfUnity m _).1 u.prop⟩
  have hdpos : 0 < d := orderOf_pos_iff.2 hu_fin
  have hprod :
      ∏ k ∈ d.divisors, Polynomial.aeval ((u : Rˣ) : R) (Polynomial.cyclotomic k ℤ) = 0 := by
    rw [← map_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hdpos ℤ, map_sub, map_pow,
      map_one, Polynomial.aeval_X]
    have hpow : (u : Rˣ) ^ d = 1 := pow_orderOf_eq_one (u : Rˣ)
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one, sub_self]
  obtain ⟨k, hkmem, hk⟩ := Finset.prod_eq_zero_iff.1 hprod
  have hkdvd : k ∣ d := Nat.dvd_of_mem_divisors hkmem
  have hkpow : (u : Rˣ) ^ k = 1 := Units.ext <| by
    have hzero : Polynomial.aeval ((u : Rˣ) : R) (Polynomial.X ^ k - 1 : Polynomial ℤ) = 0 := by
      obtain ⟨q, hq⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one k ℤ
      rw [hq, map_mul, hk, zero_mul]
    simpa [sub_eq_zero] using hzero
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hkpow
  rwa [Nat.dvd_antisymm hkdvd hdk] at hk

/-- Any `m`-th root of unity `u` in an integral domain `R` lifts to a root of unity `z` in an
integral domain `A` equipped with an injective ring homomorphism `A →+* ℂ` and a ring homomorphism
`A →+* R` sending `z` to `u`. -/
private theorem exists_cyclotomic_lift {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : m ≠ 0) (u : rootsOfUnity m R) :
    ∃ (A : Type) (_ : CommRing A) (ι : A →+* ℂ) (f : A →+* R) (z : rootsOfUnity m A),
      Function.Injective ι ∧ f ((z : Aˣ) : A) = ((u : Rˣ) : R) := by
  let d := orderOf (u : Rˣ)
  have hu_fin : IsOfFinOrder (u : Rˣ) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, (mem_rootsOfUnity m _).1 u.prop⟩
  have hdpos : 0 < d := orderOf_pos_iff.2 hu_fin
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one ((mem_rootsOfUnity m _).1 u.prop)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hdpos.ne'
  have hmin : Polynomial.cyclotomic d ℤ = minpoly ℤ ζ := Polynomial.cyclotomic_eq_minpoly hζ hdpos
  let A := AdjoinRoot (minpoly ℤ ζ)
  let ι : A →+* ℂ := (Algebra.adjoin ℤ ({ζ} : Set ℂ)).val.toRingHom.comp
    (minpoly.equivAdjoin (hζ.isIntegral hdpos)).toRingHom
  have hι : Function.Injective ι :=
    Subtype.val_injective.comp (minpoly.equivAdjoin (hζ.isIntegral hdpos)).injective
  have hu_eval : (minpoly ℤ ζ).eval₂ (Int.castRingHom R) ((u : Rˣ) : R) = 0 := by
    rw [← hmin, Subsingleton.elim (Int.castRingHom R) (algebraMap ℤ R), ← Polynomial.aeval_def]
    exact eval_cyclotomic_orderOf_eq_zero hm u
  let f : A →+* R := AdjoinRoot.lift (Int.castRingHom R) ((u : Rˣ) : R) hu_eval
  let z0 : A := AdjoinRoot.root (minpoly ℤ ζ)
  have hιz : ι z0 = ζ := by
    change (((minpoly.equivAdjoin (hζ.isIntegral hdpos)) (AdjoinRoot.mk (minpoly ℤ ζ)
      Polynomial.X) : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) = ζ
    simp [minpoly.coe_equivAdjoin]
  have hz_pow : z0 ^ d = 1 := hι (by rw [map_pow, map_one, hιz, hζ.pow_eq_one])
  let zUnit : Aˣ := ⟨z0, z0 ^ (d - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hdpos, hz_pow],
    by rw [← pow_succ, Nat.sub_add_cancel hdpos, hz_pow]⟩
  have hzUnit : zUnit ∈ rootsOfUnity m A := (mem_rootsOfUnity' m _).2 <| by
    obtain ⟨q, hq⟩ := hdm
    change z0 ^ m = 1
    rw [hq, pow_mul, hz_pow, one_pow]
  exact ⟨A, inferInstance, ι, f, ⟨zUnit, hzUnit⟩, hι, AdjoinRoot.lift_root hu_eval⟩

/-- **The Hasse–Davenport lifting relation for Jacobi sums.** For a finite extension `E / F` of
finite fields and multiplicative characters `χ` and `ψ` of `F` with values in an integral domain
`R` that are not both trivial, `-J(χ ∘ N_{E/F}, ψ ∘ N_{E/F}) = (-J(χ, ψ)) ^ [E : F]`. -/
theorem jacobiSum_lift {F : Type*} [Field F] [Fintype F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] {R : Type*} [CommRing R] [IsDomain R] {χ ψ : MulChar F R}
    (h : χ ≠ 1 ∨ ψ ≠ 1) :
    -jacobiSum (χ.liftNorm E) (ψ.liftNorm E) = (-jacobiSum χ ψ) ^ Module.finrank F E := by
  let m := Nat.card Fˣ
  have hm : m ≠ 0 := Nat.card_pos.ne'
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := rootsOfUnity m R)
  have hu_fin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.2
    ⟨m, Nat.pos_of_ne_zero hm, Subtype.ext ((mem_rootsOfUnity m _).1 u.prop)⟩
  obtain ⟨k₁, hk₁⟩ :=
    hu_fin.mem_powers_iff_mem_zpowers.2 (hu (MulChar.mulEquivRootsOfUnityOfGenerator hγ χ))
  obtain ⟨k₂, hk₂⟩ :=
    hu_fin.mem_powers_iff_mem_zpowers.2 (hu (MulChar.mulEquivRootsOfUnityOfGenerator hγ ψ))
  obtain ⟨A, hA_ring, ι, f, z, hι, hf_z⟩ := exists_cyclotomic_lift hm u
  let ωA : MulChar F A := (MulChar.mulEquivRootsOfUnityOfGenerator hγ).symm z
  let χA : MulChar F A := ωA ^ k₁
  let ψA : MulChar F A := ωA ^ k₂
  have hχ_f : χA.ringHomComp f = χ := (MulChar.mulEquivRootsOfUnityOfGenerator hγ).injective <|
    Subtype.ext <| Units.ext <| by
      rw [MulChar.mulEquivRootsOfUnityOfGenerator_apply, MulChar.ringHomComp_apply,
        MulChar.pow_apply_coe, map_pow, MulChar.mulEquivRootsOfUnityOfGenerator_symm_apply, hf_z,
        ← hk₁]
      simp [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  have hψ_f : ψA.ringHomComp f = ψ := (MulChar.mulEquivRootsOfUnityOfGenerator hγ).injective <|
    Subtype.ext <| Units.ext <| by
      rw [MulChar.mulEquivRootsOfUnityOfGenerator_apply, MulChar.ringHomComp_apply,
        MulChar.pow_apply_coe, map_pow, MulChar.mulEquivRootsOfUnityOfGenerator_symm_apply, hf_z,
        ← hk₂]
      simp [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  have hA : χA ≠ 1 ∨ ψA ≠ 1 := h.elim
    (fun hχ ↦ Or.inl fun h1 ↦ hχ (by rw [← hχ_f, h1, MulChar.ringHomComp_one]))
    (fun hψ ↦ Or.inr fun h1 ↦ hψ (by rw [← hψ_f, h1, MulChar.ringHomComp_one]))
  have hℂ : χA.ringHomComp ι ≠ 1 ∨ ψA.ringHomComp ι ≠ 1 := hA.elim
    (fun hχ ↦ Or.inl fun h1 ↦ hχ (MulChar.ext fun x ↦ hι <| by
      simpa [MulChar.ringHomComp_apply] using congrArg (fun φ : MulChar F ℂ ↦ φ x) h1))
    (fun hψ ↦ Or.inr fun h1 ↦ hψ (MulChar.ext fun x ↦ hι <| by
      simpa [MulChar.ringHomComp_apply] using congrArg (fun φ : MulChar F ℂ ↦ φ x) h1))
  have hidℂ := jacobiSum_lift_complex E hℂ
  rw [MulChar.liftNorm_ringHomComp, MulChar.liftNorm_ringHomComp, jacobiSum_ringHomComp,
    jacobiSum_ringHomComp, ← map_neg, ← map_neg, ← map_pow] at hidℂ
  have hidR := congrArg f (hι hidℂ)
  rw [map_neg, map_pow, map_neg, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp,
    ← MulChar.liftNorm_ringHomComp, ← MulChar.liftNorm_ringHomComp, hχ_f, hψ_f] at hidR
  exact hidR

end Lift

section Norm

/-- The absolute value of a complex Jacobi sum `J(χ, ψ)` is `1` when `χ ≠ 1` and `χ * ψ = 1`. -/
theorem norm_jacobiSum_of_mul_eq_one {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hmul : χ * ψ = 1) : ‖jacobiSum χ ψ‖ = 1 := by
  have hψ : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [hψ, jacobiSum_nontrivial_inv hχ, norm_neg, ← Units.coe_neg_one, MulChar.norm_apply_unit]

/-- The absolute value of a complex Jacobi sum `J(χ, ψ)` is `√(#F)` when `χ ≠ 1`, `ψ ≠ 1`, and
`χ * ψ ≠ 1`. -/
theorem norm_jacobiSum_of_mul_ne_one {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : χ * ψ ≠ 1) : ‖jacobiSum χ ψ‖ = √(Fintype.card F) := by
  have hφ := FiniteField.isPrimitive_stdAddChar F
  have hJ := congrArg norm (jacobiSum_mul_nontrivial hmul (FiniteField.stdAddChar F))
  rw [norm_mul, norm_mul, norm_gaussSum hmul hφ, norm_gaussSum hχ hφ, norm_gaussSum hψ hφ] at hJ
  have hpos : 0 < √(Fintype.card F) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  exact mul_left_cancel₀ hpos.ne' hJ

/-- The absolute value of a complex Jacobi sum `J(χ, ψ)` for nontrivial characters `χ` and `ψ`
is `1` if `χ * ψ = 1` and `√(#F)` if `χ * ψ ≠ 1`. -/
theorem norm_jacobiSum {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    [Decidable (χ * ψ = 1)] (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = if χ * ψ = 1 then 1 else √(Fintype.card F) := by
  split_ifs with hmul
  · exact norm_jacobiSum_of_mul_eq_one hχ hmul
  · exact norm_jacobiSum_of_mul_ne_one hχ hψ hmul

/-- For a finite extension `E / F` of finite fields and nontrivial complex characters `χ` and `ψ`
of `F`, `‖J(χ.liftNorm E, ψ.liftNorm E)‖` is `1` if `χ * ψ = 1` and `√(#E)` if `χ * ψ ≠ 1`. -/
theorem norm_jacobiSum_lift {F : Type*} [Field F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] {χ ψ : MulChar F ℂ} [Decidable (χ * ψ = 1)] (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    ‖jacobiSum (χ.liftNorm E) (ψ.liftNorm E)‖ = if χ * ψ = 1 then 1 else √(Fintype.card E) := by
  have hχ' : χ.liftNorm E ≠ 1 := MulChar.liftNorm_eq_one_iff.not.2 hχ
  have hψ' : ψ.liftNorm E ≠ 1 := MulChar.liftNorm_eq_one_iff.not.2 hψ
  split_ifs with hmul
  · exact norm_jacobiSum_of_mul_eq_one hχ' <| by
      rw [← MulChar.liftNorm_mul, hmul, MulChar.liftNorm_one]
  · exact norm_jacobiSum_of_mul_ne_one hχ' hψ' <| by
      rwa [← MulChar.liftNorm_mul, ne_eq, MulChar.liftNorm_eq_one_iff]

end Norm

end TauCeti
