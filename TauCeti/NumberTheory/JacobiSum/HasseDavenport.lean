/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import TauCeti.NumberTheory.MulChar.LiftNorm
import TauCeti.NumberTheory.GaussSum.HasseDavenport
import TauCeti.NumberTheory.JacobiSum.Norm
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.RingTheory.RootsOfUnity.Lift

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
`MulChar.gauss_liftNorm` applied to `χ`, `ψ`, and `χ * ψ`; the case `χ * ψ = 1` reduces via
`jacobiSum_nontrivial_inv` to `N_{E/F}(-1) = (-1) ^ n`. The general statement over any integral
domain `R` transfers the identity from `ℂ` by lifting `χ` and `ψ` along
`TauCeti.exists_cyclotomic_lift`.

## Main results

* `TauCeti.jacobiSum_lift`: `-J(χ.liftNorm E, ψ.liftNorm E) = (-J(χ, ψ)) ^ [E : F]` for characters
  valued in any integral domain `R` with `χ ≠ 1 ∨ ψ ≠ 1`.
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
      neg_neg, neg_neg, MulChar.liftNorm_apply, ← (algebraMap F E).map_one,
      ← (algebraMap F E).map_neg, Algebra.norm_algebraMap, map_pow]
  · have hmul' : χ.liftNorm E * ψ.liftNorm E ≠ 1 := by
      rw [← MulChar.liftNorm_mul]
      exact MulChar.liftNorm_eq_one_iff.not.2 hmul
    let φF := FiniteField.stdAddChar F
    let φE := FiniteField.stdAddChar E
    have hJ := jacobiSum_mul_nontrivial hmul φF
    have hJ' := jacobiSum_mul_nontrivial hmul' φE
    have h1 := MulChar.gauss_liftNorm E χ
    have h2 := MulChar.gauss_liftNorm E ψ
    have h3 := MulChar.gauss_liftNorm E (χ * ψ)
    rw [MulChar.gauss_def, MulChar.gauss_def] at h1 h2 h3
    have hprod : (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
          (-jacobiSum (χ.liftNorm E) (ψ.liftNorm E)) =
        (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
          (-jacobiSum χ ψ) ^ Module.finrank F E := by
      calc (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
              (-jacobiSum (χ.liftNorm E) (ψ.liftNorm E))
          = gaussSum (χ.liftNorm E * ψ.liftNorm E) φE *
              jacobiSum (χ.liftNorm E) (ψ.liftNorm E) := by
            rw [← h3, neg_mul_neg, MulChar.liftNorm_mul]
        _ = (-gaussSum (χ.liftNorm E) φE) * (-gaussSum (ψ.liftNorm E) φE) := by
            rw [hJ', ← neg_mul_neg]
        _ = ((-gaussSum χ φF) * (-gaussSum ψ φF)) ^ Module.finrank F E := by
            rw [h1, h2, ← mul_pow]
        _ = (gaussSum (χ * ψ) φF * jacobiSum χ ψ) ^ Module.finrank F E := by
            rw [neg_mul_neg, ← hJ]
        _ = (-gaussSum (χ * ψ) φF) ^ Module.finrank F E *
              (-jacobiSum χ ψ) ^ Module.finrank F E := by
            rw [← mul_pow, neg_mul_neg]
    have hne : (-gaussSum (χ * ψ) φF) ^ Module.finrank F E ≠ 0 := pow_ne_zero _ <|
      neg_ne_zero.2 <| gaussSum_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (χ * ψ)
        (FiniteField.isPrimitive_stdAddChar F)
    exact mul_left_cancel₀ hne hprod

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
  obtain ⟨A, _, _, ι, f, z, hι, hf_z⟩ := exists_cyclotomic_lift hm u
  let ωA : MulChar F A := (MulChar.mulEquivRootsOfUnityOfGenerator hγ).symm z
  let χA : MulChar F A := ωA ^ k₁
  let ψA : MulChar F A := ωA ^ k₂
  have h_comp (φ : MulChar F R) (k : ℕ)
      (hk : u ^ k = MulChar.mulEquivRootsOfUnityOfGenerator hγ φ) :
      (ωA ^ k).ringHomComp f = φ :=
    (MulChar.mulEquivRootsOfUnityOfGenerator hγ).injective <| Subtype.ext <| Units.ext <| by
      rw [MulChar.mulEquivRootsOfUnityOfGenerator_apply, MulChar.ringHomComp_apply,
        MulChar.pow_apply_coe, map_pow, MulChar.mulEquivRootsOfUnityOfGenerator_symm_apply, hf_z,
        ← hk]
      simp [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  have hχ_f : χA.ringHomComp f = χ := h_comp χ k₁ hk₁
  have hψ_f : ψA.ringHomComp f = ψ := h_comp ψ k₂ hk₂
  have hA : χA ≠ 1 ∨ ψA ≠ 1 := h.elim
    (fun hχ ↦ Or.inl fun h1 ↦ hχ (by rw [← hχ_f, h1, MulChar.ringHomComp_one]))
    (fun hψ ↦ Or.inr fun h1 ↦ hψ (by rw [← hψ_f, h1, MulChar.ringHomComp_one]))
  have hℂ : χA.ringHomComp ι ≠ 1 ∨ ψA.ringHomComp ι ≠ 1 := by
    simpa only [MulChar.ringHomComp_ne_one_iff hι] using hA
  have hidℂ := jacobiSum_lift_complex E hℂ
  rw [MulChar.liftNorm_ringHomComp, MulChar.liftNorm_ringHomComp, jacobiSum_ringHomComp,
    jacobiSum_ringHomComp, ← map_neg, ← map_neg, ← map_pow] at hidℂ
  have hidR := congrArg f (hι hidℂ)
  rw [map_neg, map_pow, map_neg, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp,
    ← MulChar.liftNorm_ringHomComp, ← MulChar.liftNorm_ringHomComp, hχ_f, hψ_f] at hidR
  exact hidR

end Lift

section Norm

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
