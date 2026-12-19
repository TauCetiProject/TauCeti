/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Defect.Cone
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import Mathlib.Algebra.CharP.Frobenius

/-!
# Power packing of bounded-defect forms

Let `T` be a Frobenius cycle over a ring `K` of characteristic `T.p`, and let `m = T.q ^ j` be a
power of `q = T.q = T.P ^ N`. In characteristic `T.p`, raising to the power `m` fixes the values
of every letter map `T.ι s`, so the twisted action `T.twistedAction g` commutes with variable
expansion `x ↦ x ^ m` (`TauCeti.FrobeniusCycle.twistedAction_commute_expand`).

Given a family `F` of forms of degree `n` in each letter, indexed by residue classes
`u : Fin k × ZMod N → Fin m` modulo `m`, `powerPacking a n m F` packs them injectively into one
polynomial `∑ u, expand m (formToMvPolynomial (F u)) * monomial (residueExponent a u) 1`, where
`residueExponent a u` lies in the class `u` modulo `m` and has degree in `[m * k, m * k + m]` in
each letter. When every `F u` lies in `T.defectConditions k n a a' ⊥ (3 * t)` and `g` lies in the
two-block Levi subgroup at `a'`, any occurring exponent `α` of `T.twistedAction g (powerPacking F)`
whose defect along the simple roots inside the blocks is nonpositive satisfies
`(fun y ↦ (α y : ℝ) / m) ∈ T.defectCone a (4 * t) ∩ degreeSlab k (fun _ ↦ n + k + 1)`.

## Main definitions

* `TauCeti.FrobeniusCycle.residueExponent`: the representative of a residue class `u` modulo `m`
  with degree in `[m * k, m * k + m]` in each letter.
* `TauCeti.FrobeniusCycle.powerPacking`: the `K`-linear packing of forms indexed by residue
  classes modulo `m` into `MvPolynomial (Fin k × ZMod N) K`.

## Main results

* `TauCeti.FrobeniusCycle.ι_pow_q_pow` and `TauCeti.FrobeniusCycle.twistedAction_commute_expand`:
  in characteristic `T.p`, `T.twistedAction g` commutes with `MvPolynomial.expand (T.q ^ j)`.
* `TauCeti.FrobeniusCycle.coeff_powerPacking` and `TauCeti.FrobeniusCycle.powerPacking_injective`:
  the packed terms do not interfere, so `powerPacking` is injective.
* `TauCeti.FrobeniusCycle.twistedAction_powerPacking`,
  `TauCeti.FrobeniusCycle.exists_eq_add_of_coeff_twistedAction_powerPacking`,
  `TauCeti.FrobeniusCycle.sum_mem_Icc_of_coeff_twistedAction_powerPacking`,
  `TauCeti.FrobeniusCycle.defect_le_of_coeff_twistedAction_powerPacking`, and
  `TauCeti.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab`: degree and defect bounds for
  occurring exponents of Levi translates of packed bounded-defect forms.

## Provenance

Adapted from `New.FrobeniusCycle.embedding_pow_q_pow`,
`New.FrobeniusCycle.polyAction_commute_expand`, `New.residueExponent`, `New.powerPacking`,
`New.coeff_powerPacking`, `New.FrobeniusCycle.polyAction_powerPacking`,
`New.FrobeniusCycle.exists_eq_add_of_coeff_polyAction_powerPacking`,
`New.FrobeniusCycle.sum_mem_Icc_of_coeff_polyAction_powerPacking`,
`New.FrobeniusCycle.weight_defectWeight_le_of_coeff_polyAction_powerPacking`, and
`New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab` in
`New/UpperBound/ElementaryDivisors/DefectCount.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC, commit `72fead1`).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public noncomputable section

open Finset Finsupp IsLocalRing Matrix MvPolynomial TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

/-! ### Commutation with `expand` in characteristic `T.p` -/

section Expand

variable {W K : Type*} [CommRing W] [IsLocalRing W] [CommRing K] {N k : ℕ}
  (T : FrobeniusCycle W K N)

/-- In characteristic `T.p`, every value of `T.ι s` is fixed by raising to the power `T.q ^ j`. -/
theorem ι_pow_q_pow [CharP K T.p] (s : ZMod N) (y : W) (j : ℕ) :
    T.ι s y ^ T.q ^ j = T.ι s y := by
  have hdvd := T.dvd_ι_add_natCast_sub_pow s y (N * j)
  have hs : s + ((N * j : ℕ) : ZMod N) = s := by
    simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [hs, CharP.cast_eq_zero K T.p, zero_dvd_iff, sub_eq_zero] at hdvd
  rw [T.q_def, ← pow_mul, ← hdvd]

/-- In characteristic `T.p`, the twisted action `T.twistedAction g` commutes with variable
expansion `x ↦ x ^ m` for every power `m = T.q ^ j`. -/
theorem twistedAction_commute_expand [CharP K T.p] {m j : ℕ} (hm : m = T.q ^ j)
    (g : GL (Fin k) W) :
    Commute (T.twistedAction g) (expand m) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hpow : m = T.p ^ (T.e * (N * j)) := by
    rw [hm, T.q_def, T.P_def, ← pow_mul, ← pow_mul]
  have hfixed (s : ZMod N) (y : W) : T.ι s y ^ m = T.ι s y := by
    rw [hm, T.ι_pow_q_pow]
  have hmat (s : ZMod N) (b c : Fin k) : T.letterMatrix s g b c ^ m = T.letterMatrix s g b c := by
    cases hs : T.isEven s
    · rw [T.letterMatrix_of_not_isEven hs, Matrix.map_apply, Matrix.transpose_apply, hfixed]
    · rw [T.letterMatrix_of_isEven hs, Matrix.map_apply, hfixed]
  refine MvPolynomial.algHom_ext fun ⟨c, s⟩ ↦ ?_
  change T.twistedAction g (expand m (X (c, s))) = expand m (T.twistedAction g (X (c, s)))
  rw [expand_X, map_pow, T.twistedAction_X, map_sum, hpow, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_eq_C_mul, mul_pow, ← C_pow, ← hpow, hmat, map_mul, expand_C, expand_X]

end Expand

/-! ### Residue exponents and power packing -/

section Packing

variable {N k : ℕ} [NeZero N] {K : Type*} [CommRing K]

/-- An exponent in the residue class `u` modulo `m` whose degree in each letter `s` lies in
`[m * k, m * k + m]`: `m * (k - (∑ b, (u (b, s)).val) / m)` is added at `(a, s)`. -/
def residueExponent (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) : Fin k × ZMod N →₀ ℕ :=
  equivFunOnFinite.symm fun x : Fin k × ZMod N ↦
    (u x).val + m * if x.1 = a then k - (∑ b : Fin k, (u (b, x.2)).val) / m else 0

/-- `residueExponent a u` represents the residue class `u` modulo `m`. -/
theorem residueExponent_mod (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m)
    (x : Fin k × ZMod N) :
    residueExponent a u x % m = (u x).val := by
  rw [residueExponent, equivFunOnFinite_symm_apply_apply, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (u x).isLt]

/-- The degree of `residueExponent a u` in each letter `s` lies in `[m * k, m * k + m]`. -/
theorem sum_residueExponent_mem_Icc (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m)
    (s : ZMod N) :
    ∑ b : Fin k, residueExponent a u (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  set d : ℕ := ∑ b : Fin k, (u (b, s)).val with hd
  have hsum : ∑ b : Fin k, residueExponent a u (b, s) = d + m * (k - d / m) := by
    simp [residueExponent, Finset.sum_add_distrib, hd]
  have hle : d ≤ m * k :=
    calc d ≤ ∑ _b : Fin k, m := Finset.sum_le_sum fun b _ ↦ (u (b, s)).isLt.le
      _ = m * k := by simp [mul_comm]
  have hsplit : m * (k - d / m) + m * (d / m) = m * k := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_of_le_mul hle)]
  have hdiv : m * (d / m) + d % m = d := Nat.div_add_mod d m
  have hmod : d % m < m := Nat.mod_lt d (u (a, s)).pos
  rw [hsum, Set.mem_Icc]
  omega

/-- Linear map turning a form of degree `n` in each letter into its polynomial. -/
private def formToMvPolynomialLinear (n : ℕ) :
    (Exponent N k n → K) →ₗ[K] MvPolynomial (Fin k × ZMod N) K where
  toFun := formToMvPolynomial
  map_add' F G := by
    ext α
    by_cases hα : ∀ s, ∑ b, α (b, s) = n
    · let β : Exponent N k n := ⟨α, hα⟩
      change (formToMvPolynomial (F + G)).coeff β.val =
        (formToMvPolynomial F + formToMvPolynomial G).coeff β.val
      rw [coeff_formToMvPolynomial, AddMonoidAlgebra.coeff_add, add_apply,
        coeff_formToMvPolynomial, coeff_formToMvPolynomial, Pi.add_apply]
    · rw [coeff_formToMvPolynomial_eq_zero _ hα, AddMonoidAlgebra.coeff_add, add_apply,
        coeff_formToMvPolynomial_eq_zero _ hα, coeff_formToMvPolynomial_eq_zero _ hα, add_zero]
  map_smul' c F := by
    ext α
    by_cases hα : ∀ s, ∑ b, α (b, s) = n
    · let β : Exponent N k n := ⟨α, hα⟩
      change (formToMvPolynomial (c • F)).coeff β.val =
        (c • formToMvPolynomial F).coeff β.val
      rw [coeff_formToMvPolynomial, smul_eq_C_mul, coeff_C_mul, coeff_formToMvPolynomial,
        Pi.smul_apply, smul_eq_mul]
    · rw [coeff_formToMvPolynomial_eq_zero _ hα, RingHom.id_apply, smul_eq_C_mul, coeff_C_mul,
        coeff_formToMvPolynomial_eq_zero _ hα, mul_zero]

/-- Packing of a family `F` of forms of degree `n` in each letter, indexed by residue classes
`u : Fin k × ZMod N → Fin m`, into `∑ u, expand m (formToMvPolynomial (F u)) * x ^ γ u`. -/
def powerPacking (a : Fin k) (n m : ℕ) :
    ((Fin k × ZMod N → Fin m) → Exponent N k n → K) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
  ∑ u : Fin k × ZMod N → Fin m, LinearMap.mulRight K (monomial (residueExponent a u) 1) ∘ₗ
    (expand m).toLinearMap ∘ₗ formToMvPolynomialLinear n ∘ₗ LinearMap.proj u

/-- Explicit sum formula for `powerPacking`. -/
theorem powerPacking_apply (a : Fin k) (n m : ℕ)
    (F : (Fin k × ZMod N → Fin m) → Exponent N k n → K) :
    powerPacking a n m F = ∑ u : Fin k × ZMod N → Fin m,
      expand m (formToMvPolynomial (F u)) * monomial (residueExponent a u) 1 := by
  simp [powerPacking, formToMvPolynomialLinear]

private theorem expand_formToMvPolynomial (n m : ℕ) (G : Exponent N k n → K) :
    expand m (formToMvPolynomial G) = ∑ δ : Exponent N k n, monomial (m • δ.val) (G δ) := by
  classical
  have h1 : formToMvPolynomial G = ∑ δ : Exponent N k n, monomial δ.val (G δ) := by
    ext α
    by_cases hα : ∀ s, ∑ b, α (b, s) = n
    · rw [coeff_formToMvPolynomial G ⟨α, hα⟩, coeff_sum]
      rw [Finset.sum_eq_single (⟨α, hα⟩ : Exponent N k n)
        (fun δ _ hδ ↦ by rw [coeff_monomial, ite_eq_right fun h ↦ hδ (Subtype.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [coeff_monomial, ite_eq_left rfl]
    · rw [coeff_formToMvPolynomial_eq_zero G hα, coeff_sum]
      exact (Finset.sum_eq_zero fun δ _ ↦ by
        rw [coeff_monomial, ite_eq_right fun h : α = δ.val ↦ hα (h.symm ▸ δ.property)]).symm
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun δ _ ↦ expand_monomial m δ.val (G δ)

/-- The packed terms do not interfere: the coefficient at `m • β.val + residueExponent a u` is
`F u β`. -/
theorem coeff_powerPacking {n m : ℕ} {a : Fin k}
    (F : (Fin k × ZMod N → Fin m) → Exponent N k n → K)
    (u : Fin k × ZMod N → Fin m) (β : Exponent N k n) :
    (powerPacking a n m F).coeff (m • β.val + residueExponent a u) = F u β := by
  classical
  have hclass (v : Fin k × ZMod N → Fin m) (δ : Exponent N k n)
      (heq : m • δ.val + residueExponent a v = m • β.val + residueExponent a u) : v = u := by
    ext x
    have hx := congrArg (fun f : Fin k × ZMod N →₀ ℕ ↦ f x % m) heq
    simpa only [add_apply, smul_apply, smul_eq_mul, Nat.mul_add_mod, residueExponent_mod] using hx
  simp only [powerPacking_apply, expand_formToMvPolynomial, Finset.sum_mul, monomial_mul_monomial,
    mul_one, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single u (fun v _ hv ↦
    Finset.sum_eq_zero fun δ _ ↦ ite_eq_right fun heq ↦ hv (hclass v δ heq.symm))
    (fun hu ↦ absurd (Finset.mem_univ u) hu)]
  have hm_ne : m ≠ 0 := (u (a, 0)).pos.ne'
  rw [Finset.sum_eq_single β (fun δ _ hδ ↦ ite_eq_right fun heq ↦ hδ <| by
      have h1 := add_right_cancel heq.symm
      exact Exponent.ext fun x ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm_ne)
        (congrArg (fun f : Fin k × ZMod N →₀ ℕ ↦ f x) h1))
    (fun hβ ↦ absurd (Finset.mem_univ β) hβ), ite_eq_left rfl]

/-- `powerPacking` is injective. -/
theorem powerPacking_injective (a : Fin k) (n m : ℕ) :
    Function.Injective (powerPacking (N := N) (K := K) a n m) := fun F G h ↦ by
  funext u β
  rw [← coeff_powerPacking F u β, h, coeff_powerPacking G u β]

end Packing

/-! ### Levi translates of packed bounded-defect forms -/

section Translates

variable {W K : Type*} [CommRing W] [IsLocalRing W] [CommRing K] {N k : ℕ}
  (T : FrobeniusCycle W K N)

/-- Translating a packed polynomial by `g ∈ GL_k(W)` in characteristic `T.p` translates each form
`F u` by `T.letterRep n g` and each monomial `x ^ residueExponent a u` by `T.twistedAction g`. -/
theorem twistedAction_powerPacking [CharP K T.p] {n m j : ℕ} {a : Fin k}
    {g : GL (Fin k) W} {F : (Fin k × ZMod N → Fin m) → Exponent N k n → K} (hm : m = T.q ^ j) :
    letI := T.neZero
    T.twistedAction g (powerPacking a n m F) =
      ∑ u : Fin k × ZMod N → Fin m, ∑ δ : Exponent N k n,
        monomial (m • δ.val) ((T.letterRep n g *ᵥ F u) δ) *
          T.twistedAction g (monomial (residueExponent a u) 1) := by
  let := T.neZero
  have hcomm (f : MvPolynomial (Fin k × ZMod N) K) :
      T.twistedAction g (expand m f) = expand m (T.twistedAction g f) :=
    AlgHom.congr_fun (T.twistedAction_commute_expand hm g).eq f
  simp only [powerPacking_apply, map_sum, map_mul, hcomm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [T.twistedAction_formToMvPolynomial, expand_formToMvPolynomial, Finset.sum_mul]

/-- Every occurring exponent `α` of a translate `T.twistedAction g (powerPacking a n m F)` splits
as `m • δ.val + ε`, where `δ` occurs in `T.letterRep n g *ᵥ F u` for some `u` and `ε` has degree
in `[m * k, m * k + m]` in each letter. -/
theorem exists_eq_add_of_coeff_twistedAction_powerPacking [CharP K T.p] {n m j : ℕ} {a : Fin k}
    {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponent N k n → K} (hm : m = T.q ^ j)
    (hα : (letI := T.neZero; T.twistedAction g (powerPacking a n m F)).coeff α ≠ 0) :
    letI := T.neZero
    ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponent N k n) (ε : Fin k × ZMod N →₀ ℕ),
      α = m • δ.val + ε ∧
      (T.letterRep n g *ᵥ F u) δ ≠ 0 ∧
      ∀ s : ZMod N, ∑ b : Fin k, ε (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  classical
  let := T.neZero
  obtain ⟨u, δ, hδ⟩ : ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponent N k n),
      (monomial (m • δ.val) ((T.letterRep n g *ᵥ F u) δ) *
        T.twistedAction g (monomial (residueExponent a u) 1)).coeff α ≠ 0 := by
    by_contra! hzero
    rw [T.twistedAction_powerPacking hm, coeff_sum] at hα
    exact hα (Finset.sum_eq_zero fun u _ ↦ by
      rw [coeff_sum]; exact Finset.sum_eq_zero fun δ _ ↦ hzero u δ)
  obtain ⟨ε, rfl⟩ : ∃ ε, α = m • δ.val + ε := le_iff_exists_add.mp <| by
    by_contra hnot
    simp [coeff_monomial_mul', hnot] at hδ
  rw [coeff_monomial_mul] at hδ
  refine ⟨u, δ, ε, rfl, left_ne_zero_of_mul hδ, fun s ↦ ?_⟩
  have hhom : IsWeightedHomogeneous letterDegree
      (T.twistedAction g (monomial (residueExponent a u) (1 : K)))
      (Finsupp.weight letterDegree (residueExponent a u)) :=
    T.isWeightedHomogeneous_twistedAction g
      (isWeightedHomogeneous_monomial letterDegree (residueExponent a u) (1 : K) rfl)
  have hdeg := congrFun (hhom (right_ne_zero_of_mul hδ)) s
  simp only [weight_letterDegree] at hdeg
  rw [hdeg]
  exact sum_residueExponent_mem_Icc a u s

/-- Every occurring exponent `α` of `T.twistedAction g (powerPacking a n m F)` has degree in
`[m * (n + k), m * (n + k + 1)]` in each letter `s`. -/
theorem sum_mem_Icc_of_coeff_twistedAction_powerPacking [CharP K T.p] {n m j : ℕ} {a : Fin k}
    {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponent N k n → K} (hm : m = T.q ^ j)
    (hα : (letI := T.neZero; T.twistedAction g (powerPacking a n m F)).coeff α ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, α (b, s) ∈ Set.Icc (m * (n + k)) (m * (n + k + 1)) := by
  let := T.neZero
  obtain ⟨u, δ, ε, rfl, -, hε⟩ := T.exists_eq_add_of_coeff_twistedAction_powerPacking hm hα
  have hsum : ∑ b : Fin k, (m • δ.val + ε) (b, s) = m * n + ∑ b : Fin k, ε (b, s) := by
    simp only [add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, δ.property s]
  have hrange := Set.mem_Icc.mp (hε s)
  rw [hsum, Set.mem_Icc]
  constructor <;> linarith

/-- When every `F u` lies in `T.defectConditions k n a a' ⊥ h` and `g` lies in the two-block Levi
subgroup at `a'`, every occurring exponent `α` of `T.twistedAction g (powerPacking a n m F)` has
defect at most `m * (h + 2 * (k + 1))` along `(a, a')` at every letter `i`. -/
theorem defect_le_of_coeff_twistedAction_powerPacking [CharP K T.p] {n m j : ℕ} {a a' : Fin k}
    {h : ℝ} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponent N k n → K} (hm : m = T.q ^ j)
    (hF : ∀ u, F u ∈ T.defectConditions k n a a' ⊥ h)
    (hg : g ∈ leviSubgroup (twoBlockLabel a') W)
    (hα : (letI := T.neZero; T.twistedAction g (powerPacking a n m F)).coeff α ≠ 0) (i : ZMod N) :
    T.defect a a' i α ≤ m * (h + 2 * (k + 1)) := by
  let := T.neZero
  obtain ⟨u, δ, ε, rfl, hδ, hε⟩ := T.exists_eq_add_of_coeff_twistedAction_powerPacking hm hα
  have hδ_le : T.defect a a' i δ.val ≤ h := not_lt.mp fun hlt ↦
    hδ (Ideal.mem_bot.mp ((T.mem_defectConditions_iff.mp (hF u)) g hg δ ⟨i, hlt⟩))
  have hε_le : |T.defect a a' i ε| ≤ 2 * ((m * k + m : ℕ) : ℝ) :=
    T.abs_defect_le a a' i fun s ↦ (hε s).2
  rw [map_add, map_nsmul, nsmul_eq_mul]
  push_cast at hε_le
  linarith [mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg m), le_of_abs_le hε_le]

/-- Rescaling an occurring exponent `α` of a Levi translate of packed bounded-defect forms
(whose defect along intra-block simple roots is nonpositive) by `1 / m` lands in
`T.defectCone a (4 * t) ∩ degreeSlab k (fun _ ↦ n + k + 1)`. -/
theorem div_mem_defectCone_inter_degreeSlab [CharP K T.p] {a a' : Fin k} (ha : a.val + 1 = a'.val)
    {n m j : ℕ} (hm : m = T.q ^ j) {t : ℝ} (ht : 2 * (k + 1) ≤ t)
    {F : (Fin k × ZMod N → Fin m) → Exponent N k n → K}
    (hF : ∀ u, F u ∈ T.defectConditions k n a a' ⊥ (3 * t))
    {g : GL (Fin k) W} (hg : g ∈ leviSubgroup (twoBlockLabel a') W)
    {α : Fin k × ZMod N →₀ ℕ}
    (hα : (letI := T.neZero; T.twistedAction g (powerPacking a n m F)).coeff α ≠ 0)
    (hnonpos : ∀ (b b' : Fin k), b'.val = b.val + 1 → twoBlockLabel a' b = twoBlockLabel a' b' →
      ∀ s, T.defect b b' s α ≤ 0) :
    (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 := by
  let := T.neZero
  have hm_pos : (0 : ℝ) < m := by
    rw [hm, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (zero_lt_one.trans T.one_lt_q)) j
  refine ⟨T.mem_defectCone.mpr fun i b b' hb ↦ ?_,
    mem_degreeSlab.mpr ⟨fun _ ↦ by positivity, fun s ↦ ?_⟩⟩
  · have hdot : (T.defectWeight b b' i ⬝ᵥ fun y ↦ (α y : ℝ) / m) = T.defect b b' i α / m := by
      rw [dotProduct, T.defect_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdot, div_le_iff₀' hm_pos]
    split_ifs with hba
    · subst hba
      have hb' : b' = a' := Fin.ext (by omega)
      subst hb'
      calc T.defect b b' i α ≤ m * (3 * t + 2 * (k + 1)) :=
            T.defect_le_of_coeff_twistedAction_powerPacking hm hF hg hα i
        _ ≤ m * (4 * t) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    · have hblock : twoBlockLabel a' b = twoBlockLabel a' b' := by
        rw [twoBlockLabel_eq_iff]
        have hne : b.val ≠ a.val := fun h ↦ hba (Fin.ext h)
        omega
      simpa only [mul_zero] using hnonpos b b' hb.symm hblock i
  · obtain ⟨hlow, hup⟩ := T.sum_mem_Icc_of_coeff_twistedAction_powerPacking hm hα s
    rw [← Finset.sum_div, ← Nat.cast_sum, Set.mem_Icc, le_div_iff₀' hm_pos, div_le_iff₀' hm_pos,
      add_sub_cancel_right]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩

end Translates

end TauCeti.FrobeniusCycle
