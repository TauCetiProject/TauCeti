/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.MvPolynomial.CombinatorialNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

/-!
# A deep form has a costly coefficient

Let `T` be a Frobenius cycle over an integral domain `K` of characteristic `p`. Give the variable
`x (b, s)` the weight `0` if it is shallow for `r`, `1 / P` if it is deep and `b < 2 r`, and
`1 / P ^ (2 r)` if it is deep and `2 r ≤ b`. For `2 r ≤ k`, every nonzero form all of whose
translates by `GL_k(W)` have only monomials of depth at least `τ` has a nonzero coefficient at
an exponent of weight at least `τ`.

Write `k = 2 r + m`. The proof translates the form by the unipotent matrices `1 - A`, where `A`
has `r (m + 1)` entries, lifted from the residue field, in the rows `b < r`: one in the column
`r + b` and one in each column `≥ 2 r`. Read with the shallow variables as constants in the field
of rational functions, the form vanishes to order `τ` at the point attached to each `A`. These
`q ^ (r (m + 1))` points satisfy equations `x v ^ κ v = g v` with `g v` of weight below `1`
(Frobenius powers of the linear forms in the entries of `A`, solved by a Vandermonde-type
determinant with disjoint columns), so the weighted Combinatorial Nullstellensatz applies.

## Main results

* `TauCeti.FrobeniusCycle.exists_le_weight_of_mem_deepForms`: a nonzero deep form has a nonzero
  coefficient at an exponent of weight at least its depth.

## References

* The formal proof whose route this follows: L. Alpöge and L. Sernau, grh-lean
  (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh-compact/src/New/TwistedHecke/DeepFormCost.lean`, and its expanded version in the
  community repository `leanprover-community/riemann-hypothesis` at commit
  38dc5337b9244e83d252781133df8c4871f7d0f4, file
  `src/New/UpperBound/ElementaryDivisors/Depth.lean`
  (`New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`).
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti.FrobeniusCycle

variable {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N k : ℕ}

/-- The order `κ x = P ^ e` of the variable `x` in the count of common zeros: `e = 2 r` if `x` is
deep and `2 r ≤ b`, `e = 1` if it is deep and `b < 2 r`, and `e = 0` if it is shallow, so that
`1 / κ x` is the weight of a deep variable. -/
private def deepOrder (T : FrobeniusCycle W R N) (r : ℕ) (x : Fin k × ZMod N) : ℕ :=
  T.P ^ if T.IsDeep r x then if 2 * r ≤ (x.1 : ℕ) then 2 * r else 1 else 0

private theorem nsmul_inv_deepOrder (T : FrobeniusCycle W R N) (r : ℕ) (x : Fin k × ZMod N)
    (e : ℕ) : (if T.IsDeep r x then e else 0) • ((T.deepOrder r x : ℕ) : ℝ)⁻¹ =
      e • if T.IsDeep r x then if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹
        else (T.P : ℝ)⁻¹ else 0 := by
  unfold deepOrder
  split_ifs <;> simp

/-- Shifting the letter by one swaps deep and shallow, so half of the letters make `(b, s)`
deep. -/
private theorem two_mul_sum_isDeep [NeZero N] (T : FrobeniusCycle W R N) (r : ℕ) (b : Fin k) :
    2 * ∑ s : ZMod N, (if T.IsDeep r (b, s) then 1 else 0) = N := by
  have h_pair (s : ZMod N) : (if T.IsDeep r (b, s + 1) then 1 else 0) +
      (if T.IsDeep r (b, s) then 1 else 0) = 1 := by
    simp only [isDeep_iff, T.isEven_add_one]
    cases T.isEven s <;> by_cases hb : r ≤ (b : ℕ) <;> simp [hb]
  have h_shift : ∑ s : ZMod N, (if T.IsDeep r (b, s + 1) then 1 else 0) =
      ∑ s : ZMod N, (if T.IsDeep r (b, s) then 1 else 0) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun s ↦ if T.IsDeep r (b, s) then 1 else 0
  have h := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦ h_pair s
  rw [Finset.sum_add_distrib, h_shift] at h
  simpa [two_mul] using h

/-- The product of the orders is the number `q ^ (r (m + 1))` of families of `r (m + 1)`
residues. -/
private theorem prod_deepOrder [NeZero N] (T : FrobeniusCycle W R N) (r m : ℕ) :
    ∏ x : Fin (2 * r + m) × ZMod N, T.deepOrder r x = T.q ^ (r * (m + 1)) := by
  let c : Fin (2 * r + m) → ℕ := fun b ↦ if 2 * r ≤ (b : ℕ) then 2 * r else 1
  have h_c : ∑ b, c b = 2 * r * (m + 1) := by
    rw [Fin.sum_univ_add]
    have h1 (i : Fin (2 * r)) : c (Fin.castAdd m i) = 1 := by
      simp only [c, Fin.val_castAdd]; split_ifs <;> omega
    have h2 (j : Fin m) : c (Fin.natAdd (2 * r) j) = 2 * r := by
      simp only [c, Fin.val_natAdd]; split_ifs <;> omega
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h_sum : ∑ x : Fin (2 * r + m) × ZMod N, (if T.IsDeep r x then c x.1 else 0) =
      N * (r * (m + 1)) := by
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    calc 2 * ∑ x : Fin (2 * r + m) × ZMod N, (if T.IsDeep r x then c x.1 else 0)
        = ∑ b, c b * N := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have h_s : ∑ s : ZMod N, (if T.IsDeep r (b, s) then c (b, s).1 else 0) =
              c b * ∑ s : ZMod N, (if T.IsDeep r (b, s) then 1 else 0) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
          rw [h_s, mul_left_comm, T.two_mul_sum_isDeep r b]
      _ = 2 * (N * (r * (m + 1))) := by rw [← Finset.sum_mul, h_c]; ring
  rw [T.q_def, ← pow_mul, ← h_sum, ← Finset.prod_pow_eq_pow_sum]
  rfl

/-! ### The positions of the entries -/

variable {r m : ℕ}

/-- The row `b < r` of the position `(b, l)`. -/
private def entryRow (t : Fin r × Option (Fin m)) : Fin (2 * r + m) := ⟨t.1, by omega⟩

/-- The column of the position `(b, l)`: `r + b` if `l` is `none`, `2 r + l` otherwise. -/
private def entryCol : Fin r × Option (Fin m) → Fin (2 * r + m)
  | (b, none) => ⟨r + b, by omega⟩
  | (_, some l) => ⟨2 * r + l, by omega⟩

private theorem entryRow_lt (t : Fin r × Option (Fin m)) : (entryRow t : ℕ) < r := t.1.isLt

private theorem le_entryCol (t : Fin r × Option (Fin m)) : r ≤ (entryCol t : ℕ) := by
  obtain ⟨b, _ | l⟩ := t <;> simp only [entryCol] <;> omega

private theorem entryCol_eq_entryCol_some_iff (t : Fin r × Option (Fin m)) (b : Fin r)
    (l : Fin m) : entryCol t = entryCol (b, some l) ↔ t.2 = some l := by
  obtain ⟨b', _ | l'⟩ := t
  · simp only [entryCol, Fin.ext_iff, reduceCtorEq, iff_false]
    omega
  · simp only [entryCol, Fin.ext_iff, Option.some.injEq]
    omega

private theorem entryCol_eq_entryCol_none_iff (t : Fin r × Option (Fin m)) (b : Fin r) :
    entryCol t = entryCol (b, none) ↔ t = (b, none) := by
  obtain ⟨b', _ | l'⟩ := t
  · simp only [entryCol, Fin.ext_iff, Prod.mk.injEq, and_true]
    omega
  · simp only [entryCol, Fin.ext_iff, Prod.mk.injEq, reduceCtorEq, and_false, iff_false]
    omega

/-- The matrix with the entry `a t` at each position `t`. -/
private def entryMatrix (a : Fin r × Option (Fin m) → W) :
    Matrix (Fin (2 * r + m)) (Fin (2 * r + m)) W :=
  Matrix.of fun b c ↦
    ∑ t : Fin r × Option (Fin m), if entryRow t = b ∧ entryCol t = c then a t else 0

omit [IsLocalRing W] in
private theorem entryMatrix_mul_self (a : Fin r × Option (Fin m) → W) :
    entryMatrix a * entryMatrix a = 0 := by
  ext b c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  simp only [entryMatrix, of_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
  split_ifs with h h'
  · have := le_entryCol t
    have := le_entryCol t'
    have := entryRow_lt t
    have := entryRow_lt t'
    have := congrArg Fin.val h.1
    have := congrArg Fin.val h.2
    have := congrArg Fin.val h'.1
    have := congrArg Fin.val h'.2
    omega
  all_goals simp

/-- The unipotent matrix `1 + A`, with inverse `1 - A`. -/
private def unipotent (a : Fin r × Option (Fin m) → W) : GL (Fin (2 * r + m)) W :=
  ⟨1 + entryMatrix a, 1 - entryMatrix a, by simp [add_mul, mul_sub, entryMatrix_mul_self a],
    by simp [sub_mul, mul_add, entryMatrix_mul_self a]⟩

/-! ### The translates of the deep variables -/

variable {K : Type*} [CommRing K] (T : FrobeniusCycle W K N)

/-- A lift of a residue to `W`. -/
private noncomputable def lift : IsLocalRing.ResidueField W → W :=
  Function.surjInv IsLocalRing.residue_surjective

/-- The coefficient at the position `t` of the linear form by which `1 + A` moves the variable
`v = (c, s)`: `x (b, s)` if `s` is even and `t` lies in the column `c`, `-x (c', s)` if `s` is odd
and `t` lies in the row `c` and the column `c'`, and `0` otherwise. -/
private noncomputable def entryCoeff (v : Fin (2 * r + m) × ZMod N)
    (t : Fin r × Option (Fin m)) : MvPolynomial (Fin (2 * r + m) × ZMod N) K :=
  if T.isEven v.2 then if entryCol t = v.1 then X (entryRow t, v.2) else 0
  else if entryRow t = v.1 then -X (entryCol t, v.2) else 0

/-- The linear form in the shallow variables by which `1 + A` moves the variable `v`, for the
matrix `A` with the lifted entries `y t`. -/
private noncomputable def entryForm (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (v : Fin (2 * r + m) × ZMod N) : MvPolynomial (Fin (2 * r + m) × ZMod N) K :=
  ∑ t, C (T.ι v.2 (lift (y t))) * T.entryCoeff v t

private theorem twistedAction_unipotent_inv_X
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) (v : Fin (2 * r + m) × ZMod N) :
    T.twistedAction (unipotent (lift ∘ y))⁻¹ (X v) = X v - T.entryForm y v := by
  obtain ⟨c, s⟩ := v
  rw [twistedAction_X, entryForm]
  cases hs : T.isEven s
  · rw [T.letterMatrix_of_not_isEven hs, inv_inv]
    simp only [unipotent, entryCoeff, hs, entryMatrix, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.one_apply, of_apply, map_add, add_smul, Finset.sum_add_distrib,
      apply_ite (T.ι s), map_one, map_zero, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_sum, Finset.sum_smul, ite_and, Bool.false_eq_true, ite_false,
      mul_ite, mul_neg, mul_zero, smul_eq_C_mul]
    rw [Finset.sum_comm]
    simp only [Function.comp_apply, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  · rw [T.letterMatrix_of_isEven hs]
    simp only [unipotent, entryCoeff, hs, entryMatrix, Matrix.map_apply, Units.inv_mk,
      Matrix.sub_apply, Matrix.one_apply, of_apply, map_sub, sub_smul, Finset.sum_sub_distrib,
      apply_ite (T.ι s), map_one, map_zero, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, map_sum, Finset.sum_smul, ite_and, mul_ite, mul_zero,
      smul_eq_C_mul]
    rw [Finset.sum_comm]
    simp [Function.comp_apply, eq_comm]

/-! ### Reading the shallow variables as constants -/

section Specialize

variable {L : Type*} [CommRing L]

/-- Keep the deep variables and send the coefficients and the shallow variables into `L`
along `x`. -/
private noncomputable def specialize (r : ℕ) (x : MvPolynomial (Fin k × ZMod N) K →+* L) :
    MvPolynomial (Fin k × ZMod N) K →+* MvPolynomial (Fin k × ZMod N) L :=
  eval₂Hom (C.comp (x.comp C)) fun v ↦ if T.IsDeep r v then X v else C (x (X v))

private theorem specialize_monomial (r : ℕ) (x : MvPolynomial (Fin k × ZMod N) K →+* L)
    (β : Fin k × ZMod N →₀ ℕ) (c : K) :
    T.specialize r x (monomial β c) =
      monomial (β.filter (T.IsDeep r)) (x (monomial (β.filter fun v ↦ ¬T.IsDeep r v) c)) := by
  induction β using Finsupp.induction with
  | zero =>
    rw [Finsupp.filter_zero, Finsupp.filter_zero, monomial_zero', monomial_zero']
    simp only [specialize, eval₂Hom_C, RingHom.comp_apply]
  | single_add v e β _ _ ih =>
    rw [monomial_single_add, map_mul, ih, Finsupp.filter_add, Finsupp.filter_add, map_pow]
    by_cases hv : T.IsDeep r v
    · have h : T.specialize r x (X v) = X v := by
        simp only [specialize, eval₂Hom_X', hv, ↓reduceIte]
      rw [Finsupp.filter_single_of_pos _ hv,
        Finsupp.filter_single_of_neg (fun v ↦ ¬T.IsDeep r v) (not_not.mpr hv), zero_add, h,
        X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    · have h : T.specialize r x (X v) = C (x (X v)) := by
        simp only [specialize, eval₂Hom_X', hv, ↓reduceIte]
      rw [Finsupp.filter_single_of_neg _ hv,
        Finsupp.filter_single_of_pos (fun v ↦ ¬T.IsDeep r v) hv, zero_add, monomial_single_add,
        h, ← map_pow, C_mul_monomial, map_mul x, map_pow x]

/-- A monomial of the specialization comes from a monomial of the polynomial with the same deep
part. -/
private theorem exists_of_mem_support_specialize {r : ℕ}
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} {φ : MvPolynomial (Fin k × ZMod N) K}
    {α : Fin k × ZMod N →₀ ℕ} (hα : α ∈ (T.specialize r x φ).support) :
    ∃ β ∈ φ.support, β.filter (T.IsDeep r) = α := by
  classical
  rw [φ.as_sum, map_sum] at hα
  obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp (support_sum hα)
  rw [specialize_monomial] at hαβ
  exact ⟨β, hβ, (Finset.mem_singleton.mp (support_monomial_subset hαβ)).symm⟩

/-- For an injective `x` the specialization is injective: the monomials with a given deep part
go to the image of a polynomial in the shallow variables. -/
private theorem specialize_injective {r : ℕ} {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) : Function.Injective (T.specialize r x) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  ext α
  change _ = (0 : K)
  by_contra h_ne
  set S := φ.support.filter fun β ↦ β.filter (T.IsDeep r) = α.filter (T.IsDeep r)
  have h_coeff : (T.specialize r x φ).coeff (α.filter (T.IsDeep r)) =
      x (∑ β ∈ S, monomial (β.filter fun v ↦ ¬T.IsDeep r v) (φ.coeff β)) := by
    conv_lhs => rw [φ.as_sum]
    rw [map_sum, coeff_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [specialize_monomial, coeff_monomial]
  have h_eq (β) (hβ : β ∈ S) (h : β.filter (fun v ↦ ¬T.IsDeep r v) =
      α.filter fun v ↦ ¬T.IsDeep r v) : β = α := by
    rw [← Finsupp.filter_add_filter_not β (T.IsDeep r),
      ← Finsupp.filter_add_filter_not α (T.IsDeep r), h, (Finset.mem_filter.mp hβ).2]
  have hαS : α ∈ S := Finset.mem_filter.mpr ⟨mem_support_iff.mpr h_ne, rfl⟩
  have h_sum : ∑ β ∈ S, monomial (β.filter fun v ↦ ¬T.IsDeep r v) (φ.coeff β) = 0 :=
    hx (by rw [← h_coeff, hφ, map_zero]; rfl)
  apply h_ne
  have := congrArg (fun p ↦ p.coeff (α.filter fun v ↦ ¬T.IsDeep r v)) h_sum
  rw [coeff_sum, Finset.sum_eq_single_of_mem α hαS fun β hβ hne ↦ by
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ absurd (h_eq β hβ h) hne, coeff_monomial] at this
  simp only [↓reduceIte] at this
  exact this

end Specialize

/-- If `ψ` sends every deep variable translated by `g⁻¹` into `I`, then it sends a form whose
translate by `g` has no monomial of depth below `τ` into `I ^ τ`. -/
private theorem map_formToMvPolynomial_mem_pow {L : Type*} [CommRing L] {n r τ : ℕ}
    {F : Exponent N k n → K} (hF : F ∈ T.deepForms k n r τ) (g : GL (Fin k) W)
    (ψ : MvPolynomial (Fin k × ZMod N) K →+* L) (I : Ideal L)
    (h_var : ∀ v, T.IsDeep r v → ψ (T.twistedAction g⁻¹ (X v)) ∈ I) :
    ψ (formToMvPolynomial F) ∈ I ^ τ := by
  have hF_eq : formToMvPolynomial F =
      T.twistedAction g⁻¹ (formToMvPolynomial (T.letterRep n g *ᵥ F)) := by
    rw [← twistedAction_formToMvPolynomial, ← AlgHom.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, AlgHom.one_apply]
  set φ := formToMvPolynomial (T.letterRep n g *ᵥ F)
  rw [hF_eq, φ.as_sum, map_sum, map_sum]
  refine Ideal.sum_mem _ fun β hβ_mem ↦ ?_
  have hβ_deg : ∀ s, ∑ b, β (b, s) = n := by
    by_contra h
    exact mem_support_iff.mp hβ_mem (coeff_formToMvPolynomial_eq_zero _ h)
  by_cases hβ : T.depth r β < τ
  · rw [show φ.coeff β = 0 from (coeff_formToMvPolynomial _ ⟨β, hβ_deg⟩).trans
      (T.mem_deepForms_iff.mp hF g ⟨β, hβ_deg⟩ hβ), monomial_zero, map_zero, map_zero]
    exact zero_mem _
  refine Ideal.pow_le_pow_right (not_lt.mp hβ) ?_
  rw [monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod, depth_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun v _ ↦ ?_)
  rw [map_pow, map_pow]
  split_ifs with hv
  · exact Ideal.pow_mem_pow (h_var v hv) _
  · simp

/-! ### The common zeros -/

/-- `ι s` detects residues. -/
private theorem residue_eq_of_ι_eq [Nontrivial K] {s : ZMod N} {a a' : W} (h : T.ι s a = T.ι s a') :
    IsLocalRing.residue W a = IsLocalRing.residue W a' := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  exact fun hu ↦ (hu.map (T.ι s)).ne_zero (by rw [map_sub, h, sub_self])

/-- The determinant of a matrix of powers of variables, with distinct exponents in distinct
rows and distinct variables in distinct columns, is nonzero: it specializes to an
alternant. -/
private theorem det_X_pow_ne_zero {ι σ A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    [Nontrivial A] (v : ι → ι → σ) (hv : ∀ u u' b b', v u b = v u' b' → b = b')
    (e : ι → ℕ) (he : Function.Injective e) :
    (of fun u b ↦ (X (v u b) : MvPolynomial σ A) ^ e u).det ≠ 0 := by
  classical
  let φ : MvPolynomial σ A →ₐ[A] MvPolynomial ι A :=
    aeval fun s ↦ if h : ∃ b u, v u b = s then X h.choose else 0
  have hφ (u b : ι) : φ (X (v u b)) = X b := by
    have h : ∃ b' u', v u' b' = v u b := ⟨b, u, rfl⟩
    simpa [φ, h] using congrArg (X (R := A)) (hv _ _ _ _ h.choose_spec.choose_spec)
  refine fun h_zero ↦ TauCeti.alternant_ne_zero_of_injective (R := A) he ?_
  rw [TauCeti.alternant_def, ← det_transpose, ← map_zero φ, ← h_zero, AlgHom.map_det]
  exact congrArg det (Matrix.ext fun b u ↦ by simp [hφ])

/-- One of `2 b` and `2 b + 1` is `j` with `i - j` an even letter. -/
private theorem exists_div_two_eq_and_isEven_sub (i : ZMod N) (b : ℕ) :
    ∃ j : ℕ, j / 2 = b ∧ T.isEven (i - j) = true := by
  have h : T.isEven (i - (2 * b : ℕ)) = !T.isEven (i - (2 * b + 1 : ℕ)) := by
    rw [← T.isEven_add_one]
    congr 1
    push_cast
    ring
  cases h' : T.isEven (i - (2 * b : ℕ))
  · refine ⟨2 * b + 1, by omega, ?_⟩
    cases h2 : T.isEven (i - ((2 * b + 1 : ℕ) : ZMod N)) <;> simp_all
  · exact ⟨2 * b, by omega, h'⟩

/-- A polynomial of cost below `1` for every vector in the span of vectors `u` with
`u ⬝ᵥ a y = z y v ^ e` and `e < o v`. -/
private theorem exists_eval_eq_dotProduct_of_mem_span {σ I Y L : Type*} [Fintype I] [Field L]
    {o : σ → ℕ} {z : Y → σ → L} {a : Y → I → L} {S : Set (I → L)}
    (hS : ∀ u ∈ S, ∃ v e, e < o v ∧ ∀ y, u ⬝ᵥ a y = z y v ^ e) {u : I → L}
    (hu : u ∈ Submodule.span L S) :
    ∃ g : MvPolynomial σ L, (∀ α ∈ g.support, Finsupp.weight (fun v ↦ (o v : ℝ))⁻¹ α < 1) ∧
      ∀ y, eval (z y) g = u ⬝ᵥ a y := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, e, he, h_eval⟩ := hS u hu
    refine ⟨X v ^ e, fun α hα ↦ ?_, fun y ↦ by simp [h_eval]⟩
    rw [X_pow_eq_monomial] at hα
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hα)
    have ho : (0 : ℝ) < o v := by exact_mod_cast (Nat.zero_le e).trans_lt he
    rw [Finsupp.weight_single, Pi.inv_apply, nsmul_eq_mul, mul_inv_lt_iff₀ ho, one_mul]
    exact_mod_cast he
  | zero => exact ⟨0, by simp, by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨g, hg, hge⟩ := hu
    obtain ⟨h, hh, hhe⟩ := hw
    refine ⟨g + h, fun α hα ↦ ?_, fun y ↦ by simp [hge, hhe, add_dotProduct]⟩
    rcases Finset.mem_union.mp (support_add hα) with hα | hα
    exacts [hg α hα, hh α hα]
  | smul c u _ hu =>
    obtain ⟨g, hg, hge⟩ := hu
    exact ⟨c • g, fun α hα ↦ hg α (support_smul hα), fun y ↦ by simp [hge, smul_dotProduct]⟩

section Points

variable {L : Type*} [Field L] (x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L)

/-- The common zero of the translated deep forms given by the residues `y`: the value at `v`
is the image under `x` of the linear form `entryForm y v`. -/
private noncomputable def entryValue (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (v : Fin (2 * r + m) × ZMod N) : L :=
  x (T.entryForm y v)

private theorem specialize_entryCoeff (v : Fin (2 * r + m) × ZMod N)
    (t : Fin r × Option (Fin m)) :
    T.specialize r x (T.entryCoeff v t) = C (x (T.entryCoeff v t)) := by
  have h1 : ¬r ≤ (entryRow t : ℕ) := by have := entryRow_lt t; omega
  have h2 : ¬(entryCol t : ℕ) < r := by have := le_entryCol t; omega
  unfold entryCoeff
  split_ifs with hs <;> simp [specialize, isDeep_iff, hs, h1, h2]

private theorem specialize_entryForm
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) (v : Fin (2 * r + m) × ZMod N) :
    T.specialize r x (T.entryForm y v) = C (x (T.entryForm y v)) := by
  simp only [entryForm, map_sum, map_mul, T.specialize_entryCoeff]
  simp [specialize]

/-- The specialized form of a deep form vanishes to order `τ` at every point. -/
private theorem specialize_mem_vanishingIdeal_pow {n τ : ℕ}
    {F : Exponent N (2 * r + m) n → K} (hF : F ∈ T.deepForms (2 * r + m) n r τ)
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) :
    T.specialize r x (formToMvPolynomial F) ∈ vanishingIdeal L {T.entryValue x y} ^ τ :=
  T.map_formToMvPolynomial_mem_pow hF (unipotent (lift ∘ y)) _ _ fun v hv ↦ by
    have h : T.specialize r x (X v) = X v := by
      simp only [specialize, eval₂Hom_X', hv, ↓reduceIte]
    rw [T.twistedAction_unipotent_inv_X, map_sub, T.specialize_entryForm, h,
      mem_vanishingIdeal_singleton_iff]
    simp [entryValue]

/-- The vectors of coefficients of the linear forms raised to the powers `P ^ j` that stay
below the order of the variable, for the letters `s` with `s + j = i`. -/
private noncomputable def lowPowerForms (i : ZMod N) :
    Submodule L (Fin r × Option (Fin m) → L) :=
  Submodule.span L {u | ∃ (v : Fin (2 * r + m) × ZMod N) (j : ℕ), v.2 + j = i ∧
    T.P ^ j < T.deepOrder r v ∧ (fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j) = u}

variable {x}

/-- The `r × r` determinant of the `P ^ j`-th powers of the shallow variables of the column
`2 r + l`, for distinct `j` with `j / 2` running through the rows, gives the coordinate vector
of a high entry. This works for all `r` and `N`. -/
private theorem single_some_mem_lowPowerForms [Nontrivial K] (hx : Function.Injective x)
    (i : ZMod N) (b : Fin r) (l : Fin m) :
    (Pi.single (b, some l) 1 : Fin r × Option (Fin m) → L) ∈ T.lowPowerForms x i := by
  choose J hJ_div hJ_even using T.exists_div_two_eq_and_isEven_sub i
  have hP : 2 ≤ T.P := by have := T.five_le_P; omega
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (2 * r + m) × ZMod N) K) :=
    of fun u b' ↦ X (entryRow (b', some l), i - J u) ^ T.P ^ J u
  have h_det : M.det ≠ 0 := det_X_pow_ne_zero (fun u b' ↦ (entryRow (b', some l), i - J u))
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z ↦ (z.1 : ℕ)) h)) (fun u ↦ T.P ^ J u)
    fun u u' h ↦ Fin.ext (by
      have := Nat.pow_right_injective hP h
      have := hJ_div u
      have := hJ_div u'
      omega)
  have h_unit : IsUnit (x.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff x hx).mpr h_det)
  obtain ⟨μ, hμ⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr h_unit (Pi.single b 1)
  let row (u : Fin r) : Fin r × Option (Fin m) → L :=
    fun t ↦ x (T.entryCoeff (entryCol (b, some l), i - J u) t) ^ T.P ^ J u
  have h_row_mem (u : Fin r) : row u ∈ T.lowPowerForms x i := by
    refine Submodule.subset_span ⟨(entryCol (b, some l), i - J u), J u, by simp, ?_, rfl⟩
    have h_deep : T.IsDeep r (entryCol (b, some l), i - (J u : ZMod N)) :=
      (T.isDeep_iff _ _).mpr (Or.inl ⟨hJ_even u, le_entryCol _⟩)
    have h_le : 2 * r ≤ (entryCol (b, some l) : ℕ) := by simp [entryCol]
    simp only [deepOrder, h_deep, h_le, ite_true]
    exact Nat.pow_lt_pow_right hP (by have := hJ_div u; omega)
  have h_row (u : Fin r) (t : Fin r × Option (Fin m)) :
      row u t = if t.2 = some l then x (M u t.1) else 0 := by
    simp only [row, entryCoeff, hJ_even u, ite_true, entryCol_eq_entryCol_some_iff, M, of_apply]
    split_ifs
    · rw [map_pow]
      rfl
    · simp [T.P_pos.ne']
  have h_comb : (Pi.single (b, some l) 1 : _ → L) = ∑ u, μ u • row u := by
    ext ⟨b', l'⟩
    have := congrFun hμ b'
    simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_row]
    by_cases hl : l' = some l
    · subst hl
      simp only [ite_true]
      rw [this]
      simp [Pi.single_apply]
    · simp [hl]
  rw [h_comb]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (h_row_mem u)

/-- A vector of the space with a nonzero middle coordinate in the row `b` and zero middle
coordinates in the other rows gives the coordinate vector of the middle entry of `b`. -/
private theorem single_none_mem_of_pivot [Nontrivial K] (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) {w : Fin r × Option (Fin m) → L} (hw : w ∈ T.lowPowerForms x i)
    (h_pivot : w (b, none) ≠ 0) (h_other : ∀ b', b' ≠ b → w (b', none) = 0) :
    (Pi.single (b, none) 1 : _ → L) ∈ T.lowPowerForms x i := by
  have h_solve : w (b, none) • (Pi.single (b, none) 1 : _ → L) =
      w - ∑ t : Fin r × Fin m, w (t.1, some t.2) • Pi.single (t.1, some t.2) 1 := by
    ext ⟨b', _ | l⟩
    · by_cases hb : b' = b
      · subst hb
        simp
      · simp [hb, h_other b' hb]
    · simp [Pi.single_apply, Fintype.sum_prod_type, ite_and]
  rw [← Submodule.smul_mem_iff _ h_pivot, h_solve]
  exact sub_mem hw (Submodule.sum_mem _ fun t _ ↦
    Submodule.smul_mem _ _ (T.single_some_mem_lowPowerForms hx i t.1 t.2))

/-- The linear form of the middle entry of the row `b` itself, at an odd letter, or of the
column `r + b`, at an even letter, gives the coordinate vector of that entry. -/
private theorem single_none_mem_lowPowerForms [Nontrivial K] (hx : Function.Injective x)
    (i : ZMod N) (b : Fin r) : (Pi.single (b, none) 1 : _ → L) ∈ T.lowPowerForms x i := by
  have h_row : ¬2 * r ≤ (entryRow (b, none (α := Fin m)) : ℕ) := by
    have := entryRow_lt (b, none (α := Fin m)); omega
  have h_col : ¬2 * r ≤ (entryCol (b, none (α := Fin m)) : ℕ) := by
    simp only [entryCol]; omega
  have hP : 1 < T.P := by have := T.five_le_P; omega
  cases hi : T.isEven i
  · have h_deep : T.IsDeep r (entryRow (b, none (α := Fin m)), i) :=
      (T.isDeep_iff _ _).mpr (Or.inr ⟨hi, entryRow_lt _⟩)
    refine T.single_none_mem_of_pivot hx i b (w := fun t ↦
      x (T.entryCoeff (entryRow (b, none), i) t)) (Submodule.subset_span
        ⟨(entryRow (b, none), i), 0, by simp, ?_, by simp⟩) ?_ fun b' hb' ↦ ?_
    · simpa only [deepOrder, h_deep, h_row, ↓reduceIte, pow_zero, pow_one] using hP
    · simp [entryCoeff, hi, map_eq_zero_iff x hx]
    · simp [entryCoeff, hi, entryRow, Fin.ext_iff, Fin.val_inj, hb']
  · have h_deep : T.IsDeep r (entryCol (b, none (α := Fin m)), i) :=
      (T.isDeep_iff _ _).mpr (Or.inl ⟨hi, le_entryCol _⟩)
    refine T.single_none_mem_of_pivot hx i b (w := fun t ↦
      x (T.entryCoeff (entryCol (b, none), i) t)) (Submodule.subset_span
        ⟨(entryCol (b, none), i), 0, by simp, ?_, by simp⟩) ?_ fun b' hb' ↦ ?_
    · simpa only [deepOrder, h_deep, h_col, ↓reduceIte, pow_zero, pow_one] using hP
    · simp [entryCoeff, hi, map_eq_zero_iff x hx]
    · simp [entryCoeff, hi, entryCol_eq_entryCol_none_iff, hb']

/-- Every vector lies in the space: the coordinate vectors do. -/
private theorem mem_lowPowerForms [Nontrivial K] (hx : Function.Injective x) (i : ZMod N)
    (u : Fin r × Option (Fin m) → L) : u ∈ T.lowPowerForms x i := by
  rw [pi_eq_sum_univ' u]
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨b, _ | l⟩ := t
  exacts [T.single_none_mem_lowPowerForms hx i b, T.single_some_mem_lowPowerForms hx i b l]

section Frobenius

variable [CharP K T.p] [CharP L T.p]

private theorem ι_add_natCast (s : ZMod N) (a : W) (j : ℕ) :
    T.ι (s + j) a = T.ι s a ^ T.P ^ j := by
  have h := T.dvd_ι_add_natCast_sub_pow s a j
  rwa [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at h

/-- Raising the value to the power `P ^ j` moves the residues to the letter `s + j`. -/
private theorem entryValue_pow (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (v : Fin (2 * r + m) × ZMod N) (j : ℕ) :
    T.entryValue x y v ^ T.P ^ j = (fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j) ⬝ᵥ
      fun t ↦ x (C (T.ι (v.2 + j) (lift (y t)))) := by
  have := Fact.mk T.prime
  have hP : T.P ^ j = T.p ^ (T.e * j) := by rw [T.P_def, pow_mul]
  simp only [entryValue, entryForm, map_sum, hP, sum_pow_char_pow, dotProduct]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [T.ι_add_natCast, map_pow, map_pow, hP, map_mul, mul_pow]
  exact mul_comm _ _

/-- Each generator of `lowPowerForms x i` pairs with the residues at the letter `i` to a power of
the value of a variable, with exponent below its order. -/
private theorem exists_dotProduct_eq_entryValue_pow (i : ZMod N) :
    ∀ u ∈ {u | ∃ (v : Fin (2 * r + m) × ZMod N) (j : ℕ), v.2 + j = i ∧
      T.P ^ j < T.deepOrder r v ∧ (fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j) = u},
      ∃ v e, e < T.deepOrder r v ∧ ∀ y, u ⬝ᵥ (fun t ↦ x (C (T.ι i (lift (y t))))) =
        T.entryValue x y v ^ e := by
  rintro u ⟨v, j, hj, hlt, rfl⟩
  exact ⟨v, T.P ^ j, hlt, fun y ↦ by rw [T.entryValue_pow, hj]⟩

/-- The equation of order `κ v` at the variable `v`, of cost below `1`. -/
private theorem exists_eval_eq_pow_deepOrder [Nontrivial K] (hx : Function.Injective x)
    (v : Fin (2 * r + m) × ZMod N) :
    ∃ g : MvPolynomial (Fin (2 * r + m) × ZMod N) L,
      (∀ α ∈ g.support, Finsupp.weight (fun u ↦ (T.deepOrder r u : ℝ))⁻¹ α < 1) ∧
        ∀ y, eval (T.entryValue x y) g = T.entryValue x y v ^ T.deepOrder r v := by
  let j := if T.IsDeep r v then if 2 * r ≤ (v.1 : ℕ) then 2 * r else 1 else 0
  obtain ⟨g, hg, hge⟩ :=
    exists_eval_eq_dotProduct_of_mem_span (T.exists_dotProduct_eq_entryValue_pow (v.2 + j))
      (T.mem_lowPowerForms hx (v.2 + j) fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j)
  exact ⟨g, hg, fun y ↦ by rw [hge, ← T.entryValue_pow]; rfl⟩

/-- Distinct residues give distinct points. -/
private theorem entryValue_injective [Nontrivial K] (hx : Function.Injective x) :
    Function.Injective (T.entryValue (r := r) (m := m) x) := by
  intro y y' h
  funext t
  obtain ⟨g, -, hge⟩ :=
    exists_eval_eq_dotProduct_of_mem_span (T.exists_dotProduct_eq_entryValue_pow 0)
      (T.mem_lowPowerForms hx 0 (Pi.single t 1))
  have h_eq := (hge y).symm.trans ((congrArg (eval · g) h).trans (hge y'))
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h_eq
  have := T.residue_eq_of_ι_eq (C_injective _ _ (hx h_eq))
  rwa [lift, Function.surjInv_eq IsLocalRing.residue_surjective,
    Function.surjInv_eq IsLocalRing.residue_surjective] at this

end Frobenius

end Points

/-- **The cost of a deep form.** Let `T` be a Frobenius cycle over an integral domain of
characteristic `p` and `2 r ≤ k`. A nonzero form all of whose translates have no monomial of
depth below `τ` has a monomial of cost at least `τ`, where a shallow variable costs `0`, a deep
variable in a row `b < 2 r` costs `1 / P` and a deep variable in a row `b ≥ 2 r` costs
`1 / P ^ (2 r)`. -/
theorem exists_le_weight_of_mem_deepForms [IsDomain K] [CharP K T.p] {n r τ : ℕ}
    {F : Exponent N k n → K} (hk : 2 * r ≤ k) (hF : F ∈ T.deepForms k n r τ) (hF_ne : F ≠ 0) :
    ∃ β : Exponent N k n, F β ≠ 0 ∧ (τ : ℝ) ≤ Finsupp.weight (fun x ↦ if T.IsDeep r x then
      if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹ else 0) β.val := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * r + m := ⟨k - 2 * r, by omega⟩
  have := T.neZero
  have := T.finite_residueField
  let := Fintype.ofFinite (IsLocalRing.ResidueField W)
  let x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+*
      FractionRing (MvPolynomial (Fin (2 * r + m) × ZMod N) K) := algebraMap _ _
  have hx : Function.Injective x := IsFractionRing.injective _ _
  have : CharP (FractionRing (MvPolynomial (Fin (2 * r + m) × ZMod N) K)) T.p :=
    charP_of_injective_ringHom hx T.p
  have h_card : ∏ v : Fin (2 * r + m) × ZMod N, T.deepOrder r v ≤
      Fintype.card (Fin r × Option (Fin m) → IsLocalRing.ResidueField W) := by
    rw [prod_deepOrder, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      T.card_residueField_eq_q]
  have h_ne : T.specialize r x (formToMvPolynomial F) ≠ 0 :=
    (map_ne_zero_iff _ (T.specialize_injective hx)).mpr fun h ↦ hF_ne
      (funext fun β ↦ by rw [← coeff_formToMvPolynomial F β, h]; rfl)
  choose g hg_cost hg_eval using T.exists_eval_eq_pow_deepOrder hx
  obtain ⟨α, hα, h_cost⟩ := exists_le_weight_of_mem_vanishingIdeal_pow (T.deepOrder r)
    (fun _ ↦ pow_pos T.P_pos _) (T.entryValue x) (T.entryValue_injective hx) h_card g hg_cost
    hg_eval τ _ h_ne (T.specialize_mem_vanishingIdeal_pow x hF)
  obtain ⟨β, hβ, rfl⟩ := T.exists_of_mem_support_specialize hα
  have hβ_deg : ∀ s, ∑ b, β (b, s) = n := by
    by_contra h
    exact mem_support_iff.mp hβ (coeff_formToMvPolynomial_eq_zero F h)
  refine ⟨⟨β, hβ_deg⟩, ?_, h_cost.trans_eq ?_⟩
  · rw [← coeff_formToMvPolynomial F ⟨β, hβ_deg⟩]
    exact mem_support_iff.mp hβ
  · simp only [Finsupp.weight_apply, Finsupp.sum_fintype, zero_smul, implies_true]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Finsupp.filter_apply, Pi.inv_apply]
    exact T.nsmul_inv_deepOrder r v (β v)

end TauCeti.FrobeniusCycle
