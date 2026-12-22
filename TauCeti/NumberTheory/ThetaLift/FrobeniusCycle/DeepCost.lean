/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.MvPolynomial.CombinatorialNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Ideal.Pow
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

/-!
# A deep form has a costly coefficient

Let `T` be a Frobenius cycle over a reduced ring `K` of characteristic `p`. Give the variable
`x (b, s)` the weight `0` if it is shallow for `r`, `1 / P` if it is deep and `b < 2 r`, and
`1 / P ^ (2 r)` if it is deep and `2 r ≤ b`. For `2 r ≤ k`, every nonzero form all of whose
translates by `GL_k(W)` have only monomials of depth at least `τ` has a nonzero coefficient at
an exponent of weight at least `τ`. The restriction to those exponents is therefore injective on
deep forms, bounding the dimension over a field by the number of such exponents.

Write `k = 2 r + m`. The proof translates the form by the unipotent matrices `1 + A`, with
inverse `1 - A`. In each row `b < r`, the entries of `A` in column `r + b` and each column
`≥ 2 r` are lifted from the residue field. In the fraction field of the polynomial ring in all
variables, the shallow variables are sent to their images; the resulting specialization vanishes
to order at least `τ` at the point attached to each `A`.
These `q ^ (r (m + 1))` points satisfy equations `x v ^ κ v = g v` with `g v` of weight below `1`
(Frobenius powers of the linear forms in the entries of `A`, solved by a Vandermonde-type
determinant with disjoint columns), so the weighted Combinatorial Nullstellensatz applies.

Over a field, an exponent of cost `t` is then counted for at most `t` depths, so the dimensions
of the spaces of deep forms of depths `1, …, M` add up to at most the total cost of all
exponents. By symmetry in the rows every variable has the same mean exponent `n / k`, and half
of the letters make a given row deep, so the mean cost is at most the divisor constant
`N n (P ^ (-2 r) + r ^ 2 / (k P))`.

## Main results

* `TauCeti.FrobeniusCycle.exists_le_weight_of_mem_deepForms`: a nonzero deep form has a nonzero
  coefficient at an exponent of weight at least its depth.
* `TauCeti.FrobeniusCycle.sum_deepCost_le`: the costs of all variables add up to at most
  `N (k / P ^ (2 r) + r ^ 2 / P)`.
* `TauCeti.FrobeniusCycle.sum_finrank_deepForms_le`: over a field, the dimensions of the spaces
  of deep forms of depths `1, …, M` add up to at most the divisor constant times the number of
  exponents.

## References

* The formal proof whose route this follows: L. Alpöge and L. Sernau, grh-lean
  (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh-compact/src/New/TwistedHecke/DeepFormCost.lean`, and its expanded version in the
  community repository `leanprover-community/riemann-hypothesis` at commit
  38dc5337b9244e83d252781133df8c4871f7d0f4, file
  `src/New/UpperBound/ElementaryDivisors/Depth.lean`
  (`New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`). The dimension count follows
  `New.FrobeniusCycle.sum_finrank_deepForms_le`, `New.FrobeniusCycle.sum_deepIndicator_div_le` and
  `New.mul_sum_exponentOf` in `grh/src/New/UpperBound/ElementaryDivisors/Depth.lean` of grh-lean
  at the same commit.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti.FrobeniusCycle

variable {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N k : ℕ}

/-- The order `κ x = P ^ e` of the variable `x` in the count of common zeros: `e = 2 r` if `x` is
deep and `2 r ≤ b`, `e = 1` if it is deep and `b < 2 r`, and `e = 0` if it is shallow, so that
`1 / κ x` is the weight of a deep variable. -/
private def deepOrderExponent (T : FrobeniusCycle W R N) (r : ℕ) (x : Fin k × ZMod N) : ℕ :=
  if T.IsDeep r x then if 2 * r ≤ (x.1 : ℕ) then 2 * r else 1 else 0

private def deepOrder (T : FrobeniusCycle W R N) (r : ℕ) (x : Fin k × ZMod N) : ℕ :=
  T.P ^ T.deepOrderExponent r x

private theorem deepOrder_eq_pow (T : FrobeniusCycle W R N) (r : ℕ) (x : Fin k × ZMod N) :
    T.deepOrder r x = T.P ^ T.deepOrderExponent r x := rfl

private theorem nsmul_inv_deepOrder (T : FrobeniusCycle W R N) (r : ℕ) (x : Fin k × ZMod N)
    (e : ℕ) : (if T.IsDeep r x then e else 0) • ((T.deepOrder r x : ℕ) : ℝ)⁻¹ =
      e • if T.IsDeep r x then if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹
        else (T.P : ℝ)⁻¹ else 0 := by
  unfold deepOrder deepOrderExponent
  split_ifs <;> simp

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
  have h_sum : ∑ x : Fin (2 * r + m) × ZMod N, T.deepOrderExponent r x =
      N * (r * (m + 1)) := by
    simp only [deepOrderExponent]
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
  simp only [deepOrder_eq_pow, Finset.prod_pow_eq_pow_sum, h_sum, T.q_def, pow_mul]

/-! ### The positions of the entries -/

variable {r m : ℕ}

/-- The embedding of the first `r` rows. -/
private def entryRow (b : Fin r) : Fin (2 * r + m) := ⟨b, by omega⟩

/-- The column of the position `(b, l)`: `r + b` if `l` is `none`, `2 r + l` otherwise. -/
private def entryCol : Fin r × Option (Fin m) → Fin (2 * r + m)
  | (b, none) => ⟨r + b, by omega⟩
  | (_, some l) => ⟨2 * r + l, by omega⟩

private theorem entryRow_lt (b : Fin r) : (entryRow (m := m) b : ℕ) < r := b.isLt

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
  ∑ t, Matrix.single (entryRow t.1) (entryCol t) (a t)

omit [IsLocalRing W] in
private theorem entryMatrix_apply (a : Fin r × Option (Fin m) → W) (b c : Fin (2 * r + m)) :
    entryMatrix a b c = ∑ t, if entryRow t.1 = b ∧ entryCol t = c then a t else 0 := by
  simp [entryMatrix, Matrix.single_apply, eq_comm]

omit [IsLocalRing W] in
private theorem entryMatrix_mul_self (a : Fin r × Option (Fin m) → W) :
    entryMatrix a * entryMatrix a = 0 := by
  unfold entryMatrix
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  have h : entryCol t ≠ entryRow u.1 := by
    intro h
    exact (not_le_of_gt (entryRow_lt (m := m) u.1)) (h ▸ le_entryCol t)
  exact Matrix.single_mul_single_of_ne (c := a t) _ _ _ h (a u)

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
  if T.isEven v.2 then if entryCol t = v.1 then X (entryRow t.1, v.2) else 0
  else if entryRow t.1 = v.1 then -X (entryCol t, v.2) else 0

/-- The linear form in the shallow variables by which `1 + A` moves the variable `v`, for the
matrix `A` with the lifted entries `y t`. -/
private noncomputable def entryForm (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (v : Fin (2 * r + m) × ZMod N) : MvPolynomial (Fin (2 * r + m) × ZMod N) K :=
  ∑ t, C (T.ι v.2 (lift (y t))) * T.entryCoeff v t

private theorem odd_entryCoeff_sum
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) (c : Fin (2 * r + m))
    (s : ZMod N) (hs : T.isEven s = false) (t : Fin r × Option (Fin m)) :
    (∑ b, -(if entryRow t.1 = c ∧ entryCol t = b then
      C (T.ι s (lift (y t))) * X (b, s) else 0)) =
      C (T.ι s (lift (y t))) * T.entryCoeff (c, s) t := by
  by_cases h : entryRow t.1 = c <;>
    simp [entryCoeff, hs, h, eq_comm]

private theorem sum_one_smul_X (s : ZMod N) (c : Fin (2 * r + m)) :
    ∑ b, T.ι s ((1 : Matrix (Fin (2 * r + m)) (Fin (2 * r + m)) W) b c) •
      (X (b, s) : MvPolynomial _ K) = X (c, s) := by
  simp [Matrix.one_apply, apply_ite (T.ι s), ite_smul]

private theorem sum_entryMatrix_smul_X
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) (c : Fin (2 * r + m))
    (s : ZMod N) :
    (∑ b, T.ι s ((if T.isEven s then entryMatrix (lift ∘ y) else
      -(entryMatrix (lift ∘ y))ᵀ) b c) • X (b, s)) = T.entryForm y (c, s) := by
  unfold entryForm
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ite_false, Matrix.neg_apply, Matrix.transpose_apply,
      entryMatrix_apply, map_neg, neg_smul, map_sum, Finset.sum_smul, smul_eq_C_mul,
      apply_ite (T.ι s), map_zero, apply_ite C, ite_mul, zero_mul]
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa only [Function.comp_apply] using T.odd_entryCoeff_sum y c s hs t
  · simp only [ite_true, entryMatrix_apply, map_sum, Finset.sum_smul, smul_eq_C_mul,
      apply_ite (T.ι s), map_zero, apply_ite C, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [entryCoeff, hs, ite_and, mul_ite, eq_comm]

private theorem twistedAction_unipotent_inv_X
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) (v : Fin (2 * r + m) × ZMod N) :
    T.twistedAction (unipotent (lift ∘ y))⁻¹ (X v) = X v - T.entryForm y v := by
  obtain ⟨c, s⟩ := v
  have h_entry := T.sum_entryMatrix_smul_X y c s
  rw [twistedAction_X]
  cases hs : T.isEven s
  · rw [T.letterMatrix_of_not_isEven hs, inv_inv]
    simp only [hs, Bool.false_eq_true, ite_false, Matrix.neg_apply, map_neg, neg_smul,
      Finset.sum_neg_distrib] at h_entry
    simp only [unipotent, Matrix.transpose_add, Matrix.transpose_one, Matrix.map_apply,
      Matrix.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    rw [T.sum_one_smul_X, sub_eq_add_neg, ← h_entry, neg_neg]
  · rw [T.letterMatrix_of_isEven hs]
    simp only [hs, ite_true] at h_entry
    simp only [unipotent, Matrix.map_apply, Units.inv_mk, Matrix.sub_apply, map_sub, sub_smul,
      Finset.sum_sub_distrib]
    rw [T.sum_one_smul_X, h_entry]

/-! ### The common zeros -/

section Points

variable {L : Type*} [CommRing L] (x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L)

/-- The point indexed by the residues `y`, with coordinates given by the images of
`entryForm y`. At positive depth these points are common zeros of the specialized deep forms. -/
private noncomputable def entryValue (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (v : Fin (2 * r + m) × ZMod N) : L :=
  x (T.entryForm y v)

private theorem specialize_entryCoeff (v : Fin (2 * r + m) × ZMod N)
    (t : Fin r × Option (Fin m)) :
    specializeExcept (T.IsDeep r) x (T.entryCoeff v t) = C (x (T.entryCoeff v t)) := by
  have h1 : ¬r ≤ (entryRow (m := m) t.1 : ℕ) := by have := entryRow_lt (m := m) t.1; omega
  have h2 : ¬(entryCol t : ℕ) < r := by have := le_entryCol t; omega
  unfold entryCoeff
  split_ifs with hs <;> simp [isDeep_iff, hs, h1, h2]

private theorem specialize_entryForm
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) (v : Fin (2 * r + m) × ZMod N) :
    specializeExcept (T.IsDeep r) x (T.entryForm y v) = C (x (T.entryForm y v)) := by
  simp only [entryForm, map_sum, map_mul, T.specialize_entryCoeff]
  simp

private theorem specialize_twistedAction_unipotent_inv_X
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (v : Fin (2 * r + m) × ZMod N) (hv : T.IsDeep r v) :
    specializeExcept (T.IsDeep r) x (T.twistedAction (unipotent (lift ∘ y))⁻¹ (X v)) =
      X v - C (T.entryValue x y v) := by
  rw [T.twistedAction_unipotent_inv_X, map_sub, T.specialize_entryForm, specializeExcept_X,
    ite_eq_left hv, entryValue]

/-- The specialization of a deep form vanishes to order at least `τ` at each residue-indexed
point. -/
private theorem specialize_mem_vanishingIdeal_pow {L' : Type*} [Field L']
    (x' : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L') {n τ : ℕ}
    {F : Exponent N (2 * r + m) n → K} (hF : F ∈ T.deepForms (2 * r + m) n r τ)
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) :
    specializeExcept (T.IsDeep r) x' (formToMvPolynomial F) ∈
      vanishingIdeal L' {T.entryValue x' y} ^ τ := by
  let g := unipotent (lift ∘ y)
  let ψ := (specializeExcept (T.IsDeep r) x').comp (T.twistedAction g⁻¹).toRingHom
  let I := vanishingIdeal L' {T.entryValue x' y}
  have hX (v) (hv : T.IsDeep r v) : ψ (X v) ∈ I := by
    change specializeExcept (T.IsDeep r) x' (T.twistedAction g⁻¹ (X v)) ∈ I -- ψ unfolds
    rw [T.specialize_twistedAction_unipotent_inv_X x' y v hv, mem_vanishingIdeal_singleton_iff]
    simp
  have hF_eq : formToMvPolynomial F =
      T.twistedAction g⁻¹ (formToMvPolynomial (T.letterRep n g *ᵥ F)) := by
    rw [← twistedAction_formToMvPolynomial, ← AlgHom.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, AlgHom.one_apply]
  let φ := formToMvPolynomial (T.letterRep n g *ᵥ F)
  change specializeExcept (T.IsDeep r) x' (formToMvPolynomial F) ∈ I ^ τ -- I unfolds
  rw [hF_eq]
  change ψ φ ∈ I ^ τ -- Unfold ψ and the AlgHom-to-RingHom coercion after translating the form.
  rw [φ.as_sum, map_sum]
  refine Ideal.sum_mem _ fun α hα ↦ ?_
  obtain ⟨β, rfl, hβ⟩ := exists_of_mem_support_formToMvPolynomial hα
  have hdepth : τ ≤ T.depth r β.val := le_of_not_gt fun h ↦
    hβ (T.mem_deepForms_iff.mp hF g β h)
  let δ := β.val.subtypeDomain (T.IsDeep r)
  have hδ : δ.mapDomain Subtype.val = β.val.filter (T.IsDeep r) :=
    Finsupp.mapDomain_subtypeDomain_eq_filter _ _
  have hdegree : τ ≤ δ.degree := by
    have := T.neZero
    rw [← Finsupp.degree_mapDomain Subtype.val, hδ, Finsupp.degree_eq_sum]
    rw [T.depth_apply, Finsupp.sum_fintype _ _ (by simp)] at hdepth
    simpa only [Finsupp.filter_apply] using hdepth
  let η : MvPolynomial {v // T.IsDeep r v} ℕ →+* MvPolynomial (Fin (2 * r + m) × ZMod N) K :=
    (rename Subtype.val).toRingHom.comp (MvPolynomial.map (Nat.castRingHom K))
  have hcomp : (aeval (R := ℕ) (fun v : {v // T.IsDeep r v} ↦ ψ (X v.val))).toRingHom =
      ψ.comp η := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp [η]
  have hmem : (aeval (R := ℕ) (fun v : {v // T.IsDeep r v} ↦ ψ (X v.val))).toRingHom
      (monomial δ 1) ∈ I ^ τ :=
    aeval_monomial_mem_pow (R := ℕ) (I := I) (γ := δ)
      (fun v : {v // T.IsDeep r v} ↦ hX v.val v.property) hdegree
  rw [hcomp] at hmem
  have hrename : η (monomial δ 1) = monomial (β.val.filter (T.IsDeep r)) (1 : K) := by
    simp only [η, RingHom.comp_apply, map_monomial, map_one, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, rename_monomial, hδ]
  rw [RingHom.comp_apply, hrename] at hmem
  have hfactor : monomial β.val (φ.coeff β.val) =
      monomial (β.val.filter fun v ↦ ¬T.IsDeep r v) (φ.coeff β.val) *
        monomial (β.val.filter (T.IsDeep r)) 1 := by
    rw [monomial_mul_monomial, mul_one, add_comm (β.val.filter fun v ↦ ¬T.IsDeep r v),
      Finsupp.filter_add_filter_not]
  rw [hfactor, map_mul]
  exact Ideal.mul_mem_left _ _ hmem

/-- The vectors of coefficients of the linear forms raised to the powers `P ^ j` that stay
below the order of the variable, for the letters `s` with `s + j = i`. -/
private noncomputable def lowPowerForms (i : ZMod N) :
    Submodule L (Fin r × Option (Fin m) → L) :=
  Submodule.span L {u | ∃ (v : Fin (2 * r + m) × ZMod N) (j : ℕ), v.2 + j = i ∧
    T.P ^ j < T.deepOrder r v ∧ (fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j) = u}

variable {L : Type*} [Field L] {x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L}

/-- The `r × r` determinant of the `P ^ j`-th powers of the shallow variables of the column
`2 r + l`, for distinct `j` with `j / 2` running through the rows, gives the coordinate vector
of a high entry. -/
private theorem single_some_mem_lowPowerForms [Nontrivial K] (hx : Function.Injective x)
    (i : ZMod N) (b : Fin r) (l : Fin m) :
    (Pi.single (b, some l) 1 : Fin r × Option (Fin m) → L) ∈ T.lowPowerForms x i := by
  choose J hJ_div hJ_even using T.exists_div_two_eq_and_isEven_sub i
  have hP : 2 ≤ T.P := by have := T.five_le_P; omega
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (2 * r + m) × ZMod N) K) :=
    of fun u b' ↦ X (entryRow b', i - J u) ^ T.P ^ J u
  have h_det : M.det ≠ 0 := det_X_pow_ne_zero (fun u b' ↦ (entryRow b', i - J u))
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
    simp only [deepOrder_eq_pow, deepOrderExponent, h_deep, h_le, ite_true]
    exact Nat.pow_lt_pow_right hP (by have := hJ_div u; omega)
  have h_row (u : Fin r) (t : Fin r × Option (Fin m)) :
      row u t = if t.2 = some l then x (M u t.1) else 0 := by
    simp only [row, entryCoeff, hJ_even u, ite_true, entryCol_eq_entryCol_some_iff, M, of_apply]
    split_ifs
    · rw [map_pow]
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

/-- The coordinate vector for the middle entry of row `b` lies in `lowPowerForms x i`.
The pivot comes from row `b` at an odd letter or column `r + b` at an even letter. -/
private theorem single_none_mem_lowPowerForms [Nontrivial K] (hx : Function.Injective x)
    (i : ZMod N) (b : Fin r) : (Pi.single (b, none) 1 : _ → L) ∈ T.lowPowerForms x i := by
  have h_row : ¬2 * r ≤ (entryRow (m := m) b : ℕ) := by
    have := entryRow_lt (m := m) b; omega
  have h_col : ¬2 * r ≤ (entryCol (b, none (α := Fin m)) : ℕ) := by
    simp only [entryCol]; omega
  have hP : 1 < T.P := by have := T.five_le_P; omega
  cases hi : T.isEven i
  · have h_deep : T.IsDeep r (entryRow (m := m) b, i) :=
      (T.isDeep_iff _ _).mpr (Or.inr ⟨hi, entryRow_lt _⟩)
    refine T.single_none_mem_of_pivot hx i b (w := fun t ↦
      x (T.entryCoeff (entryRow b, i) t)) (Submodule.subset_span
        ⟨(entryRow b, i), 0, by simp, ?_, by simp⟩) ?_ fun b' hb' ↦ ?_
    · simpa only [deepOrder_eq_pow, deepOrderExponent, h_deep, h_row, ↓reduceIte, pow_zero, pow_one]
        using hP
    · simp [entryCoeff, hi, map_eq_zero_iff x hx]
    · simp [entryCoeff, hi, entryRow, Fin.ext_iff, Fin.val_inj, hb']
  · have h_deep : T.IsDeep r (entryCol (b, none (α := Fin m)), i) :=
      (T.isDeep_iff _ _).mpr (Or.inl ⟨hi, le_entryCol _⟩)
    refine T.single_none_mem_of_pivot hx i b (w := fun t ↦
      x (T.entryCoeff (entryCol (b, none), i) t)) (Submodule.subset_span
        ⟨(entryCol (b, none), i), 0, by simp, ?_, by simp⟩) ?_ fun b' hb' ↦ ?_
    · simpa only [deepOrder_eq_pow, deepOrderExponent, h_deep, h_col, ↓reduceIte, pow_zero, pow_one]
        using hP
    · simp [entryCoeff, hi, map_eq_zero_iff x hx]
    · simp [entryCoeff, hi, entryCol_eq_entryCol_none_iff, hb']

/-- Every vector lies in the space: the coordinate vectors do. -/
private theorem mem_lowPowerForms [Nontrivial K] (hx : Function.Injective x) (i : ZMod N)
    (u : Fin r × Option (Fin m) → L) : u ∈ T.lowPowerForms x i := by
  rw [pi_eq_sum_univ' u]
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨b, _ | l⟩ := t
  exacts [T.single_none_mem_lowPowerForms hx i b, T.single_some_mem_lowPowerForms hx i b l]

/-- Pair a coefficient vector with the residue family at letter `i`. -/
private noncomputable def entryLinearMap {L : Type*} [CommRing L]
    (x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L) (i : ZMod N)
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W) :
    (Fin r × Option (Fin m) → L) →ₗ[L] L :=
  (dotProductBilin L L).flip (fun t ↦ x (C (T.ι i (lift (y t)))))

private theorem entryLinearMap_apply {L : Type*} [CommRing L]
    (x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L) (i : ZMod N)
    (y : Fin r × Option (Fin m) → IsLocalRing.ResidueField W)
    (u : Fin r × Option (Fin m) → L) :
    T.entryLinearMap x i y u = u ⬝ᵥ (fun t ↦ x (C (T.ι i (lift (y t))))) := rfl

section Frobenius

variable {L : Type*} [CommRing L] {x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L}
  [CharP K T.p] [CharP L T.p]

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
private theorem exists_entryLinearMap_eq_entryValue_pow (i : ZMod N) :
    ∀ u ∈ {u | ∃ (v : Fin (2 * r + m) × ZMod N) (j : ℕ), v.2 + j = i ∧
      T.P ^ j < T.deepOrder r v ∧ (fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j) = u},
      ∃ v e, e < T.deepOrder r v ∧ ∀ y, T.entryLinearMap x i y u = T.entryValue x y v ^ e := by
  rintro u ⟨v, j, hj, hlt, rfl⟩
  exact ⟨v, T.P ^ j, hlt, fun y ↦ by rw [T.entryValue_pow, hj, T.entryLinearMap_apply]⟩

variable {L : Type*} [Field L] {x : MvPolynomial (Fin (2 * r + m) × ZMod N) K →+* L}
  [CharP L T.p]

/-- The equation of order `κ v` at the variable `v`, of cost below `1`. -/
private theorem exists_eval_eq_pow_deepOrder [Nontrivial K] (hx : Function.Injective x)
    (v : Fin (2 * r + m) × ZMod N) :
    ∃ g : MvPolynomial (Fin (2 * r + m) × ZMod N) L,
      (∀ α ∈ g.support, Finsupp.weight (fun u ↦ (T.deepOrder r u : ℝ))⁻¹ α < 1) ∧
        ∀ y, eval (T.entryValue x y) g = T.entryValue x y v ^ T.deepOrder r v := by
  let j := T.deepOrderExponent r v
  obtain ⟨g, hg, hge⟩ :=
    exists_eval_eq_linearMap_of_mem_span
      (a := T.entryLinearMap x (v.2 + j))
      (T.exists_entryLinearMap_eq_entryValue_pow (v.2 + j))
      (T.mem_lowPowerForms hx (v.2 + j) fun t ↦ x (T.entryCoeff v t) ^ T.P ^ j)
  exact ⟨g, hg, fun y ↦ by
    simp only [hge, T.entryLinearMap_apply, ← T.entryValue_pow,
      deepOrder_eq_pow, j]⟩

/-- Distinct residues give distinct points. -/
private theorem entryValue_injective [Nontrivial K] (hx : Function.Injective x) :
    Function.Injective (T.entryValue (r := r) (m := m) x) := by
  intro y y' h
  funext t
  obtain ⟨g, -, hge⟩ :=
    exists_eval_eq_linearMap_of_mem_span
      (a := T.entryLinearMap x 0)
      (T.exists_entryLinearMap_eq_entryValue_pow 0)
      (T.mem_lowPowerForms hx 0 (Pi.single t 1))
  have h_eq := (hge y).symm.trans ((congrArg (eval · g) h).trans (hge y'))
  simp only [T.entryLinearMap_apply, dotProduct, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h_eq
  have := IsLocalRing.residue_eq_of_map_eq (f := T.ι 0) (C_injective _ _ (hx h_eq))
  rwa [lift, Function.surjInv_eq IsLocalRing.residue_surjective,
    Function.surjInv_eq IsLocalRing.residue_surjective] at this

end Frobenius

end Points

private theorem exists_le_weight_of_mem_deepForms_of_isDomain [IsDomain K] [CharP K T.p] {n r τ : ℕ}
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
    simp only [prod_deepOrder, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option]
    rw [← Nat.card_eq_fintype_card, T.card_residueField_eq_q]
  have h_ne : specializeExcept (T.IsDeep r) x (formToMvPolynomial F) ≠ 0 := by
    apply (map_ne_zero_iff _ (specializeExcept_injective (T.IsDeep r) hx)).mpr
    simpa only [formToMvPolynomial_zero] using formToMvPolynomial_injective.ne hF_ne
  choose g hg_cost hg_eval using T.exists_eval_eq_pow_deepOrder hx
  obtain ⟨α, hα, h_cost⟩ := exists_le_weight_of_mem_vanishingIdeal_pow (T.deepOrder r)
    (fun _ ↦ pow_pos T.P_pos _) (T.entryValue x) (T.entryValue_injective hx) h_card g hg_cost
    hg_eval τ _ h_ne (T.specialize_mem_vanishingIdeal_pow x hF)
  obtain ⟨γ, hγ, rfl⟩ := exists_of_mem_support_specializeExcept (T.IsDeep r) hα
  obtain ⟨β, rfl, hβ⟩ := exists_of_mem_support_formToMvPolynomial hγ
  refine ⟨β, hβ, h_cost.trans_eq ?_⟩
  simp only [Finsupp.weight_apply, Finsupp.sum_fintype, zero_smul, implies_true]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Finsupp.filter_apply, Pi.inv_apply]
  exact T.nsmul_inv_deepOrder r v (β.val v)

/-- **The cost of a deep form.** Let `T` be a Frobenius cycle over a reduced ring of
characteristic `p` and `2 r ≤ k`. A nonzero form all of whose translates have no monomial of
depth below `τ` has a monomial of cost at least `τ`. Shallow variables cost `0`, deep variables
in rows `b < 2 r` cost `1 / P`, and deep variables in rows `b ≥ 2 r` cost `1 / P ^ (2 r)`. -/
theorem exists_le_weight_of_mem_deepForms [IsReduced K] [CharP K T.p] {n r τ : ℕ}
    {F : Exponent N k n → K} (hk : 2 * r ≤ k) (hF : F ∈ T.deepForms k n r τ) (hF_ne : F ≠ 0) :
    ∃ β : Exponent N k n, F β ≠ 0 ∧ (τ : ℝ) ≤ Finsupp.weight (fun x ↦ if T.IsDeep r x then
      if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹ else 0) β.val := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β, F β ≠ 0 := by
    by_contra! h
    exact hF_ne (funext h)
  have hprime : ∃ I : Ideal K, I.IsPrime ∧ F β ∉ I := by
    by_contra! h
    exact hβ (nilpotent_iff_mem_prime.mpr h).eq_zero
  obtain ⟨I, hI, hbI⟩ := hprime
  let q := Ideal.Quotient.mk I
  have : CharP (K ⧸ I) (T.map q).p := by
    rw [map_p]
    exact (CharP.charP_iff_prime_eq_zero T.prime).mpr
      (by rw [← map_natCast q, CharP.cast_eq_zero, map_zero])
  have hFq : q ∘ F ∈ (T.map q).deepForms k n r τ := by
    refine (T.map q).mem_deepForms_iff.mpr fun g γ hγ ↦ ?_
    rw [T.map_depth] at hγ
    rw [T.map_letterRep, ← RingHom.map_mulVec, T.mem_deepForms_iff.mp hF g γ hγ, map_zero]
  have hFq_ne : q ∘ F ≠ 0 := fun h ↦ hbI (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h β))
  obtain ⟨γ, hγ, hcost⟩ := (T.map q).exists_le_weight_of_mem_deepForms_of_isDomain hk hFq hFq_ne
  exact ⟨γ, fun h ↦ hγ (by simp [h]), by simpa only [map_isDeep, map_P] using hcost⟩

end TauCeti.FrobeniusCycle

/-! ### The dimensions of the spaces of deep forms -/

namespace TauCeti.FrobeniusCycle

variable {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N k : ℕ}
  (T : FrobeniusCycle W R N)

/-- The cost of a variable: `0` if it is shallow for `r`, `1 / P` if it is deep in a row
`b < 2 r`, and `1 / P ^ (2 r)` if it is deep in a row `b ≥ 2 r`. -/
noncomputable def deepCost (r : ℕ) (x : Fin k × ZMod N) : ℝ :=
  if T.IsDeep r x then if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹
  else 0

/-- Unfolding `deepCost`. -/
theorem deepCost_def (r : ℕ) (x : Fin k × ZMod N) : T.deepCost r x = if T.IsDeep r x then
    if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹ else 0 := (rfl)

/-- A shallow variable costs `0`. -/
theorem deepCost_of_not_isDeep {r : ℕ} {x : Fin k × ZMod N} (hx : ¬T.IsDeep r x) :
    T.deepCost r x = 0 := by
  simp only [deepCost_def, hx, ↓reduceIte]

/-- A deep variable in a row `b < 2 r` costs `1 / P`. -/
theorem deepCost_of_isDeep_of_lt {r : ℕ} {x : Fin k × ZMod N} (hx : T.IsDeep r x)
    (hb : (x.1 : ℕ) < 2 * r) : T.deepCost r x = (T.P : ℝ)⁻¹ := by
  simp only [deepCost_def, hx, hb.not_ge, ↓reduceIte]

/-- A deep variable in a row `b ≥ 2 r` costs `1 / P ^ (2 r)`. -/
theorem deepCost_of_isDeep_of_le {r : ℕ} {x : Fin k × ZMod N} (hx : T.IsDeep r x)
    (hb : 2 * r ≤ (x.1 : ℕ)) : T.deepCost r x = ((T.P : ℝ) ^ (2 * r))⁻¹ := by
  simp only [deepCost_def, hx, hb, ↓reduceIte]

/-- Every variable has a nonnegative cost. -/
theorem deepCost_nonneg (r : ℕ) (x : Fin k × ZMod N) : 0 ≤ T.deepCost r x := by
  unfold deepCost
  split_ifs <;> positivity

/-- The costs of all variables add up to at most `N (k / P ^ (2 r) + r ^ 2 / P)`. -/
theorem sum_deepCost_le [NeZero N] (r : ℕ) :
    ∑ x : Fin k × ZMod N, T.deepCost r x ≤ N * (k / (T.P : ℝ) ^ (2 * r) + r ^ 2 / T.P) := by
  -- In each row half of the letters are deep.
  have h_row (b : Fin k) : ∑ s : ZMod N, T.deepCost r (b, s) =
      N / 2 * if 2 * r ≤ (b : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹ := by
    have h : (2 : ℝ) * ∑ s : ZMod N, (if T.IsDeep r (b, s) then 1 else 0) = N := by
      exact_mod_cast T.two_mul_sum_isDeep r b
    have h_eq (s : ZMod N) : T.deepCost r (b, s) = (if T.IsDeep r (b, s) then 1 else 0) *
        if 2 * r ≤ (b : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹ := by
      unfold deepCost
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun s _ ↦ h_eq s, ← Finset.sum_mul]
    congr 1
    linarith
  have hP : (0 : ℝ) < T.P := by exact_mod_cast T.P_pos
  have h_low : (#{b : Fin k | (b : ℕ) < 2 * r} : ℝ) ≤ 2 * r := by
    rw [Fin.card_filter_val_lt]
    exact_mod_cast min_le_right k (2 * r)
  calc ∑ x : Fin k × ZMod N, T.deepCost r x
      = N / 2 * ∑ b : Fin k,
          if 2 * r ≤ (b : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ h_row b
    _ ≤ N / 2 * ∑ b : Fin k, (((T.P : ℝ) ^ (2 * r))⁻¹ +
          if (b : ℕ) < 2 * r then (T.P : ℝ)⁻¹ else 0) := by
        gcongr with b
        split_ifs <;> first | omega | simp
    _ ≤ N / 2 * (k / (T.P : ℝ) ^ (2 * r) + 2 * r / T.P) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv (k : ℝ),
          div_eq_mul_inv (2 * (r : ℝ))]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right h_low (by positivity))) (by positivity)
    _ ≤ N * (k / (T.P : ℝ) ^ (2 * r) + r ^ 2 / T.P) := by
        have hr' : (r : ℝ) ≤ r ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero r
        have hkP : 0 ≤ (k : ℝ) / (T.P : ℝ) ^ (2 * r) := by positivity
        rw [mul_add, mul_add]
        gcongr ?_ + ?_
        · exact mul_le_mul_of_nonneg_right (half_le_self (Nat.cast_nonneg _)) hkP
        · calc (N : ℝ) / 2 * (2 * r / T.P) = N * (r / T.P) := by ring
            _ ≤ N * (r ^ 2 / T.P) := by gcongr

/-- Over a field of characteristic `p` and for `2 r ≤ k`, the dimension of the space of deep
forms of depth `τ` is at most the number of exponents of cost at least `τ`. -/
theorem finrank_deepForms_le {K : Type*} [Field K] (T : FrobeniusCycle W K N) [CharP K T.p]
    {n r τ : ℕ} (hk : 2 * r ≤ k) :
    Module.finrank K (T.deepForms k n r τ) ≤
      #{β : Exponent N k n | (τ : ℝ) ≤ Finsupp.weight (T.deepCost r) β.val} := by
  let s : Finset (Exponent N k n) := {β | (τ : ℝ) ≤ Finsupp.weight (T.deepCost r) β.val}
  let res : T.deepForms k n r τ →ₗ[K] s → K :=
    (LinearMap.funLeft K K ((↑) : s → Exponent N k n)).domRestrict _
  have h_inj : Function.Injective res := by
    refine (injective_iff_map_eq_zero res).2 fun F hF ↦ Subtype.ext ?_
    by_contra h_ne
    obtain ⟨β, hβ, hβ_cost⟩ := T.exists_le_weight_of_mem_deepForms hk F.prop h_ne
    have hβs : β ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ β, hβ_cost⟩
    exact hβ (by simpa [res] using congrFun hF ⟨β, hβs⟩)
  simpa using LinearMap.finrank_le_finrank_of_injective h_inj

/-- **Few forms have only deep translates.** Let `T` be a Frobenius cycle over a field of
characteristic `p` and `2 r ≤ k`. For every `M`, the dimensions of the spaces of deep
forms `Deep(r, δ)`, `1 ≤ δ ≤ M`, add up to at most `T.divisorConstant k n r` times the number of
exponents of degree `n` in each letter. -/
theorem sum_finrank_deepForms_le {K : Type*} [Field K] (T : FrobeniusCycle W K N) [CharP K T.p]
    (n : ℕ) {r : ℕ} (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, Module.finrank K (T.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Exponent N k n) := by
  classical
  have := T.neZero
  let cost (β : Exponent N k n) : ℝ := Finsupp.weight (T.deepCost r) β.val
  have h_cost (β : Exponent N k n) : cost β = ∑ x, β.val x * T.deepCost r x := by
    simpa only [cost, nsmul_eq_mul] using Finsupp.weight_eq_sum (T.deepCost r) β.val
  have h_nonneg (β : Exponent N k n) : 0 ≤ cost β := by
    rw [h_cost]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (T.deepCost_nonneg r x)
  have h_rank (d : ℕ) := T.finrank_deepForms_le (n := n) (τ := d + 1) hk
  -- An exponent of cost `t` is counted for at most `t` depths.
  have h_count (β : Exponent N k n) :
      (#{d ∈ range M | ((d + 1 : ℕ) : ℝ) ≤ cost β} : ℝ) ≤ cost β := by
    refine le_trans ?_ (Nat.floor_le (h_nonneg β))
    exact_mod_cast (Finset.card_le_card fun d hd ↦ Finset.mem_range.2
      (Nat.le_floor (Finset.mem_filter.1 hd).2)).trans_eq (Finset.card_range _)
  -- The mean cost of an exponent is at most the divisor constant.
  have h_total : ∑ β : Exponent N k n, cost β ≤
      T.divisorConstant k n r * Fintype.card (Exponent N k n) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [h_cost, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero]
      exact mul_nonneg (T.divisorConstant_nonneg _ _ _) (Nat.cast_nonneg _)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have h_mean (x : Fin k × ZMod N) :
        ∑ β : Exponent N k n, (β.val x : ℝ) = n * Fintype.card (Exponent N k n) / k := by
      rw [eq_div_iff hk_pos.ne', mul_comm]
      exact_mod_cast mul_sum_exponent_apply n x
    calc ∑ β : Exponent N k n, cost β
        = n * Fintype.card (Exponent N k n) / k * ∑ x, T.deepCost r x := by
          simp only [h_cost, Finset.sum_comm (γ := Exponent N k n), ← Finset.sum_mul, h_mean,
            Finset.mul_sum]
          rfl
      _ ≤ n * Fintype.card (Exponent N k n) / k *
            (N * (k / (T.P : ℝ) ^ (2 * r) + r ^ 2 / T.P)) := by
          gcongr
          exact T.sum_deepCost_le r
      _ = T.divisorConstant k n r * Fintype.card (Exponent N k n) := by
          rw [divisorConstant_def]
          field_simp
  calc (∑ d ∈ range M, Module.finrank K (T.deepForms k n r (d + 1)) : ℝ)
      ≤ ∑ d ∈ range M, (#{β : Exponent N k n | ((d + 1 : ℕ) : ℝ) ≤ cost β} : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by exact_mod_cast h_rank d
    _ = ∑ β : Exponent N k n, (#{d ∈ range M | ((d + 1 : ℕ) : ℝ) ≤ cost β} : ℝ) := by
        simp only [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_comm
    _ ≤ ∑ β : Exponent N k n, cost β := Finset.sum_le_sum fun β _ ↦ h_count β
    _ ≤ T.divisorConstant k n r * Fintype.card (Exponent N k n) := h_total

end TauCeti.FrobeniusCycle
