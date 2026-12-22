/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic

/-!
# Faber polynomials and principal parts in level one

This file constructs the integral Faber polynomials for the modular invariant `j`.  Their
evaluations form the basis dual to the nonpositive Laurent coefficients at the cusp.
-/

public section

open Polynomial UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.ModularForm

local notation "Jq" => UpperHalfPlane.laurentQExpansion 1 j

/-- The integral lift of a Laurent coefficient of a power of `j`. -/
noncomputable def jPowerCoefficient (n : ℕ) (k : ℤ) : ℤ :=
  Classical.choose (exists_laurentQExpansion_j_pow_coeff_eq_intCast n k)

/-- The integral lift `jPowerCoefficient n k` maps to the Laurent coefficient of `jⁿ` at `qᵏ`. -/
@[simp]
theorem intCast_jPowerCoefficient (n : ℕ) (k : ℤ) :
    (jPowerCoefficient n k : ℂ) = (Jq ^ n).coeff k :=
  (Classical.choose_spec (exists_laurentQExpansion_j_pow_coeff_eq_intCast n k)).symm

/-- The canonical integral Faber polynomial.  At stage `n + 1`, the already constructed
polynomials remove, in increasing pole order, all coefficients from `q⁰` through `q⁻ⁿ`. -/
noncomputable def faberPolynomial (n : ℕ) : ℤ[X] :=
  Nat.strongRecOn n fun n previous ↦
    match n with
    | 0 => 1
    | n + 1 => X ^ (n + 1) - ∑ r : Fin (n + 1),
        C (jPowerCoefficient (n + 1) (-r.val : ℤ)) * previous r.val r.isLt

@[simp]
theorem faberPolynomial_zero : faberPolynomial 0 = 1 := by
  rw [faberPolynomial, Nat.strongRecOn_eq]

theorem faberPolynomial_succ (n : ℕ) :
    faberPolynomial (n + 1) = X ^ (n + 1) - ∑ r : Fin (n + 1),
      C (jPowerCoefficient (n + 1) (-r.val : ℤ)) * faberPolynomial r.val := by
  rw [faberPolynomial, Nat.strongRecOn_eq]
  congr 2

/-- The canonical Faber polynomial is monic of exactly its index degree. -/
theorem faberPolynomial_isMonicOfDegree (n : ℕ) :
    IsMonicOfDegree (faberPolynomial n) n := by
  induction n using Nat.strongRecOn with
  | ind N ih =>
    cases N with
    | zero => simp [faberPolynomial_zero]
    | succ N =>
      rw [faberPolynomial_succ]
      apply (isMonicOfDegree_X_pow ℤ (N + 1)).sub
      refine (natDegree_sum_le_of_forall_le (s := Finset.univ) (n := N) _ ?_).trans_lt
        (Nat.lt_succ_self N)
      · intro r _
        exact ((natDegree_C_mul_le _ _).trans_eq (ih r.val r.isLt).natDegree_eq).trans (by omega)

/-- The canonical Faber polynomial is monic. -/
theorem faberPolynomial_monic (n : ℕ) : (faberPolynomial n).Monic :=
  (faberPolynomial_isMonicOfDegree n).monic

/-- The canonical Faber polynomial has degree exactly its index. -/
@[simp]
theorem faberPolynomial_natDegree (n : ℕ) : (faberPolynomial n).natDegree = n :=
  (faberPolynomial_isMonicOfDegree n).natDegree_eq

/-- The Laurent series obtained by evaluating the `n`-th Faber polynomial at that of `j`. -/
noncomputable def faberSeries (n : ℕ) : LaurentSeries ℂ :=
  eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ)) Jq (faberPolynomial n)

@[simp]
theorem faberSeries_zero : faberSeries 0 = 1 := by
  simp [faberSeries]

theorem faberSeries_succ (n : ℕ) :
    faberSeries (n + 1) = Jq ^ (n + 1) - ∑ r : Fin (n + 1),
      HahnSeries.C (jPowerCoefficient (n + 1) (-r.val : ℤ) : ℂ) * faberSeries r.val := by
  simp only [faberSeries, faberPolynomial_succ, eval₂_sub, eval₂_X_pow, eval₂_finsetSum,
    eval₂_mul, eval₂_C, RingHom.comp_apply, Int.coe_castRingHom]

private theorem faberSeries_zero_coeff_and_vanish :
    (∀ m : ℤ, m < 0 → (faberSeries 0).coeff m = 0) ∧
      ∀ r : ℕ, r ≤ 0 → (faberSeries 0).coeff (-(r : ℤ)) = if r = 0 then 1 else 0 := by
  constructor
  · intro m hm
    have hm0 : m ≠ 0 := by omega
    simp [faberSeries_zero, hm0]
  · intro r hr
    have : r = 0 := Nat.eq_zero_of_le_zero hr
    subst r
    simp [faberSeries_zero]

private theorem faberSeries_succ_vanish (N : ℕ)
    (ih : ∀ i : Fin (N + 1), ∀ m : ℤ, m < -(i.val : ℤ) →
      (faberSeries i.val).coeff m = 0) :
    ∀ m : ℤ, m < -(N + 1 : ℕ) → (faberSeries (N + 1)).coeff m = 0 := by
  intro m hm
  rw [faberSeries_succ, HahnSeries.coeff_sub, laurentQExpansion_j_pow_coeff_of_lt _ hm]
  have hzero (i : Fin (N + 1)) : (faberSeries i.val).coeff m = 0 := ih i m (by omega)
  simp [hzero]

/-- On the nonpositive exponents, the two vanishing properties of a Faber series combine to the
Kronecker delta at every `q⁻ʳ`, not only for `r ≤ n`. -/
private theorem faberSeries_coeff_neg_of_coeff_and_vanish {n : ℕ}
    (h : (∀ m : ℤ, m < -(n : ℤ) → (faberSeries n).coeff m = 0) ∧
      ∀ r ≤ n, (faberSeries n).coeff (-(r : ℤ)) = if r = n then 1 else 0) (r : ℕ) :
    (faberSeries n).coeff (-(r : ℤ)) = if r = n then 1 else 0 := by
  by_cases hr : r ≤ n
  · exact h.2 r hr
  · have hne : r ≠ n := by omega
    simp [h.1 _ (by omega : -(r : ℤ) < -(n : ℤ)), hne]

private theorem faberSeries_succ_coeff (N : ℕ)
    (ih : ∀ i : Fin (N + 1),
      (∀ m : ℤ, m < -(i.val : ℤ) → (faberSeries i.val).coeff m = 0) ∧
        ∀ r ≤ i.val, (faberSeries i.val).coeff (-(r : ℤ)) = if r = i.val then 1 else 0) :
    ∀ r ≤ N + 1, (faberSeries (N + 1)).coeff (-(r : ℤ)) =
      if r = N + 1 then 1 else 0 := by
  intro r hr
  by_cases hrN : r = N + 1
  · subst r
    have hzero (i : Fin (N + 1)) : (faberSeries i.val).coeff (-1 + -(N : ℤ)) = 0 :=
      (ih i).1 _ (by omega)
    rw [faberSeries_succ, HahnSeries.coeff_sub, laurentQExpansion_j_pow_coeff_neg]
    simp [HahnSeries.coeff_sum, hzero]
  · have hrlt : r < N + 1 := lt_of_le_of_ne hr hrN
    rw [faberSeries_succ, HahnSeries.coeff_sub]
    simp_rw [HahnSeries.coeff_sum, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      fun i : Fin (N + 1) ↦ faberSeries_coeff_neg_of_coeff_and_vanish (ih i) r]
    rw [Finset.sum_eq_single ⟨r, hrlt⟩]
    · simp [hrN]
    · intro i _ hir
      simp [(Fin.val_ne_of_ne hir).symm]
    · simp

/-- The Faber series has leading term `q⁻ⁿ`, and no term below it; among the coefficients from
`q⁻ⁿ` through `q⁰`, only the leading one is nonzero. -/
theorem faberSeries_coeff_and_vanish (n : ℕ) :
    (∀ m : ℤ, m < -(n : ℤ) → (faberSeries n).coeff m = 0) ∧
      ∀ r ≤ n, (faberSeries n).coeff (-(r : ℤ)) = if r = n then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind N ih =>
    cases N with
    | zero => exact faberSeries_zero_coeff_and_vanish
    | succ N =>
      exact ⟨faberSeries_succ_vanish N fun i ↦ And.left (ih i.val i.isLt),
        faberSeries_succ_coeff N fun i ↦ ih i.val i.isLt⟩

/-- A Faber series has no Laurent coefficient below its leading term `q⁻ⁿ`. -/
theorem faberSeries_coeff_of_lt (n : ℕ) {m : ℤ} (hm : m < -(n : ℤ)) :
    (faberSeries n).coeff m = 0 :=
  (faberSeries_coeff_and_vanish n).1 m hm

/-- The coefficient of a Faber series at `q⁻ʳ` is the Kronecker delta `δ_{r,n}`, for every `r`. -/
@[simp]
theorem faberSeries_coeff_neg (n r : ℕ) :
    (faberSeries n).coeff (-(r : ℤ)) = if r = n then 1 else 0 :=
  faberSeries_coeff_neg_of_coeff_and_vanish (faberSeries_coeff_and_vanish n) r

/-- The order of a Faber series is exactly the exponent of its leading term. -/
@[simp]
theorem faberSeries_orderTop (n : ℕ) : (faberSeries n).orderTop = (-(n : ℤ) : ℤ) := by
  apply HahnSeries.orderTop_eq_of_le
  · simp [HahnSeries.mem_support]
  · intro m hm
    by_contra hle
    exact (HahnSeries.mem_support _ _).mp hm (faberSeries_coeff_of_lt n (lt_of_not_ge hle))

/-- The `n`-th integral Faber polynomial, regarded as a complex polynomial. -/
noncomputable def complexFaberPolynomial (n : ℕ) : ℂ[X] :=
  (faberPolynomial n).map (Int.castRingHom ℂ)

/-- The actual modular function obtained by evaluating the `n`-th Faber polynomial at `j`. -/
noncomputable def faberFunction (n : ℕ) (τ : ℍ) : ℂ :=
  aeval (j τ) (complexFaberPolynomial n)

/-- Evaluating the complex Faber polynomial at the Laurent expansion of `j` gives the Faber
series. -/
theorem eval₂_complexFaberPolynomial (n : ℕ) :
    eval₂ HahnSeries.C Jq (complexFaberPolynomial n) = faberSeries n := by
  rw [complexFaberPolynomial, eval₂_map, faberSeries]

/-- The cusp function of the actual Faber modular function is meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspFunction_faberFunction (n : ℕ) :
    MeromorphicAt (cuspFunction 1 (faberFunction n)) 0 :=
  (complexFaberPolynomial n).meromorphicAt_cuspFunction_aeval_j

/-- The Laurent expansion of the actual Faber modular function is its recursively constructed
Faber series. -/
@[simp]
theorem laurentQExpansion_faberFunction (n : ℕ) :
    UpperHalfPlane.laurentQExpansion 1 (faberFunction n) = faberSeries n := by
  unfold faberFunction
  rw [Polynomial.laurentQExpansion_aeval_j, Algebra.algebraMap_self, RingHom.comp_id,
    eval₂_complexFaberPolynomial]

/-- The actual Faber modular function has cusp order exactly `-n`; for positive `n` this is a
pole of exact order `n`. -/
@[simp]
theorem meromorphicOrderAt_faberFunction (n : ℕ) :
    meromorphicOrderAt (cuspFunction 1 (faberFunction n)) 0 = (-(n : ℤ) : WithTop ℤ) := by
  rw [← UpperHalfPlane.orderTop_laurentQExpansion (meromorphicAt_cuspFunction_faberFunction n),
    laurentQExpansion_faberFunction, faberSeries_orderTop]
  norm_num

/-- Each actual Faber function is a native level-one weak form of weight zero. -/
theorem faberFunction_isWeakForm (n : ℕ) :
    IsWeakForm (⊤ : Subgroup (SL(2, ℤ))) 0 (faberFunction n) :=
  (complexFaberPolynomial n).isWeakForm_aeval_j

/-- The polynomial that realizes prescribed coefficients from `q⁻ᴺ` through `q⁰`. -/
noncomputable def principalPolynomial (N : ℕ) (c : Fin (N + 1) → ℂ) : ℂ[X] :=
  ∑ r : Fin (N + 1), C (c r) * complexFaberPolynomial r.val

/-- The actual modular function reconstructed from prescribed coefficients from `q⁻ᴺ` through
`q⁰`. -/
noncomputable def principalReconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) (τ : ℍ) : ℂ :=
  aeval (j τ) (principalPolynomial N c)

/-- Every reconstructed function is holomorphic on the upper half-plane. -/
theorem mdifferentiable_principalReconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    MDiff (principalReconstruction N c) :=
  (principalPolynomial N c).mdifferentiable_aeval_j

/-- The cusp function of every reconstructed function is meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspFunction_principalReconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    MeromorphicAt (cuspFunction 1 (principalReconstruction N c)) 0 :=
  (principalPolynomial N c).meromorphicAt_cuspFunction_aeval_j

/-- The Laurent series of the reconstructed function is the corresponding linear combination of
Faber series. -/
theorem laurentQExpansion_principalReconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    UpperHalfPlane.laurentQExpansion 1 (principalReconstruction N c) =
      ∑ r : Fin (N + 1), HahnSeries.C (c r) * faberSeries r.val := by
  unfold principalReconstruction
  simp only [Polynomial.laurentQExpansion_aeval_j, Algebra.algebraMap_self, RingHom.comp_id,
    principalPolynomial, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_complexFaberPolynomial]

/-- Reconstruction realizes every prescribed coefficient from `q⁻ᴺ` through `q⁰`. -/
@[simp]
theorem principalReconstruction_coeff (N : ℕ) (c : Fin (N + 1) → ℂ)
    (r : Fin (N + 1)) :
    (UpperHalfPlane.laurentQExpansion 1 (principalReconstruction N c)).coeff (-(r.val : ℤ)) =
      c r := by
  simp [laurentQExpansion_principalReconstruction, HahnSeries.coeff_sum, Fin.val_inj]

/-- Reconstruction has no Laurent coefficient below its prescribed pole cutoff. -/
@[simp]
theorem principalReconstruction_coeff_of_lt (N : ℕ) (c : Fin (N + 1) → ℂ)
    (m : ℤ) (hm : m < -(N : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1 (principalReconstruction N c)).coeff m = 0 := by
  have hzero (r : Fin (N + 1)) : (faberSeries r.val).coeff m = 0 :=
    faberSeries_coeff_of_lt r.val (by omega)
  simp [laurentQExpansion_principalReconstruction, HahnSeries.coeff_sum, hzero]

/-- Every reconstructed function has cusp pole order at most `N`. -/
theorem principalReconstruction_order_le (N : ℕ) (c : Fin (N + 1) → ℂ) :
    ((-N : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 (principalReconstruction N c)) 0 := by
  rw [← UpperHalfPlane.orderTop_laurentQExpansion
    (meromorphicAt_cuspFunction_principalReconstruction N c),
    HahnSeries.le_orderTop_iff_forall]
  intro m hm
  exact principalReconstruction_coeff_of_lt N c m (WithTop.coe_lt_coe.mp hm)

private theorem principalDifference_order_nonnegative {f : ℍ → ℂ} (N : ℕ)
    (c : Fin (N + 1) → ℂ) (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0)
    (hc : ∀ r : Fin (N + 1),
      (UpperHalfPlane.laurentQExpansion 1 f).coeff (-(r.val : ℤ)) = c r) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt
      (cuspFunction 1 (f - principalReconstruction N c)) 0 := by
  have hFmer := meromorphicAt_cuspFunction_principalReconstruction N c
  have hgmer : MeromorphicAt
      (cuspFunction 1 (f - principalReconstruction N c)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer hFmer
  have hfbelow := HahnSeries.le_orderTop_iff_forall.mp
    ((UpperHalfPlane.orderTop_laurentQExpansion hmer).symm ▸ hN)
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hgmer,
    HahnSeries.le_orderTop_iff_forall]
  intro m hm
  rw [UpperHalfPlane.laurentQExpansion_sub hmer hFmer, HahnSeries.coeff_sub]
  have hmneg : m < 0 := WithTop.coe_lt_coe.mp hm
  by_cases hmN : m < -(N : ℤ)
  · rw [hfbelow m (WithTop.coe_lt_coe.mpr hmN),
      principalReconstruction_coeff_of_lt N c m hmN, sub_self]
  · let r : Fin (N + 1) := ⟨(-m).toNat, by omega⟩
    have hmr : m = -(r.val : ℤ) := by simp [r]; omega
    rw [hmr, hc r, principalReconstruction_coeff N c r, sub_self]

/-- An actual level-one modular function with pole order at most `N` is uniquely determined by
its coefficients from `q⁻ᴺ` through `q⁰`. -/
theorem principalReconstruction_unique {f : ℍ → ℂ} (N : ℕ) (c : Fin (N + 1) → ℂ)
    (hf : MDiff f) (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0)
    (hc : ∀ r : Fin (N + 1),
      (UpperHalfPlane.laurentQExpansion 1 f).coeff (-(r.val : ℤ)) = c r) :
    f = principalReconstruction N c := by
  let F := principalReconstruction N c
  let g : ℍ → ℂ := f - F
  have hFmer : MeromorphicAt (cuspFunction 1 F) 0 :=
    meromorphicAt_cuspFunction_principalReconstruction N c
  have hgmer : MeromorphicAt (cuspFunction 1 g) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer hFmer
  have hg0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 g) 0 := by
    simpa [g, F] using principalDifference_order_nonnegative N c hmer hN hc
  have hgdiff : MDiff g := hf.sub (mdifferentiable_principalReconstruction N c)
  have hginv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), g (γ • τ) = g τ := by
    intro γ τ
    simp only [g, Pi.sub_apply, hinv, F, principalReconstruction, j_smul_SL2Z]
  obtain ⟨P, hPdeg, hP⟩ := exists_natDegree_le_and_aeval_j_eq (R := ℂ) (N := 0) hgdiff hginv
    hgmer hg0 (fun n _ ↦ ⟨(UpperHalfPlane.laurentQExpansion 1 g).coeff n, by simp⟩)
  have hgcoeff0 : (UpperHalfPlane.laurentQExpansion 1 g).coeff 0 = 0 := by
    rw [UpperHalfPlane.laurentQExpansion_sub hmer hFmer, HahnSeries.coeff_sub]
    let r : Fin (N + 1) := ⟨0, by omega⟩
    have hf0 : (UpperHalfPlane.laurentQExpansion 1 f).coeff 0 = c r := by
      simpa [r] using hc r
    have hF0 : (UpperHalfPlane.laurentQExpansion 1 F).coeff 0 = c r := by
      simpa [F, r] using principalReconstruction_coeff N c r
    rw [hf0, hF0, sub_self]
  have hPzero : P = 0 := by
    have hPdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hPdeg
    rw [eq_C_of_natDegree_eq_zero hPdeg0]
    apply C_eq_zero.mpr
    have hseries : UpperHalfPlane.laurentQExpansion 1 g =
        UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ aeval (j τ) P) := by
      congr 1
      funext τ
      exact (hP τ).symm
    rw [hseries, Polynomial.laurentQExpansion_aeval_j,
      eq_C_of_natDegree_eq_zero hPdeg0] at hgcoeff0
    simpa using hgcoeff0
  have hg : g = 0 := by
    funext τ
    rw [← hP τ, hPzero, Pi.zero_apply, map_zero]
  exact sub_eq_zero.mp hg

/-- Every reconstructed function is an actual native level-one weak form of weight zero. -/
theorem principalReconstruction_isWeakForm (N : ℕ) (c : Fin (N + 1) → ℂ) :
    IsWeakForm (⊤ : Subgroup (SL(2, ℤ))) 0 (principalReconstruction N c) :=
  (principalPolynomial N c).isWeakForm_aeval_j

/-- Principal-part reconstruction as a complex-linear map to actual functions. -/
noncomputable def principalReconstructionLinear (N : ℕ) :
    (Fin (N + 1) → ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun := principalReconstruction N
  map_add' c d := by
    have hpoly : principalPolynomial N (c + d) =
        principalPolynomial N c + principalPolynomial N d := by
      simp [principalPolynomial, add_mul, Finset.sum_add_distrib]
    funext τ
    simp [principalReconstruction, hpoly]
  map_smul' a c := by
    funext τ
    simp [principalReconstruction, principalPolynomial, Finset.mul_sum, mul_assoc]

/-- The bundled reconstruction map evaluates to `principalReconstruction`. -/
@[simp]
theorem principalReconstructionLinear_apply (N : ℕ) (c : Fin (N + 1) → ℂ) :
    principalReconstructionLinear N c = principalReconstruction N c := by
  simp [principalReconstructionLinear]

/-- Reconstruction is injective because its nonpositive Laurent coefficients recover the input. -/
theorem principalReconstructionLinear_injective (N : ℕ) :
    Function.Injective (principalReconstructionLinear N) := by
  intro c d h
  funext r
  have hs := congrArg
    (fun f : ℍ → ℂ ↦ (UpperHalfPlane.laurentQExpansion 1 f).coeff (-(r.val : ℤ))) h
  simpa using hs

/-- The actual bounded level-one function space generated by pole orders at most `N`. -/
noncomputable def principalFunctionSpace (N : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  LinearMap.range (principalReconstructionLinear N)

/-- Reconstruction is a complex-linear equivalence onto its actual-function range. -/
noncomputable def principalReconstructionEquiv (N : ℕ) :
    (Fin (N + 1) → ℂ) ≃ₗ[ℂ] principalFunctionSpace N :=
  LinearEquiv.ofInjective (principalReconstructionLinear N)
    (principalReconstructionLinear_injective N)

/-- The function underlying `principalReconstructionEquiv N c` is `principalReconstruction N c`. -/
@[simp]
theorem coe_principalReconstructionEquiv_apply (N : ℕ) (c : Fin (N + 1) → ℂ) :
    (principalReconstructionEquiv N c : ℍ → ℂ) = principalReconstruction N c :=
  (LinearEquiv.ofInjective_apply _ c).trans (principalReconstructionLinear_apply N c)

/-- The bounded actual level-one function space has complex dimension exactly `N + 1`. -/
theorem finrank_principalFunctionSpace (N : ℕ) :
    Module.finrank ℂ (principalFunctionSpace N) = N + 1 := by
  rw [← (principalReconstructionEquiv N).finrank_eq]
  simp

/-- Finite Laurent-coefficient extraction on the actual bounded function space. -/
noncomputable def principalCoefficientLinear (N : ℕ) :
    principalFunctionSpace N →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
  (principalReconstructionEquiv N).symm

/-- Coefficient extraction followed by reconstruction is the identity on actual bounded
functions. -/
@[simp]
theorem principalReconstruction_coefficient_inverse (N : ℕ) (f : principalFunctionSpace N) :
    principalReconstructionEquiv N (principalCoefficientLinear N f) = f :=
  (principalReconstructionEquiv N).apply_symm_apply f

/-- Reconstruction followed by coefficient extraction is the identity on finite data. -/
@[simp]
theorem principalCoefficient_reconstruction_inverse (N : ℕ) (c : Fin (N + 1) → ℂ) :
    principalCoefficientLinear N (principalReconstructionEquiv N c) = c :=
  (principalReconstructionEquiv N).symm_apply_apply c

/-- The inverse linear map really is extraction of the coefficients at `q⁻ʳ`. -/
@[simp]
theorem principalCoefficientLinear_apply (N : ℕ) (f : principalFunctionSpace N)
    (r : Fin (N + 1)) :
    principalCoefficientLinear N f r =
      (UpperHalfPlane.laurentQExpansion 1 (f : ℍ → ℂ)).coeff (-(r.val : ℤ)) := by
  rw [← principalReconstruction_coefficient_inverse N f, coe_principalReconstructionEquiv_apply,
    principalReconstruction_coeff, principalReconstruction_coefficient_inverse]

/-- The generated actual-function space is exactly the space of holomorphic invariant modular
functions whose cusp pole order is at most `N`. -/
theorem mem_principalFunctionSpace_iff (N : ℕ) (f : ℍ → ℂ) :
    f ∈ principalFunctionSpace N ↔
      MDiff f ∧ (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) ∧
        MeromorphicAt (cuspFunction 1 f) 0 ∧
          ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨mdifferentiable_principalReconstruction N c, ?_,
      meromorphicAt_cuspFunction_principalReconstruction N c,
      principalReconstruction_order_le N c⟩
    intro γ τ
    simp [principalReconstruction]
  · rintro ⟨hf, hinv, hmer, hN⟩
    let c : Fin (N + 1) → ℂ := fun r ↦
      (UpperHalfPlane.laurentQExpansion 1 f).coeff (-(r.val : ℤ))
    have heq : f = principalReconstruction N c :=
      principalReconstruction_unique N c hf hinv hmer hN fun _ ↦ rfl
    exact ⟨c, by simpa using heq.symm⟩

/-- The integral reconstruction polynomial for integral principal-part data. -/
noncomputable def integerPrincipalPolynomial (N : ℕ) (c : Fin (N + 1) → ℤ) : ℤ[X] :=
  ∑ r : Fin (N + 1), C (c r) * faberPolynomial r.val

/-- Integral reconstruction agrees with complex reconstruction after mapping coefficients. -/
theorem map_integerPrincipalPolynomial (N : ℕ) (c : Fin (N + 1) → ℤ) :
    (integerPrincipalPolynomial N c).map (Int.castRingHom ℂ) =
      principalPolynomial N fun r ↦ (c r : ℂ) := by
  ext n
  simp [integerPrincipalPolynomial, principalPolynomial, complexFaberPolynomial]

/-- The actual modular function reconstructed from integral principal-part data. -/
noncomputable def integerPrincipalReconstruction (N : ℕ) (c : Fin (N + 1) → ℤ)
    (τ : ℍ) : ℂ :=
  aeval (j τ) (integerPrincipalPolynomial N c)

/-- Integral and complex reconstruction give the same actual function. -/
theorem integerPrincipalReconstruction_eq (N : ℕ) (c : Fin (N + 1) → ℤ) :
    integerPrincipalReconstruction N c =
      principalReconstruction N fun r ↦ (c r : ℂ) := by
  funext τ
  rw [integerPrincipalReconstruction, principalReconstruction, ← map_integerPrincipalPolynomial]
  exact (eval_map_algebraMap (integerPrincipalPolynomial N c) (j τ)).symm

/-- Every Laurent coefficient of an integrally reconstructed function is an integer. -/
theorem integerPrincipalReconstruction_coeff_mem (N : ℕ) (c : Fin (N + 1) → ℤ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (integerPrincipalReconstruction N c)).coeff m ∈
      (Int.castRingHom ℂ).range := by
  exact Polynomial.laurentQExpansion_aeval_j_coeff_mem (integerPrincipalPolynomial N c) m

/-- The first Faber polynomial is `X - 744`. -/
theorem faberPolynomial_one : faberPolynomial 1 = X - 744 := by
  have hcoeff : jPowerCoefficient 1 0 = 744 := by
    apply Int.cast_injective (α := ℂ)
    simp [intCast_jPowerCoefficient]
  rw [faberPolynomial_succ]
  simp [hcoeff]

/-- The second Faber polynomial is `X² - 1488 X + 159768`. -/
theorem faberPolynomial_two : faberPolynomial 2 = X ^ 2 - 1488 * X + 159768 := by
  have hneg : jPowerCoefficient 2 (-1) = 1488 := by
    apply Int.cast_injective (α := ℂ)
    rw [intCast_jPowerCoefficient, laurentQExpansion_j_pow_coeff]
    norm_num
    rw [PowerSeries.coeff_one_pow]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      qExpansion_qParam_mul_j_coeff_zero, qExpansion_qParam_mul_j_coeff_one]
    norm_num
  have hzero : jPowerCoefficient 2 0 = 947304 := by
    apply Int.cast_injective (α := ℂ)
    rw [intCast_jPowerCoefficient, laurentQExpansion_j_pow_coeff]
    norm_num
    rw [pow_two, PowerSeries.coeff_mul]
    norm_num [Finset.Nat.antidiagonal_succ]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      qExpansion_qParam_mul_j_coeff_zero, qExpansion_qParam_mul_j_coeff_one,
      qExpansion_qParam_mul_j_coeff_two]
    norm_num
  rw [faberPolynomial_succ]
  simp [faberPolynomial_one, hneg, hzero]
  ring

end TauCeti.ModularForm
