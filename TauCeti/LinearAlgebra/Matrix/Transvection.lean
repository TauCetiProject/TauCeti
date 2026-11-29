/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Rigidity of additive functions of nonsingular matrices

`Matrix.eq_zero_of_map_mul_of_diagonal_of_transvection` shows that an additive function on
nonsingular matrices over a domain vanishes if it vanishes on nonsingular diagonal matrices and
transvections. The proof clears denominators to apply Mathlib's diagonal-transvection induction
over the fraction field.

The file also records the action `Matrix.toLin'_transvection_single` of a transvection on the
standard basis vectors.
-/

public section

namespace Matrix

/-- An elementary transvection fixes every standard basis vector except the `j`-th one, which it
moves by `c` times the `i`-th one. -/
theorem toLin'_transvection_single {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A]
    (i j a : n) (c : A) :
    toLin' (transvection i j c) (Pi.single a 1) =
      Pi.single a 1 + if a = j then c • Pi.single i 1 else 0 := by
  rw [toLin'_apply]
  ext r
  by_cases h : a = j <;>
    simp [transvection, Matrix.single_apply, Matrix.one_apply, h, Pi.single_apply]
  all_goals grind

/-- A diagonal matrix over a fraction ring `K` of `A` with nonzero entries has a multiple, by a
nonzero divisor of `A`, that is the image of a diagonal matrix over `A` with nonzero entries. -/
private lemma exists_map_diagonal_eq_smul_diagonal {A K ι : Type*} [CommSemiring A]
    [CommSemiring K] [Algebra A K] [IsFractionRing A K] [Finite ι] [DecidableEq ι] {D : ι → K}
    (hD : ∀ i, D i ≠ 0) :
    ∃ s ∈ nonZeroDivisors A, ∃ d : ι → A, (∀ i, d i ≠ 0) ∧
      (diagonal d).map (algebraMap A K) = algebraMap A K s • diagonal D := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) D
  choose d hd using hb
  have hd' : ∀ i, algebraMap A K (d i) = algebraMap A K b * D i := fun i ↦ by
    rw [hd, Algebra.smul_def]
  refine ⟨b, b.property, d, fun i h ↦ hD i ?_, ?_⟩
  · rw [← (IsLocalization.map_units K b).mul_right_eq_zero, ← hd', h, map_zero]
  · rw [diagonal_map (map_zero _), ← diagonal_smul]
    exact congrArg diagonal (funext hd')

/-- Up to the scalar `t`, the transvection over a field `K` with entry `x / t` is the image of a
transvection over `A` with entry `x`, multiplied on both sides by diagonal matrices with nonzero
entries. -/
private lemma exists_map_diagonal_mul_transvection_mul_diagonal {A K ι : Type*} [CommRing A]
    [Field K] [Algebra A K] [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (x : A) {t : A}
    (ht : algebraMap A K t ≠ 0) :
    ∃ u v : ι → A, (∀ k, u k ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
      (diagonal u * transvection i j x * diagonal v).map (algebraMap A K) =
        algebraMap A K t • transvection i j (algebraMap A K x / algebraMap A K t) := by
  have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h, map_zero])
  have : Nontrivial A := nontrivial_of_ne t 0 ht0
  refine ⟨Function.update 1 j t, Function.update (fun _ ↦ t) j 1,
    fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · by_cases hk : k = j <;> simp [hk, ht0]
  · by_cases hk : k = j <;> simp [hk, ht0]
  ext a b
  simp only [map_apply, mul_diagonal, diagonal_mul, transvection, Function.update_apply,
    Pi.one_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬(i = a ∧ j = a) := fun h ↦ hij (h.1.trans h.2.symm)
    by_cases haj : a = j <;> simp [haj, this, mul_comm, hij]
  · by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h
      simp [hab, mul_div_cancel₀ _ ht]
    · simp [hab, h]

section Rigidity

variable {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι] [DecidableEq ι]

/-- **Rigidity of additive functions of nonsingular matrices.** Over a domain `A`, a function `g`
on square matrices with `g (M * N) = g M + g N` for nonsingular `M` and `N`, vanishing on
nonsingular diagonal matrices and on transvections, vanishes on every nonsingular matrix. -/
theorem eq_zero_of_map_mul_of_diagonal_of_transvection {G : Type*}
    [AddZeroClass G] (g : Matrix ι ι A → G)
    (hmul : ∀ M N : Matrix ι ι A, M.det ≠ 0 → N.det ≠ 0 → g (M * N) = g M + g N)
    (hdiag : ∀ d : ι → A, (∀ i, d i ≠ 0) → g (diagonal d) = 0)
    (htransvec : ∀ i j : ι, i ≠ j → ∀ x : A, g (transvection i j x) = 0)
    {M : Matrix ι ι A} (hM : M.det ≠ 0) : g M = 0 := by
  classical
  let K := FractionRing A
  have hdet : ∀ d : ι → A, (∀ i, d i ≠ 0) → (diagonal d).det ≠ 0 := fun d hd ↦ by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i
  -- The matrices over `K` with a nonzero multiple that is the image of a nonsingular matrix over
  -- `A` on which `g` vanishes.
  let Good (N : Matrix ι ι K) : Prop :=
    ∃ s : A, s ≠ 0 ∧ ∃ M : Matrix ι ι A, M.det ≠ 0 ∧
      M.map (algebraMap A K) = algebraMap A K s • N ∧ g M = 0
  have hgood_mul : ∀ N N' : Matrix ι ι K, Good N → Good N' → Good (N * N') := by
    rintro N N' ⟨s₁, hs₁, M₁, hd₁, hM₁, hg₁⟩ ⟨s₂, hs₂, M₂, hd₂, hM₂, hg₂⟩
    refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, M₁ * M₂, by rw [det_mul]; exact mul_ne_zero hd₁ hd₂,
      ?_, by rw [hmul _ _ hd₁ hd₂, hg₁, hg₂, add_zero]⟩
    rw [Matrix.map_mul, hM₁, hM₂, smul_mul_smul_comm, map_mul]
  have hgood_diag : ∀ D : ι → K, (∀ i, D i ≠ 0) → Good (diagonal D) := by
    intro D hD
    obtain ⟨s, hs, d, hd, hdD⟩ := exists_map_diagonal_eq_smul_diagonal (A := A) hD
    exact ⟨s, nonZeroDivisors.ne_zero hs, diagonal d, hdet d hd, hdD, hdiag d hd⟩
  have hgood_transvec : ∀ (i j : ι), i ≠ j → ∀ c : K, Good (transvection i j c) := by
    intro i j hij c
    obtain ⟨x, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := A) c
    obtain ⟨u, v, hu, hv, huv⟩ := exists_map_diagonal_mul_transvection_mul_diagonal (K := K) hij x
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht)
    have hT : (transvection i j x).det ≠ 0 := by
      rw [det_transvection_of_ne _ _ hij]; exact one_ne_zero
    have huT : (diagonal u * transvection i j x).det ≠ 0 := by
      rw [det_mul]; exact mul_ne_zero (hdet u hu) hT
    refine ⟨t, nonZeroDivisors.ne_zero ht, _, by rw [det_mul]; exact mul_ne_zero huT (hdet v hv),
      huv, ?_⟩
    rw [hmul _ _ huT (hdet v hv), hmul _ _ (hdet u hu) hT, hdiag u hu, hdiag v hv,
      htransvec i j hij x, add_zero, add_zero]
  have hMK : (M.map (algebraMap A K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hM
  obtain ⟨s, hs, M', -, hM', hgM'⟩ : Good (M.map (algebraMap A K)) := by
    refine diagonal_transvection_induction_of_det_ne_zero Good _ hMK
      (fun D hD ↦ hgood_diag D ?_) (fun T ↦ hgood_transvec T.i T.j T.hij T.c)
      fun N N' _ _ ↦ hgood_mul N N'
    simpa only [det_diagonal, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] using hD
  -- `M'` is `s • M`, and multiplying by the nonzero scalar `s` does not change `g`.
  have hM's : M' = s • M := map_injective (IsFractionRing.injective A K) <| by
    beta_reduce; rw [hM']; ext; simp
  rwa [hM's, smul_eq_diagonal_mul, hmul _ _ (hdet _ fun _ ↦ hs) hM, hdiag _ fun _ ↦ hs,
    zero_add] at hgM'

end Rigidity

end Matrix
