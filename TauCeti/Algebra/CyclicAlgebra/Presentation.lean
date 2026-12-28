/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Presentations of cyclic algebras and of their standard orders

Let `B` be a commutative `R`-algebra, `σ` an endomorphism of `B` over `R`, `π ∈ R` and `n : ℕ`. A
presentation `TauCeti.CyclicAlgebraPresentation σ π n D` of an `R`-algebra `D` consists of a map
`B → D` and an element `Π ∈ D` with

`Π b = σ(b) Π`, `Π ^ n = π`, and `D = B ⊕ B Π ⊕ ⋯ ⊕ B Π ^ (n - 1)`,

the last sum being a free left `B`-module on the powers of `Π`. The element `π` need not be a unit.
If `B / R` is a cyclic field extension with generator `σ` and `π ≠ 0`, then `D` is the cyclic
algebra `(B / R, σ, π)`. If `R` is the ring of integers of a nonarchimedean local field, `B` that of
its unramified extension of degree `n`, `σ` the Frobenius and `π` a uniformizer, then `D` is the
maximal order of the division algebra of invariant `1 / n`.

## Main definitions

* `TauCeti.CyclicAlgebraPresentation σ π n D`: the presentation.
* `TauCeti.CyclicAlgebraPresentation.coord`: the coordinates `D ≃ₗ[R] (Fin n → B)` in the left
  basis `1, Π, …, Π ^ (n - 1)`.
* `TauCeti.cyclicAlgebra σ π n hσ`: for `σ ^ n = 1`, an algebra with such a presentation
  (`TauCeti.cyclicAlgebraPresentation`).

## Main results

* `TauCeti.CyclicAlgebraPresentation.coord_coeff_mul`,
  `TauCeti.CyclicAlgebraPresentation.coord_unif_mul`: left multiplication by `B` and by `Π` in
  coordinates.
* `TauCeti.CyclicAlgebraPresentation.adjoin_eq_top`: `B` and `Π` generate `D`.

## References

* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5 (1975), §14 and §30.
-/

public section

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A **presentation** of an `R`-algebra `D` by a commutative `R`-algebra `B` with an endomorphism
`σ` and an element `Π` with `Π b = σ(b) Π` and `Π ^ n = π`, such that the powers
`1, Π, …, Π ^ (n - 1)` are a left `B`-basis of `D`. -/
structure CyclicAlgebraPresentation (σ : B →ₐ[R] B) (π : R) (n : ℕ) (D : Type*) [Ring D]
    [Algebra R D] where
  /-- The map from the coefficients. -/
  coeff : B →ₐ[R] D
  /-- The generator `Π`. -/
  unif : D
  /-- Moving `Π` past a coefficient applies `σ` to it. -/
  unif_mul_coeff (b : B) : unif * coeff b = coeff (σ b) * unif
  /-- The `n`th power of `Π` is `π`. -/
  unif_pow : unif ^ n = algebraMap R D π
  /-- The powers `1, Π, …, Π ^ (n - 1)` are a left basis over the coefficients. -/
  bijective_sum : Function.Bijective fun x : Fin n → B ↦ ∑ j, coeff (x j) * unif ^ (j : ℕ)

namespace CyclicAlgebraPresentation

variable {σ : B →ₐ[R] B} {π : R} {n : ℕ} {D : Type*} [Ring D] [Algebra R D]
  (h : CyclicAlgebraPresentation σ π n D)

/-- The coordinates in the left basis `1, Π, …, Π ^ (n - 1)`. -/
noncomputable def coord : D ≃ₗ[R] (Fin n → B) :=
  (LinearEquiv.ofBijective
    (∑ j : Fin n, LinearMap.mulRight R (h.unif ^ (j : ℕ)) ∘ₗ h.coeff.toLinearMap ∘ₗ
      LinearMap.proj j)
    (by convert h.bijective_sum with x; simp)).symm

theorem coord_symm_apply (x : Fin n → B) :
    h.coord.symm x = ∑ j, h.coeff (x j) * h.unif ^ (j : ℕ) := by
  simp [coord]

/-- Every element is the combination of the powers of `Π` with its coordinates. -/
theorem sum_coeff_coord_mul_unif_pow (d : D) :
    ∑ j, h.coeff (h.coord d j) * h.unif ^ (j : ℕ) = d := by
  rw [← coord_symm_apply, LinearEquiv.symm_apply_apply]

/-- Left multiplication by a coefficient multiplies the coordinates by it. -/
@[simp]
theorem coord_coeff_mul (b : B) (d : D) : h.coord (h.coeff b * d) = b • h.coord d := by
  rw [← LinearEquiv.eq_symm_apply, coord_symm_apply]
  conv_lhs => rw [← h.sum_coeff_coord_mul_unif_pow d]
  simp [Finset.mul_sum, mul_assoc]

/-- Left multiplication by `Π` applies `σ` to the coordinates and shifts them cyclically by one
place; the coordinate which comes back to the place `0` is multiplied by `π`. -/
theorem coord_unif_mul [NeZero n] (d : D) (j : Fin n) :
    h.coord (h.unif * d) j =
      (if j = 0 then algebraMap R B π else 1) * σ (h.coord d (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  suffices h.unif * d = h.coord.symm fun j ↦
      (if j = 0 then algebraMap R B π else 1) * σ (h.coord d (j - 1)) by
    rw [this, LinearEquiv.apply_symm_apply]
  rw [coord_symm_apply]
  conv_lhs => rw [← h.sum_coeff_coord_mul_unif_pow d]
  rw [Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ, add_comm]
  congr 1
  · -- the last power of `Π` becomes `π`
    have h0 : (0 : Fin (m + 1)) - 1 = Fin.last m := by rw [sub_eq_iff_eq_add, Fin.last_add_one]
    rw [← mul_assoc, unif_mul_coeff, mul_assoc, ← pow_succ', Fin.val_last, h.unif_pow, h0]
    simp [mul_comm (algebraMap R B π)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.succ - 1 = j.castSucc := by simp [sub_eq_iff_eq_add]
    rw [← mul_assoc, unif_mul_coeff, mul_assoc, ← pow_succ', hj]
    simp [Fin.succ_ne_zero]

/-- The coefficients and `Π` generate the algebra. -/
theorem adjoin_eq_top : Algebra.adjoin R (insert h.unif (Set.range h.coeff)) = ⊤ := by
  refine eq_top_iff.2 fun d _ ↦ ?_
  rw [← h.sum_coeff_coord_mul_unif_pow d]
  exact sum_mem fun j _ ↦ mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
    (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)

include h in
/-- The algebra is a finite module over the base if the coefficients are. -/
theorem moduleFinite [Module.Finite R B] : Module.Finite R D :=
  .equiv h.coord.symm

include h in
/-- The algebra is a projective module over the base if the coefficients are. -/
theorem moduleProjective [Module.Projective R B] : Module.Projective R D :=
  .of_equiv h.coord.symm

end CyclicAlgebraPresentation

/-! ### Existence -/

section Existence

variable (σ : B →ₐ[R] B) (π : R) (n : ℕ)

/-- Left multiplication by `Π` on `B ^ n = B ⊕ B Π ⊕ ⋯ ⊕ B Π ^ (n - 1)`. -/
private def shift [NeZero n] : Module.End R (Fin n → B) :=
  LinearMap.pi fun j ↦ (if j = 0 then π else 1) • (σ.toLinearMap ∘ₗ LinearMap.proj (j - 1))

private theorem shift_apply [NeZero n] (x : Fin n → B) (j : Fin n) :
    shift σ π n x j = (if j = 0 then π else 1) • σ (x (j - 1)) := rfl

private theorem shift_smul [NeZero n] (b : B) (x : Fin n → B) :
    shift σ π n (b • x) = σ b • shift σ π n x := by
  ext j
  simp [shift_apply]

private theorem shift_pow_smul [NeZero n] (k : ℕ) (b : B) (x : Fin n → B) :
    (shift σ π n ^ k) (b • x) = (σ ^ k) b • (shift σ π n ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ', ih, shift_smul]

private theorem shift_pow_single [NeZero n] (j : Fin n) :
    (shift σ π n ^ (j : ℕ)) (Pi.single 0 1) = Pi.single j 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_succ, pow_succ', mul_apply_eq_comp, ← Fin.val_castSucc, ih]
    ext k
    have hk : k - 1 = j.castSucc ↔ k = j.succ := by simp [sub_eq_iff_eq_add]
    rcases eq_or_ne k j.succ with rfl | h
    · simp [shift_apply, hk.2 rfl, Fin.succ_ne_zero]
    · simp [shift_apply, h, mt hk.1 h]

private theorem shift_pow_card [NeZero n] (hσ : σ ^ n = 1) : shift σ π n ^ n = π • 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have h0 : (shift σ π (m + 1) ^ (m + 1)) (Pi.single 0 1) = π • Pi.single 0 1 := by
    have h := shift_pow_single σ π (m + 1) (Fin.last m)
    rw [Fin.val_last] at h
    rw [pow_succ', mul_apply_eq_comp, h]
    ext k
    have hk : k - 1 = Fin.last m ↔ k = 0 := by simp [sub_eq_iff_eq_add]
    rcases eq_or_ne k 0 with rfl | h
    · simp [shift_apply, hk.2 rfl]
    · simp [shift_apply, h, mt hk.1 h]
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin (m + 1) → B) := pi_eq_sum_univ' x
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (shift σ π (m + 1) ^ (m + 1)) (Pi.single j 1) = π • Pi.single j 1 := by
    have h := LinearMap.congr_fun (pow_mul_comm (shift σ π (m + 1)) (m + 1) j) (Pi.single 0 1)
    simpa only [mul_apply_eq_comp, h0, map_smul, shift_pow_single] using h
  simp [shift_pow_smul, hσ, hj, smul_comm π]

/-- The left multiplication by `∑ j, x j Π ^ j`. -/
private noncomputable def lmulSum [NeZero n] : (Fin n → B) →ₗ[R] Module.End R (Fin n → B) :=
  ∑ j : Fin n, LinearMap.mulRight R (shift σ π n ^ (j : ℕ)) ∘ₗ
    (Algebra.lsmul R R (Fin n → B)).toLinearMap ∘ₗ LinearMap.proj j

private theorem lmulSum_apply [NeZero n] (x : Fin n → B) :
    lmulSum σ π n x =
      ∑ j : Fin n, Algebra.lsmul R R (Fin n → B) (x j) * shift σ π n ^ (j : ℕ) := by
  simp [lmulSum]

private theorem lmulSum_apply_single [NeZero n] (x : Fin n → B) :
    lmulSum σ π n x (Pi.single 0 1) = x := by
  rw [lmulSum_apply, LinearMap.sum_apply]
  simp only [mul_apply_eq_comp, shift_pow_single]
  exact (pi_eq_sum_univ' x).symm

private theorem shift_mul_lsmul [NeZero n] (b : B) :
    shift σ π n * Algebra.lsmul R R (Fin n → B) b =
      Algebra.lsmul R R (Fin n → B) (σ b) * shift σ π n :=
  LinearMap.ext fun x ↦ by simp [shift_smul]

private theorem lsmul_mul_mem [NeZero n] (b : B) {f : Module.End R (Fin n → B)}
    (hf : f ∈ (lmulSum σ π n).range) :
    Algebra.lsmul R R (Fin n → B) b * f ∈ (lmulSum σ π n).range := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨b • x, by simp [lmulSum_apply, Finset.mul_sum, mul_assoc]⟩

private theorem lsmul_mul_shift_pow_mem [NeZero n] (b : B) (j : Fin n) :
    Algebra.lsmul R R (Fin n → B) b * shift σ π n ^ (j : ℕ) ∈ (lmulSum σ π n).range := by
  refine ⟨Pi.single j b, ?_⟩
  rw [lmulSum_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

private theorem shift_mul_mem [NeZero n] (hσ : σ ^ n = 1) {f : Module.End R (Fin n → B)}
    (hf : f ∈ (lmulSum σ π n).range) : shift σ π n * f ∈ (lmulSum σ π n).range := by
  obtain ⟨x, rfl⟩ := hf
  rw [lmulSum_apply, Finset.mul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [← mul_assoc, shift_mul_lsmul, mul_assoc, ← pow_succ']
  refine lsmul_mul_mem σ π n _ ?_
  rcases (Nat.succ_le_of_lt j.isLt).lt_or_eq with hj | hj
  · simpa using lsmul_mul_shift_pow_mem σ π n 1 ⟨j + 1, hj⟩
  · rw [Nat.succ_eq_add_one] at hj
    rw [hj, shift_pow_card σ π n hσ]
    refine Submodule.smul_mem _ _ ?_
    simpa using lsmul_mul_shift_pow_mem σ π n 1 0

/-- **The cyclic algebra** `(B / R, σ, π)` for an endomorphism `σ` with `σ ^ n = 1` and an arbitrary
`π ∈ R`: the algebra of the endomorphisms `∑ j, b_j Π ^ j` of
`B ^ n = B ⊕ B Π ⊕ ⋯ ⊕ B Π ^ (n - 1)`. Its structure is `TauCeti.cyclicAlgebraPresentation`. -/
noncomputable def cyclicAlgebra [NeZero n] (hσ : σ ^ n = 1) :
    Subalgebra R (Module.End R (Fin n → B)) :=
  (lmulSum σ π n).range.toSubalgebra (by simpa using lsmul_mul_shift_pow_mem σ π n 1 0)
    fun f g ⟨x, hx⟩ hg ↦ by
      rw [← hx, lmulSum_apply, Finset.sum_mul]
      refine sum_mem fun j _ ↦ ?_
      rw [mul_assoc]
      refine lsmul_mul_mem σ π n _ ?_
      induction (j : ℕ) with
      | zero => simpa using hg
      | succ k ih => rw [pow_succ', mul_assoc]; exact shift_mul_mem σ π n hσ ih

/-- The map from the coefficients to the cyclic algebra. -/
private noncomputable def cyclicAlgebraCoeff [NeZero n] (hσ : σ ^ n = 1) :
    B →ₐ[R] cyclicAlgebra σ π n hσ :=
  (Algebra.lsmul R R (Fin n → B)).codRestrict _ fun b ↦ by
    have h := lsmul_mul_shift_pow_mem σ π n b 0
    rwa [Fin.val_zero, pow_zero, mul_one] at h

/-- The generator `Π` of the cyclic algebra. -/
private noncomputable def cyclicAlgebraUnif [NeZero n] (hσ : σ ^ n = 1) :
    cyclicAlgebra σ π n hσ :=
  ⟨shift σ π n, by
    have h := shift_mul_mem σ π n hσ (lsmul_mul_shift_pow_mem σ π n 1 0)
    rwa [Fin.val_zero, pow_zero, map_one, mul_one, mul_one] at h⟩

@[simp]
private theorem val_cyclicAlgebraCoeff [NeZero n] (hσ : σ ^ n = 1) (b : B) :
    (cyclicAlgebraCoeff σ π n hσ b).val = Algebra.lsmul R R (Fin n → B) b := rfl

@[simp]
private theorem val_cyclicAlgebraUnif [NeZero n] (hσ : σ ^ n = 1) :
    (cyclicAlgebraUnif σ π n hσ).val = shift σ π n := rfl

private theorem val_sum_cyclicAlgebra [NeZero n] (hσ : σ ^ n = 1) (x : Fin n → B) :
    (∑ j, cyclicAlgebraCoeff σ π n hσ (x j) * cyclicAlgebraUnif σ π n hσ ^ (j : ℕ) :
      cyclicAlgebra σ π n hσ).val = lmulSum σ π n x := by
  simp [lmulSum_apply]

/-- The presentation of the cyclic algebra `TauCeti.cyclicAlgebra σ π n hσ`. In particular the
relations of `TauCeti.CyclicAlgebraPresentation` are consistent as soon as `σ ^ n = 1`. -/
noncomputable def cyclicAlgebraPresentation [NeZero n] (hσ : σ ^ n = 1) :
    CyclicAlgebraPresentation σ π n (cyclicAlgebra σ π n hσ) where
  coeff := cyclicAlgebraCoeff σ π n hσ
  unif := cyclicAlgebraUnif σ π n hσ
  unif_mul_coeff b := Subtype.ext (by simpa using shift_mul_lsmul σ π n b)
  unif_pow := Subtype.ext (by simpa [Algebra.algebraMap_eq_smul_one] using shift_pow_card σ π n hσ)
  bijective_sum := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨f, x, hx⟩ ↦
      ⟨x, Subtype.ext ((val_sum_cyclicAlgebra σ π n hσ x).trans hx)⟩⟩
    have h := (val_sum_cyclicAlgebra σ π n hσ x).symm.trans
      ((congrArg Subtype.val hxy).trans (val_sum_cyclicAlgebra σ π n hσ y))
    rw [← lmulSum_apply_single σ π n x, h, lmulSum_apply_single]

end Existence

end TauCeti
