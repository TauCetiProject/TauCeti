/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Split
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-!
# Quadratic forms that split after a faithfully flat extension

Let `R` be a commutative ring, `n ≥ 1` and `q` a quadratic form on `R^{2n}`. A matrix
`P ∈ GL_{2n}(A)` over an `R`-algebra `A` *splits* `q` when it carries `q_A` to the standard split
form `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` (`QuadraticForm.IsSplitting`), and `q` is
*flat-locally split* when such a `P` exists over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`).

Nothing is assumed of `2`. A binary form `a x² + b x y + c y²` with `a` and `b² - 4ac` units is
flat-locally split, whether or not it is isotropic over `R`: it splits over the free algebra
obtained by adjoining a root of `a t² + b t + c`
(`QuadraticForm.isFlatLocallySplit_of_isUnit_discrim`).

## Main definitions

* `QuadraticForm.IsSplitting`: `P` carries `q_A` to the split form.
* `QuadraticForm.IsFlatLocallySplit`: `q` is split by a matrix over a faithfully flat
  `R`-algebra.

## Main results

* `QuadraticForm.IsSplitting.map`: a splitting over `A` gives one over every algebra
  receiving a map from `A`.
* `QuadraticForm.IsFlatLocallySplit.baseChangeForm`: being flat-locally split is stable
  under base change.
* `QuadraticForm.isFlatLocallySplit_of_isUnit_discrim`: a binary form with unit
  leading coefficient and unit discriminant is flat-locally split.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for nondegenerate quadratic
  spaces of even rank, which are split locally for the fppf topology.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm baseChangeForm_splitForm splitForm_two)
open scoped TensorProduct

namespace QuadraticForm

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} (q : QuadraticForm R (Fin (2 * n) → R))

/-- **A splitting of `q` over an `R`-algebra `A`**: an invertible matrix `P` over `A` which carries
`q_A` to the standard split form, `q_{2n}(P x) = q_A(x)`. -/
def IsSplitting {A : Type w} [CommRing A] [Algebra R A] (P : GL (Fin (2 * n)) A) : Prop :=
  ∀ x, splitForm A (2 * n) ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) = baseChangeForm q A x

/-- **A quadratic form is flat-locally split** when it is isometric to the standard split form over
some faithfully flat algebra. -/
def IsFlatLocallySplit : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (P : GL (Fin (2 * n)) S),
    Module.FaithfullyFlat R S ∧ IsSplitting q P

variable {q} {A : Type w} [CommRing A] [Algebra R A]

/-- Unfolding `QuadraticForm.IsSplitting`. -/
theorem isSplitting_iff {P : GL (Fin (2 * n)) A} :
    IsSplitting q P ↔ ∀ x, splitForm A (2 * n) ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
      baseChangeForm q A x :=
  Iff.rfl

/-- Unfolding `QuadraticForm.IsFlatLocallySplit`. -/
theorem isFlatLocallySplit_iff :
    IsFlatLocallySplit q ↔ ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (P : GL (Fin (2 * n)) S), Module.FaithfullyFlat R S ∧ IsSplitting q P :=
  Iff.rfl

/-- A form split over a faithfully flat algebra is flat-locally split. -/
theorem IsSplitting.isFlatLocallySplit {S : Type u} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {P : GL (Fin (2 * n)) S} (hP : IsSplitting q P) :
    IsFlatLocallySplit q :=
  ⟨S, inferInstance, inferInstance, P, inferInstance, hP⟩

/-- A splitting `P` of `q` over `A` is an isometry from `q_A` to the base change to `A` of the split
form over `R`. -/
theorem IsSplitting.baseChangeForm_splitForm_mulVec {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (x : Fin (2 * n) → A) :
    baseChangeForm (splitForm R (2 * n)) A ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
      baseChangeForm q A x := by
  rw [baseChangeForm_splitForm, isSplitting_iff.mp hP]

/-- A splitting over `A` gives one over every algebra receiving a map from `A`. -/
theorem IsSplitting.map {B : Type*} [CommRing B] [Algebra R B] {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (φ : A →ₐ[R] B) :
    IsSplitting q (GeneralLinearGroup.map (φ : A →+* B) P) := fun x ↦ by
  rw [← baseChangeForm_splitForm (R := R)]
  exact baseChangeForm_map_mulVec_of_algHom φ hP.baseChangeForm_splitForm_mulVec x

/-- Splittings do not depend on the ring of coefficients: over an algebra `A` over an `R`-algebra
`S`, the splittings of `q_S` are those of `q`. -/
@[simp]
theorem isSplitting_baseChangeForm_iff {S : Type*} [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] {P : GL (Fin (2 * n)) A} :
    IsSplitting (QuadraticForm.baseChangeForm q S) P ↔ IsSplitting q P := by
  simp only [isSplitting_iff, baseChangeForm_baseChangeForm]

/-- The identity matrix splits the split form. -/
theorem isSplitting_one : IsSplitting (splitForm R (2 * n)) (1 : GL (Fin (2 * n)) A) := fun x ↦ by
  rw [Units.val_one, one_mulVec, baseChangeForm_splitForm]

/-- The split form is flat-locally split. -/
theorem isFlatLocallySplit_splitForm : IsFlatLocallySplit (splitForm R (2 * n)) :=
  (isSplitting_one (A := R)).isFlatLocallySplit

/-- **Being flat-locally split is stable under base change.** -/
protected theorem IsFlatLocallySplit.baseChangeForm (hq : IsFlatLocallySplit q) (S : Type u)
    [CommRing S] [Algebra R S] : IsFlatLocallySplit (QuadraticForm.baseChangeForm q S) := by
  obtain ⟨T, _, _, P, _, hP⟩ := hq
  obtain ⟨P', h⟩ : ∃ P' : GL (Fin (2 * n)) (S ⊗[R] T), IsSplitting q P' :=
    ⟨_, hP.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T))⟩
  refine ⟨S ⊗[R] T, inferInstance, inferInstance, P', inferInstance, isSplitting_iff.mpr fun x ↦ ?_⟩
  rw [baseChangeForm_baseChangeForm]
  exact h x

/-- **Binary forms with unit leading coefficient and unit discriminant are flat-locally split**: a
form `a x² + b x y + c y²` for which `a` and the discriminant `b² - 4ac` are units splits over the
free `R`-algebra of rank two obtained by adjoining a root of `a t² + b t + c`. -/
theorem isFlatLocallySplit_of_isUnit_discrim {q : QuadraticForm R (Fin (2 * 1) → R)}
    (ha : IsUnit (q (Pi.single 0 1)))
    (hd : IsUnit (discrim (q (Pi.single 0 1)) (QuadraticMap.polar q (Pi.single 0 1) (Pi.single 1 1))
      (q (Pi.single 1 1)))) :
    IsFlatLocallySplit q := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact IsSplitting.isFlatLocallySplit (S := R) (P := 1) fun x ↦ Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := ha
  rw [discrim, ← hu] at hd
  set b := QuadraticMap.polar q (Pi.single 0 1) (Pi.single 1 1)
  set c := q (Pi.single 1 1)
  obtain ⟨v, huv⟩ : ∃ v : R, u * v = 1 := ⟨_, u.mul_inv⟩
  -- the form is `u (x - t y) (x - t' y)` for `t`, `t'` the roots of `t² + v b t + v c`
  have hf : (Polynomial.X ^ 2 + Polynomial.C (v * b) * Polynomial.X +
      Polynomial.C (v * c)).Monic := by
    monicity!
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C (v * b) * Polynomial.X +
      Polynomial.C (v * c)).natDegree = 2 := by
    compute_degree!
  set f : Polynomial R := .X ^ 2 + .C (v * b) * .X + .C (v * c)
  have := hf.free_adjoinRoot
  have : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
  let S := AdjoinRoot f
  let t : S := AdjoinRoot.root f
  let κ : R →+* S := algebraMap R S
  have ht : t ^ 2 + κ v * κ b * t + κ v * κ c = 0 := by
    have h := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul] at h
    exact h
  have huv' : κ u * κ v = 1 := by rw [← map_mul, huv, map_one]
  -- `M` is indexed by `Fin 2`; below it is used as a matrix over `Fin (2 * 1)`, and the splitting
  -- condition is evaluated with the lemmas about `splitForm S 2` and binary forms over `Fin 2`, all
  -- through the definitional reduction of `2 * 1` to `2`.
  let M : Matrix (Fin 2) (Fin 2) S := !![κ u, -(κ u * t); 1, t + κ v * κ b]
  have hM : IsUnit M.det := by
    have hdet : M.det ^ 2 = κ (b ^ 2 - 4 * u * c) := by
      rw [Matrix.det_fin_two_of]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      linear_combination 4 * κ u ^ 2 * ht + (κ u * κ v * κ b ^ 2 + κ b ^ 2 - 4 * κ u * κ c) * huv'
    rw [← isUnit_pow_iff two_ne_zero, hdet]
    exact hd.map κ
  refine IsSplitting.isFlatLocallySplit (S := S) (P := M.nonsingInvUnit hM) fun x ↦ ?_
  have hsplit : splitForm S 2 (M *ᵥ x) = (M *ᵥ x) 0 * (M *ᵥ x) 1 :=
    DFunLike.congr_fun (splitForm_two S) (M *ᵥ x)
  have h0 : (M *ᵥ x) 0 = κ u * x 0 - κ u * t * x 1 := by
    simp [M, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have h1 : (M *ᵥ x) 1 = x 0 + (t + κ v * κ b) * x 1 := by
    simp [M, mulVec, dotProduct, Fin.sum_univ_two]
  refine hsplit.trans ?_
  rw [h0, h1, baseChangeForm_fin_two_apply q S x, ← hu]
  linear_combination -(κ u * x 1 ^ 2) * ht + (κ b * (x 0 * x 1) + κ c * x 1 ^ 2) * huv'

end QuadraticForm
