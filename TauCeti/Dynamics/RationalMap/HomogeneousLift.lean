/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm

import TauCeti.Algebra.Polynomial.Homogenize.Evaluation

/-!
# Homogeneous lifts of self-maps of the projective line

A rational self-map `f` of `ℙ¹` over a field `K` of degree `d` is given in homogeneous coordinates
by a pair `F = (F₀, F₁)` of binary forms of degree `d` with no common zero in `ℙ¹` over an
algebraic closure of `K`, so that `f([x₀ : x₁]) = [F₀(x₀, x₁) : F₁(x₀, x₁)]`. The condition on
common zeros is expressed by the nonvanishing of the resultant `Res_{d,d}(F₀, F₁)`
(`MvPolynomial.binaryResultant`). This file introduces the type `TauCeti.HomogeneousLift K d` of
such pairs. In degree zero the resultant is `1` for every pair, so the forms are also required
not to vanish simultaneously; in positive degree this follows from the nonvanishing of the
resultant.

The resultant certificate (`MvPolynomial.IsHomogeneous.exists_mul_add_mul_eq_C_binaryResultant_mul`)
divided by the resultant writes each `X_k ^ (2 d - 1)` as a combination `∑ⱼ qₖⱼ Fⱼ` of the forms,
with `qₖⱼ` homogeneous of degree `d - 1`. This is the relative primality of the forms of a lift in
the shape consumed by height lower bounds (`Height.logHeight_eval_ge`). It shows that the map
`x ↦ F(x) = (F₀(x), F₁(x))` of `K²` sends nonzero vectors to nonzero vectors; together with
`F(c x) = cᵈ F(x)` this is what lets a lift act on `ℙ¹(K)`.

## Main definitions

* `TauCeti.HomogeneousLift K d`: pairs of binary forms of degree `d` over `K`, not both zero,
  with nonzero resultant.
* `TauCeti.HomogeneousLift.eval`: the induced map `K² → K²`.
* The action of `Kˣ` by scaling both forms, which does not change the map of `ℙ¹`.
* `TauCeti.HomogeneousLift.id`: the identity lift `(X₀, X₁)`.
* `TauCeti.HomogeneousLift.ofGL`: the linear lift of an invertible `2 × 2` matrix.
* `TauCeti.HomogeneousLift.ofPolynomial`: the lift `Polynomial.toTupleMvPolynomial p` of a
  polynomial map, of degree `p.natDegree`.
* `TauCeti.HomogeneousLift.ofConst`: the constant lift of degree zero at a nonzero vector.
* `TauCeti.HomogeneousLift.map`: base change along a ring homomorphism of fields.

## Main results

* `TauCeti.HomogeneousLift.exists_sum_mul_forms_eq_X_pow`: the forms generate every
  `X_k ^ (2 d - 1)` with coefficients homogeneous of degree `d - 1`.
* `TauCeti.HomogeneousLift.eval_eq_zero_iff`, `TauCeti.HomogeneousLift.eval_ne_zero`:
  `F(x) = 0` exactly when `x = 0` and `d ≠ 0`.
* `TauCeti.HomogeneousLift.eval_smul`: `F(c x) = cᵈ F(x)`.
* `TauCeti.HomogeneousLift.eq_ofConst`: every lift of degree zero is constant.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §4.1
  and §6.1.
* R. Rumely, *The minimal resultant locus*, Acta Arith. 169 (2015), §0.
* J. Milnor, *Geometry and dynamics of quadratic rational maps*, Experiment. Math. 2 (1993),
  Appendix B.
-/

public section

open MvPolynomial
open scoped Polynomial

namespace TauCeti

/-- A **homogeneous lift** of degree `d` over a field `K`: a pair `(F₀, F₁)` of binary forms in
`K[X₀, X₁]`, homogeneous of degree `d` and not both zero, whose resultant `Res_{d,d}(F₀, F₁)` is
nonzero. It defines the self-map `[x] ↦ [F₀(x) : F₁(x)]` of `ℙ¹(K)`; for `d ≥ 1` the nonvanishing
of the resultant says that the two forms have no common zero in `ℙ¹` over an algebraic closure
of `K`. -/
@[ext]
structure HomogeneousLift (K : Type*) [Field K] (d : ℕ) where
  /-- The two binary forms `(F₀, F₁)` of the lift. -/
  forms : Fin 2 → MvPolynomial (Fin 2) K
  /-- Both forms are homogeneous of degree `d`. -/
  isHomogeneous_forms : ∀ i, (forms i).IsHomogeneous d
  /-- The forms are not both zero. -/
  forms_ne_zero : forms ≠ 0
  /-- The resultant `Res_{d,d}(F₀, F₁)` of the forms is nonzero. -/
  binaryResultant_forms_ne_zero : (forms 0).binaryResultant (forms 1) d d ≠ 0

namespace HomogeneousLift

variable {K L M : Type*} [Field K] [Field L] [Field M] {d : ℕ}

/-- In positive degree, a pair of forms with nonzero resultant is not the zero pair. -/
private theorem ne_zero_of_binaryResultant_ne_zero {F : Fin 2 → MvPolynomial (Fin 2) K}
    (hd : d ≠ 0) (hF : (F 0).binaryResultant (F 1) d d ≠ 0) : F ≠ 0 := by
  rintro rfl
  exact hF (binaryResultant_zero_left _ _ hd)

/-- A homogeneous lift is determined by its pair of forms. -/
theorem forms_injective : Function.Injective (forms : HomogeneousLift K d → _) :=
  fun _ _ ↦ HomogeneousLift.ext

/-! ### Evaluation -/

/-- The map `K² → K²`, `x ↦ (F₀(x), F₁(x))`, of a homogeneous lift. -/
def eval (F : HomogeneousLift K d) (x : Fin 2 → K) : Fin 2 → K :=
  fun i ↦ (F.forms i).eval x

@[simp]
theorem eval_apply (F : HomogeneousLift K d) (x : Fin 2 → K) (i : Fin 2) :
    F.eval x i = (F.forms i).eval x :=
  (rfl)

/-- `F(c x) = cᵈ F(x)`: a homogeneous lift of degree `d` commutes with scaling up to the factor
`cᵈ`, so it induces a map on `ℙ¹(K)`. -/
theorem eval_smul (F : HomogeneousLift K d) (c : K) (x : Fin 2 → K) :
    F.eval (c • x) = c ^ d • F.eval x := by
  ext i
  simp [(F.isHomogeneous_forms i).eval_smul]

/-- The forms of a lift of degree zero are the constants given by its value. -/
theorem forms_eq_C (F : HomogeneousLift K 0) (i : Fin 2) : F.forms i = C (F.eval 0 i) := by
  rw [eval_apply, MvPolynomial.eval_zero, constantCoeff_eq]
  exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (F.isHomogeneous_forms i).totalDegree_le)

/-- **The forms of a lift generate a power of each variable.** For a homogeneous lift `F` of
degree `d` and each variable `X_k` there are binary forms `qₖ₀, qₖ₁`, homogeneous of degree
`d - 1`, with `qₖ₀ F₀ + qₖ₁ F₁ = X_k ^ (d - 1 + d)`. For `d ≥ 1` these are the resultant
certificate divided by the resultant; in degree zero the forms are constants, not both zero. -/
theorem exists_sum_mul_forms_eq_X_pow (F : HomogeneousLift K d) :
    ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K, (∀ a, (q a).IsHomogeneous (d - 1)) ∧
      ∀ k, ∑ j, q (k, j) * F.forms j = X k ^ (d - 1 + d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · -- In degree zero the forms are constants; divide by one that is nonzero.
    obtain ⟨i, hi⟩ := Function.ne_iff.mp F.forms_ne_zero
    obtain ⟨c, hFi⟩ : ∃ c, F.forms i = C c := ⟨_, F.forms_eq_C i⟩
    have hc : c ≠ 0 := fun h ↦ hi (by simp [hFi, h])
    refine ⟨fun a ↦ if a.2 = i then C c⁻¹ else 0, fun a ↦ ?_, fun k ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact isHomogeneous_C _ _
      · exact isHomogeneous_zero _ _ _
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp [hFi, ← map_mul, hc]
  · have hcert k := (F.isHomogeneous_forms 0).exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow
      (F.isHomogeneous_forms 1) (.inl hd) k
    choose A B hA hB hAB using hcert
    set r := (F.forms 0).binaryResultant (F.forms 1) d d
    refine ⟨fun a ↦ C r⁻¹ * ![A a.1, B a.1] a.2, fun a ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨k, j⟩ := a
      fin_cases j
      · simpa using (hA k).C_mul r⁻¹
      · simpa using (hB k).C_mul r⁻¹
    · have hr : C r⁻¹ * C r = (1 : MvPolynomial (Fin 2) K) := by
        rw [← C_mul, inv_mul_cancel₀ F.binaryResultant_forms_ne_zero, C_1]
      rw [Fin.sum_univ_two, show d - 1 + d = d + d - 1 by omega]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination C r⁻¹ * hAB k + X k ^ (d + d - 1) * hr

/-- A homogeneous lift vanishes exactly at the zero vector, and only in positive degree; in
degree zero it vanishes nowhere. -/
theorem eval_eq_zero_iff (F : HomogeneousLift K d) {x : Fin 2 → K} :
    F.eval x = 0 ↔ x = 0 ∧ d ≠ 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, hd⟩ ↦ ?_⟩
  · obtain ⟨q, -, hq⟩ := F.exists_sum_mul_forms_eq_X_pow
    have hpow k : x k ^ (d - 1 + d) = 0 := by
      have := congr(MvPolynomial.eval x $(hq k))
      simp only [map_sum, map_mul, map_pow, eval_X] at this
      rw [← this]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← eval_apply, hx, Pi.zero_apply, mul_zero]
    have hd : d ≠ 0 := by
      rintro rfl
      simpa using hpow 0
    exact ⟨funext fun k ↦ pow_eq_zero_iff (by omega) |>.mp (hpow k), hd⟩
  · subst hx
    simpa [zero_pow hd] using F.eval_smul 0 0

/-- A homogeneous lift sends nonzero vectors to nonzero vectors. -/
theorem eval_ne_zero (F : HomogeneousLift K d) {x : Fin 2 → K} (hx : x ≠ 0) : F.eval x ≠ 0 :=
  fun h ↦ hx (F.eval_eq_zero_iff.mp h).1

/-! ### Scaling by units -/

noncomputable instance : SMul Kˣ (HomogeneousLift K d) where
  smul c F :=
    { forms := (c : K) • F.forms
      isHomogeneous_forms := fun i ↦ by
        simpa [smul_eq_C_mul] using (F.isHomogeneous_forms i).C_mul (c : K)
      forms_ne_zero := smul_ne_zero c.ne_zero F.forms_ne_zero
      binaryResultant_forms_ne_zero := by
        simpa [binaryResultant_smul_smul] using F.binaryResultant_forms_ne_zero }

@[simp]
theorem forms_smul (c : Kˣ) (F : HomogeneousLift K d) : (c • F).forms = (c : K) • F.forms :=
  (rfl)

noncomputable instance : MulAction Kˣ (HomogeneousLift K d) where
  one_smul F := by ext1; simp
  mul_smul c c' F := by ext1; simp [mul_smul]

/-- Scaling a lift by `c` scales its values by `c`, so the map of `ℙ¹` is unchanged. -/
@[simp]
theorem smul_eval (c : Kˣ) (F : HomogeneousLift K d) (x : Fin 2 → K) :
    (c • F).eval x = (c : K) • F.eval x := by
  ext i
  simp

/-! ### Constructions -/

variable (K) in
/-- The identity lift `(X₀, X₁)`, of degree one. -/
protected noncomputable def id : HomogeneousLift K 1 where
  forms := X
  isHomogeneous_forms := isHomogeneous_X K
  forms_ne_zero h := X_ne_zero (0 : Fin 2) (congrFun h 0)
  binaryResultant_forms_ne_zero := by
    have h := binaryResultant_X_pow_X_pow (R := K) 1 1
    simp only [pow_one] at h
    simp [h]

@[simp]
theorem forms_id : (HomogeneousLift.id K).forms = X :=
  (rfl)

@[simp]
theorem eval_id (x : Fin 2 → K) : (HomogeneousLift.id K).eval x = x := by
  ext i
  simp

/-- The resultant of the linear forms `(γ₀₀ X₀ + γ₀₁ X₁, γ₁₀ X₀ + γ₁₁ X₁)` is `det γ`. -/
private theorem binaryResultant_ofGL_aux (γ : Matrix (Fin 2) (Fin 2) K) :
    (C (γ 0 0) * X 0 + C (γ 0 1) * X 1 : MvPolynomial (Fin 2) K).binaryResultant
      (C (γ 1 0) * X 0 + C (γ 1 1) * X 1) 1 1 = γ.det := by
  rw [binaryResultant_C_mul_X_add_C_mul_X, Matrix.det_fin_two]

/-- The linear lift `(γ₀₀ X₀ + γ₀₁ X₁, γ₁₀ X₀ + γ₁₁ X₁)` of an invertible matrix `γ`, of degree
one; its resultant is `det γ`. -/
noncomputable def ofGL (γ : GL (Fin 2) K) : HomogeneousLift K 1 where
  forms i := C (γ i 0) * X 0 + C (γ i 1) * X 1
  isHomogeneous_forms _ := (isHomogeneous_C_mul_X _ 0).add (isHomogeneous_C_mul_X _ 1)
  forms_ne_zero := ne_zero_of_binaryResultant_ne_zero one_ne_zero
    ((binaryResultant_ofGL_aux _).trans_ne γ.det_ne_zero)
  binaryResultant_forms_ne_zero := (binaryResultant_ofGL_aux _).trans_ne γ.det_ne_zero

@[simp]
theorem forms_ofGL (γ : GL (Fin 2) K) (i : Fin 2) :
    (ofGL γ).forms i = C (γ i 0) * X 0 + C (γ i 1) * X 1 :=
  (rfl)

/-- The resultant of the linear lift of `γ` is `det γ`. -/
theorem binaryResultant_forms_ofGL (γ : GL (Fin 2) K) :
    ((ofGL γ).forms 0).binaryResultant ((ofGL γ).forms 1) 1 1 =
      (γ : Matrix (Fin 2) (Fin 2) K).det :=
  binaryResultant_ofGL_aux _

/-- The linear lift of `γ` acts on `K²` by matrix multiplication. -/
@[simp]
theorem eval_ofGL (γ : GL (Fin 2) K) (x : Fin 2 → K) :
    (ofGL γ).eval x = (γ : Matrix (Fin 2) (Fin 2) K).mulVec x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem ofGL_one : ofGL (1 : GL (Fin 2) K) = HomogeneousLift.id K := by
  ext i : 2
  fin_cases i <;> simp

/-- The lift `(p.homogenize n, X₁ ^ n)` of the polynomial map `z ↦ p(z)`, where `n` is the
degree of `p` (Mathlib's `Polynomial.toTupleMvPolynomial`). Its resultant is
`p.leadingCoeff ^ n`; for `p = 0` it is the lift `(0, 1)` of the constant map `0`. -/
noncomputable def ofPolynomial (p : K[X]) : HomogeneousLift K p.natDegree where
  forms := p.toTupleMvPolynomial
  isHomogeneous_forms := p.isHomogeneous_toTupleMvPolynomial
  forms_ne_zero h := pow_ne_zero p.natDegree (X_ne_zero (1 : Fin 2)) (congrFun h 1)
  binaryResultant_forms_ne_zero := by
    rw [Polynomial.binaryResultant_toTupleMvPolynomial]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)

@[simp]
theorem forms_ofPolynomial (p : K[X]) : (ofPolynomial p).forms = p.toTupleMvPolynomial :=
  (rfl)

/-- On the affine line the polynomial lift is `(x, 1) ↦ (p(x), 1)`. -/
@[simp]
theorem eval_ofPolynomial (p : K[X]) (x : K) :
    (ofPolynomial p).eval ![x, 1] = ![p.eval x, 1] := by
  ext i
  fin_cases i
  · simp [Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.eval_homogenize le_rfl]
  · simp [Polynomial.toTupleMvPolynomial_one_eq]

/-- At `∞ = [1 : 0]` the polynomial lift takes the value `(p.leadingCoeff, 0 ^ p.natDegree)`;
so a polynomial map of positive degree fixes `∞`. -/
@[simp]
theorem eval_ofPolynomial_one_zero (p : K[X]) :
    (ofPolynomial p).eval ![1, 0] = ![p.leadingCoeff, 0 ^ p.natDegree] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simpa [Polynomial.toTupleMvPolynomial_zero_eq, aeval_eq_eval,
      -Polynomial.aeval_homogenize_one_zero] using
      Polynomial.aeval_homogenize_one_zero (A := K) p p.natDegree
  · simp [Polynomial.toTupleMvPolynomial_one_eq]

/-- The constant lift `(c₀, c₁)` of degree zero at a nonzero vector `c`, which defines the
constant map with value `[c₀ : c₁]`. -/
noncomputable def ofConst (c : Fin 2 → K) (hc : c ≠ 0) : HomogeneousLift K 0 where
  forms i := C (c i)
  isHomogeneous_forms i := isHomogeneous_C _ _
  forms_ne_zero h := hc (funext fun i ↦ by simpa using congrFun h i)
  binaryResultant_forms_ne_zero := by simp

@[simp]
theorem forms_ofConst (c : Fin 2 → K) (hc : c ≠ 0) (i : Fin 2) :
    (ofConst c hc).forms i = C (c i) :=
  (rfl)

@[simp]
theorem eval_ofConst (c : Fin 2 → K) (hc : c ≠ 0) (x : Fin 2 → K) :
    (ofConst c hc).eval x = c := by
  ext i
  simp

/-- Every homogeneous lift of degree zero is the constant lift at its value. -/
theorem eq_ofConst (F : HomogeneousLift K 0) :
    F = ofConst (F.eval 0) (by simp [eval_eq_zero_iff]) := by
  ext i : 2
  exact F.forms_eq_C i

/-! ### Base change -/

/-- The base change of a homogeneous lift along a ring homomorphism of fields `σ : K →+* L`,
obtained by applying `σ` to the coefficients of both forms. -/
noncomputable def map (σ : K →+* L) (F : HomogeneousLift K d) : HomogeneousLift L d where
  forms i := MvPolynomial.map σ (F.forms i)
  isHomogeneous_forms i := (F.isHomogeneous_forms i).map σ
  forms_ne_zero h := F.forms_ne_zero <| funext fun i ↦
    map_injective σ σ.injective (by simpa using congrFun h i)
  binaryResultant_forms_ne_zero := by
    rw [binaryResultant_map]
    exact (map_ne_zero σ).mpr F.binaryResultant_forms_ne_zero

@[simp]
theorem forms_map (σ : K →+* L) (F : HomogeneousLift K d) (i : Fin 2) :
    (F.map σ).forms i = MvPolynomial.map σ (F.forms i) :=
  (rfl)

/-- Base change commutes with evaluation: `(σ F)(σ x) = σ (F(x))`. -/
@[simp]
theorem eval_map (σ : K →+* L) (F : HomogeneousLift K d) (x : Fin 2 → K) :
    (F.map σ).eval (σ ∘ x) = σ ∘ F.eval x := by
  ext i
  simp [eval₂_comp]

@[simp]
theorem map_id (F : HomogeneousLift K d) : F.map (RingHom.id K) = F := by
  ext1
  simp [funext_iff, MvPolynomial.map_id]

theorem map_map (σ : K →+* L) (τ : L →+* M) (F : HomogeneousLift K d) :
    (F.map σ).map τ = F.map (τ.comp σ) := by
  ext1
  simp [funext_iff, MvPolynomial.map_map]

@[simp]
theorem map_smul (σ : K →+* L) (c : Kˣ) (F : HomogeneousLift K d) :
    (c • F).map σ = Units.map (σ : K →* L) c • F.map σ := by
  ext1
  simp [funext_iff, smul_eq_C_mul]

/-- Base change of the identity lift is the identity lift. -/
@[simp]
theorem map_homogeneousLiftId (σ : K →+* L) :
    (HomogeneousLift.id K).map σ = HomogeneousLift.id L := by
  ext i : 2
  simp

/-- Base change of a constant lift is the constant lift at the image of its value. -/
@[simp]
theorem map_ofConst (σ : K →+* L) (c : Fin 2 → K) (hc : c ≠ 0) :
    (ofConst c hc).map σ =
      ofConst (σ ∘ c) fun h ↦ hc (funext fun i ↦ σ.injective (by simpa using congrFun h i)) := by
  ext i : 2
  simp

@[simp]
theorem map_ofGL (σ : K →+* L) (γ : GL (Fin 2) K) :
    (ofGL γ).map σ = ofGL (Matrix.GeneralLinearGroup.map σ γ) := by
  ext i : 2
  simp [Matrix.GeneralLinearGroup.map_apply]

end HomogeneousLift

end TauCeti
