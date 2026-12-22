/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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

Substituting the forms of a lift `G` of degree `e` into those of a lift `F` of degree `d` gives a
lift `F ∘ G` of degree `d * e` of the composite map, the lift of an iterate being the iterated
composite. Its resultant is nonzero by the criterion
`MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff`: a common zero `x ≠ 0` of its forms over
an algebraic closure of `K` would make `G(x) ≠ 0` a common zero of the forms of `F`.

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
* `TauCeti.HomogeneousLift.comp`: the composite `F ∘ G = (F₀(G₀, G₁), F₁(G₀, G₁))` of lifts of
  degrees `d` and `e`, a lift of degree `d * e`.

## Main results

* `TauCeti.HomogeneousLift.exists_sum_mul_forms_eq_X_pow`: the forms generate every
  `X_k ^ (2 d - 1)` with coefficients homogeneous of degree `d - 1`.
* `TauCeti.HomogeneousLift.eval_eq_zero_iff`, `TauCeti.HomogeneousLift.eval_ne_zero`:
  `F(x) = 0` exactly when `x = 0` and `d ≠ 0`.
* `TauCeti.HomogeneousLift.eval_smul`: `F(c x) = cᵈ F(x)`.
* `TauCeti.HomogeneousLift.eval_ofPolynomial_X_pow`: the lift of `z ↦ z ^ d` sends `x` to
  `x ^ d`.
* `TauCeti.HomogeneousLift.isCoprime_aeval_X_one_forms`,
  `TauCeti.HomogeneousLift.max_natDegree_aeval_X_one_forms`: the dehomogenizations `F₀(X, 1)` and
  `F₁(X, 1)` are coprime, and the larger of their degrees is `d`.
* `TauCeti.HomogeneousLift.eq_ofConst`: every lift of degree zero is constant.
* `TauCeti.HomogeneousLift.eval_comp`: `(F ∘ G)(x) = F(G(x))`.
* `TauCeti.HomogeneousLift.forms_comp_assoc`, `TauCeti.HomogeneousLift.forms_id_comp`,
  `TauCeti.HomogeneousLift.forms_comp_id`: composition is associative with unit the identity lift.
* `TauCeti.HomogeneousLift.smul_comp`, `TauCeti.HomogeneousLift.comp_smul`: scaling the outer lift
  by `c` scales the composite by `c`, and scaling the inner lift scales it by `cᵈ`.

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
  · rcases eq_or_ne d 0 with rfl | hd
    · -- In degree zero the forms are the constants `F(0)`, which are not both zero.
      refine absurd (funext fun i ↦ ?_) F.forms_ne_zero
      have hi := congrFun hx i
      rw [eval_apply, F.forms_eq_C i, eval_C, Pi.zero_apply] at hi
      rw [F.forms_eq_C i, hi, map_zero, Pi.zero_apply]
    · exact ⟨(F.isHomogeneous_forms 0).eq_zero_of_eval_eq_zero_of_binaryResultant_ne_zero
        (F.isHomogeneous_forms 1) (.inl hd) F.binaryResultant_forms_ne_zero
        (congrFun hx 0) (congrFun hx 1), hd⟩
  · subst hx
    simpa [zero_pow hd] using F.eval_smul 0 0

/-- A homogeneous lift sends nonzero vectors to nonzero vectors. -/
theorem eval_ne_zero (F : HomogeneousLift K d) {x : Fin 2 → K} (hx : x ≠ 0) : F.eval x ≠ 0 :=
  fun h ↦ hx (F.eval_eq_zero_iff.mp h).1

/-! ### Dehomogenization -/

/-- The dehomogenizations `F₀(X, 1)` and `F₁(X, 1)` of the forms of a lift are coprime. -/
theorem isCoprime_aeval_X_one_forms (F : HomogeneousLift K d) :
    IsCoprime (aeval ![Polynomial.X, 1] (F.forms 0) : K[X])
      (aeval ![Polynomial.X, 1] (F.forms 1)) := by
  obtain ⟨q, -, hq⟩ := F.exists_sum_mul_forms_eq_X_pow
  refine ⟨aeval ![Polynomial.X, 1] (q (1, 0)), aeval ![Polynomial.X, 1] (q (1, 1)), ?_⟩
  simpa [Fin.sum_univ_two] using congrArg (aeval ![Polynomial.X, (1 : K[X])]) (hq 1)

/-- The degree of a lift is the larger of the degrees of the dehomogenizations `F₀(X, 1)` and
`F₁(X, 1)` of its forms. -/
theorem max_natDegree_aeval_X_one_forms (F : HomogeneousLift K d) :
    max (aeval ![Polynomial.X, 1] (F.forms 0) : K[X]).natDegree
      (aeval ![Polynomial.X, 1] (F.forms 1) : K[X]).natDegree = d := by
  refine le_antisymm (max_le (F.isHomogeneous_forms 0).natDegree_aeval_X_one_le
    (F.isHomogeneous_forms 1).natDegree_aeval_X_one_le) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (F.eval_ne_zero (x := ![1, 0]) (by simp [funext_iff]))
  rw [eval_apply, Pi.zero_apply, ← (F.isHomogeneous_forms i).coeff_aeval_X_one] at hi
  fin_cases i
  · exact le_max_of_le_left (Polynomial.le_natDegree_of_ne_zero hi)
  · exact le_max_of_le_right (Polynomial.le_natDegree_of_ne_zero hi)

/-- In positive degree, the dehomogenization `F₁(X, 1)` of the second form of a lift is
nonzero. -/
theorem aeval_X_one_forms_one_ne_zero (F : HomogeneousLift K d) (hd : d ≠ 0) :
    (aeval ![Polynomial.X, 1] (F.forms 1) : K[X]) ≠ 0 := by
  intro h
  refine F.binaryResultant_forms_ne_zero ?_
  rw [← Polynomial.homogenize_eq_of_isHomogeneous (F.isHomogeneous_forms 1) h,
    Polynomial.homogenize_zero, binaryResultant_zero_right _ _ hd]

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

/-- The linear lift `(γ₀₀ X₀ + γ₀₁ X₁, γ₁₀ X₀ + γ₁₁ X₁)` of an invertible matrix `γ`, of degree
one, given by Mathlib's `Matrix.toMvPolynomial`; its resultant is `det γ`. -/
noncomputable def ofGL (γ : GL (Fin 2) K) : HomogeneousLift K 1 where
  forms := (γ : Matrix (Fin 2) (Fin 2) K).toMvPolynomial
  isHomogeneous_forms := (γ : Matrix (Fin 2) (Fin 2) K).toMvPolynomial_isHomogeneous
  forms_ne_zero h := γ.det_ne_zero (by
    rw [← Matrix.binaryResultant_toMvPolynomial, congrFun h 0, Pi.zero_apply,
      binaryResultant_zero_left _ _ one_ne_zero])
  binaryResultant_forms_ne_zero :=
    (Matrix.binaryResultant_toMvPolynomial _).trans_ne γ.det_ne_zero

@[simp]
theorem forms_ofGL (γ : GL (Fin 2) K) :
    (ofGL γ).forms = (γ : Matrix (Fin 2) (Fin 2) K).toMvPolynomial :=
  (rfl)

/-- The resultant of the linear lift of `γ` is `det γ`. -/
theorem binaryResultant_forms_ofGL (γ : GL (Fin 2) K) :
    ((ofGL γ).forms 0).binaryResultant ((ofGL γ).forms 1) 1 1 =
      (γ : Matrix (Fin 2) (Fin 2) K).det :=
  Matrix.binaryResultant_toMvPolynomial _

/-- The linear lift of `γ` acts on `K²` by matrix multiplication. -/
@[simp]
theorem eval_ofGL (γ : GL (Fin 2) K) (x : Fin 2 → K) :
    (ofGL γ).eval x = (γ : Matrix (Fin 2) (Fin 2) K).mulVec x := by
  ext i
  simp [Matrix.toMvPolynomial_eval_eq_apply]

@[simp]
theorem ofGL_one : ofGL (1 : GL (Fin 2) K) = HomogeneousLift.id K := by
  ext1
  simp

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
  · rw [eval_apply, forms_ofPolynomial, Polynomial.toTupleMvPolynomial_zero_eq,
      ← MvPolynomial.aeval_eq_eval, Polynomial.aeval_homogenize_one_zero]
    simp
  · simp [Polynomial.toTupleMvPolynomial_one_eq]

/-- The lift `(X₀ ^ d, X₁ ^ d)` of the power map `z ↦ z ^ d` sends `x` to `x ^ d`. -/
@[simp]
theorem eval_ofPolynomial_X_pow (d : ℕ) (x : Fin 2 → K) :
    (ofPolynomial (Polynomial.X ^ d : K[X])).eval x = x ^ d := by
  ext i
  fin_cases i <;>
    simp [Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.toTupleMvPolynomial_one_eq]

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

@[simp]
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
  simp [Matrix.toMvPolynomial_map]

/-- Base change of the scalars along `algebraMap K L` turns evaluation of the forms into
`MvPolynomial.aeval`. -/
theorem eval_map_algebraMap [Algebra K L] (F : HomogeneousLift K d) (x : Fin 2 → L) (i : Fin 2) :
    (F.map (algebraMap K L)).eval x i = aeval x (F.forms i) := by
  rw [eval_apply, forms_map, MvPolynomial.eval_map, aeval_def]

/-! ### Composition -/

variable {e f : ℕ}

/-- If `G` has degree `e` and `F` has degree `d`, the forms `Fᵢ(G₀, G₁)` are homogeneous of
degree `d * e`. -/
private theorem isHomogeneous_aeval_forms (F : HomogeneousLift K d) (G : HomogeneousLift K e)
    (i : Fin 2) : (aeval G.forms (F.forms i)).IsHomogeneous (d * e) :=
  mul_comm e d ▸ (F.isHomogeneous_forms i).aeval G.forms G.isHomogeneous_forms

/-- Substituting the forms of `G` into a polynomial `P` and evaluating at `x ∈ L²` is evaluating
`P` at the value `G(x)` of the base change of `G` to `L`. -/
theorem aeval_aeval_forms [Algebra K L] (G : HomogeneousLift K e) (P : MvPolynomial (Fin 2) K)
    (x : Fin 2 → L) : aeval x (aeval G.forms P) = aeval ((G.map (algebraMap K L)).eval x) P := by
  rw [comp_aeval_apply]
  exact congrArg (aeval · P) (funext fun j ↦ (eval_map_algebraMap G x j).symm)

/-- Substituting the forms of `G` into a polynomial `P` and evaluating at `x ∈ K²` is evaluating
`P` at `G(x)`. -/
theorem eval_aeval_forms (G : HomogeneousLift K e) (P : MvPolynomial (Fin 2) K) (x : Fin 2 → K) :
    MvPolynomial.eval x (aeval G.forms P) = MvPolynomial.eval (G.eval x) P := by
  simpa using aeval_aeval_forms G P x

/-- The composite `F ∘ G = (F₀(G₀, G₁), F₁(G₀, G₁))` of homogeneous lifts of degrees `d` and `e`:
a homogeneous lift of degree `d * e` of the composite self-map of `ℙ¹`. -/
noncomputable def comp (F : HomogeneousLift K d) (G : HomogeneousLift K e) :
    HomogeneousLift K (d * e) where
  forms i := aeval G.forms (F.forms i)
  isHomogeneous_forms := F.isHomogeneous_aeval_forms G
  forms_ne_zero h := by
    -- Evaluating at `x = (1, 0)` would give `F(G(x)) = 0` with `G(x) ≠ 0`.
    refine F.eval_ne_zero (G.eval_ne_zero (x := ![1, 0]) (by simp [funext_iff])) (funext fun i ↦ ?_)
    rw [eval_apply, ← eval_aeval_forms, congrFun h i, Pi.zero_apply, map_zero, Pi.zero_apply]
  binaryResultant_forms_ne_zero := by
    rcases eq_or_ne (d * e) 0 with hde | hde
    · simp [hde]
    -- A common zero `x ≠ 0` over the algebraic closure `L` gives the common zero `G(x) ≠ 0` of
    -- `F₀` and `F₁` over `L`.
    let L := AlgebraicClosure K
    rw [Ne, (F.isHomogeneous_aeval_forms G 0).binaryResultant_eq_zero_iff L
      (F.isHomogeneous_aeval_forms G 1) (.inl hde)]
    rintro ⟨x, hx, h₀, h₁⟩
    refine (F.map (algebraMap K L)).eval_ne_zero ((G.map (algebraMap K L)).eval_ne_zero hx)
      (funext fun i ↦ ?_)
    rw [eval_map_algebraMap, ← aeval_aeval_forms]
    fin_cases i
    exacts [h₀, h₁]

@[simp]
theorem forms_comp (F : HomogeneousLift K d) (G : HomogeneousLift K e) (i : Fin 2) :
    (F.comp G).forms i = aeval G.forms (F.forms i) :=
  (rfl)

/-- The composite of lifts evaluates as the composite map: `(F ∘ G)(x) = F(G(x))`. -/
@[simp]
theorem eval_comp (F : HomogeneousLift K d) (G : HomogeneousLift K e) (x : Fin 2 → K) :
    (F.comp G).eval x = F.eval (G.eval x) := by
  ext i
  exact eval_aeval_forms G (F.forms i) x

/-- Composition of lifts is associative. The two composites have the degrees `d * e * f` and
`d * (e * f)`, so the statement compares their forms. -/
theorem forms_comp_assoc (F : HomogeneousLift K d) (G : HomogeneousLift K e)
    (H : HomogeneousLift K f) : ((F.comp G).comp H).forms = (F.comp (G.comp H)).forms := by
  ext1 i
  rw [forms_comp, forms_comp, forms_comp, comp_aeval_apply]
  exact congrArg (aeval · (F.forms i)) (funext fun j ↦ (forms_comp G H j).symm)

/-- The identity lift is a left unit for composition. -/
@[simp]
theorem forms_id_comp (F : HomogeneousLift K d) :
    ((HomogeneousLift.id K).comp F).forms = F.forms := by
  ext1 i
  simp

/-- The identity lift is a right unit for composition. -/
@[simp]
theorem forms_comp_id (F : HomogeneousLift K d) :
    (F.comp (HomogeneousLift.id K)).forms = F.forms := by
  ext1 i
  simp [aeval_X_left_apply]

/-- Scaling the outer lift by `c` scales the composite by `c`. -/
@[simp]
theorem smul_comp (c : Kˣ) (F : HomogeneousLift K d) (G : HomogeneousLift K e) :
    (c • F).comp G = c • F.comp G := by
  ext i : 2
  simp [smul_eq_C_mul]

/-- Scaling the inner lift by `c` scales the composite by `cᵈ`, where `d` is the degree of the
outer lift. -/
@[simp]
theorem comp_smul (c : Kˣ) (F : HomogeneousLift K d) (G : HomogeneousLift K e) :
    F.comp (c • G) = c ^ d • F.comp G := by
  ext i : 2
  simp [(F.isHomogeneous_forms i).aeval_smul]

/-- Base change commutes with composition. -/
@[simp]
theorem map_comp (σ : K →+* L) (F : HomogeneousLift K d) (G : HomogeneousLift K e) :
    (F.comp G).map σ = (F.map σ).comp (G.map σ) := by
  ext i : 2
  rw [forms_map, forms_comp, forms_comp, forms_map, map_aeval_eq_aeval_map_map]
  exact congrArg (aeval · _) (funext fun j ↦ (forms_map σ G j).symm)

end HomogeneousLift

end TauCeti
