/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Inverse
public import TauCeti.Dynamics.HyperbolicSet.Linear
public import TauCeti.Examples.Dynamics.HyperbolicSet.Linear.Splitting
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Inverses and iterates of hyperbolic linear fixed points

Checks of the inverse and iterate statements of `TauCeti.Dynamics.HyperbolicSet.Inverse` on two
linear maps of `ℝ²` (the Euclidean plane `EuclideanSpace ℝ (Fin 2)`).

* **The square of `diag(2, 1/2)`.** The fixed point `0` of `f = diag(2, 1/2)` has the hyperbolic
  splitting `TauCeti.Examples.diagTwoHalfSplitting` with `E^s` the second axis, `E^u` the first,
  `C = 1` and rate `1/2`. Its square `f² = diag(4, 1/4)`
  (`TauCeti.Examples.iterate_two_diagTwoHalf`) has the same subspaces and rate `1/4 = (1/2)²`
  (`TauCeti.Examples.diagTwoHalfSplitting_iterate_two_rate`).
* **The cat map and its inverse.** The cat map `A = (2 1; 1 1)` (`TauCeti.Examples.catCLE`) has
  inverse `A⁻¹ = (1 −1; −1 2)` (`TauCeti.Examples.catCLE_symm_apply`). With
  `λ± = (3 ± √5)/2`, the vectors `v₊ = (2, √5 − 1)` and `v₋ = (2, −1 − √5)` satisfy
  `A v± = λ± v±` and `A⁻¹ v± = λ∓ v±` (`TauCeti.Examples.catCLE_vPlus`,
  `TauCeti.Examples.catCLE_symm_vPlus`, `TauCeti.Examples.catCLE_vMinus`,
  `TauCeti.Examples.catCLE_symm_vMinus`): `A⁻¹` has the same eigenlines, with the roles of the
  eigenvalues exchanged. The fixed point `0` is hyperbolic for `A`, with `E^s = ℝ v₋`,
  `E^u = ℝ v₊`, `C = 1` and rate `λ₋` (`TauCeti.Examples.catSplitting`); the splitting of `A⁻¹`
  exchanges them (`TauCeti.Examples.catSplitting_symm_stable`,
  `TauCeti.Examples.catSplitting_symm_unstable`), and `0` is a hyperbolic set of `A⁻¹`
  (`TauCeti.Examples.isHyperbolicSet_catCLE_symm`).
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti.Examples

/-! ### The square of `diag(2, 1/2)` -/

/-- The hyperbolic splitting of the fixed point `0` of `diag(2, 1/2)`: `E^s` the second axis,
`E^u` the first, `C = 1` and rate `1/2`. -/
def diagTwoHalfSplitting :
    HyperbolicSplitting 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (diagTwoHalf.toContDiffDiffeomorph 1)
      {0} :=
  diagTwoHalf.hyperbolicSplittingSingletonZero isCompl_axisKer (map_diagCLE_axisKer _ _ 0)
    (map_diagCLE_axisKer _ _ 1) one_pos (r := 1 / 2) (by norm_num) (by norm_num)
    (fun n v hv ↦ le_of_eq (by
      rw [iterate_diagCLE_eq_smul _ _ zero_ne_one (mem_axisKer.1 hv)]
      simp [norm_smul]))
    (fun n v hv ↦ le_of_eq (by
      rw [diagCLE_symm, iterate_diagCLE_eq_smul _ _ one_ne_zero (mem_axisKer.1 hv)]
      simp [norm_smul]))

theorem diagTwoHalfSplitting_rate : diagTwoHalfSplitting.rate = 1 / 2 :=
  (rfl)

theorem four_quarter_ne_zero : ∀ i, (![4, 1 / 4] : Fin 2 → ℝ) i ≠ 0 := by
  intro i; fin_cases i <;> norm_num

/-- `diag(2, 1/2)² = diag(4, 1/4)`. -/
theorem iterate_two_diagTwoHalf :
    ⇑((diagCLE ![4, 1 / 4] four_quarter_ne_zero).toContDiffDiffeomorph 1) =
      (⇑(diagTwoHalf.toContDiffDiffeomorph 1))^[2] := by
  funext x
  ext i
  fin_cases i <;> simp <;> ring

/-- **Check: the square of `diag(2, 1/2)`.** The splitting of `f² = diag(4, 1/4)` obtained from
that of `f` has the same subspaces and rate `1/4 = (1/2)²`. -/
theorem diagTwoHalfSplitting_iterate_two_rate :
    (diagTwoHalfSplitting.iterate two_ne_zero iterate_two_diagTwoHalf).rate = 1 / 4 ∧
      (diagTwoHalfSplitting.iterate two_ne_zero iterate_two_diagTwoHalf).stable =
        (fun _ ↦ axisKer 0) ∧
      (diagTwoHalfSplitting.iterate two_ne_zero iterate_two_diagTwoHalf).unstable =
        (fun _ ↦ axisKer 1) := by
  refine ⟨?_, rfl, rfl⟩
  rw [HyperbolicSplitting.iterate_rate, diagTwoHalfSplitting_rate]
  norm_num

/-! ### The cat map -/

/-- The cat map `A = (2 1; 1 1)` of `ℝ²`, with inverse `(1 −1; −1 2)`. -/
def catLinearEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[2 * x 0 + x 1, x 0 + x 1]
  invFun x := !₂[x 0 - x 1, -x 0 + 2 * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv x := by ext i; fin_cases i <;> simp <;> ring

/-- The cat map `A = (2 1; 1 1)` as a continuous linear automorphism of `ℝ²`. -/
def catCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  catLinearEquiv.toContinuousLinearEquiv

theorem catCLE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    catCLE x = !₂[2 * x 0 + x 1, x 0 + x 1] :=
  (rfl)

/-- **Check: the inverse of the cat map** is `A⁻¹ = (1 −1; −1 2)`. -/
theorem catCLE_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    catCLE.symm x = !₂[x 0 - x 1, -x 0 + 2 * x 1] :=
  (rfl)

/-- The expanding eigenvalue `λ₊ = (3 + √5)/2` of the cat map. -/
def lamPlus : ℝ := (3 + √5) / 2

/-- The contracting eigenvalue `λ₋ = (3 − √5)/2` of the cat map. -/
def lamMinus : ℝ := (3 - √5) / 2

/-- The expanding eigenvector `v₊ = (2, √5 − 1)` of the cat map. -/
def vPlus : EuclideanSpace ℝ (Fin 2) := !₂[2, √5 - 1]

/-- The contracting eigenvector `v₋ = (2, −1 − √5)` of the cat map. -/
def vMinus : EuclideanSpace ℝ (Fin 2) := !₂[2, -1 - √5]

private theorem sq_sqrt_five : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem sqrt_five_lt_three : √5 < 3 := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem lamMinus_pos : 0 < lamMinus := by
  unfold lamMinus; linarith [sqrt_five_lt_three]

theorem lamMinus_lt_one : lamMinus < 1 := by
  unfold lamMinus; linarith [Real.sqrt_nonneg 5, show (1 : ℝ) < √5 by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]

theorem lamPlus_mul_lamMinus : lamPlus * lamMinus = 1 := by
  unfold lamPlus lamMinus; nlinarith [sq_sqrt_five]

/-- `A v₊ = λ₊ v₊`. -/
theorem catCLE_vPlus : catCLE vPlus = lamPlus • vPlus := by
  ext i; fin_cases i <;> simp [catCLE_apply, vPlus, lamPlus] <;> nlinarith [sq_sqrt_five]

/-- `A v₋ = λ₋ v₋`. -/
theorem catCLE_vMinus : catCLE vMinus = lamMinus • vMinus := by
  ext i; fin_cases i <;> simp [catCLE_apply, vMinus, lamMinus] <;> nlinarith [sq_sqrt_five]

/-- **Check: `A⁻¹ v₊ = λ₋ v₊`**: the expanding eigenline of `A` is contracting for `A⁻¹`. -/
theorem catCLE_symm_vPlus : catCLE.symm vPlus = lamMinus • vPlus := by
  ext i; fin_cases i <;> simp [catCLE_symm_apply, vPlus, lamMinus] <;> nlinarith [sq_sqrt_five]

/-- **Check: `A⁻¹ v₋ = λ₊ v₋`**: the contracting eigenline of `A` is expanding for `A⁻¹`. -/
theorem catCLE_symm_vMinus : catCLE.symm vMinus = lamPlus • vMinus := by
  ext i; fin_cases i <;> simp [catCLE_symm_apply, vMinus, lamPlus] <;> nlinarith [sq_sqrt_five]

/-- The lines `ℝ v₋` and `ℝ v₊` are complementary in `ℝ²`. -/
theorem isCompl_span_vMinus_vPlus : IsCompl (ℝ ∙ vMinus) (ℝ ∙ vPlus) := by
  have h5 : 0 < √5 := by positivity
  refine ⟨Submodule.disjoint_def.2 fun x h₁ h₂ ↦ ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h₂
    have h0 := congrArg (· 0) hb
    have h1 := congrArg (· 1) hb
    simp [vPlus, vMinus] at h0 h1
    have ha : a = 0 := by nlinarith
    simp [ha]
  · -- `x = a v₋ + b v₊` with `a = ((√5 − 1) x₀ − 2 x₁) / (4√5)` and
    -- `b = ((1 + √5) x₀ + 2 x₁) / (4√5)`.
    refine Submodule.mem_sup.2 ⟨(((√5 - 1) * x 0 - 2 * x 1) / (4 * √5)) • vMinus,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (((1 + √5) * x 0 + 2 * x 1) / (4 * √5)) • vPlus,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext i
    fin_cases i <;> simp [vPlus, vMinus] <;> field_simp <;> ring_nf

/-- An eigenline of a continuous linear automorphism, for a nonzero eigenvalue, is invariant. -/
theorem map_span_singleton_of_apply_eq_smul (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : A v = c • v) :
    (ℝ ∙ v).map (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ℝ ∙ v := by
  rw [Submodule.map_span, Set.image_singleton]
  change ℝ ∙ A v = ℝ ∙ v
  rw [hv, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- On an eigenline for `c ≥ 0`, the iterates of `A` scale norms by `cⁿ`. -/
theorem norm_iterate_of_mem_span_singleton (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 ≤ c) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : A v = c • v) (n : ℕ) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ℝ ∙ v) :
    ‖(⇑A)^[n] w‖ ≤ 1 * c ^ n * ‖w‖ := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h : (⇑A)^[n] (a • v) = c ^ n • a • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, map_smul, map_smul, hv, smul_comm a c, pow_succ,
        mul_smul]
  rw [h, norm_smul, Real.norm_of_nonneg (pow_nonneg hc n), one_mul]

/-- **The hyperbolic splitting of the cat map** at its fixed point `0`: `E^s = ℝ v₋`,
`E^u = ℝ v₊`, `C = 1` and rate `λ₋`. -/
def catSplitting :
    HyperbolicSplitting 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (catCLE.toContDiffDiffeomorph 1) {0} :=
  catCLE.hyperbolicSplittingSingletonZero isCompl_span_vMinus_vPlus
    (map_span_singleton_of_apply_eq_smul _ lamMinus_pos.ne' catCLE_vMinus)
    (map_span_singleton_of_apply_eq_smul _ (by unfold lamPlus; positivity) catCLE_vPlus)
    one_pos lamMinus_pos lamMinus_lt_one
    (fun n _ hw ↦ norm_iterate_of_mem_span_singleton _ lamMinus_pos.le catCLE_vMinus n hw)
    (fun n _ hw ↦ norm_iterate_of_mem_span_singleton _ lamMinus_pos.le catCLE_symm_vPlus n hw)

theorem catSplitting_stable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    catSplitting.stable x = ℝ ∙ vMinus :=
  (rfl)

theorem catSplitting_unstable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    catSplitting.unstable x = ℝ ∙ vPlus :=
  (rfl)

/-- **Check: the inverse of the cat map** has the splitting with `E^s` and `E^u` exchanged: its
stable line is `ℝ v₊`. -/
theorem catSplitting_symm_stable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (catSplitting.symm (by simp [MapsTo])).stable x = ℝ ∙ vPlus :=
  (rfl)

/-- **Check: the inverse of the cat map** has the splitting with `E^s` and `E^u` exchanged: its
unstable line is `ℝ v₋`, and its rate is the same `λ₋`. -/
theorem catSplitting_symm_unstable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (catSplitting.symm (by simp [MapsTo])).unstable x = ℝ ∙ vMinus ∧
      (catSplitting.symm (by simp [MapsTo])).rate = lamMinus :=
  ⟨rfl, rfl⟩

/-- The fixed point `0` is a hyperbolic set of the inverse of the cat map. -/
theorem isHyperbolicSet_catCLE_symm :
    IsHyperbolicSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (catCLE.toContDiffDiffeomorph 1).symm {0} :=
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω) (F := EuclideanSpace ℝ (Fin 2))
    (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
  IsHyperbolicSet.symm (.mk isCompact_singleton (by simp [catCLE_apply]) catSplitting)

end TauCeti.Examples
