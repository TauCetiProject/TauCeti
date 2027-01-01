/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.Antitranspose
-- Private: `fin_cases` is used only inside proofs.
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Group.MulOpposite

/-!
# The triangular group

The **triangular group** `TauCeti.TriangularGroup` is the group of real upper triangular matrices
`[[1, a, b], [0, e^τ, d], [0, 0, 1]]`, written in the coordinates `(a, b, d, τ)`, so that

  `(a, b, d, τ) * (a', b', d', τ') = (a' + a e^{τ'}, b + b' + a d', d + e^τ d', τ + τ')`

(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §5.1.1 (1)–(13),
pp. 207–208). It contains the Heisenberg group as the subgroup `τ = 0`. Among its one-parameter
subgroups are the translations `g₊(t) = (t, 0, 0, 0)`, the modulations `g₋(t) = (0, 0, t, 0)`,
the central elements `z(t) = (0, t, 0, 0)`, the dilations `ε(t) = (0, 0, 0, t)`, and the
subgroups `g₁(t) = (t, t²/2, t, 0)` and `g₂(t) = (-t, -t²/2, t, 0)`. It acts on `ℝ` by
`g • x = e^{-τ}(x - a)`.

## Main definitions

* `TauCeti.TriangularGroup`: the triangular group, with its group structure and its action on
  `ℝ`.
* `TauCeti.TriangularGroup.toMatrix`: the matrix `[[1, a, b], [0, e^τ, d], [0, 0, 1]]`.
* `TauCeti.TriangularGroup.translationElement`, `modulationElement`, `centralElement`,
  `dilation`, `equalTranslationModulation`, `oppositeTranslationModulation`: the one-parameter
  subgroups `g₊`, `g₋`, `z`, `ε`, `g₁`, `g₂`.
* `TauCeti.heisenbergToTriangular`: the Heisenberg group as the subgroup `τ = 0`,
  `(x, y, z) ↦ (x, z, y, 0)`.

## Main results

* `TauCeti.TriangularGroup.toMatrix_mul`: `toMatrix` is multiplicative and injective.
* `TauCeti.TriangularGroup.mem_center_iff`: the centre is `{z(t)}`.
* `TauCeti.TriangularGroup.factorizations`: `(0, b, d, τ) = ε(τ) g₋(d e^{-τ}) z(b)`,
  `g₁(t) = g₋(t) g₊(t) z(t²/2)`, and `g₊(t) g₁(x) = ε(τ) g₁(r) ε(-τ) z(tx/2)` for `x > 0`,
  `x + t > 0`, with `r = (x(x + t))^{1/2}` and `e^{2τ} = x/(x + t)` (Vilenkin–Klimyk Vol. 1,
  §5.1.1 (8), p. 208, §5.2.4 (2), p. 219, and §5.2.1 (1)–(2), p. 213).
* `TauCeti.heisenbergToTriangular_injective`, `TauCeti.mem_range_heisenbergToTriangular_iff`:
  the Heisenberg group embeds onto `{τ = 0}`, compatibly with its matrix realization
  (`TauCeti.TriangularGroup.toMatrix_heisenbergToTriangular`).

The definitions and proofs are adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Basic/Groups.lean` and `SFVK/AffineHeisenberg/Groups.lean`.
-/

public section

noncomputable section

namespace TauCeti

/-- The triangular group, in the coordinates `(a, b, d, τ)` of the real matrix
`[[1, a, b], [0, e^τ, d], [0, 0, 1]]`. -/
@[ext]
structure TriangularGroup where
  /-- The `(1, 2)` entry. -/
  a : ℝ
  /-- The `(1, 3)` entry. -/
  b : ℝ
  /-- The `(2, 3)` entry. -/
  d : ℝ
  /-- The logarithm of the `(2, 2)` entry. -/
  τ : ℝ

namespace TriangularGroup

instance : Mul TriangularGroup :=
  ⟨fun g h ↦ ⟨h.a + g.a * Real.exp h.τ, g.b + h.b + g.a * h.d, g.d + Real.exp g.τ * h.d,
    g.τ + h.τ⟩⟩

instance : One TriangularGroup := ⟨⟨0, 0, 0, 0⟩⟩

instance : Inv TriangularGroup :=
  ⟨fun g ↦ ⟨-(g.a * Real.exp (-g.τ)), g.a * g.d * Real.exp (-g.τ) - g.b,
    -(g.d * Real.exp (-g.τ)), -g.τ⟩⟩

/-- The `(1, 2)` coordinate of a product in `TriangularGroup`. -/
@[simp] theorem mul_a (g h : TriangularGroup) : (g * h).a = h.a + g.a * Real.exp h.τ := rfl
/-- The `(1, 3)` coordinate of a product in `TriangularGroup`. -/
@[simp] theorem mul_b (g h : TriangularGroup) : (g * h).b = g.b + h.b + g.a * h.d := rfl
/-- The `(2, 3)` coordinate of a product in `TriangularGroup`. -/
@[simp] theorem mul_d (g h : TriangularGroup) : (g * h).d = g.d + Real.exp g.τ * h.d := rfl
/-- The logarithmic dilation of a product in `TriangularGroup`. -/
@[simp] theorem mul_τ (g h : TriangularGroup) : (g * h).τ = g.τ + h.τ := rfl
/-- The `(1, 2)` coordinate of the identity in `TriangularGroup`. -/
@[simp] theorem one_a : (1 : TriangularGroup).a = 0 := rfl
/-- The `(1, 3)` coordinate of the identity in `TriangularGroup`. -/
@[simp] theorem one_b : (1 : TriangularGroup).b = 0 := rfl
/-- The `(2, 3)` coordinate of the identity in `TriangularGroup`. -/
@[simp] theorem one_d : (1 : TriangularGroup).d = 0 := rfl
/-- The logarithmic dilation of the identity in `TriangularGroup`. -/
@[simp] theorem one_τ : (1 : TriangularGroup).τ = 0 := rfl
/-- The `(1, 2)` coordinate of the inverse in `TriangularGroup`. -/
@[simp] theorem inv_a (g : TriangularGroup) : g⁻¹.a = -(g.a * Real.exp (-g.τ)) := rfl
/-- The `(1, 3)` coordinate of the inverse in `TriangularGroup`. -/
@[simp] theorem inv_b (g : TriangularGroup) : g⁻¹.b = g.a * g.d * Real.exp (-g.τ) - g.b := rfl
/-- The `(2, 3)` coordinate of the inverse in `TriangularGroup`. -/
@[simp] theorem inv_d (g : TriangularGroup) : g⁻¹.d = -(g.d * Real.exp (-g.τ)) := rfl
/-- The logarithmic dilation of the inverse in `TriangularGroup`. -/
@[simp] theorem inv_τ (g : TriangularGroup) : g⁻¹.τ = -g.τ := rfl

instance : Group TriangularGroup where
  mul_assoc g h k := by
    ext <;> simp [Real.exp_add] <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext <;> simp [Real.exp_neg] <;> field_simp <;> ring

/-- Anti-diagonal reflection of a triangular matrix, exchanging `a` and `d`. -/
def reflect (g : TriangularGroup) : TriangularGroup := ⟨g.d, g.b, g.a, g.τ⟩

/-- The reflected coordinates in the order `(a, b, d, τ)`. -/
theorem reflect_apply (g : TriangularGroup) : reflect g = ⟨g.d, g.b, g.a, g.τ⟩ := (rfl)

/-- Reflection exchanges the `(1, 2)` entry with the `(2, 3)` entry. -/
@[simp] theorem reflect_a (g : TriangularGroup) : (reflect g).a = g.d := (rfl)

/-- Reflection fixes the `(1, 3)` entry. -/
@[simp] theorem reflect_b (g : TriangularGroup) : (reflect g).b = g.b := (rfl)

/-- Reflection exchanges the `(2, 3)` entry with the `(1, 2)` entry. -/
@[simp] theorem reflect_d (g : TriangularGroup) : (reflect g).d = g.a := (rfl)

/-- Reflection fixes the logarithmic dilation. -/
@[simp] theorem reflect_τ (g : TriangularGroup) : (reflect g).τ = g.τ := (rfl)

/-- Anti-diagonal reflection reverses multiplication. -/
@[simp] theorem reflect_mul (g h : TriangularGroup) :
    reflect (g * h) = reflect h * reflect g := by
  ext <;> simp [add_comm, mul_comm]

/-- Anti-diagonal reflection is an involution. -/
@[simp] theorem reflect_reflect (g : TriangularGroup) : reflect (reflect g) = g := by
  ext <;> simp

/-- Anti-diagonal reflection fixes the identity. -/
@[simp] theorem reflect_one : reflect (1 : TriangularGroup) = 1 := by
  ext <;> simp

/-- Anti-diagonal reflection commutes with inversion. -/
@[simp] theorem reflect_inv (g : TriangularGroup) : reflect g⁻¹ = (reflect g)⁻¹ :=
  map_inv_of_map_mul_rev reflect_mul g

/-- The matrix `[[1, a, b], [0, e^τ, d], [0, 0, 1]]` of `(a, b, d, τ)`. -/
def toMatrix (g : TriangularGroup) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, g.a, g.b; 0, Real.exp g.τ, g.d; 0, 0, 1]

/-- The entries of the matrix of a triangular group element. -/
theorem toMatrix_def (g : TriangularGroup) :
    toMatrix g = !![1, g.a, g.b; 0, Real.exp g.τ, g.d; 0, 0, 1] := by
  rw [toMatrix]

/-- Reflection corresponds to the antitranspose of the matrix realization. -/
@[simp] theorem toMatrix_reflect (g : TriangularGroup) :
    toMatrix (reflect g) = (toMatrix g).antitranspose := by
  ext i j : 2
  rw [Matrix.antitranspose_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- **Matrix realization**: `toMatrix` is multiplicative and injective. -/
theorem toMatrix_mul :
    (∀ g h : TriangularGroup, toMatrix (g * h) = toMatrix g * toMatrix h) ∧
      Function.Injective toMatrix := by
  refine ⟨fun g h ↦ ?_, fun g h heq ↦ ?_⟩
  · ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [toMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, Real.exp_add] <;> ring
  · simp only [toMatrix_def] at heq
    ext
    · simpa using congrFun (congrFun heq 0) 1
    · simpa using congrFun (congrFun heq 0) 2
    · simpa using congrFun (congrFun heq 1) 2
    · exact Real.exp_injective (by simpa using congrFun (congrFun heq 1) 1)

/-- The matrix realization preserves multiplication. -/
@[simp] theorem toMatrix_mul_apply (g h : TriangularGroup) :
    toMatrix (g * h) = toMatrix g * toMatrix h :=
  toMatrix_mul.1 g h

/-- The matrix realization is injective. -/
theorem toMatrix_injective : Function.Injective toMatrix :=
  toMatrix_mul.2

/-- The matrix realization sends the group identity to the identity matrix. -/
@[simp] theorem toMatrix_one : toMatrix 1 = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [toMatrix_def]

-- The generated coordinate lemmas have definitional-equality proofs, so `simps` requires
-- these six definitions to be exposed.

/-- The translation `g₊(t) = (t, 0, 0, 0)`. -/
@[expose, simps]
def translationElement (t : ℝ) : TriangularGroup := ⟨t, 0, 0, 0⟩

/-- The modulation `g₋(t) = (0, 0, t, 0)`. -/
@[expose, simps]
def modulationElement (t : ℝ) : TriangularGroup := ⟨0, 0, t, 0⟩

/-- The central element `z(t) = (0, t, 0, 0)`. -/
@[expose, simps]
def centralElement (t : ℝ) : TriangularGroup := ⟨0, t, 0, 0⟩

/-- The dilation `ε(t) = (0, 0, 0, t)`, the diagonal matrix `diag(1, e^t, 1)`. -/
@[expose, simps]
def dilation (t : ℝ) : TriangularGroup := ⟨0, 0, 0, t⟩

/-- The element `g₁(t) = (t, t²/2, t, 0)`, the matrix `[[1, t, t²/2], [0, 1, t], [0, 0, 1]]`. -/
@[expose, simps]
def equalTranslationModulation (t : ℝ) : TriangularGroup := ⟨t, t ^ 2 / 2, t, 0⟩

/-- The element `g₂(t) = (-t, -t²/2, t, 0)`, the matrix
`[[1, -t, -t²/2], [0, 1, t], [0, 0, 1]]`. -/
@[expose, simps]
def oppositeTranslationModulation (t : ℝ) : TriangularGroup := ⟨-t, -(t ^ 2 / 2), t, 0⟩

/-- Translations send zero to the identity. -/
@[simp] theorem translationElement_zero : translationElement 0 = 1 := by
  ext <;> simp

/-- Translations send addition to multiplication. -/
@[simp] theorem translationElement_add (s t : ℝ) :
    translationElement (s + t) = translationElement s * translationElement t := by
  ext <;> simp [add_comm]

/-- Modulations send zero to the identity. -/
@[simp] theorem modulationElement_zero : modulationElement 0 = 1 := by
  ext <;> simp

/-- Modulations send addition to multiplication. -/
@[simp] theorem modulationElement_add (s t : ℝ) :
    modulationElement (s + t) = modulationElement s * modulationElement t := by
  ext <;> simp

/-- Central elements send zero to the identity. -/
@[simp] theorem centralElement_zero : centralElement 0 = 1 := by
  ext <;> simp

/-- Central elements send addition to multiplication. -/
@[simp] theorem centralElement_add (s t : ℝ) :
    centralElement (s + t) = centralElement s * centralElement t := by
  ext <;> simp

/-- Dilations send zero to the identity. -/
@[simp] theorem dilation_zero : dilation 0 = 1 := by
  ext <;> simp

/-- Dilations send addition to multiplication. -/
@[simp] theorem dilation_add (s t : ℝ) :
    dilation (s + t) = dilation s * dilation t := by
  ext <;> simp

/-- The subgroup `g₁` sends zero to the identity. -/
@[simp] theorem equalTranslationModulation_zero : equalTranslationModulation 0 = 1 := by
  ext <;> simp

/-- The subgroup `g₁` sends addition to multiplication. -/
@[simp] theorem equalTranslationModulation_add (s t : ℝ) :
    equalTranslationModulation (s + t) =
      equalTranslationModulation s * equalTranslationModulation t := by
  ext <;> simp [add_comm]
  ring

/-- The subgroup `g₂` sends zero to the identity. -/
@[simp] theorem oppositeTranslationModulation_zero : oppositeTranslationModulation 0 = 1 := by
  ext <;> simp

/-- The subgroup `g₂` sends addition to multiplication. -/
@[simp] theorem oppositeTranslationModulation_add (s t : ℝ) :
    oppositeTranslationModulation (s + t) =
      oppositeTranslationModulation s * oppositeTranslationModulation t := by
  ext <;> simp
  ring

/-- **Centre**: the centre of the triangular group is the subgroup of the central elements
`z(t) = (0, t, 0, 0)`. -/
theorem mem_center_iff (g : TriangularGroup) :
    g ∈ Subgroup.center TriangularGroup ↔ g.a = 0 ∧ g.d = 0 ∧ g.τ = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hd, hτ⟩ h ↦ ?_⟩
  · -- commuting with `g₋(1)` and `g₊(1)` forces `a = 0`, `e^τ = 1` and `d = 0`
    have ha := congrArg b (h (modulationElement 1))
    have hτ := congrArg d (h (modulationElement 1))
    have hd := congrArg b (h (translationElement 1))
    simp only [mul_b, mul_d, modulationElement_b, modulationElement_a, modulationElement_d,
      modulationElement_τ, translationElement_a, translationElement_b, translationElement_d,
      Real.exp_zero, zero_mul, mul_zero, mul_one, zero_add, add_zero, one_mul] at ha hτ hd
    exact ⟨by linarith, by linarith, Real.exp_eq_one_iff _ |>.mp (by linarith)⟩
  · ext <;> simp [ha, hd, hτ, add_comm]

/-- **Factorizations** of triangular group elements: `(0, b, d, τ) = ε(τ) g₋(d e^{-τ}) z(b)`;
`g₁(t) = g₋(t) g₊(t) z(t²/2)`; and, for `x > 0` and `x + t > 0`,
`g₊(t) g₁(x) = ε(τ) g₁(r) ε(-τ) z(tx/2)` with `r = (x(x + t))^{1/2}` and `e^{2τ} = x/(x + t)`. -/
theorem factorizations :
    (∀ b d τ : ℝ,
      (⟨0, b, d, τ⟩ : TriangularGroup) =
        dilation τ * modulationElement (d * Real.exp (-τ)) * centralElement b) ∧
    (∀ t : ℝ, equalTranslationModulation t =
      modulationElement t * translationElement t * centralElement (t ^ 2 / 2)) ∧
    ∀ t x : ℝ, 0 < x → 0 < x + t →
      translationElement t * equalTranslationModulation x =
        dilation (Real.log (x / (x + t)) / 2) *
          equalTranslationModulation (Real.sqrt (x * (x + t))) *
          dilation (-(Real.log (x / (x + t)) / 2)) * centralElement (t * x / 2) := by
  refine ⟨fun b d τ ↦ ?_, fun t ↦ ?_, fun t x hx hxt ↦ ?_⟩
  · ext <;> simp [Real.exp_neg, mul_left_comm (Real.exp τ), (Real.exp_pos τ).ne']
  · ext <;> simp
  set α := Real.log (x / (x + t)) / 2
  set r := Real.sqrt (x * (x + t))
  have hr : r ^ 2 = x * (x + t) := Real.sq_sqrt (mul_nonneg hx.le hxt.le)
  have hα : Real.exp α ^ 2 = x / (x + t) := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (div_pos hx hxt)]
  -- `r = (x + t) e^α`, both sides being nonnegative with the same square
  have hrα : r = (x + t) * Real.exp α := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hα, hr]
    field_simp
  have hexp : Real.exp α * Real.exp (-α) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext
  · simp only [mul_a, translationElement_a, equalTranslationModulation_a,
      equalTranslationModulation_τ, dilation_a, dilation_τ, centralElement_a, centralElement_τ,
      Real.exp_zero, mul_one, zero_add, add_zero, hrα]
    linear_combination -(x + t) * hexp
  · simp [hr]
    ring
  · have hα' : (x + t) * Real.exp α ^ 2 = x := by
      rw [hα]
      field_simp
    simp only [mul_d, translationElement_d, translationElement_τ, equalTranslationModulation_d,
      dilation_d, dilation_τ, centralElement_d, mul_zero, add_zero, zero_add, Real.exp_zero,
      one_mul, hrα]
    linear_combination -hα'
  · simp

/-- The triangular group acts on `ℝ` by `g • x = e^{-τ}(x - a)`. -/
instance : SMul TriangularGroup ℝ :=
  ⟨fun g x ↦ Real.exp (-g.τ) * (x - g.a)⟩

/-- The action of the triangular group on `ℝ`: `g • x = e^{-τ}(x - a)`. -/
theorem smul_def (g : TriangularGroup) (x : ℝ) : g • x = Real.exp (-g.τ) * (x - g.a) :=
  (rfl)

/-- The triangular group acts on `ℝ` by `g • x = e^{-τ}(x - a)`, so that `g⁻¹ • x = e^τ x + a`. -/
instance : MulAction TriangularGroup ℝ where
  one_smul x := by simp [smul_def]
  mul_smul g h x := by
    simp only [smul_def, mul_a, mul_τ]
    rw [neg_add, Real.exp_add]
    have : Real.exp (-h.τ) * Real.exp h.τ = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(Real.exp (-g.τ) * g.a)) * this

/-- The inverse of a triangular group element acts on `ℝ` by `g⁻¹ • x = e^τ x + a`. -/
theorem inv_smul_def (g : TriangularGroup) (x : ℝ) : g⁻¹ • x = Real.exp g.τ * x + g.a := by
  have : Real.exp g.τ * Real.exp (-g.τ) = 1 := by rw [← Real.exp_add]; simp
  rw [smul_def, inv_τ, inv_a, neg_neg]
  linear_combination g.a * this

end TriangularGroup

open TriangularGroup

/-- The Heisenberg group as the subgroup `τ = 0` of the triangular group:
`(x, y, z) ↦ (x, z, y, 0)`. -/
def heisenbergToTriangular : HeisenbergGroup ℝ →* TriangularGroup where
  toFun p := ⟨p.x, p.z, p.y, 0⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp [add_comm]

/-- The coordinates of the image of a Heisenberg group element in the triangular group. -/
@[simp]
theorem heisenbergToTriangular_apply (p : HeisenbergGroup ℝ) :
    heisenbergToTriangular p = ⟨p.x, p.z, p.y, 0⟩ :=
  (rfl)

/-- **Heisenberg subgroup**: `heisenbergToTriangular` is injective. -/
theorem heisenbergToTriangular_injective : Function.Injective heisenbergToTriangular :=
  fun p q h ↦ by
    simp only [heisenbergToTriangular_apply, TriangularGroup.mk.injEq] at h
    exact HeisenbergGroup.ext h.1 h.2.2.1 h.2.1

/-- The image of the Heisenberg group in the triangular group is the subgroup `τ = 0`. -/
theorem mem_range_heisenbergToTriangular_iff {g : TriangularGroup} :
    g ∈ heisenbergToTriangular.range ↔ g.τ = 0 := by
  refine ⟨fun ⟨p, hp⟩ ↦ by rw [← hp, heisenbergToTriangular_apply], fun h ↦ ⟨⟨g.a, g.d, g.b⟩, ?_⟩⟩
  ext <;> simp [h]

/-- The matrix of the image of a Heisenberg group element is its unipotent matrix
`[[1, x, z], [0, 1, y], [0, 0, 1]]`. -/
theorem TriangularGroup.toMatrix_heisenbergToTriangular (p : HeisenbergGroup ℝ) :
    (heisenbergToTriangular p).toMatrix = HeisenbergGroup.toMatrix p := by
  rw [toMatrix_def, HeisenbergGroup.toMatrix_apply, heisenbergToTriangular_apply, Real.exp_zero]

end TauCeti
