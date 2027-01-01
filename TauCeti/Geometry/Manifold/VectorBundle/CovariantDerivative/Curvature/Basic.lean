/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature of a covariant derivative

For a covariant derivative `∇` on a vector bundle, this file defines its curvature operator

`R(X, Y) σ = ∇ X (∇ Y σ) - ∇ Y (∇ X σ) - ∇ [X, Y] σ`.

We use the sign convention of Lee.  The arguments to Mathlib's `CovariantDerivative` are ordered
as `cov σ x (X x) = ∇ X σ`, so the order in the defining formula is worth making explicit.
The operator is alternating in its vector-field arguments.  For a smooth connection it takes
smooth fields and sections to a smooth section.  For a connection of class `C^n`, `1 ≤ n`, it is
linear over `C^n` functions in its vector-field arguments, which are of class `C^n`, and over
`C^(n + 1)` functions in its section argument, which is of class `C^(n + 1)`; this is the
tensoriality statement behind the pointwise `(1,3)`-curvature tensor of a connection on the tangent
bundle.

## Main definitions and results

* `CovariantDerivative.curvatureOperator`: the curvature operator of a connection.
* `CovariantDerivative.curvatureOperator_antisymm`: curvature is antisymmetric in its two
  vector-field arguments.
* `CovariantDerivative.contMDiff_curvatureOperator`: a smooth connection has smooth
  curvature on smooth fields and sections.
* `CovariantDerivative.covariantDerivative_curvatureOperator`: for a smooth connection, the
  covariant derivative of `R(X, Y) σ` is `∇ (∇_X (∇_Y σ)) - ∇ (∇_Y (∇_X σ)) - ∇ (∇_[X, Y] σ)`.
* `CovariantDerivative.curvatureOperator_smul_first`,
  `CovariantDerivative.curvatureOperator_smul_second`, and
  `CovariantDerivative.curvatureOperator_smul_section`: the curvature of a `C^n` connection,
  `1 ≤ n`, is linear over `C^n` functions in its vector-field arguments and over `C^(n + 1)`
  functions in its section argument.
* `CovariantDerivative.curvatureOperator_congr`: on finite-rank smooth bundles over
  finite-dimensional Hausdorff manifolds, curvature at a point depends only on the values of
  its three inputs there.
* `CovariantDerivative.curvatureOperator_congr_of_eventuallyEq`: curvature agrees at a point
  when its inputs agree near that point with `C^n` vector fields and a `C^(n + 1)` section;
  `CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt` only asks
  for differentiability near the point.
* `CovariantDerivative.curvatureOperator_congr_covariantDerivative`: two connections which agree
  on differentiable sections have the same curvature at a point, on a section differentiable near
  that point.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018,
  Chapter 7, pp. 196--198.
-/

public section

open Bundle FiberBundle Module NormedSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

section Basic

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]

variable (cov : _root_.CovariantDerivative I F V)

/-- The curvature operator of a covariant derivative, with Lee's sign convention:

`R(X, Y) σ = ∇ X (∇ Y σ) - ∇ Y (∇ X σ) - ∇ [X, Y] σ`.

The output is left as an unbundled section so that the definition is available without any
regularity assumption on the connection.  Smoothness is supplied by
`contMDiff_curvatureOperator` when the connection and input sections are smooth. -/
def curvatureOperator
    (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) : V x :=
  cov (fun y ↦ cov σ y (Y y)) x (X x) -
    cov (fun y ↦ cov σ y (X y)) x (Y x) -
      cov σ x (mlieBracket I X Y x)

/-- The curvature operator as a section, expressed using covariant derivatives. -/
theorem curvatureOperator_def (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    curvatureOperator cov X Y σ = fun x ↦
      cov (fun y ↦ cov σ y (Y y)) x (X x) -
        cov (fun y ↦ cov σ y (X y)) x (Y x) -
          cov σ x (mlieBracket I X Y x) := (rfl)

/-- The defining formula for the curvature operator evaluated at a point. -/
theorem curvatureOperator_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) :
    curvatureOperator cov X Y σ x =
      cov (fun y ↦ cov σ y (Y y)) x (X x) -
        cov (fun y ↦ cov σ y (X y)) x (Y x) -
          cov σ x (mlieBracket I X Y x) := (rfl)

/-- Curvature is antisymmetric in its two vector-field arguments. -/
theorem curvatureOperator_antisymm (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    curvatureOperator cov X Y σ = -curvatureOperator cov Y X σ := by
  funext x
  simp only [Pi.neg_apply]
  rw [curvatureOperator_apply, curvatureOperator_apply,
    mlieBracket_swap_apply (V := X) (W := Y)]
  simp only [map_neg]
  abel

/-- Curvature vanishes when its two vector-field arguments coincide. -/
@[simp]
theorem curvatureOperator_self (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    curvatureOperator cov X X σ = 0 := by
  funext x
  rw [curvatureOperator_apply]
  simp

/-- Two connections which agree on every section differentiable at the point of evaluation have
the same curvature at `x` on a section which is differentiable near `x`, if the covariant
derivatives of that section along the two vector fields are differentiable at `x`. A connection
is unconstrained on sections which are not differentiable, so this is the form in which a
connection determined by other data, such as a Levi-Civita connection, is compared with an
explicit one. -/
theorem curvatureOperator_congr_covariantDerivative {cov' : _root_.CovariantDerivative I F V}
    (h : ∀ ⦃σ : Π x : M, V x⦄ ⦃y : M⦄, MDiffAt (T% σ) y → cov σ y = cov' σ y)
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y)
    (hXσ : MDiffAt (T% (fun y ↦ cov' σ y (X y))) x)
    (hYσ : MDiffAt (T% (fun y ↦ cov' σ y (Y y))) x) :
    curvatureOperator cov X Y σ x = curvatureOperator cov' X Y σ x := by
  -- The covariant derivatives of `σ` for the two connections have the same germ at `x`.
  have hinner {Z : Π x : M, TangentSpace I x} (hZσ : MDiffAt (T% (fun y ↦ cov' σ y (Z y))) x) :
      cov (fun y ↦ cov σ y (Z y)) x = cov' (fun y ↦ cov' σ y (Z y)) x := by
    have heq : ∀ᶠ y in 𝓝 x, cov' σ y (Z y) = cov σ y (Z y) := hσ.mono fun y hy ↦ by rw [h hy]
    rw [← h hZσ, cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem hZσ heq]
  rw [curvatureOperator_apply, curvatureOperator_apply, hinner hXσ, hinner hYσ,
    h hσ.self_of_nhds]

variable [VectorBundle 𝕜 F V]

/-- Curvature vanishes when its first vector-field argument is zero. -/
@[simp]
theorem curvatureOperator_zero_first (Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    curvatureOperator cov 0 Y σ = 0 := by
  funext x
  have hz : (fun y ↦ cov σ y ((0 : Π x : M, TangentSpace I x) y)) = 0 := by
    funext y
    simp
  rw [curvatureOperator_apply, hz, cov.zero]
  simp

/-- Curvature vanishes when its second vector-field argument is zero. -/
@[simp]
theorem curvatureOperator_zero_second (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    curvatureOperator cov X 0 σ = 0 := by
  rw [curvatureOperator_antisymm]
  simp

/-- Curvature vanishes on the zero section. -/
@[simp]
theorem curvatureOperator_zero_section (X Y : Π x : M, TangentSpace I x) :
    curvatureOperator cov X Y 0 = 0 := by
  funext x
  have hzX : (fun y ↦ cov (0 : Π x : M, V x) y (X y)) = 0 := by
    rw [cov.zero]
    rfl
  have hzY : (fun y ↦ cov (0 : Π x : M, V x) y (Y y)) = 0 := by
    rw [cov.zero]
    rfl
  rw [curvatureOperator_apply, hzX, hzY, cov.zero]
  simp

end Basic

section Smooth

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

variable (cov : _root_.CovariantDerivative I F V)

variable [CompleteSpace E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The curvature operator of a smooth connection sends smooth vector fields and smooth sections
to a smooth section. -/
theorem contMDiff_curvatureOperator
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hσ : CMDiff ∞ (T% σ)) :
    CMDiff ∞ (T% (curvatureOperator cov X Y σ)) := by
  have hYσ := cov.contMDiff_apply hY hσ
  have hXσ := cov.contMDiff_apply hX hσ
  exact ((cov.contMDiff_apply hX hYσ).sub_section
    (cov.contMDiff_apply hY hXσ)).sub_section
      (cov.contMDiff_apply (contMDiff_mlieBracket hX hY) hσ)

/-- For smooth vector fields `B`, `C` and a smooth section `σ`, the covariant derivative of the
curvature section `R(B, C) σ` at `x` expands, as a continuous linear map on the tangent space, into
`∇ (∇_B (∇_C σ)) - ∇ (∇_C (∇_B σ)) - ∇ (∇_[B, C] σ)`. -/
theorem covariantDerivative_curvatureOperator
    {B C : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (hσ : CMDiff ∞ (T% σ)) (x : M) :
    cov (curvatureOperator cov B C σ) x =
      cov (fun y ↦ cov (fun y ↦ cov σ y (C y)) y (B y)) x -
        cov (fun y ↦ cov (fun y ↦ cov σ y (B y)) y (C y)) x -
          cov (fun y ↦ cov σ y (mlieBracket I B C y)) x := by
  have hCσ := cov.contMDiff_apply hC hσ
  have hBσ := cov.contMDiff_apply hB hσ
  have hBC := cov.contMDiff_apply hB hCσ
  have hCB := cov.contMDiff_apply hC hBσ
  have hbrσ := cov.contMDiff_apply (contMDiff_mlieBracket hB hC) hσ
  rw [← cov.isCovariantDerivativeOnUniv.sub (hBC.mdifferentiable (by simp) x)
      (hCB.mdifferentiable (by simp) x),
    ← cov.isCovariantDerivativeOnUniv.sub ((hBC.sub_section hCB).mdifferentiable (by simp) x)
      (hbrσ.mdifferentiable (by simp) x)]
  -- `R(B, C) σ` is by definition the difference of the three sections.
  rfl

/-- For smooth vector fields `B`, `C` and a smooth section `σ`, the covariant derivative of the
curvature section `R(B, C) σ` along a tangent vector `v` at `x` expands as
`∇_v (R(B, C) σ) = ∇_v (∇_B (∇_C σ)) - ∇_v (∇_C (∇_B σ)) - ∇_v (∇_[B, C] σ)`. -/
theorem covariantDerivative_curvatureOperator_apply
    {B C : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (hσ : CMDiff ∞ (T% σ)) (x : M)
    (v : TangentSpace I x) :
    cov (curvatureOperator cov B C σ) x v =
      cov (fun y ↦ cov (fun y ↦ cov σ y (C y)) y (B y)) x v -
        cov (fun y ↦ cov (fun y ↦ cov σ y (B y)) y (C y)) x v -
          cov (fun y ↦ cov σ y (mlieBracket I B C y)) x v := by
  rw [cov.covariantDerivative_curvatureOperator hB hC hσ x, sub_apply, sub_apply]

end Smooth

/-! ### Tensoriality for connections of finite order

For a connection of class `C^n`, `1 ≤ n`, the curvature operator is linear over `C^n` functions in
its vector-field arguments and over `C^(n + 1)` functions in its section argument, for vector fields
of class `C^n` and sections of class `C^(n + 1)`. -/

section FiniteOrder

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [CompleteSpace E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  {cov : _root_.CovariantDerivative I F V} {n : ℕ∞ω}
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov n]
  {X X' Y Y' : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x} {f : M → ℝ}

/-- Curvature is additive in its first vector-field argument. -/
theorem curvatureOperator_add_first (hn : 1 ≤ n)
    (hX : CMDiff n (T% X)) (hX' : CMDiff n (T% X'))
    (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov (X + X') Y σ =
      curvatureOperator cov X Y σ + curvatureOperator cov X' Y σ := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  funext x
  simp only [Pi.add_apply]
  have hXσ := cov.contMDiff_apply hX hσ
  have hX'σ := cov.contMDiff_apply hX' hσ
  have hXd : MDiff (T% X) := hX.mdifferentiable hn0
  have hX'd : MDiff (T% X') := hX'.mdifferentiable hn0
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) := hXσ.mdifferentiable hn0
  have hX'σd : MDiff (T% (fun y ↦ cov σ y (X' y))) := hX'σ.mdifferentiable hn0
  have einner : (fun y ↦ cov σ y ((X + X') y)) =
      (fun y ↦ cov σ y (X y)) + fun y ↦ cov σ y (X' y) := by
    funext y
    exact map_add (cov σ y) (X y) (X' y)
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply, einner,
    cov.isCovariantDerivativeOnUniv.add (hXσd x) (hX'σd x),
    mlieBracket_add_left (hXd x) (hX'd x)]
  simp only [Pi.add_apply, map_add, add_apply]
  abel

/-- Curvature is additive in its second vector-field argument. -/
theorem curvatureOperator_add_second (hn : 1 ≤ n)
    (hY : CMDiff n (T% Y)) (hY' : CMDiff n (T% Y'))
    (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov X (Y + Y') σ =
      curvatureOperator cov X Y σ + curvatureOperator cov X Y' σ := by
  rw [curvatureOperator_antisymm cov X (Y + Y') σ,
    curvatureOperator_add_first hn hY hY' hσ,
    curvatureOperator_antisymm cov Y X σ, curvatureOperator_antisymm cov Y' X σ]
  module

omit [CompleteSpace E] in
/-- Curvature is additive in its section argument. -/
theorem curvatureOperator_add_section (hn : 1 ≤ n)
    (hX : CMDiff n (T% X)) (hY : CMDiff n (T% Y))
    (hσ : CMDiff (n + 1) (T% σ)) (hτ : CMDiff (n + 1) (T% τ)) :
    curvatureOperator cov X Y (σ + τ) =
      curvatureOperator cov X Y σ + curvatureOperator cov X Y τ := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  funext x
  have hYσ := cov.contMDiff_apply hY hσ
  have hYτ := cov.contMDiff_apply hY hτ
  have hXσ := cov.contMDiff_apply hX hσ
  have hXτ := cov.contMDiff_apply hX hτ
  have hσd : MDiff (T% σ) := hσ.mdifferentiable (by simp)
  have hτd : MDiff (T% τ) := hτ.mdifferentiable (by simp)
  have hYσd : MDiff (T% (fun y ↦ cov σ y (Y y))) := hYσ.mdifferentiable hn0
  have hYτd : MDiff (T% (fun y ↦ cov τ y (Y y))) := hYτ.mdifferentiable hn0
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) := hXσ.mdifferentiable hn0
  have hXτd : MDiff (T% (fun y ↦ cov τ y (X y))) := hXτ.mdifferentiable hn0
  have hinnerY : (fun y ↦ cov (σ + τ) y (Y y)) =
      (fun y ↦ cov σ y (Y y)) + fun y ↦ cov τ y (Y y) := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.add (hσd y) (hτd y)]
    rfl
  have hinnerX : (fun y ↦ cov (σ + τ) y (X y)) =
      (fun y ↦ cov σ y (X y)) + fun y ↦ cov τ y (X y) := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.add (hσd y) (hτd y)]
    rfl
  simp only [Pi.add_apply]
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply, hinnerY,
    hinnerX, cov.isCovariantDerivativeOnUniv.add (hYσd x) (hYτd x),
    cov.isCovariantDerivativeOnUniv.add (hXσd x) (hXτd x),
    cov.isCovariantDerivativeOnUniv.add (hσd x) (hτd x)]
  simp only [add_apply]
  abel

omit [CompleteSpace E] in
/-- Curvature changes sign when its first vector-field argument is negated. -/
theorem curvatureOperator_neg_first (hn : 1 ≤ n)
    (hX : CMDiff n (T% X)) (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov (-X) Y σ = -curvatureOperator cov X Y σ := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  funext x
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) :=
    (cov.contMDiff_apply hX hσ).mdifferentiable hn0
  have hinner : (fun y ↦ cov σ y ((-X) y)) = -fun y ↦ cov σ y (X y) :=
    funext fun y ↦ map_neg (cov σ y) (X y)
  rw [Pi.neg_apply, curvatureOperator_apply, curvatureOperator_apply, mlieBracket_neg_left, hinner,
    cov.isCovariantDerivativeOnUniv.neg (hXσd x)]
  simp only [Pi.neg_apply, map_neg, neg_apply]
  abel

omit [CompleteSpace E] in
/-- Curvature changes sign when its second vector-field argument is negated. -/
theorem curvatureOperator_neg_second (hn : 1 ≤ n)
    (hY : CMDiff n (T% Y)) (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov X (-Y) σ = -curvatureOperator cov X Y σ := by
  rw [curvatureOperator_antisymm cov X (-Y) σ, curvatureOperator_neg_first hn hY hσ, neg_neg,
    curvatureOperator_antisymm cov Y X σ]

omit [CompleteSpace E] in
/-- Curvature changes sign when its section argument is negated. -/
theorem curvatureOperator_neg_section (hn : 1 ≤ n)
    (hX : CMDiff n (T% X)) (hY : CMDiff n (T% Y)) (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov X Y (-σ) = -curvatureOperator cov X Y σ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← curvatureOperator_add_section hn hX hY hσ.neg_section hσ, neg_add_cancel,
    curvatureOperator_zero_section]

/-- Curvature is linear over `C^n` functions in its first vector-field argument. -/
theorem curvatureOperator_smul_first (hn : 1 ≤ n)
    (hf : ContMDiff I 𝓘(ℝ) n f) (hX : CMDiff n (T% X))
    (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov (f • X) Y σ = f • curvatureOperator cov X Y σ := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  funext x
  -- The pointwise `Pi` action on the right hides the applied curvature operator from `rw`.
  change curvatureOperator cov (f • X) Y σ x = f x • curvatureOperator cov X Y σ x
  have hXσ := cov.contMDiff_apply hX hσ
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) := hXσ.mdifferentiable hn0
  have hfd : MDiff f := hf.mdifferentiable hn0
  have hXd : MDiff (T% X) := hX.mdifferentiable hn0
  have eX : (f • X) x = f x • X x := rfl
  have einner : (fun y ↦ cov σ y ((f • X) y)) = f • fun y ↦ cov σ y (X y) := by
    funext y
    exact map_smul (cov σ y) (f y) (X y)
  rw [curvatureOperator_apply, curvatureOperator_apply, einner,
    cov.isCovariantDerivativeOnUniv.leibniz (hXσd x) (hfd x),
    mlieBracket_smul_left (hfd x) (hXd x)]
  simp only [eX, map_smul, map_add, add_apply, ContinuousLinearMap.smulRight_apply]
  -- Fold the expanded vector expressions into local names: rewriting cannot target these
  -- abbreviations, while `change` recognizes their definitional equality before `abel`.
  let A := f x • cov (fun y ↦ cov σ y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ cov σ y (X y)) x (Y x)
  let C := d% f x (Y x) • cov σ x (X x)
  let D := f x • cov σ x (mlieBracket I X Y x)
  rw [smul_sub, smul_sub, neg_smul]
  change A - (B + C) - (-C + D) = A - B - D
  abel

/-- Curvature is linear over `C^n` functions in its second vector-field argument. -/
theorem curvatureOperator_smul_second (hn : 1 ≤ n)
    (hf : ContMDiff I 𝓘(ℝ) n f) (hY : CMDiff n (T% Y))
    (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov X (f • Y) σ = f • curvatureOperator cov X Y σ := by
  rw [curvatureOperator_antisymm cov X (f • Y) σ,
    curvatureOperator_smul_first hn hf hY hσ, curvatureOperator_antisymm cov Y X σ]
  simp

/-- Curvature is linear over `C^(n + 1)` functions in its section argument. -/
theorem curvatureOperator_smul_section (hn : 1 ≤ n)
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hX : CMDiff n (T% X))
    (hY : CMDiff n (T% Y)) (hσ : CMDiff (n + 1) (T% σ)) :
    curvatureOperator cov X Y (f • σ) = f • curvatureOperator cov X Y σ := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  funext x
  -- The pointwise `Pi` action on the right hides the applied curvature operator from `rw`.
  change curvatureOperator cov X Y (f • σ) x = f x • curvatureOperator cov X Y σ x
  have hfd : MDiff f := hf.mdifferentiable (by simp)
  have hXd : MDiff (T% X) := hX.mdifferentiable hn0
  have hYd : MDiff (T% Y) := hY.mdifferentiable hn0
  have hσd : MDiff (T% σ) := hσ.mdifferentiable (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := by
    rw [← one_add_one_eq_two]
    gcongr
  -- The commutator identity below cancels the second-derivative terms.
  have hcomm := mvfderiv_mlieBracket (f := f) (V := X) (W := Y) (x := x)
    hf.contMDiffAt (by simpa using h2) (hXd x) (hYd x)
  rw [curvatureOperator_apply, curvatureOperator_apply,
    covariantDerivative_covariantDerivative_smul_section hn cov (X := X) hf hY hσ x,
    covariantDerivative_covariantDerivative_smul_section hn cov (X := Y) hf hX hσ x,
    cov.isCovariantDerivativeOnUniv.leibniz (hσd x) (hfd x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hcomm]
  simp only [sub_smul, smul_sub]
  -- Fold the expanded vector expressions into local names: rewriting cannot target these
  -- abbreviations, while `change` recognizes their definitional equality before `abel`.
  let A := f x • cov (fun y ↦ cov σ y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ cov σ y (X y)) x (Y x)
  let D := f x • cov σ x (mlieBracket I X Y x)
  let P := d% f x (X x) • cov σ x (Y x)
  let Q := d% f x (Y x) • cov σ x (X x)
  let S := d% (fun y ↦ d% f y (Y y)) x (X x) • σ x
  let T := d% (fun y ↦ d% f y (X y)) x (Y x) • σ x
  change A + P + (Q + S) - (B + Q + (P + T)) - (D + (S - T)) = A - B - D
  abel

omit [CompleteSpace E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov n] in
/-- Curvature at a point is unchanged when its inputs agree in a neighborhood of that point,
provided the second section is differentiable near the point and the covariant derivatives of it
entering the curvature are differentiable at the point. Nothing is asked of the first inputs, and
no global smoothness is required, so this applies to local frames. -/
theorem curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
    {X X' Y Y' : Π x : M, TangentSpace I x} {σ σ' : Π x : M, V x} {x : M}
    (hσ' : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ') y)
    (hY'σ' : MDiffAt (T% (fun y ↦ cov σ' y (Y' y))) x)
    (hX'σ' : MDiffAt (T% (fun y ↦ cov σ' y (X' y))) x)
    (hXX' : X =ᶠ[𝓝 x] X') (hYY' : Y =ᶠ[𝓝 x] Y')
    (hσσ' : Filter.Eventually (fun y ↦ σ y = σ' y) (𝓝 x)) :
    curvatureOperator cov X Y σ x = curvatureOperator cov X' Y' σ' x := by
  -- Differentiability transfers from `σ'` to `σ`, which agrees with it near every point near `x`.
  have hσ : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    filter_upwards [eventually_eventually_nhds.2 hσσ', hσ'] with y hσy hd
    exact hd.congr_of_eventuallyEq (hσy.mono fun z hz ↦ by simp [hz])
  have hinnerY : Filter.Eventually
      (fun y ↦ cov σ y (Y y) = cov σ' y (Y' y)) (𝓝 x) := by
    filter_upwards [eventually_eventually_nhds.2 hσσ', hYY'.eventuallyEq_nhds, hσ, hσ']
      with y hσy hYy hσd hσ'd
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq hσd hσ'd Filter.univ_mem hσy,
      hYy.eq_of_nhds]
  have hinnerX : Filter.Eventually
      (fun y ↦ cov σ y (X y) = cov σ' y (X' y)) (𝓝 x) := by
    filter_upwards [eventually_eventually_nhds.2 hσσ', hXX'.eventuallyEq_nhds, hσ, hσ']
      with y hσy hXy hσd hσ'd
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq hσd hσ'd Filter.univ_mem hσy,
      hXy.eq_of_nhds]
  have hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x :=
    hY'σ'.congr_of_eventuallyEq (hinnerY.mono fun z hz ↦ by simp [hz])
  have hXσ : MDiffAt (T% (fun y ↦ cov σ y (X y))) x :=
    hX'σ'.congr_of_eventuallyEq (hinnerX.mono fun z hz ↦ by simp [hz])
  have hfirst : cov (fun y ↦ cov σ y (Y y)) x (X x) =
      cov (fun y ↦ cov σ' y (Y' y)) x (X' x) := by
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq hYσ hY'σ' Filter.univ_mem hinnerY,
      hXX'.self_of_nhds]
  have hsecond : cov (fun y ↦ cov σ y (X y)) x (Y x) =
      cov (fun y ↦ cov σ' y (X' y)) x (Y' x) := by
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq hXσ hX'σ' Filter.univ_mem hinnerX,
      hYY'.self_of_nhds]
  have hthird : cov σ x (mlieBracket I X Y x) = cov σ' x (mlieBracket I X' Y' x) := by
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq hσ.self_of_nhds hσ'.self_of_nhds
      Filter.univ_mem hσσ', hXX'.mlieBracket_vectorField_eq hYY']
  rw [curvatureOperator_apply, curvatureOperator_apply, hfirst, hsecond, hthird]

omit [CompleteSpace E] in
/-- Curvature at a point is unchanged when its inputs agree in a neighborhood of that point with
vector fields of class `C^n` and a section of class `C^(n + 1)`, for a `C^n` connection, `1 ≤ n`. -/
theorem curvatureOperator_congr_of_eventuallyEq (hn : 1 ≤ n)
    {X X' Y Y' : Π x : M, TangentSpace I x} {σ σ' : Π x : M, V x} {x : M}
    (hX' : CMDiff n (T% X')) (hY' : CMDiff n (T% Y')) (hσ' : CMDiff (n + 1) (T% σ'))
    (hXX' : X =ᶠ[nhds x] X') (hYY' : Y =ᶠ[nhds x] Y')
    (hσσ' : Filter.Eventually (fun y ↦ σ y = σ' y) (nhds x)) :
    curvatureOperator cov X Y σ x = curvatureOperator cov X' Y' σ' x :=
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
    (Filter.Eventually.of_forall (hσ'.mdifferentiable (by simp)))
    ((cov.contMDiff_apply hY' hσ').mdifferentiable hn0 x)
    ((cov.contMDiff_apply hX' hσ').mdifferentiable hn0 x) hXX' hYY' hσσ'

omit [CompleteSpace E] in
/-- On a finite-dimensional Hausdorff manifold and a finite-rank smooth vector bundle, the value of
the curvature of a `C^n` connection, `1 ≤ n ≤ ∞`, on `C^n` vector fields and a `C^(n + 1)` section
depends only on their values at the given point. -/
theorem curvatureOperator_congr [ENat.LEInfty n] (hn : 1 ≤ n)
    [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I]
    {X X' Y Y' : Π x : M, TangentSpace I x} {σ σ' : Π x : M, V x} {x : M}
    (hX : CMDiff n (T% X)) (hX' : CMDiff n (T% X'))
    (hY : CMDiff n (T% Y)) (hY' : CMDiff n (T% Y'))
    (hσ : CMDiff (n + 1) (T% σ)) (hσ' : CMDiff (n + 1) (T% σ'))
    (hXX' : X x = X' x) (hYY' : Y x = Y' x) (hσσ' : σ x = σ' x) :
    curvatureOperator cov X Y σ x = curvatureOperator cov X' Y' σ' x := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  calc
    curvatureOperator cov X Y σ x = curvatureOperator cov X' Y σ x :=
      TauCeti.Manifold.eq_of_contMDiff_tensorial (n := n) (G := E) (W := TangentSpace I)
        (fun Z ↦ curvatureOperator cov Z Y σ x) x
        (fun hZ hZ' ↦ congrFun (curvatureOperator_add_first hn hZ hZ' hσ) x)
        (fun hf hZ ↦ congrFun (curvatureOperator_smul_first hn hf hZ hσ) x)
        hX hX' hXX'
    _ = curvatureOperator cov X' Y' σ x :=
      TauCeti.Manifold.eq_of_contMDiff_tensorial (n := n) (G := E) (W := TangentSpace I)
        (fun Z ↦ curvatureOperator cov X' Z σ x) x
        (fun hZ hZ' ↦ congrFun (curvatureOperator_add_second hn hZ hZ' hσ) x)
        (fun hf hZ ↦ congrFun (curvatureOperator_smul_second hn hf hZ hσ) x)
        hY hY' hYY'
    _ = curvatureOperator cov X' Y' σ' x :=
      TauCeti.Manifold.eq_of_contMDiff_tensorial (n := n + 1) (G := F) (W := V)
        (fun τ ↦ curvatureOperator cov X' Y' τ x) x
        (fun hτ hτ' ↦ congrFun (curvatureOperator_add_section hn hX' hY' hτ hτ') x)
        (fun hf hτ ↦ congrFun (curvatureOperator_smul_section hn hf hX' hY' hτ) x)
        hσ hσ' hσσ'

end FiniteOrder

end CovariantDerivative
