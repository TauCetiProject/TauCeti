/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Torsion-free covariant derivatives

This file names the pointwise torsion-free condition for a covariant derivative on the tangent
bundle.  When the bundled torsion tensor is available, `isTorsionFree_iff_torsion_eq_zero`
identifies this condition with its vanishing. The condition is available without finite
dimensionality or completeness, shows that vector fields whose covariant derivatives vanish at a
point have vanishing Lie bracket there (`IsTorsionFree.mlieBracket_eq_zero_of_cov_eq_zero`), and
supplies the torsion hypothesis for curvature identities such as the first Bianchi identity.
`isTorsionFree_addOneForm` shows that adding a symmetric endomorphism-valued one-form to a
torsion-free connection keeps it torsion-free, as used for the conformally changed Levi-Civita
connection. Conversely, the difference of two torsion-free connections is symmetric
(`IsTorsionFree.difference_apply_comm`). On vector fields with constant coordinates in a chart, a
torsion-free connection is symmetric at the centre of the chart (`IsTorsionFree.apply_extend_swap`).
-/

public section

open Bundle VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A covariant derivative on the tangent bundle is torsion-free when it evaluates the Lie
bracket of differentiable vector fields as the difference of their two covariant derivatives. -/
def IsTorsionFree
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x

/-- The pointwise characterization of a torsion-free covariant derivative. -/
theorem isTorsionFree_iff
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.IsTorsionFree ↔ ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
        cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x := Iff.rfl

/-- Adding a symmetric endomorphism-valued one-form to a torsion-free covariant derivative on the
tangent bundle keeps it torsion-free. -/
theorem isTorsionFree_addOneForm
    {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    {A : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] TangentSpace I x}
    (hA : ∀ (x : M) (v w : TangentSpace I x), A x v w = A x w v) :
    (cov.addOneForm A).IsTorsionFree := by
  intro X Y x hX hY
  simp only [addOneForm, add_apply]
  rw [← ht hX hY, hA x (Y x)]
  abel

/-- For a torsion-free connection, two differentiable vector fields whose covariant derivatives
vanish at `x` have vanishing Lie bracket at `x`. -/
theorem IsTorsionFree.mlieBracket_eq_zero_of_cov_eq_zero
    {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hX0 : cov X x = 0) (hY0 : cov Y x = 0) :
    mlieBracket I X Y x = 0 := by
  rw [← (isTorsionFree_iff cov).mp ht hX hY, hY0, hX0]
  simp

section TorsionFree

variable {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} {n : ℕ∞ω}
  [cov.ContMDiffCovariantDerivative n]

/-- Applying a torsion-free connection of class `C^n`, `1 ≤ n`, to the Lie bracket of `C^(n + 1)`
vector fields gives the difference of applying it to their two covariant derivatives. -/
theorem covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free (hn : 1 ≤ n)
    (ht : cov.IsTorsionFree)
    {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff (n + 1) (T% Y)) (hZ : CMDiff (n + 1) (T% Z))
    (x : M) (u : TangentSpace I x) :
    cov (mlieBracket I Y Z) x u =
      cov (fun y ↦ cov Z y (Y y)) x u - cov (fun y ↦ cov Y y (Z y)) x u := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hYZ := cov.contMDiff_apply (hY.of_le le_self_add) hZ
  have hZY := cov.contMDiff_apply (hZ.of_le le_self_add) hY
  have heq : mlieBracket I Y Z =
      (fun y ↦ cov Z y (Y y)) - fun y ↦ cov Y y (Z y) := by
    funext y
    exact ((isTorsionFree_iff cov).mp ht
      (hY.mdifferentiable (by simp) y) (hZ.mdifferentiable (by simp) y)).symm
  rw [heq, cov.isCovariantDerivativeOnUniv.sub (hYZ.mdifferentiable hn0 x)
    (hZY.mdifferentiable hn0 x), sub_apply]

end TorsionFree

section ConstantCoordinates

variable [CompleteSpace E] [IsManifold I (minSmoothness 𝕜 2) M]

/-- **Symmetry of a torsion-free connection on vector fields with constant coordinates.** Let `V`
and `W` be the vector fields which extend the tangent vectors `v` and `w` at `x` with constant
coordinates in the chart at `x`. Then `∇_v W = ∇_w V` at `x`, because `V` and `W` commute there. -/
theorem IsTorsionFree.apply_extend_swap
    {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    {x : M} (v w : TangentSpace I x) :
    cov (FiberBundle.extend E w) x v = cov (FiberBundle.extend E v) x w := by
  have h := ht (FiberBundle.mdifferentiableAt_extend I E v)
    (FiberBundle.mdifferentiableAt_extend I E w)
  rwa [TauCeti.Manifold.mlieBracket_extend_extend_self, FiberBundle.extend_apply_self,
    FiberBundle.extend_apply_self, sub_eq_zero] at h

end ConstantCoordinates

variable [CompleteSpace 𝕜] [CompleteSpace E] [FiniteDimensional 𝕜 E] [IsManifold I 2 M]

omit [CompleteSpace E] in
/-- **The difference of two torsion-free connections is symmetric.** If `cov` and `cov'` are
torsion-free, their difference tensor `CovariantDerivative.difference` satisfies
`Δ(v, w) = Δ(w, v)`: both connections evaluate the same Lie bracket. -/
theorem IsTorsionFree.difference_apply_comm
    {cov cov' : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (ht' : cov'.IsTorsionFree) (x : M) (v w : TangentSpace I x) :
    cov.difference cov' x v w = cov.difference cov' x w v := by
  have hv := FiberBundle.mdifferentiableAt_extend I E v
  have hw := FiberBundle.mdifferentiableAt_extend I E w
  have h := (ht hw hv).trans (ht' hw hv).symm
  simp only [FiberBundle.extend_apply_self] at h
  rw [difference_apply_eq_extend, difference_apply_eq_extend, sub_apply, sub_apply,
    sub_eq_sub_iff_sub_eq_sub, h]

/-- The named torsion-free condition is equivalent to vanishing of the bundled torsion tensor. -/
theorem isTorsionFree_iff_torsion_eq_zero
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.IsTorsionFree ↔ cov.torsion = 0 :=
  cov.torsion_eq_zero_iff.symm

end CovariantDerivative
