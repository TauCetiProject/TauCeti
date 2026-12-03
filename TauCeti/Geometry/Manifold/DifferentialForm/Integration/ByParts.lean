/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Integration by parts for `C¹` forms on a boundaryless manifold

On an oriented boundaryless manifold of dimension `j + (k + 1)`, a `C¹` real `j`-form `η` and a
compactly supported `C¹` real `k`-form `ψ` satisfy

`∫ η ∧ dψ = (-1) ^ (j + 1) ∫ dη ∧ ψ`

(`TauCeti.integralTopForm_wedge_mextDeriv`). The form `η` need not be compactly supported. This is
Stokes' theorem `∫ d (η ∧ ψ) = 0` for the compactly supported `C¹` form `η ∧ ψ`
(`TauCeti.integralTopForm_mextDeriv_eq_zero`), expanded by the Leibniz rule
`d (η ∧ ψ) = dη ∧ ψ + (-1) ^ j η ∧ dψ` (`TauCeti.mextDeriv_wedge`). The top form `dη ∧ ψ` has degree
`j + 1 + k`, so its integral is taken against the orientation reindexed along
`j + (k + 1) = j + 1 + k`.

For smooth forms the same identity, written with the transported form `dη ∧ ψ`, is
`TauCeti.integralTopForm_cast_mextDerivₗ_wedge`. The statement here asks only for `C¹` forms, which
is the regularity at which the boundary of the current of a form is computed
(`TauCeti.Manifold.Orientation.boundaryCLM_formCurrent`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 16.11 (Stokes' theorem) and
  Proposition 14.23 (the Leibniz rule for the wedge product).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {j k : ℕ}

/-- Casting a rough form along an equality of degrees evaluates on the cast tuple. -/
private theorem cast_roughForm_apply {m n : ℕ} (h : m = n) (φ : RoughForm I M ℝ m) (x : M)
    (v : Fin n → TangentSpace I x) :
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h φ x v =
      φ x (v ∘ Fin.cast h) := by
  subst h
  rfl

/-- Casting a rough form along an equality of degrees preserves its regularity. -/
private theorem isSmoothForm_cast_iff [IsManifold I 1 M] {m n : ℕ} (h : m = n) {r : WithTop ℕ∞}
    {φ : RoughForm I M ℝ m} :
    IsSmoothForm I r (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h φ) ↔
      IsSmoothForm I r φ := by
  subst h
  rfl

/-- Casting a rough form along an equality of degrees preserves its support. -/
private theorem tsupport_cast {m n : ℕ} (h : m = n) (φ : RoughForm I M ℝ m) :
    _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ)
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h φ) =
      _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ := by
  subst h
  rfl

/-- Integrating a top form cast along an equality of degrees against an orientation is integrating
the form against the orientation reindexed the other way. -/
private theorem integralTopForm_cast [FiniteDimensional ℝ E] {m p : ℕ} (h : m = p) (h' : p = m)
    (o : Manifold.Orientation I M (Fin m)) (φ : RoughForm I M ℝ p) :
    integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h' φ) =
      integralTopForm (o.reindex (finCongr h)) φ := by
  subst h
  rw [finCongr_refl, Manifold.Orientation.reindex_refl]
  -- A cast along `rfl` is the identity.
  rfl

/-- The tsupport of a real wedge lies in the tsupport of its right factor. -/
private theorem tsupport_wedge_subset_right (φ : RoughForm I M ℝ j) (ψ : RoughForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin (j + k)]→L[ℝ] ℝ) (φ.wedge ψ) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ := by
  rw [RoughForm.wedge_def]
  exact RoughForm.tsupport_wedgeWith_subset_right _ _ _

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M]

/-- **Integration by parts for `C¹` forms.** On an oriented boundaryless manifold of dimension
`j + (k + 1)`, a `C¹` `j`-form `η` and a compactly supported `C¹` `k`-form `ψ` satisfy
`∫ η ∧ dψ = (-1) ^ (j + 1) ∫ dη ∧ ψ`, the second integral being taken against the orientation
reindexed to the degree `j + 1 + k` of `dη ∧ ψ`. -/
theorem integralTopForm_wedge_mextDeriv (o : Manifold.Orientation I M (Fin (j + (k + 1))))
    {η : RoughForm I M ℝ j} {ψ : RoughForm I M ℝ k} (hη : IsSmoothForm I 1 η)
    (hψ : IsSmoothForm I 1 ψ) (hcψ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ)) :
    integralTopForm o (η.wedge (mextDeriv ψ)) = (-1 : ℝ) ^ (j + 1) *
      integralTopForm (o.reindex (finCongr (show j + (k + 1) = j + 1 + k by omega)))
        ((mextDeriv η).wedge ψ) := by
  have h₁ : j + 1 + k = j + (k + 1) := by omega
  -- The two terms of the Leibniz rule for `d (η ∧ ψ)`, in degree `j + (k + 1)`.
  set A : RoughForm I M ℝ (j + (k + 1)) :=
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) h₁ ((mextDeriv η).wedge ψ)
  set B : RoughForm I M ℝ (j + (k + 1)) := η.wedge (mextDeriv ψ)
  have hA : IsSmoothForm I 0 A :=
    (isSmoothForm_cast_iff h₁).2 (hη.continuous_mextDeriv.wedge (hψ.of_le (by simp)))
  have hcA : IsCompact (_root_.tsupport (α := E [⋀^Fin (j + (k + 1))]→L[ℝ] ℝ) A) := by
    refine hcψ.of_isClosed_subset (isClosed_tsupport _) ?_
    rw [tsupport_cast h₁]
    exact tsupport_wedge_subset_right _ _
  -- Give the support lemma the model fibre explicitly, as in
  -- `integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary`.
  have hcB : IsCompact (_root_.tsupport (α := E [⋀^Fin (j + (k + 1))]→L[ℝ] ℝ)
      ((-1 : ℝ) ^ j • B)) :=
    hcψ.of_isClosed_subset (isClosed_tsupport _)
      ((_root_.tsupport_smul_subset_right (fun _ : M ↦ (-1 : ℝ) ^ j)
        (show M → E [⋀^Fin (j + (k + 1))]→L[ℝ] ℝ from B)).trans
          ((tsupport_wedge_subset_right _ _).trans (RoughForm.tsupport_mextDeriv_subset ψ)))
  -- The Leibniz rule `d (η ∧ ψ) = dη ∧ ψ + (-1) ^ j η ∧ dψ`.
  have hL : mextDeriv (η.wedge ψ) = A + (-1 : ℝ) ^ j • B := by
    funext x
    ext v
    rw [mextDeriv_wedge (((isSmoothForm_def _ _).1 hη).mdifferentiableAt (by simp))
      (((isSmoothForm_def _ _).1 hψ).mdifferentiableAt (by simp)) v, Pi.add_apply,
      Pi.smul_apply, add_apply, smul_apply, cast_roughForm_apply]
    -- The transport along `j + (k + 1) = j + k + 1` in the second term is the identity.
    rfl
  -- Stokes' theorem for the compactly supported `C¹` form `η ∧ ψ`.
  have hS : integralTopForm o (mextDeriv (η.wedge ψ)) = 0 :=
    integralTopForm_mextDeriv_eq_zero (n := j + k) o (hη.wedge hψ)
      (hcψ.of_isClosed_subset (isClosed_tsupport _) (tsupport_wedge_subset_right _ _))
  rw [hL, integralTopForm_add o hA (((hη.of_le (by simp)).wedge
      hψ.continuous_mextDeriv).smul _) hcA hcB, integralTopForm_smul,
    integralTopForm_cast (by omega) h₁] at hS
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1 : ℝ) ^ j * hS - integralTopForm o B * hsq

end TauCeti
