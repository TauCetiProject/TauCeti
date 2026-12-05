/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# The energy identity for linear symmetric hyperbolic systems

For a linear system `A⁰ ∂ₜu + Σⱼ Aʲ ∂ⱼu + B u` with symmetric principal coefficients, the
quadratic forms `⟪A⁰u, u⟫` and `⟪Aʲu, u⟫` satisfy the pointwise identity

    ∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪L u, u⟫,
    K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ,

where `L u` is the differential expression `LinearSystem.apply` and `⟪v, w⟫ = v ⬝ᵥ w`.

* `LinearSystem.energyMatrix S t x` is the matrix `K`;
* `LinearSystem.energy_identity` is the identity at a point where `A⁰` is differentiable in
  `t`, `Aʲ` is differentiable in `x`, the unknown is differentiable in `t` and in `x`, and
  `A⁰`, `Aʲ` are symmetric;
* `LinearSystem.IsClassicalSolution.energy_identity` is the identity with `L u = F` for a
  classical solution, at a point of the open slab where `A⁰`, `Aʲ` are symmetric and
  differentiable in `(t, x)`.

Symmetry of `Aʲ` is used exactly in `∂ⱼ⟪Aʲu, u⟫ = ⟪(∂ⱼAʲ)u, u⟫ + 2⟪Aʲ∂ⱼu, u⟫`
(`Matrix.IsSymm.fderiv_dotProduct_mulVec_self_apply`).

## References

* F. John, *Partial Differential Equations* (1982), Ch. 5, (3.5a)–(3.5b), p. 164.
-/

public section

open Function Matrix Set

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-- The matrix `K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ` of the energy identity. -/
noncomputable def LinearSystem.energyMatrix (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  matDt S.A0 t x + ∑ j, matDx (S.A j) j t x - S.B t x - (S.B t x)ᵀ

/-- The defining formula of the energy matrix. -/
theorem LinearSystem.energyMatrix_def (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    S.energyMatrix t x = matDt S.A0 t x + ∑ j, matDx (S.A j) j t x - S.B t x - (S.B t x)ᵀ := by
  rw [LinearSystem.energyMatrix]

/-- **The energy identity** at a point:
`∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪L u, u⟫`, where `L u = S.apply u` and
`K = S.energyMatrix`. It needs, at the point, differentiability of `A⁰` in `t`, (Fréchet)
differentiability of `Aʲ` in `x` (in all space directions), differentiability of `u` in `t` and
(Fréchet) in `x`, and symmetry of `A⁰` and `Aʲ`. -/
theorem LinearSystem.energy_identity (S : LinearSystem n N)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA0 : ∀ a b, DifferentiableAt ℝ (fun s ↦ S.A0 s x a b) t)
    (hA : ∀ j a b, DifferentiableAt ℝ (fun y ↦ S.A j t y a b) x)
    (hut : DifferentiableAt ℝ (fun s ↦ u s x) t) (hux : DifferentiableAt ℝ (u t) x)
    (hS0 : (S.A0 t x).IsSymm) (hS : ∀ j, (S.A j t x).IsSymm) :
    deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t +
        ∑ j, fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
      u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ S.apply u t x) := by
  have htime : deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t =
      u t x ⬝ᵥ (matDt S.A0 t x *ᵥ u t x) +
        2 * (u t x ⬝ᵥ (S.A0 t x *ᵥ deriv (fun s ↦ u s x) t)) := by
    refine (Matrix.IsSymm.hasDerivAt_dotProduct_mulVec_self_of_entries
      (M := fun s ↦ S.A0 s x) (u := fun s ↦ u s x) hS0 (fun a b ↦ ?_) hut.hasDerivAt).deriv
    rw [matDt_apply]
    exact (hA0 a b).hasDerivAt
  have hspace (j : Fin n) :
      fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
        u t x ⬝ᵥ (matDx (S.A j) j t x *ᵥ u t x) +
          2 * (u t x ⬝ᵥ (S.A j t x *ᵥ fderiv ℝ (u t) x (EuclideanSpace.single j 1))) := by
    rw [(hS j).fderiv_dotProduct_mulVec_self_apply (hA j) hux]
    congr 3
    ext a b
    rw [matDx_apply, of_apply]
  have hBt : u t x ⬝ᵥ ((S.B t x)ᵀ *ᵥ u t x) = u t x ⬝ᵥ (S.B t x *ᵥ u t x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp only [htime, hspace, Finset.sum_add_distrib, LinearSystem.energyMatrix_def,
    LinearSystem.apply_def, sub_mulVec, add_mulVec, sum_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_sum, hBt, mul_add, Finset.mul_sum]
  ring

/-- **The energy identity for classical solutions.** For a classical solution `u` with source
`F`, at a point `(t, x)` of the open slab `(0, T) × ℝⁿ` where the coefficients `A⁰` and `Aʲ` are
symmetric and differentiable in `(t, x)`,
`∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪F, u⟫`. -/
theorem LinearSystem.IsClassicalSolution.energy_identity {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (hA0 : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
      (t, x))
    (hA : ∀ j, DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      of.symm (S.A j p.1 p.2)) (t, x))
    (hS0 : (S.A0 t x).IsSymm) (hS : ∀ j, (S.A j t x).IsSymm) :
    deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t +
        ∑ j, fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
      u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x) := by
  rw [S.energy_identity (differentiableAt_entry_fst hA0)
    (fun j ↦ differentiableAt_entry_snd (hA j))
    (hu.differentiableAt_time ht x) (hu.differentiableAt_space ht x) hS0 hS, hu.apply_eq ht x]

end TauCeti.SymmetricHyperbolic
