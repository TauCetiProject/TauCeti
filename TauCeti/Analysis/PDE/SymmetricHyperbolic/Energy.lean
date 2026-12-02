/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The energy identity for linear symmetric hyperbolic systems

For a linear system `A⁰ ∂ₜu + Σⱼ Aʲ ∂ⱼu + B u` with symmetric principal coefficients, the
quadratic forms `⟪A⁰u, u⟫` and `⟪Aʲu, u⟫` satisfy the pointwise identity

    ∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪L u, u⟫,
    K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ,

where `L u` is the differential expression `LinearSystem.apply` and `⟪v, w⟫ = v ⬝ᵥ w`.

* `LinearSystem.energyMatrix S t x` is the matrix `K`;
* `LinearSystem.energy_identity` is the identity at a point where the coefficients `A⁰`, `Aʲ`
  and the unknown have the relevant partial derivatives and `A⁰`, `Aʲ` are symmetric;
* `LinearSystem.IsClassicalSolution.energy_identity` is the identity with `L u = F` for a
  classical solution of a symmetric hyperbolic system with differentiable `A⁰`, `Aʲ`, at every
  point of the open slab.

Symmetry of `Aʲ` is used exactly in `∂ⱼ⟪Aʲu, u⟫ = ⟪(∂ⱼAʲ)u, u⟫ + 2⟪Aʲ∂ⱼu, u⟫`
(`fderiv_dotProduct_mulVec_self_apply`).

## References

* F. John, *Partial Differential Equations* (1982), Ch. 5, (3.5a)–(3.5b), p. 164.
-/

public section

open Function Matrix Set

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-- **Directional derivative of a symmetric quadratic form.** If the entries of `M` and the
vector field `u` are differentiable at `x` and `M x` is symmetric, the derivative of
`y ↦ ⟪M y u y, u y⟫` in the direction `d` is `⟪(∂_d M) u, u⟫ + 2⟪M ∂_d u, u⟫`. -/
theorem fderiv_dotProduct_mulVec_self_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : E → Matrix (Fin N) (Fin N) ℝ} {u : E → Fin N → ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) (hu : DifferentiableAt ℝ u x)
    (hS : (M x).IsSymm) (d : E) :
    fderiv ℝ (fun y ↦ u y ⬝ᵥ (M y *ᵥ u y)) x d =
      u x ⬝ᵥ (of (fun a b ↦ fderiv ℝ (fun y ↦ M y a b) x d) *ᵥ u x) +
        2 * (u x ⬝ᵥ (M x *ᵥ fderiv ℝ u x d)) := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hx : x + (0 : ℝ) • d = x := by simp
  have hf : DifferentiableAt ℝ (fun y ↦ u y ⬝ᵥ (M y *ᵥ u y)) x := by
    have hMu : DifferentiableAt ℝ (fun y ↦ M y *ᵥ u y) x := differentiableAt_mulVec hM hu
    simp only [dotProduct]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.1 hu i).mul (differentiableAt_pi.1 hMu i)
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hx.symm
  have hS' : (M (x + (0 : ℝ) • d)).IsSymm := by rwa [hx]
  have h2 := Matrix.IsSymm.hasDerivAt_dotProduct_mulVec_self_of_entries
    (M := fun r : ℝ ↦ M (x + r • d)) (u := fun r : ℝ ↦ u (x + r • d))
    (M' := of fun a b ↦ fderiv ℝ (fun y ↦ M y a b) x d) hS'
    (fun a b ↦ (hM a b).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hx.symm)
    (hu.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hx.symm)
  rw [hx] at h2
  exact h1.unique h2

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
`K = S.energyMatrix`. It needs the time derivative of `A⁰` and the `xⱼ`-derivative of `Aʲ` at the
point, the partial derivatives of `u`, and symmetry of `A⁰` and `Aʲ` at the point. -/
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
    rw [fderiv_dotProduct_mulVec_self_apply (hA j) hux (hS j)]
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
`F` of a symmetric hyperbolic system whose coefficients `A⁰` and `Aʲ` are differentiable in
`(t, x)`, at every point of the open slab `(0, T) × ℝⁿ`,
`∂ₜ⟪A⁰u, u⟫ + Σⱼ ∂ⱼ⟪Aʲu, u⟫ = ⟪K u, u⟫ + 2⟪F, u⟫`. -/
theorem LinearSystem.IsClassicalSolution.energy_identity {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T lowerBound t : ℝ}
    (hu : S.IsClassicalSolution F T u) (hS : S.IsSymmetricHyperbolic lowerBound)
    (hA0 : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      of.symm (S.A j p.1 p.2))
    (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) t +
        ∑ j, fderiv ℝ (fun y ↦ u t y ⬝ᵥ (S.A j t y *ᵥ u t y)) x (EuclideanSpace.single j 1) =
      u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x) := by
  have hentry {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
      (hM : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2))
      (a b : Fin N) : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 a b :=
    fun p ↦ differentiableAt_pi.1 (differentiableAt_pi.1 (hM p) a) b
  have htime {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
      (hM : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2))
      (a b : Fin N) : DifferentiableAt ℝ (fun s ↦ M s x a b) t := by
    have hg : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t := by fun_prop
    exact ((hentry hM a b) (t, x)).comp t hg
  have hspace {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
      (hM : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2))
      (a b : Fin N) : DifferentiableAt ℝ (fun y ↦ M t y a b) x := by
    have hg : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) x := by fun_prop
    exact ((hentry hM a b) (t, x)).comp x hg
  obtain ⟨-, hco⟩ := (S.isSymmetricHyperbolic_iff lowerBound).mp hS
  rw [S.energy_identity (htime hA0) (fun j ↦ hspace (hA j)) (hu.differentiableAt_time ht x)
    (hu.differentiableAt_space ht x) (hco t x).1 (hco t x).2.1, hu.apply_eq ht x]

end TauCeti.SymmetricHyperbolic
