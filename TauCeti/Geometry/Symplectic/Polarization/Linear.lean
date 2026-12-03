/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Polarization.Observable
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.AffineAlong
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Observables of a linear polarization

Let `(V, ω)` be a finite-dimensional symplectic vector space and `L` a Lagrangian subspace. Taken
at every point, `L` is a real polarization of the constant form `ω`
(`TauCeti.SymplecticForm.isRealPolarization_const`). This file determines its observables, the
functions `f` whose Hamiltonian vector fields preserve it
(`TauCeti.SmoothTwoForm.PreservesDistribution`).

* **The observables are the functions whose second derivative vanishes on `L`**
  (`TauCeti.SymplecticForm.IsLagrangian.preservesDistribution_constSmooth_iff`): for a vector field
  `Y` tangent to `L`, `[X_f, Y](x) = dY(x) X_f(x) - dX_f(x) Y(x)`, whose first term lies in `L`,
  and `dX_f(x) v` lies in `L = L^ω` exactly when `ω(dX_f(x) v, w) = f''(x) v w`
  (`TauCeti.SymplecticForm.apply_fderiv_hamiltonianVectorField`) vanishes for every `w ∈ L`.
  For a `C²` function this says that `f` is affine along `L`, that is
  `f (x + v) = f x + f'(x) v` for `v ∈ L`
  (`TauCeti.SymplecticForm.IsLagrangian.preservesDistribution_constSmooth_iff_add`).
* **Vertical polarization of a cotangent space.** On `V × V*` with its canonical form
  `ω((q, α), (q', β)) = β(q) - α(q')` and the vertical polarization `{0} × V*`, a `C^n` function,
  `n ≥ 2`, is an observable exactly when it is affine in the momenta,
  `f(q, α) = α(v(q)) + u(q)` for a `C^n` vector field `v` and a `C^n` function `u` on `V`
  (`TauCeti.preservesDistribution_strongDualCotangentFiber_iff`). In particular the square
  `(α(b))²` of a nonzero momentum coordinate, on the line twice the kinetic energy `p²/2` of a
  particle of unit mass, is not an observable
  (`TauCeti.not_preservesDistribution_strongDualCotangentFiber_sq`).

## References

* M. Schottenloher, *Geometric Quantization*, lecture notes, version 15.6, Section 9.
* N. M. J. Woodhouse, *Geometric Quantization*, 2nd ed., Oxford, 1992, Section 5.7.
-/

public section

open VectorField
open scoped ContDiff Manifold

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {L : Submodule ℝ V}

namespace IsLagrangian

/-- For a Lagrangian `L`, the derivative of a Hamiltonian vector field maps `v` into `L` exactly
when the second derivative of the Hamiltonian vanishes on `v` and `L`. -/
private theorem fderiv_hamiltonianVectorField_apply_mem_iff (hL : ω₀.IsLagrangian L) (f : V → ℝ)
    (x v : V) : fderiv ℝ (ω₀.hamiltonianVectorField f) x v ∈ L ↔
      ∀ w ∈ L, fderiv ℝ (fderiv ℝ f) x v w = 0 := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
  · simp_rw [← ω₀.apply_fderiv_hamiltonianVectorField hd]
    refine ⟨fun h w hw ↦ hL.symplecticForm_apply_eq_zero h hw, fun h ↦ ?_⟩
    exact isCoisotropic_iff.1 hL.isCoisotropic _ (mem_orthogonal_iff'.2 h)
  · -- Otherwise both derivatives vanish: `df = ω♭ ∘ X_f`, so `X_f` is not differentiable at `x`.
    have hX : ¬ DifferentiableAt ℝ (ω₀.hamiltonianVectorField f) x := fun h ↦ hd <| by
      have hdf : fderiv ℝ f = fun y ↦
          ω₀.toBilinForm.toContinuousBilinearMap (ω₀.hamiltonianVectorField f y) :=
        funext fun y ↦ ContinuousLinearMap.ext fun w ↦ by
          rw [LinearMap.toContinuousBilinearMap_apply]
          exact (ω₀.apply_hamiltonianVectorField f y w).symm
      rw [hdf]
      exact ω₀.toBilinForm.toContinuousBilinearMap.differentiableAt.comp x h
    simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hX]

/-- **The observables of a constant Lagrangian polarization.** For a Lagrangian subspace `L` of a
finite-dimensional symplectic vector space, taken at every point, the Hamiltonian vector field of
`f` preserves `L` exactly when the second derivative of `f` vanishes on `L × L` everywhere. -/
theorem preservesDistribution_constSmooth_iff (hL : ω₀.IsLagrangian L) {f : V → ℝ} :
    ω₀.constSmooth.PreservesDistribution (fun _ ↦ L) f ↔
      ∀ x, ∀ v ∈ L, ∀ w ∈ L, fderiv ℝ (fderiv ℝ f) x v w = 0 := by
  constructor
  · -- Test against the constant vector field `v`, whose bracket with `X_f` is `-dX_f(x) v`.
    intro h x v hv
    have hbr := SmoothTwoForm.preservesDistribution_iff.1 h isOpen_univ (Y := fun _ ↦ v)
      (contMDiff_tangentBundle_mk_const v).contMDiffOn (fun _ _ ↦ hv) x trivial
    rw [hamiltonianVectorField_constSmooth] at hbr
    have hbr' : -fderiv ℝ (ω₀.hamiltonianVectorField f) x v ∈ L :=
      mlieBracket_const_right_model_space (𝕜 := ℝ) (ω₀.hamiltonianVectorField f) v x ▸ hbr
    exact (fderiv_hamiltonianVectorField_apply_mem_iff hL f x v).1 (neg_mem_iff.1 hbr')
  · -- The bracket `[X_f, Y](x) = dY(x) X_f(x) - dX_f(x) Y(x)`: as `Y` is tangent to `L` near `x`,
    -- its derivative takes values in `L`.
    refine fun h ↦ SmoothTwoForm.preservesDistribution_iff.2 fun U hU Y _ hY x hx ↦ ?_
    rw [hamiltonianVectorField_constSmooth]
    have hbr : mlieBracket 𝓘(ℝ, V) (ω₀.hamiltonianVectorField f) Y x =
        fderiv ℝ Y x (ω₀.hamiltonianVectorField f x) -
          fderiv ℝ (ω₀.hamiltonianVectorField f) x (Y x) :=
      (congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ)) x).trans (congrFun lieBracket_eq x)
    refine hbr ▸ L.sub_mem (fderiv_apply_mem_of_eventually_sub_mem L.isClosed_of_finiteDimensional
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ L.sub_mem (hY y hy) (hY x hx)) _) ?_
    exact (fderiv_hamiltonianVectorField_apply_mem_iff hL f x (Y x)).2 (h x _ (hY x hx))

/-- **The observables of a constant Lagrangian polarization are the functions affine along it.**
For a Lagrangian subspace `L` of a finite-dimensional symplectic vector space and a `C²` function
`f`, the Hamiltonian vector field of `f` preserves `L`, taken at every point, exactly when
`f (x + v) = f x + f'(x) v` for every `x` and every `v ∈ L`. -/
theorem preservesDistribution_constSmooth_iff_add (hL : ω₀.IsLagrangian L) {f : V → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ω₀.constSmooth.PreservesDistribution (fun _ ↦ L) f ↔
      ∀ x, ∀ v ∈ L, f (x + v) = f x + fderiv ℝ f x v := by
  rw [hL.preservesDistribution_constSmooth_iff, forall_fderiv_fderiv_apply_eq_zero_iff_add hf]

end IsLagrangian

end SymplecticForm

/-! ### The vertical polarization of a cotangent space -/

section Cotangent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : V × StrongDual ℝ V → ℝ}

/-- The observables of the vertical polarization of `V × V*` are the functions affine along the
fibres: `f(q, α + β) = f(q, α) + f'(q, α)(0, β)`. -/
private theorem preservesDistribution_strongDualCotangentFiber_iff_add (hf : ContDiff ℝ 2 f) :
    strongDualCotangentSymplecticForm.constSmooth.PreservesDistribution
        (fun _ ↦ strongDualCotangentFiber (V := V)) f ↔
      ∀ q α β, f (q, α + β) = f (q, α) + fderiv ℝ f (q, α) (0, β) := by
  rw [isLagrangian_strongDualCotangentFiber.preservesDistribution_constSmooth_iff_add hf]
  refine ⟨fun h q α β ↦ by simpa using h (q, α) (0, β) (by simp), fun h x z hz ↦ ?_⟩
  obtain ⟨q, α⟩ := x
  obtain ⟨z₁, β⟩ := z
  obtain rfl : z₁ = 0 := by simpa using hz
  simpa using h q α β

/-- **The observables of the vertical polarization of a cotangent space are the functions affine
in the momenta.** On `V × V*` with its canonical symplectic form
`ω((q, α), (q', β)) = β(q) - α(q')`, a `C^n` function `f`, `n ≥ 2`, has Hamiltonian vector
field preserving the vertical polarization `{0} × V*` exactly when `f(q, α) = α(v(q)) + u(q)` for
a `C^n` vector field `v` and a `C^n` function `u` on `V`. -/
theorem preservesDistribution_strongDualCotangentFiber_iff {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : 2 ≤ n) :
    strongDualCotangentSymplecticForm.constSmooth.PreservesDistribution
        (fun _ ↦ strongDualCotangentFiber (V := V)) f ↔
      ∃ u : V → ℝ, ∃ v : V → V, ContDiff ℝ n u ∧ ContDiff ℝ n v ∧
        ∀ q (α : StrongDual ℝ V), f (q, α) = α (v q) + u q := by
  rw [preservesDistribution_strongDualCotangentFiber_iff_add (hf.of_le hn)]
  constructor
  · intro h
    -- The momentum part of `f` at `q` is the linear functional `α ↦ f(q, α) - f(q, 0)` on `V*`,
    -- evaluation at a unique vector `v(q)` of `V`.
    let Φ := inclusionInDoubleDualEquiv ℝ V
    let ψ : V → StrongDual ℝ (StrongDual ℝ V) := fun q ↦
      fderiv ℝ f (q, 0) ∘L ContinuousLinearMap.inr ℝ V (StrongDual ℝ V)
    have hψ (q : V) (α : StrongDual ℝ V) : ψ q α = f (q, α) - f (q, 0) := by
      simpa [ψ, eq_sub_iff_add_eq, add_comm] using (h q 0 α).symm
    have hΦ (q : V) (α : StrongDual ℝ V) : α (Φ.symm (ψ q)) = ψ q α := by
      conv_rhs => rw [← Φ.apply_symm_apply (ψ q)]
      simp [Φ]
    refine ⟨fun q ↦ f (q, 0), fun q ↦ Φ.symm (ψ q), ?_, ?_, fun q α ↦ ?_⟩
    · exact hf.comp (contDiff_id.prodMk contDiff_const)
    · refine Φ.symm.contDiff.comp ((contDiff_clm_apply_iff (f := ψ)).2 fun α ↦ ?_)
      simp_rw [hψ]
      exact (hf.comp (contDiff_id.prodMk contDiff_const)).sub
        (hf.comp (contDiff_id.prodMk contDiff_const))
    · rw [hΦ, hψ, sub_add_cancel]
  · rintro ⟨u, v, -, -, hfuv⟩ q α β
    have hfd : DifferentiableAt ℝ f (q, α) := ((hf.of_le hn).differentiable (by simp)) _
    -- Along the vertical line through `(q, α)`, `f` is affine with slope `β(v(q))`.
    rw [hfd.fderiv_apply_eq_of_add_smul (d := (0, β)) (y := β (v q))
      (Filter.Eventually.of_forall fun s ↦ by simp [hfuv, add_right_comm])]
    simp [hfuv, add_right_comm]

/-- **The square of a momentum coordinate is not an observable of the vertical polarization.**
For a nonzero vector `b`, the function `(q, α) ↦ α(b)²` on `V × V*` does not preserve the vertical
polarization `{0} × V*`; on the line it is twice the kinetic energy `p²/2` of a particle of unit
mass. -/
theorem not_preservesDistribution_strongDualCotangentFiber_sq {b : V} (hb : b ≠ 0) :
    ¬ strongDualCotangentSymplecticForm.constSmooth.PreservesDistribution
        (fun _ ↦ strongDualCotangentFiber (V := V)) (fun x : V × StrongDual ℝ V ↦ x.2 b ^ 2) := by
  have hf : ContDiff ℝ 2 fun x : V × StrongDual ℝ V ↦ x.2 b ^ 2 :=
    ((ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp contDiff_snd).pow 2
  rw [preservesDistribution_strongDualCotangentFiber_iff_add hf]
  intro h
  obtain ⟨α, hα⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hb
  -- Affinity along the fibre over `0` would give `α(b)² = ℓ(α)` and `(-α)(b)² = -ℓ(α)` for the
  -- linear map `ℓ = f'(0, 0)(0, ·)`, so `α(b)² = 0`.
  have h₁ := h 0 0 α
  have h₂ := h 0 0 (-α)
  rw [show ((0 : V), -α) = -((0 : V), α) by simp, map_neg] at h₂
  simp only [zero_add, neg_apply, neg_sq, zero_apply] at h₁ h₂
  exact hα (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

end Cotangent

end TauCeti
