/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Matrix.ContDiff

/-!
# The difference of two solutions of a quasilinear symmetric hyperbolic system

Let `U₁` and `U₂` be classical solutions of `A⁰(U) ∂ₜU + Σᵢ Aⁱ(U) ∂ᵢU = F(U)` with values in a
compact set `K` of admissible states. Their difference `W = U₁ - U₂` solves the linear system with
the coefficients of `U₁`, up to an error of size `|W|`:

    |A⁰(U₁) ∂ₜW + Σᵢ Aⁱ(U₁) ∂ᵢW| ≤ C |W|,

where `C` depends only on the system, on `K` and on a bound for the first derivatives of `U₂`.
This holds because `A^μ` and `F` are Lipschitz on compact sets of states. It is the input of the
energy estimate for `W` which proves local uniqueness.

The proof compares the values at `U₁` and `U₂` of the *residual*
`A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ) - F(u)` of a state `u` and a spacetime derivative `T`, for the
same `T = ∂U₂`.

## Main declarations

* `TauCeti.QuasilinearSystem.exists_norm_principalPart_sub_le`: the difference bound.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
-/

public section

open Set Matrix Metric
open scoped ContDiff Matrix.Norms.Elementwise

namespace TauCeti.QuasilinearSystem

variable {n N : ℕ} (Q : QuasilinearSystem n N)

/-- The left side `A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ)` of the system at a state `u`, for a
spacetime derivative `T`. -/
noncomputable def principalPart (u : EuclideanSpace ℝ (Fin N))
    (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Q.timeCoefficient u *ᵥ (T (1, 0)).ofLp +
    ∑ i, Q.spaceCoefficient i u *ᵥ (T (0, EuclideanSpace.single i 1)).ofLp)

/-- The components of the principal part of the system. -/
theorem ofLp_principalPart (u : EuclideanSpace ℝ (Fin N))
    (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    (Q.principalPart u T).ofLp = Q.timeCoefficient u *ᵥ (T (1, 0)).ofLp +
      ∑ i, Q.spaceCoefficient i u *ᵥ (T (0, EuclideanSpace.single i 1)).ofLp := (rfl)

/-- The principal part of a difference of spacetime derivatives. -/
theorem principalPart_sub (u : EuclideanSpace ℝ (Fin N))
    (T T' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Q.principalPart u (T - T') = Q.principalPart u T - Q.principalPart u T' := by
  refine WithLp.ofLp_injective 2 ?_
  simp only [ofLp_principalPart, WithLp.ofLp_sub, _root_.sub_apply, mulVec_sub,
    Finset.sum_sub_distrib]
  abel

/-- The system says that the principal part of the derivative is the source. -/
theorem IsClassicalSolution.principalPart_eq {Q : QuasilinearSystem n N}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (h : Q.IsClassicalSolution D U) {z : ℝ × EuclideanSpace ℝ (Fin n)} (hz : z ∈ D) :
    Q.principalPart (U z) (fderivWithin ℝ U D z) = Q.source (U z) :=
  WithLp.ofLp_injective 2 (h.equation z hz)

/-- The principal part is smooth in the state and the spacetime derivative. -/
theorem contDiffOn_principalPart :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin N) ×
      ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        Q.principalPart p.1 p.2) (Q.domain ×ˢ univ) := by
  have hT (y : ℝ × EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin N) ×
        ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦ (p.2 y).ofLp) :=
    (PiLp.contDiff_ofLp (p := 2)).comp (contDiff_snd.clm_apply contDiff_const)
  refine (PiLp.contDiff_toLp (p := 2)).comp_contDiffOn (ContDiffOn.add ?_
    (ContDiffOn.sum fun i _ ↦ ?_))
  · exact (Q.contDiffOn_timeCoefficient.comp contDiffOn_fst fun _ h ↦
      (mem_prod.1 h).1).matrix_mulVec (hT _).contDiffOn
  · exact ((Q.contDiffOn_spaceCoefficient i).comp contDiffOn_fst fun _ h ↦
      (mem_prod.1 h).1).matrix_mulVec (hT _).contDiffOn

/-- On a compact set of admissible states, for spacetime derivatives bounded by `L`, the residual
`A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ) - F(u)` is Lipschitz in the state, uniformly in `T`. -/
theorem exists_lipschitzOnWith_principalPart_sub_source {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKQ : K ⊆ Q.domain) (L : ℝ) :
    ∃ C, ∀ T ∈ closedBall (0 : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) L,
      LipschitzOnWith C (fun u ↦ Q.principalPart u T - Q.source u) K := by
  have hopen : IsOpen (Q.domain ×ˢ (univ : Set
      ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)))) :=
    Q.isOpen_domain.prod isOpen_univ
  have hsmooth := Q.contDiffOn_principalPart.sub
    (Q.contDiffOn_source.comp contDiffOn_fst fun _ h ↦ h.1)
  have hloc : LocallyLipschitzOn (Q.domain ×ˢ univ)
      (fun p : EuclideanSpace ℝ (Fin N) ×
        ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
          Q.principalPart p.1 p.2 - Q.source p.1) := fun p hp ↦ by
    obtain ⟨C, t, ht, hC⟩ := ((hsmooth.contDiffAt (hopen.mem_nhds hp)).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨C, hC⟩ := (hloc.mono (prod_mono hKQ (subset_univ _))).exists_lipschitzOnWith_of_compact
    (hK.prod (isCompact_closedBall 0 L))
  refine ⟨C, fun T hT ↦ ?_⟩
  have h := hC.comp (LipschitzWith.prodMk_right T).lipschitzOnWith fun u (hu : u ∈ K) ↦
    (⟨hu, hT⟩ : (u, T) ∈ K ×ˢ closedBall _ L)
  rwa [mul_one] at h

/-- **The difference bound.** For a compact set `K` of admissible states and `L`, there is a
constant `C` such that for all classical solutions `U₁`, `U₂` on a set `D` with values in `K`, at
every point of `D` where the derivative of `U₂` is bounded by `L`, the difference `W = U₁ - U₂`
satisfies `|A⁰(U₁) ∂ₜW + Σᵢ Aⁱ(U₁) ∂ᵢW| ≤ C |W|`. -/
theorem exists_norm_principalPart_sub_le {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKQ : K ⊆ Q.domain) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
      {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)},
      Q.IsClassicalSolution D U₁ → Q.IsClassicalSolution D U₂ → MapsTo U₁ D K → MapsTo U₂ D K →
        ∀ z ∈ D, ‖fderivWithin ℝ U₂ D z‖ ≤ L →
          ‖Q.principalPart (U₁ z) (fderivWithin ℝ (fun r ↦ U₁ r - U₂ r) D z)‖ ≤
            C * ‖U₁ z - U₂ z‖ := by
  obtain ⟨C, hC⟩ := Q.exists_lipschitzOnWith_principalPart_sub_source hK hKQ L
  refine ⟨C, C.coe_nonneg, fun {D U₁ U₂} h₁ h₂ hK₁ hK₂ z hz hL ↦ ?_⟩
  have hd := fderivWithin_fun_sub (h₁.uniqueDiffOn z hz)
    (h₁.contDiffOn_state.differentiableOn one_ne_zero z hz)
    (h₂.contDiffOn_state.differentiableOn one_ne_zero z hz)
  -- Both solutions satisfy the system, so only the change of the coefficients remains.
  have key : Q.principalPart (U₁ z) (fderivWithin ℝ (fun r ↦ U₁ r - U₂ r) D z) =
      (Q.principalPart (U₂ z) (fderivWithin ℝ U₂ D z) - Q.source (U₂ z)) -
        (Q.principalPart (U₁ z) (fderivWithin ℝ U₂ D z) - Q.source (U₁ z)) := by
    rw [hd, principalPart_sub, h₁.principalPart_eq hz, h₂.principalPart_eq hz]
    abel
  rw [key, norm_sub_rev (U₁ z)]
  exact (hC _ (mem_closedBall_zero_iff.2 hL)).norm_sub_le (hK₂ hz) (hK₁ hz)

end TauCeti.QuasilinearSystem
