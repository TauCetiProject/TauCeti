/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic

/-!
# The pullback of a form along the motion of a Hamiltonian diffeotopy

Let `σ` be a two-form on a manifold `M` and let `φ_t`, `t ∈ [0, 1]`, be a smooth diffeotopy of
`M` through diffeomorphisms preserving `σ`, with motion `Φ (x, t) = φ_t x` on the cylinder
`M × [0, 1]` and a Hamiltonian `F` read along the motion (`TauCeti.Diffeotopy.HasHamiltonian`):
`σ_{φ_t x}(∂ₜ φ_t x, dφ_t v) = -d(F_t)_x(v)`. This file computes the whole pullback `Φ^* σ`. A
tangent vector of the cylinder at `(x, t)` is `u = (v, a ∂ₜ)`, a spatial vector `v` plus a
multiple of the unit time vector, and

`(Φ^* σ)(u, u') = σ(v, v') + b d(F_t)(v) - a d(F_t)(v')`

for `u = (v, a ∂ₜ)` and `u' = (v', b ∂ₜ)`
(`TauCeti.Diffeotopy.HasHamiltonian.eval₂_mpullback_cylinderMap`). On two spatial vectors this is
`σ`, because `φ_t` preserves `σ`; on `∂ₜ` and a spatial vector it is the defining identity of the
Hamiltonian; and `σ(∂ₜ φ_t x, ∂ₜ φ_t x) = 0`. The right side is the value of
`pr^* σ + d(F dt)`, by the formula `d(F dt) = dF ∧ dt` (`TauCeti.mextDeriv_smulTimeForm_apply`),
in which the time derivative of `F` cancels: the motion of a Hamiltonian diffeotopy changes `σ`
by the exact form `d(F dt)`. Reading the motion along time reparametrizations, this is how the
fibre forms of the mapping tori of isotopic monodromies are compared.

## Main results

* `TauCeti.Diffeotopy.HasHamiltonian.eval₂_mpullback_cylinderMap`: the pullback of `σ` along the
  motion, on two tangent vectors of the cylinder.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (Hamiltonian isotopies and the flux).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {σ : SmoothForm J M ℝ 2} {Φ : Diffeotopy J ∞ M} {F : M × unitInterval → ℝ}

/-- **The pullback of `σ` along the motion of a Hamiltonian diffeotopy.** If every `φ_t` preserves
`σ` and `F` is a Hamiltonian of `φ_t`, read along the motion `Φ (x, t) = φ_t x`, then on tangent
vectors `u = (v, a ∂ₜ)` and `u' = (v', b ∂ₜ)` of the cylinder at `(x, t)`, where `a` and `b` are
the time components of `u` and `u'` read in `ℝ`,

`(Φ^* σ)(u, u') = σ(v, v') + (b d(F_t)(v) - a d(F_t)(v'))`. -/
theorem HasHamiltonian.eval₂_mpullback_cylinderMap (h : Φ.HasHamiltonian σ F)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) (p : M × unitInterval)
    (u u' : TangentSpace (J.prod (𝓡∂ 1)) p) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ) p u u' =
      SmoothBundleForm.eval₂ σ p.1 u.1 u'.1 +
        (mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 u'.2 *
            mvfderiv (J.prod (𝓡∂ 1)) F p (u.1, (0 : EuclideanSpace ℝ (Fin 1))) -
          mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 u.2 *
            mvfderiv (J.prod (𝓡∂ 1)) F p (u'.1, (0 : EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨x, t⟩ := p
  rw [SmoothForm.eval₂_mpullback]
  set D := mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (x, t)
  -- On two spatial vectors the pullback is `σ`, because `φ_t` preserves `σ`.
  have hss : ∀ v v' : E, SmoothBundleForm.eval₂ σ (Φ.cylinderMap (x, t))
      (D (v, (0 : EuclideanSpace ℝ (Fin 1)))) (D (v', (0 : EuclideanSpace ℝ (Fin 1)))) =
        SmoothBundleForm.eval₂ σ x v v' := fun v v' ↦ by
    rw [show D (v, (0 : EuclideanSpace ℝ (Fin 1))) = mfderiv J J (Φ.timeSlice t) x v from
        Φ.mfderiv_cylinderMap_inl (by simp) (x, t) v,
      show D (v', (0 : EuclideanSpace ℝ (Fin 1))) = mfderiv J J (Φ.timeSlice t) x v' from
        Φ.mfderiv_cylinderMap_inl (by simp) (x, t) v']
    exact (SmoothForm.eval₂_congr_basePoint σ (y := Φ.timeSlice t x)
      ((Φ.cylinderMap_apply (x, t)).trans (Φ.timeSlice_apply t x).symm) _ _).trans
      (SmoothForm.eval₂_mfderiv_of_mem_diffeomorphStabilizer (hΦσ t) x v v')
  -- On `∂ₜ` and a spatial vector it is the spatial derivative of `F`.
  have hts : ∀ v : E, SmoothBundleForm.eval₂ σ (Φ.cylinderMap (x, t))
      (D ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))) (D (v, (0 : EuclideanSpace ℝ (Fin 1)))) =
        -mvfderiv (J.prod (𝓡∂ 1)) F (x, t) (v, (0 : EuclideanSpace ℝ (Fin 1))) := fun v ↦ by
    rw [SmoothBundleForm.eval₂_apply]
    exact (mpullback_apply_pair _ _ _ _ _).symm.trans (h.mpullback_cylinderMap_apply (x, t) v)
  have hst : ∀ v : E, SmoothBundleForm.eval₂ σ (Φ.cylinderMap (x, t))
      (D (v, (0 : EuclideanSpace ℝ (Fin 1)))) (D ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))) =
        mvfderiv (J.prod (𝓡∂ 1)) F (x, t) (v, (0 : EuclideanSpace ℝ (Fin 1))) := fun v ↦ by
    rw [SmoothBundleForm.eval₂_swap, hts, neg_neg]
  rw [D.apply_eq_apply_add_smul_apply_one_Icc u, D.apply_eq_apply_add_smul_apply_one_Icc u']
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, hss, hts, hst, smul_eq_mul, mul_zero]
  ring

end Diffeotopy

end TauCeti
