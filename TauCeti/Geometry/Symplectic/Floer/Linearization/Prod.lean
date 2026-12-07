/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Prod.Hamiltonian
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The linearized Floer operator of split Floer data

Let `(V₁, ω₁)` and `(V₂, ω₂)` be finite-dimensional symplectic inner product spaces, and let
`(J₁, K_{s,1}, K_{t,1})` and `(J₂, K_{s,2}, K_{t,2})` be Floer data on them, with maps
`u₁ : ℝ × ℝ → V₁` and `u₂ : ℝ × ℝ → V₂`. On the Euclidean direct sum `WithLp 2 (V₁ × V₂)` with
the direct-sum form `ω₁ ⊕ ω₂` (`TauCeti.SymplecticForm.prodL2`), the *split* Floer data are the
block-sum structures `J(z, p) = J₁(z, p₁) ⊕ J₂(z, p₂)` and the split Hamiltonians
`K(z, p) = K₁(z, p₁) + K₂(z, p₂)`, along the map `u = (u₁, u₂)`. This file proves that the
zeroth-order part of the linearized Floer operator of split data is the block sum of the
zeroth-order parts of the two factors
(`TauCeti.SymplecticForm.floerLinearizationCoeff_prodL2`), at a point where the data and the maps
are regular enough for every derivative in it to be the derivative of the factors. So the
linearized Floer operator of split data is the direct sum of the linearized operators of the
factors.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, Section 3.1, on the linearized operator, and Appendix C.1, on the
  direct-sum property of the index of real Cauchy–Riemann operators.
-/

public section

open Filter Topology

namespace TauCeti.SymplecticForm

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]

/-- **The zeroth-order part of the linearized Floer operator of split data is the block sum.**
For the direct-sum form `ω₁ ⊕ ω₂` on `WithLp 2 (V₁ × V₂)`, the block-sum structures
`J₁ ⊕ J₂`, the split Hamiltonians `K₁ + K₂` and the map `u = (u₁, u₂)`, the zeroth-order part of
the linearized Floer operator at `z` is the block sum of those of the two factors, when at `z` the
maps `uᵢ` and the structures `Jᵢ(z, ·)` at `uᵢ(z)` are differentiable and the Hamiltonians
`K_{s,i}(z, ·)`, `K_{t,i}(z, ·)` are `C²` near `uᵢ(z)`. -/
theorem floerLinearizationCoeff_prodL2 (ω₁ : SymplecticForm V₁) (ω₂ : SymplecticForm V₂)
    {J₁ : ℝ × ℝ → V₁ → V₁ →L[ℝ] V₁} {J₂ : ℝ × ℝ → V₂ → V₂ →L[ℝ] V₂}
    {Ks₁ Kt₁ : ℝ × ℝ → V₁ → ℝ} {Ks₂ Kt₂ : ℝ × ℝ → V₂ → ℝ} {u₁ : ℝ × ℝ → V₁}
    {u₂ : ℝ × ℝ → V₂} {z : ℝ × ℝ} (hJ₁ : DifferentiableAt ℝ (J₁ z) (u₁ z))
    (hJ₂ : DifferentiableAt ℝ (J₂ z) (u₂ z)) (hKs₁ : ContDiffAt ℝ 2 (Ks₁ z) (u₁ z))
    (hKs₂ : ContDiffAt ℝ 2 (Ks₂ z) (u₂ z)) (hKt₁ : ContDiffAt ℝ 2 (Kt₁ z) (u₁ z))
    (hKt₂ : ContDiffAt ℝ 2 (Kt₂ z) (u₂ z)) (hu₁ : DifferentiableAt ℝ u₁ z)
    (hu₂ : DifferentiableAt ℝ u₂ z) :
    (ω₁.prodL2 ω₂).floerLinearizationCoeff (fun z p ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
        (fun z p ↦ Ks₁ z p.fst + Ks₂ z p.snd) (fun z p ↦ Kt₁ z p.fst + Kt₂ z p.snd)
        (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z)) z =
      (ω₁.floerLinearizationCoeff J₁ Ks₁ Kt₁ u₁ z).withLpProdMap 2
        (ω₂.floerLinearizationCoeff J₂ Ks₂ Kt₂ u₂ z) := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂
  -- The block sum `(A, B) ↦ A ⊕ B` of operators is continuous linear.
  set Φ : (V₁ →L[ℝ] V₁) × (V₂ →L[ℝ] V₂) →L[ℝ]
      (WithLp 2 (V₁ × V₂) →L[ℝ] WithLp 2 (V₁ × V₂)) :=
    (e.symm.arrowCongr e.symm : (V₁ × V₂ →L[ℝ] V₁ × V₂) ≃L[ℝ] _).toContinuousLinearMap ∘L
      ContinuousLinearMap.prodMapL ℝ V₁ V₁ V₂ V₂ with hΦ
  have hJfun : (fun p : WithLp 2 (V₁ × V₂) ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd)) =
      fun p ↦ Φ (J₁ z p.fst, J₂ z p.snd) :=
    funext fun p ↦ ContinuousLinearMap.ext fun x ↦ by simp [hΦ, e, Prod.map]
  have hJ : HasFDerivAt (fun p : WithLp 2 (V₁ × V₂) ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
      (Φ ∘L ((fderiv ℝ (J₁ z) (u₁ z)).comp (WithLp.fstL 2 ℝ V₁ V₂)).prod
        ((fderiv ℝ (J₂ z) (u₂ z)).comp (WithLp.sndL 2 ℝ V₁ V₂))) (WithLp.toLp 2 (u₁ z, u₂ z)) := by
    rw [hJfun]
    set p : WithLp 2 (V₁ × V₂) := WithLp.toLp 2 (u₁ z, u₂ z)
    exact Φ.hasFDerivAt.comp _
      ((hJ₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ V₁ V₂).hasFDerivAt).prodMk
        (hJ₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ V₁ V₂).hasFDerivAt))
  have hu : HasFDerivAt (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z))
      ((e.symm : V₁ × V₂ →L[ℝ] WithLp 2 (V₁ × V₂)) ∘L
        (fderiv ℝ u₁ z).prod (fderiv ℝ u₂ z)) z :=
    e.symm.hasFDerivAt.comp z (hu₁.hasFDerivAt.prodMk hu₂.hasFDerivAt)
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [floerLinearizationCoeff_apply, hJ.fderiv, hu.fderiv,
    fderiv_hamiltonianVectorField_prodL2 ω₁ ω₂ hKs₁ hKs₂,
    fderiv_hamiltonianVectorField_prodL2 ω₁ ω₂ hKt₁ hKt₂,
    hamiltonianVectorField_prodL2 ω₁ ω₂ (hKt₁.differentiableAt (by norm_num))
      (hKt₂.differentiableAt (by norm_num))]
  simp [hΦ, e, floerLinearizationCoeff_apply, WithLp.ext_iff]

end TauCeti.SymplecticForm
