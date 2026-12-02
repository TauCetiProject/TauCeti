/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Prod.Metric
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Hamiltonian vector fields of split Hamiltonians on a direct sum

On the Euclidean direct sum `WithLp 2 (V × W)` of two finite-dimensional symplectic vector spaces,
with the direct-sum form `ω₁ ⊕ ω₂` (`TauCeti.SymplecticForm.prodL2`), a *split* Hamiltonian
`(v, w) ↦ K₁ v + K₂ w` generates the direct sum of the two Hamiltonian vector fields:

`X_{K₁ ⊕ K₂}(v, w) = (X_{K₁}(v), X_{K₂}(w))`

(`TauCeti.SymplecticForm.hamiltonianVectorField_prodL2`), and so its derivative is the block sum of
the derivatives of the two fields
(`TauCeti.SymplecticForm.fderiv_hamiltonianVectorField_prodL2`). These are the linear-algebra
inputs for splitting linearized Floer operators of split Floer data into their blocks.

## References

* D. McDuff and D. Salamon, *Introduction to symplectic topology*, 3rd ed., Oxford Graduate Texts
  in Mathematics, 2017, Section 1.1, on Hamiltonian vector fields and product symplectic forms.
-/

public section

open Filter Topology

namespace TauCeti.SymplecticForm

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The Hamiltonian vector field of a split Hamiltonian** `(v, w) ↦ K₁ v + K₂ w` for the
direct-sum form `ω₁ ⊕ ω₂` on `WithLp 2 (V × W)` is `(X_{K₁}(v), X_{K₂}(w))`, at a point where
both Hamiltonians are differentiable. -/
theorem hamiltonianVectorField_prodL2 (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {K₁ : V → ℝ} {K₂ : W → ℝ} {p : WithLp 2 (V × W)} (hK₁ : DifferentiableAt ℝ K₁ p.fst)
    (hK₂ : DifferentiableAt ℝ K₂ p.snd) :
    (ω₁.prodL2 ω₂).hamiltonianVectorField (fun q ↦ K₁ q.fst + K₂ q.snd) p =
      WithLp.toLp 2 (ω₁.hamiltonianVectorField K₁ p.fst, ω₂.hamiltonianVectorField K₂ p.snd) := by
  have hd : HasFDerivAt (fun q : WithLp 2 (V × W) ↦ K₁ q.fst + K₂ q.snd)
      ((fderiv ℝ K₁ p.fst).comp (WithLp.fstL 2 ℝ V W) +
        (fderiv ℝ K₂ p.snd).comp (WithLp.sndL 2 ℝ V W)) p :=
    (hK₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ V W).hasFDerivAt).add
      (hK₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ V W).hasFDerivAt)
  refine ((eq_hamiltonianVectorField_iff _ _ _ _).2 fun v ↦ ?_).symm
  simp [hd.fderiv]

/-- **The derivative of the Hamiltonian vector field of a split Hamiltonian** is the block sum of
the derivatives of the Hamiltonian vector fields of its two summands, at a point near which both
Hamiltonians are `C²`. -/
theorem fderiv_hamiltonianVectorField_prodL2 (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {K₁ : V → ℝ} {K₂ : W → ℝ} {p : WithLp 2 (V × W)} (hK₁ : ContDiffAt ℝ 2 K₁ p.fst)
    (hK₂ : ContDiffAt ℝ 2 K₂ p.snd) :
    fderiv ℝ ((ω₁.prodL2 ω₂).hamiltonianVectorField fun q ↦ K₁ q.fst + K₂ q.snd) p =
      (fderiv ℝ (ω₁.hamiltonianVectorField K₁) p.fst).withLpProdMap 2
        (fderiv ℝ (ω₂.hamiltonianVectorField K₂) p.snd) := by
  -- Near `p` both Hamiltonians are differentiable, so the field is the pair of the two fields.
  have hev : ((ω₁.prodL2 ω₂).hamiltonianVectorField fun q ↦ K₁ q.fst + K₂ q.snd) =ᶠ[𝓝 p]
      fun q ↦ WithLp.toLp 2
        (ω₁.hamiltonianVectorField K₁ q.fst, ω₂.hamiltonianVectorField K₂ q.snd) := by
    have h₁ := (WithLp.fstL 2 ℝ V W).continuous.continuousAt.eventually
      (hK₁.eventually (by simp))
    have h₂ := (WithLp.sndL 2 ℝ V W).continuous.continuousAt.eventually
      (hK₂.eventually (by simp))
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    exact hamiltonianVectorField_prodL2 ω₁ ω₂ (hq₁.differentiableAt (by norm_num))
      (hq₂.differentiableAt (by norm_num))
  -- Each field is the inverse contraction applied to a `C¹` derivative, so it is differentiable.
  have hX₁ : DifferentiableAt ℝ (ω₁.hamiltonianVectorField K₁) p.fst := by
    have hfun : ω₁.hamiltonianVectorField K₁ = fun x ↦ _ :=
      funext (ω₁.hamiltonianVectorField_def K₁)
    rw [hfun]
    exact (ω₁.toBilinForm.toContinuousBilinearMap.inverse.contDiff.contDiffAt.comp _
      (hK₁.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hX₂ : DifferentiableAt ℝ (ω₂.hamiltonianVectorField K₂) p.snd := by
    have hfun : ω₂.hamiltonianVectorField K₂ = fun x ↦ _ :=
      funext (ω₂.hamiltonianVectorField_def K₂)
    rw [hfun]
    exact (ω₂.toBilinForm.toContinuousBilinearMap.inverse.contDiff.contDiffAt.comp _
      (hK₂.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hd := ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.hasFDerivAt.comp p
    ((hX₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ V W).hasFDerivAt).prodMk
      (hX₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ V W).hasFDerivAt)))
  rw [hev.fderiv_eq]
  exact hd.fderiv.trans (by ext v; simp)

end TauCeti.SymplecticForm
