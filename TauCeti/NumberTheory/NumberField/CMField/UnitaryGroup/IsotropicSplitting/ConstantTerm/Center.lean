/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ConstantTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact

/-!
# The constant term along an isotropic splitting through the centre of the radical

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, with `x₀` the
adelic frame of `V₀`. The constant term of `f` along `D` is an iterated mean over the elements
`n(x₀⁻¹ c, b)` of the unipotent radical. For a continuous function `f` left invariant under the
rational points, the inner mean, over `b`, is the Fourier coefficient of `f` at `0` along the centre
of the radical (`TauCeti.IsotropicSplitting.centerCoeff`), so the constant term is the mean over `c`
of that coefficient.

## Main results

* `TauCeti.GlobalNumberFields.quotientMean_comp_algebraMap_smul`: the mean over
  `M_{ι × κ}(𝔸) / M_{ι × κ}(E)` is unchanged by scaling by a nonzero element of `E`.
* `TauCeti.IsotropicSplitting.quotientMean_apply_adelicUnipotent_mul_eq_centerCoeff_zero`: the mean
  over `b` of `f(n(c, b) g)` is the coefficient of `f` at `0` along the centre, at `n(c, 0) g`.
* `TauCeti.IsotropicSplitting.constantTerm_eq_quotientMean_centerCoeff_zero`: the constant term as a
  mean of these coefficients.

## Attribution

Adapted from the splitting of the mean over the radical into a mean over its centre and a mean over
the quotient, in `New.Exchange.constTermAt_eq_integral` and
`New.Exchange.integral_thetaIntegral_lineRadical` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the radical is that of an isotropic line and the
function is a theta kernel; here the splitting and the function are general.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {ι κ : Type*}

/-- **Scaling the mean over rational adelic matrices.** For `e ∈ E` nonzero and a continuous
function `F` on `M_{ι × κ}(𝔸)` invariant under the rational matrices, the mean over
`M_{ι × κ}(𝔸) / M_{ι × κ}(E)` of `M ↦ F(e M)` is the mean of `F`. -/
theorem quotientMean_comp_algebraMap_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : E} (he : e ≠ 0) {F : Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E] → X}
    (hF : ∀ M, ∀ r ∈ principalMatrixProdSubgroup E ι κ, F (M + r) = F M) (hc : Continuous F) :
    ((principalMatrixProdSubgroup E ι κ).quotientMean fun M ↦
        F (algebraMap E (InfiniteAdeleRing E) e • M.1, algebraMap E 𝔸ᶠ[E] e • M.2)) =
      (principalMatrixProdSubgroup E ι κ).quotientMean F := by
  -- Scaling by `e` is a continuous additive automorphism preserving the rational matrices.
  let π : (Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E]) →+
      Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E] :=
    (DistribSMul.toAddMonoidHom _ (algebraMap E (InfiniteAdeleRing E) e)).prodMap
      (DistribSMul.toAddMonoidHom _ (algebraMap E 𝔸ᶠ[E] e))
  have hπ (M : Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E]) :
      π M = (algebraMap E (InfiniteAdeleRing E) e • M.1, algebraMap E 𝔸ᶠ[E] e • M.2) := rfl
  have hcont : Continuous π := by
    simp only [funext hπ]
    fun_prop
  have hle : principalMatrixProdSubgroup E ι κ ≤ (principalMatrixProdSubgroup E ι κ).comap π :=
    fun M hM ↦ by
      obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hM
      refine (mem_principalMatrixProdSubgroup E).mpr ⟨e • q, ?_⟩
      rw [hπ]
      refine Prod.ext ?_ ?_ <;> ext <;> simp
  have hsurj : Function.Surjective (QuotientAddGroup.map _ _ π hle) := by
    refine QuotientAddGroup.map_surjective_of_surjective _ _ _
      (QuotientAddGroup.mk_surjective.comp fun M ↦ ?_) hle
    refine ⟨(algebraMap E (InfiniteAdeleRing E) e⁻¹ • M.1, algebraMap E 𝔸ᶠ[E] e⁻¹ • M.2), ?_⟩
    simp only [hπ, smul_smul, ← map_mul, mul_inv_cancel₀ he, map_one, one_smul]
  exact AddSubgroup.quotientMean_comp_of_surjective _ _ hcont hle hsurj hF hc

end GlobalNumberFields

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {j : Eˣ} (hj : star (j : E) = -j)

/-- **The mean over the centre in the coordinates of the radical.** For a continuous function `f`
left invariant under the rational points, the mean over `b ∈ M_p(𝔸) / M_p(E)` of `f(n(c, b) g)` is
the Fourier coefficient of `f` at `0` along the centre, at `n(c, 0) g`. -/
theorem quotientMean_apply_adelicUnipotent_mul_eq_centerCoeff_zero {f : adelicUnitaryGroup E s → ℂ}
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    ((GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
        f (D.adelicUnipotent hj c b * g)) = D.centerCoeff 0 f (D.adelicUnipotent hj c 0 * g) := by
  -- `z_D(M) n(c, 0) = n(c, -2 j M)`, and scaling by `-2 j` does not change the mean over `M`.
  rw [centerCoeff_zero, ← GlobalNumberFields.quotientMean_comp_algebraMap_smul
    (neg_ne_zero.2 (mul_ne_zero two_ne_zero j.ne_zero))
    (F := fun b ↦ f (D.adelicUnipotent hj c b * g))
    (fun b r hr ↦ D.apply_adelicUnipotent_add_mul hj hΓ c b hr g)
    (hf.comp (((D.continuous_adelicUnipotent hj).comp (continuous_const.prodMk continuous_id)).mul
      continuous_const))]
  congr with M
  rw [← mul_assoc, D.adelicCenter_eq_adelicUnipotent_smul hj, adelicUnipotent_mul_adelicUnipotent]
  simp

/-- **The constant term through the centre.** For a continuous function `f` left invariant under
the rational points, the constant term along `D` at `m(a, g₀)` is the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of the Fourier coefficient of `f` at `0` along the centre, at
`n(x₀⁻¹ c, 0) m(a, g₀)`. -/
theorem constantTerm_eq_quotientMean_centerCoeff_zero {f : adelicUnitaryGroup E s → ℂ}
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj f x =
      (GlobalNumberFields.principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
        D.centerCoeff 0 f (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 * D.adelicLevi x) := by
  simp only [constantTerm_def,
    D.quotientMean_apply_adelicUnipotent_mul_eq_centerCoeff_zero hj hΓ hf]

end IsotropicSplitting

end TauCeti
