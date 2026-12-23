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
`n(x₀⁻¹ c, b)` of the unipotent radical. For a function `f` left invariant under the rational
points, the inner mean, over `b`, is the Fourier coefficient of `f` at `0` along the centre
of the radical (`TauCeti.IsotropicSplitting.centerCoeff`), so the constant term is the mean over `c`
of that coefficient.

## Main results

* `TauCeti.IsotropicSplitting.quotientMean_apply_adelicUnipotent_mul_eq_centerCoeff_zero`: the mean
  over `b` of `f(n(c, b) g)` is the coefficient of `f` at `0` along the centre, at `n(c, 0) g`.
* `TauCeti.IsotropicSplitting.constantTerm_eq_quotientMean_centerCoeff_zero`: the constant term as a
  mean of these coefficients.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {j : Eˣ} (hj : star (j : E) = -j)

omit [IsCMField E] [Fintype p] [DecidableEq p] in
/-- Scaling by a nonzero `a : E` preserves the mean over `M_p(𝔸) / M_p(E)`. -/
private theorem quotientMean_smul_of_ne_zero {a : E} (ha : a ≠ 0)
    {F : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] → ℂ}
    (hF : ∀ M, ∀ N ∈ GlobalNumberFields.principalMatrixProdSubgroup E p p, F (M + N) = F M) :
    ((GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun M ↦
        F (algebraMap E (InfiniteAdeleRing E) a • M.1, algebraMap E 𝔸ᶠ[E] a • M.2)) =
      (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean F := by
  have hsmul (b : E) (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
      b • M = (algebraMap E (InfiniteAdeleRing E) b • M.1, algebraMap E 𝔸ᶠ[E] b • M.2) :=
    Prod.ext (IsScalarTower.algebraMap_smul (InfiniteAdeleRing E) _ M.1).symm
      (IsScalarTower.algebraMap_smul 𝔸ᶠ[E] _ M.2).symm
  have hcont (b : E) :
      Continuous fun M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] ↦ b • M := by
    simp only [hsmul]
    fun_prop
  have hmem (b : E) {N} (hN : N ∈ GlobalNumberFields.principalMatrixProdSubgroup E p p) :
      b • N ∈ GlobalNumberFields.principalMatrixProdSubgroup E p p := by
    obtain ⟨q, rfl⟩ := (GlobalNumberFields.mem_principalMatrixProdSubgroup E).mp hN
    refine (GlobalNumberFields.mem_principalMatrixProdSubgroup E).mpr ⟨b • q, ?_⟩
    rw [hsmul]
    refine Prod.ext ?_ ?_ <;> ext <;> simp
  -- `M ↦ a M` is an automorphism of `M_p(𝔸)` preserving `M_p(E)`
  let e : (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ≃ₜ+ _ :=
    { (LinearEquiv.smulOfNeZero E _ a ha).toAddEquiv with
      continuous_toFun := hcont a
      continuous_invFun := hcont a⁻¹ }
  -- `LinearEquiv.smulOfNeZero` is multiplication by the unit `a`
  have he_apply (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) : e M = a • M := rfl
  have he : (GlobalNumberFields.principalMatrixProdSubgroup E p p).map (e : _ →+ _) =
      GlobalNumberFields.principalMatrixProdSubgroup E p p := by
    refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun N hN ↦ hmem a hN)
      fun N hN ↦ ⟨a⁻¹ • N, hmem _ hN, ?_⟩
    rw [AddMonoidHom.coe_ofClass, he_apply, smul_inv_smul₀ ha]
  rw [← AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ e he hF]
  simp only [he_apply, hsmul]

/-- **The mean over the centre in the coordinates of the radical.** For a function `f` left
invariant under the rational points, the mean over `b ∈ M_p(𝔸) / M_p(E)` of `f(n(c, b) g)` is the
Fourier coefficient of `f` at `0` along the centre, at `n(c, 0) g`. -/
theorem quotientMean_apply_adelicUnipotent_mul_eq_centerCoeff_zero {f : adelicUnitaryGroup E s → ℂ}
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    ((GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
        f (D.adelicUnipotent hj c b * g)) = D.centerCoeff 0 f (D.adelicUnipotent hj c 0 * g) := by
  -- `z_D(M) n(c, 0) = n(c, -2 j M)`, and scaling by `-2 j` preserves the mean over `b`
  rw [centerCoeff_zero, ← quotientMean_smul_of_ne_zero
    (neg_ne_zero.2 (mul_ne_zero two_ne_zero j.ne_zero))
    (F := fun b ↦ f (D.adelicUnipotent hj c b * g))
    (fun b r hr ↦ D.apply_adelicUnipotent_add_mul hj hΓ c b hr g)]
  congr with M
  rw [← mul_assoc, D.adelicCenter_eq_adelicUnipotent_smul hj, adelicUnipotent_mul_adelicUnipotent]
  simp

/-- **The constant term through the centre.** For a function `f` left invariant under the rational
points, the constant term along `D` at `m(a, g₀)` is the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of the Fourier coefficient of `f` at `0` along the centre, at
`n(x₀⁻¹ c, 0) m(a, g₀)`. -/
theorem constantTerm_eq_quotientMean_centerCoeff_zero {f : adelicUnitaryGroup E s → ℂ}
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj f x =
      (GlobalNumberFields.principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
        D.centerCoeff 0 f (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 * D.adelicLevi x) := by
  simp only [constantTerm_def,
    D.quotientMean_apply_adelicUnipotent_mul_eq_centerCoeff_zero hj hΓ]

end IsotropicSplitting

end TauCeti
