/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Translation
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap

import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Examples: the sign of the canonical form of `T*ℝ`

The cotangent bundle `T*ℝ = TauCeti.CotangentBundle 𝓘(ℝ) ℝ` of the line carries the Liouville form
`λ = TauCeti.CotangentBundle.liouvilleForm` and the canonical symplectic form
`ω = dλ = TauCeti.CotangentBundle.symplecticForm`. Write `p = z(1)` for the momentum of a covector
`z` (`momentum`), and `∂_q = (1, 0)`, `∂_p = (0, 1)` for the coordinate vectors of the tangent
space at `z`, read in the preferred chart at `z` (`partialQ`, `partialP`). These examples test the
sign conventions of `ω` and of Hamiltonian vector fields, `ι_{X_H} ω = -dH`, on the bundle itself.

* **`λ = p dq` and `ω = dp ∧ dq`.** The Liouville form is `λ(v) = p δq`
  (`liouvilleForm_apply_line`), and `ω(∂_p, ∂_q) = 1`
  (`eval₂_symplecticForm_partialP_partialQ`), so `ω(∂_q, ∂_p) = -1`
  (`eval₂_symplecticForm_partialQ_partialP`). This is `dλ(∂_p, ∂_q) = 1`
  (`mextDeriv_liouvilleForm_partialP_partialQ`).
* **The translations of the line.** The action of `ℝ` on itself by translations lifts to `T*ℝ`.
  The moment map of the lifted action pairs its generator `1` with `p`
  (`momentMap_translationGenerator`): its Hamiltonian is `H = p`. The constant field `∂_q`
  satisfies `ι_{∂_q} ω = -dp` (`isHamiltonianVectorField_momentum`), so by nondegeneracy of `ω`
  the lifted field is `∂_q` (`fundamentalVectorField_translationGenerator`): the flow of the
  momentum translates the position, as Hamilton's equation `q' = ∂H/∂p` requires. Both sides of
  `ι_{∂_q} ω = -dH` evaluate on `∂_p` to `-1`, whereas for `-ω = dq ∧ dp` the left side is `1`:
  `∂_q` is not the Hamiltonian vector field of `p` for the opposite form
  (`not_isHamiltonianVectorField_neg_symplecticForm_momentum`).
* **Symplecticity does not single out the canonical form.** The form `2 dp ∧ dq = 2 ω` is
  symplectic (`isSymplectic_two_smul_symplecticForm`), but it takes the value `-2` on `(∂_q, ∂_p)`
  (`eval₂_two_smul_symplecticForm_partialQ_partialP`) while `-dp(∂_p) = -1`, so `∂_q` is not the
  Hamiltonian vector field of `p` for it
  (`not_isHamiltonianVectorField_two_smul_symplecticForm_momentum`), and it fails the chart
  identity `TauCeti.CotangentBundle.inChartAt_symplecticForm_apply` of `ω`
  (`not_forall_inChartAt_two_smul_symplecticForm_apply`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 2.2–2.3 (the tautological and canonical forms) and 22 (moment maps of
  cotangent lifts).
* C. Wendl, *Signs (or how to annoy a symplectic topologist)*, 2015, for the sign conventions.
-/

public section

noncomputable section

open Bundle Set TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCanonicalForm

/-- The momentum `p = z(1)` of a covector `z` on the line. -/
def momentum (z : CotangentBundle 𝓘(ℝ) ℝ) : ℝ :=
  z.snd (1 : ℝ)

/-- The momentum of `z` is the value of `z` on the unit vector. -/
@[simp]
theorem momentum_apply (z : CotangentBundle 𝓘(ℝ) ℝ) : momentum z = z.snd (1 : ℝ) :=
  (rfl)

/-- The position direction `∂_q` of the tangent space of `T*ℝ` at a covector `z`, read in the
preferred chart at `z`. -/
def partialQ (z : CotangentBundle 𝓘(ℝ) ℝ) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z :=
  ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))

/-- The momentum direction `∂_p` of the tangent space of `T*ℝ` at a covector `z`, read in the
preferred chart at `z`. -/
def partialP (z : CotangentBundle 𝓘(ℝ) ℝ) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z :=
  ((0 : ℝ), (1 : ℝ →L[ℝ] ℝ))

/-- In the preferred chart, `∂_q` is the pair `(1, 0)`. -/
theorem partialQ_eq (z : CotangentBundle 𝓘(ℝ) ℝ) :
    partialQ z = ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) :=
  (rfl)

/-- In the preferred chart, `∂_p` is the pair `(0, 1)`. -/
theorem partialP_eq (z : CotangentBundle 𝓘(ℝ) ℝ) :
    partialP z = ((0 : ℝ), (1 : ℝ →L[ℝ] ℝ)) :=
  (rfl)

/-- The position component of `∂_q` is `1`. -/
@[simp]
theorem partialQ_fst (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialQ z).1 = 1 :=
  (rfl)

/-- The momentum component of `∂_q` is `0`. -/
@[simp]
theorem partialQ_snd (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialQ z).2 = 0 :=
  (rfl)

/-- The position component of `∂_p` is `0`. -/
@[simp]
theorem partialP_fst (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialP z).1 = 0 :=
  (rfl)

/-- The momentum component of `∂_p` is the identity covector `1`. -/
@[simp]
theorem partialP_snd (z : CotangentBundle 𝓘(ℝ) ℝ) : (partialP z).2 = 1 :=
  (rfl)

/-- **`λ = p dq`.** The Liouville form of `T*ℝ` evaluates a tangent vector `(δq, δp)` at a
covector of momentum `p` to `p δq`. -/
theorem liouvilleForm_apply_line (z : CotangentBundle 𝓘(ℝ) ℝ)
    (v : Fin 1 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z) :
    (liouvilleForm 𝓘(ℝ) ℝ).val z v = momentum z * (v 0).1 := by
  rw [liouvilleForm_apply, mfderiv_proj_apply, momentum_apply]
  -- A covector `p` on the line is multiplication by `p 1`.
  exact (Dual.apply_one_mul_eq z.snd.toLinearMap ((v 0).1)).symm

/-- **`ω(∂_p, ∂_q) = 1`.** The canonical symplectic form of `T*ℝ` is `dp ∧ dq`. -/
theorem eval₂_symplecticForm_partialP_partialQ (z : CotangentBundle 𝓘(ℝ) ℝ) :
    SmoothBundleForm.eval₂ (symplecticForm 𝓘(ℝ) ℝ) z (partialP z) (partialQ z) = 1 := by
  rw [eval₂_symplecticForm, partialQ_eq, partialP_eq, strongDualCotangentSymplecticForm_real_dp_dq]

/-- `ω(∂_q, ∂_p) = -1`, by antisymmetry. -/
theorem eval₂_symplecticForm_partialQ_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    SmoothBundleForm.eval₂ (symplecticForm 𝓘(ℝ) ℝ) z (partialQ z) (partialP z) = -1 := by
  rw [eval₂_symplecticForm, partialQ_eq, partialP_eq]
  simp [strongDualCotangentSymplecticForm_apply]

/-- **`ω = dλ`.** The exterior derivative of the Liouville form takes the value `1` on
`(∂_p, ∂_q)`. -/
theorem mextDeriv_liouvilleForm_partialP_partialQ (z : CotangentBundle 𝓘(ℝ) ℝ) :
    mextDeriv (liouvilleForm 𝓘(ℝ) ℝ).val z ![partialP z, partialQ z] = 1 := by
  rw [mextDeriv_liouvilleForm, ← SmoothBundleForm.eval₂_apply,
    eval₂_symplecticForm_partialP_partialQ]

/-- The differential of the momentum `p` reads off the momentum component of a tangent vector:
`dp(δq, δp) = δp(1)`. -/
theorem mvfderiv_momentum (z : CotangentBundle 𝓘(ℝ) ℝ) (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) momentum z v = v.2 1 := by
  -- In the global coordinates `T*ℝ ≃ ℝ × ℝ`, `(q, p) ↦ (q, p 1)`, the momentum is the second
  -- coordinate.
  have h : momentum = Prod.snd ∘ lineDiffeomorph ℝ := by
    ext z
    rw [momentum_apply, Function.comp_apply, lineDiffeomorph_apply]
  have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) z :=
    ((lineDiffeomorph ℝ).mdifferentiable (by simp)) z
  rw [h, mvfderiv_comp_apply_of_differentiableAt differentiableAt_snd hd v, fderiv_snd]
  exact congrArg Prod.snd (mfderiv_lineDiffeomorph_apply (𝕜 := ℝ) z v)

/-- `dp(∂_p) = 1`. -/
theorem mvfderiv_momentum_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) momentum z (partialP z) = 1 :=
  (mvfderiv_momentum z _).trans (by rw [partialP_snd, one_apply_eq_self])

/-- **`ι_{∂_q} ω = -dp`.** The constant field `∂_q` is the Hamiltonian vector field of the
momentum `p` for the canonical symplectic form of `T*ℝ`. -/
theorem isHamiltonianVectorField_momentum :
    (symplecticForm 𝓘(ℝ) ℝ).IsHamiltonianVectorField momentum partialQ := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun z v ↦ ?_
  rw [eval₂_symplecticForm, partialQ_eq, mvfderiv_momentum z v]
  -- `ω((1, 0), (δq, δp)) = -δp(1)`.
  exact (strongDualCotangentSymplecticForm_apply ((1 : ℝ), (0 : StrongDual ℝ ℝ))
    (v : ℝ × StrongDual ℝ ℝ)).trans (by simp)

/-- **For the opposite form the sign of `∂_q` flips.** For the form `-ω = dq ∧ dp`, the field
`∂_q` is not the Hamiltonian vector field of `p`: on `∂_p` the contraction `-ω(∂_q, ∂_p)` is `1`,
whereas `-dp(∂_p) = -1`. -/
theorem not_isHamiltonianVectorField_neg_symplecticForm_momentum :
    ¬ (-symplecticForm 𝓘(ℝ) ℝ).IsHamiltonianVectorField momentum partialQ := by
  intro h
  have h₁ := SmoothTwoForm.isHamiltonianVectorField_iff.1 h ⟨0, 0⟩ (partialP _)
  rw [SmoothBundleForm.eval₂_neg, eval₂_symplecticForm_partialQ_partialP,
    mvfderiv_momentum_partialP] at h₁
  norm_num at h₁

/-- The generator `1` of the Lie algebra of the translation group `Multiplicative ℝ` of the line.
-/
def translationGenerator : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ) :=
  (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ)).symm 1

/-- The generator of the translations of the line is `1`, read in the model space. -/
@[simp]
theorem tangentSpaceCastModel_translationGenerator :
    tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ) translationGenerator = 1 :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- **The Hamiltonian of the lifted translations is the momentum.** The moment map of the
cotangent lift of the translations of the line pairs their generator with `p`. -/
theorem momentMap_translationGenerator (z : CotangentBundle 𝓘(ℝ) ℝ) :
    momentMap 𝓘(ℝ) (Multiplicative ℝ) z translationGenerator = momentum z := by
  rw [momentMap_apply, fundamentalVectorField_multiplicative,
    tangentSpaceCastModel_translationGenerator, momentum_apply]

/-- **The lifted translation field is `∂_q`.** The fundamental vector field of the cotangent lift
of the translations of the line is the constant field `∂_q` of `T*ℝ`: both are Hamiltonian vector
fields of the momentum for the nondegenerate form `ω`. -/
theorem fundamentalVectorField_translationGenerator :
    fundamentalVectorField (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (M := CotangentBundle 𝓘(ℝ) ℝ)
      translationGenerator = partialQ := by
  have h := (isEquivariantMomentMap_momentMap (IG := 𝓘(ℝ)) (G := Multiplicative ℝ)
    (I := 𝓘(ℝ)) (M := ℝ)).isHamiltonianVectorField translationGenerator
  simp only [momentMap_translationGenerator, InfinitesimalAction.fundamental_apply] at h
  exact h.unique isSymplectic_symplecticForm.isNondegenerate isHamiltonianVectorField_momentum

/-- The form `2 dp ∧ dq = 2 ω` on `T*ℝ` is symplectic. -/
theorem isSymplectic_two_smul_symplecticForm :
    ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ).IsSymplectic :=
  isSymplectic_symplecticForm.smul 2 two_ne_zero

/-- The form `2 dp ∧ dq` takes the value `-2` on `(∂_q, ∂_p)`. -/
theorem eval₂_two_smul_symplecticForm_partialQ_partialP (z : CotangentBundle 𝓘(ℝ) ℝ) :
    SmoothBundleForm.eval₂ ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ) z (partialQ z) (partialP z) =
      -2 := by
  rw [SmoothForm.eval₂_smul, eval₂_symplecticForm_partialQ_partialP, smul_eq_mul, mul_neg_one]

/-- For the symplectic form `2 dp ∧ dq`, the field `∂_q` is not the Hamiltonian vector field of
the momentum: `2 dp ∧ dq (∂_q, ∂_p) = -2`, whereas `-dp(∂_p) = -1`. -/
theorem not_isHamiltonianVectorField_two_smul_symplecticForm_momentum :
    ¬ ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ).IsHamiltonianVectorField momentum partialQ := by
  intro h
  have h₁ := SmoothTwoForm.isHamiltonianVectorField_iff.1 h ⟨0, 0⟩ (partialP _)
  rw [eval₂_two_smul_symplecticForm_partialQ_partialP, mvfderiv_momentum_partialP] at h₁
  norm_num at h₁

/-- **`2 dp ∧ dq` fails the chart identity of the canonical form.** The symplectic form
`2 dp ∧ dq` is not the linear form `TauCeti.strongDualCotangentSymplecticForm` in every preferred
chart of `T*ℝ`, unlike the canonical form
(`TauCeti.CotangentBundle.inChartAt_symplecticForm_apply`). -/
theorem not_forall_inChartAt_two_smul_symplecticForm_apply :
    ¬ ∀ (z₀ : CotangentBundle 𝓘(ℝ) ℝ) (w : ℝ × (ℝ →L[ℝ] ℝ)),
      w ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z₀).target →
      ∀ v : Fin 2 → ℝ × (ℝ →L[ℝ] ℝ),
        RoughForm.inChartAt ((2 : ℝ) • symplecticForm 𝓘(ℝ) ℝ).val z₀ w v =
          strongDualCotangentSymplecticForm (v 0) (v 1) := by
  intro h
  set z₀ : CotangentBundle 𝓘(ℝ) ℝ := ⟨0, 0⟩
  -- At the centre of the chart at `z₀` the chart expression is the form itself.
  have h₁ := h z₀ _ (mem_extChartAt_target z₀) ![partialQ z₀, partialP z₀]
  rw [RoughForm.inChartAt_extChartAt_self] at h₁
  have h₂ := eval₂_two_smul_symplecticForm_partialQ_partialP z₀
  rw [SmoothBundleForm.eval₂_apply] at h₂
  -- The linear form takes the value `-1` on `(∂_q, ∂_p) = ((1, 0), (0, 1))`.
  have h₃ : strongDualCotangentSymplecticForm (V := ℝ) (![partialQ z₀, partialP z₀] 0)
      (![partialQ z₀, partialP z₀] 1) = -1 := by
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, partialQ_eq,
      partialP_eq]
    simp [strongDualCotangentSymplecticForm_apply]
  have h₄ : (-2 : ℝ) = -1 := (h₂.symm.trans h₁).trans h₃
  norm_num at h₄

end TauCeti.Examples.CotangentCanonicalForm
