/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Hilbert.Domain
public import TauCeti.NumberTheory.ModularForms.Hilbert.Weight
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.NumberTheory.NumberField.InfinitePlace.Norm

/-!
# The arithmetic slash action for Hilbert modular forms

For a weight vector `k` and its half-differences `m`, the arithmetic slash factor at
a real place is `det(g) ^ (k + m - 1) * denom(g, z) ^ (-k)`. Their product defines
a complex-linear right action on functions on the Hilbert upper half-space.
The action preserves manifold holomorphy. A scalar matrix acts by the signed
field norm raised to `k.top - 2`, even when the scalar is negative at some places.

On products of one-variable functions, the parallel-weight action is the product
of Mathlib's arithmetic slash actions. The normalization follows Dembélé–Voight,
*Explicit methods for Hilbert modular forms*, arXiv:1010.5727v2, §7, equation (7.10).
The cocycle uses Mathlib's `UpperHalfPlane.denom_cocycle`, and the action is
`TauCeti.AutomorphicBundles.slashActionOfAutomorphyFactor` for its inverse.
The one-variable comparison uses `ModularForm.slash_apply`.
-/

public section

open NumberField UpperHalfPlane
open scoped Manifold ModularForm

namespace TauCeti.HilbertModularForm

variable {F : Type*} [Field F] [IsTotallyReal F]
variable [Fintype (InfinitePlace F)] [Nonempty (InfinitePlace F)]

/-- The arithmetic slash factor as a unit-valued automorphy cocycle. -/
noncomputable def automorphyFactor (k : Weight F) :
    AutomorphicBundles.AutomorphyFactor (gl2Pos F) (UpperHalfSpace F) ℂˣ where
  toFun g z := Units.mk0
    (∏ w, (w.realEmbedding (det₀ g) : ℂ) ^ (k.k w + (k.m w : ℤ) - 1) *
      denom (w.toGLReal g.val) (z w) ^ (-k.k w))
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ mul_ne_zero
      (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        ((map_ne_zero w.realEmbedding).mpr (det₀_ne_zero g))))
      (zpow_ne_zero _ (denom_ne_zero _ _)))
  map_one' z := Units.ext (by simp)
  map_mul' g h z := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, det₀_mul, map_mul, Complex.ofReal_mul,
      Subgroup.coe_mul, smul_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [denom_cocycle_σ, σ, ite_eq_left (det_toGLReal_pos h w), ContinuousAlgEquiv.refl_apply,
      mul_zpow, mul_zpow]
    ring

/-- Evaluation of the arithmetic slash factor as a complex number. -/
theorem coe_automorphyFactor_apply (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) :
    (automorphyFactor k g z : ℂ) =
      ∏ w, (w.realEmbedding (det₀ g) : ℂ) ^ (k.k w + (k.m w : ℤ) - 1) *
        denom (w.toGLReal g.val) (z w) ^ (-k.k w) := (rfl)

/-- The arithmetic Hilbert slash uses the general automorphy-factor slash construction.
The inverse cocycle is supplied because that construction inverts the transformation factor. -/
noncomputable instance : SlashAction (Weight F) (gl2Pos F) (UpperHalfSpace F → ℂ) :=
  AutomorphicBundles.slashActionOfAutomorphyFactor fun k ↦ (automorphyFactor k)⁻¹

/-- The weight-`k` arithmetic slash operator on functions, as a complex-linear map. -/
noncomputable def slash (k : Weight F) (g : gl2Pos F) :
    (UpperHalfSpace F → ℂ) →ₗ[ℂ] (UpperHalfSpace F → ℂ) where
  toFun f := f ∣[k] g
  map_add' := SlashAction.add_slash k g
  map_smul' c f := AutomorphicBundles.slashActionOfAutomorphyFactor_map_smul
    (fun k ↦ (automorphyFactor k)⁻¹) k g c f

/-- Evaluation of the arithmetic slash operator. -/
theorem slash_apply (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) : slash k g f z = (automorphyFactor k g z : ℂ) * f (g • z) := by
  simp [slash, AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply, Units.smul_def]

/-- Mathlib's slash notation agrees with the arithmetic Hilbert slash operator. -/
@[simp]
theorem slash_action_eq (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    f ∣[k] g = slash k g f := (rfl)

/-- Slashing by the identity fixes every function. -/
@[simp]
theorem slash_one (k : Weight F) (f : UpperHalfSpace F → ℂ) : slash k 1 f = f :=
  SlashAction.slash_one k f

/-- Slashing successively by `g` and `h` is slashing by `g * h`. -/
theorem slash_mul (k : Weight F) (g h : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    slash k (g * h) f = slash k h (slash k g f) :=
  SlashAction.slash_mul k g h f

/-- Slashing is invertible, with inverse given by the inverse matrix. -/
noncomputable def slashEquiv (k : Weight F) (g : gl2Pos F) :
    (UpperHalfSpace F → ℂ) ≃ₗ[ℂ] (UpperHalfSpace F → ℂ) :=
  LinearEquiv.ofLinearMap (slash k g) (slash k g⁻¹)
    (by ext f z; simp [← slash_mul]) (by ext f z; simp [← slash_mul])

/-- The slash equivalence acts by the slash linear map. -/
@[simp]
theorem slashEquiv_apply (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    slashEquiv k g f = slash k g f := (rfl)

/-- The inverse slash equivalence is the slash by the inverse matrix. -/
@[simp]
theorem slashEquiv_symm (k : Weight F) (g : gl2Pos F) :
    (slashEquiv k g).symm = slashEquiv k g⁻¹ := by
  ext f z
  rfl

/-- The arithmetic factor is holomorphic in the product complex manifold. -/
theorem mdifferentiable_automorphyFactor (k : Weight F) (g : gl2Pos F) :
    MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ)
      (fun z ↦ (automorphyFactor k g z : ℂ)) := by
  simp only [coe_automorphyFactor_apply]
  simpa only [Finset.prod_fn] using MDifferentiable.prod (t := Finset.univ)
    (f := fun w (z : UpperHalfSpace F) ↦
      (w.realEmbedding (det₀ g) : ℂ) ^ (k.k w + (k.m w : ℤ) - 1) *
        denom (w.toGLReal g.val) (z w) ^ (-k.k w)) fun w _ ↦ mdifferentiable_const.mul
    ((mdifferentiable_denom_zpow (w.toGLReal g.val) _).comp (mdifferentiable_apply (i := w)))

/-- The arithmetic slash preserves holomorphy in the product manifold structure. -/
theorem mdifferentiable_slash (k : Weight F) (g : gl2Pos F) {f : UpperHalfSpace F → ℂ}
    (hf : MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ) f) :
    MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ) (slash k g f) := by
  simp only [funext (slash_apply k g f)]
  exact (mdifferentiable_automorphyFactor k g).mul
    (hf.comp (mdifferentiable_const_smul g))

/-- In parallel weight, slashing a product is the product of Mathlib's one-variable slashes. -/
theorem slash_parallel_prod (a : ℤ) (g : gl2Pos F) (f : InfinitePlace F → ℍ → ℂ)
    (z : UpperHalfSpace F) :
    slash (Weight.parallel a) g (fun z ↦ ∏ w, f w (z w)) z =
      ∏ w, (f w ∣[a] w.toGLReal g.val) (z w) := by
  simp only [slash_apply, coe_automorphyFactor_apply, Weight.parallel_k, Weight.m_parallel,
    Nat.cast_zero, add_zero, smul_apply, ModularForm.slash_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [σ, ite_eq_left (det_toGLReal_pos g w), ContinuousAlgEquiv.refl_apply,
    abs_of_pos (det_toGLReal_pos g w), det_toGLReal]
  ring

section Scalars

variable [NumberField F]

/-- A scalar matrix has the constant arithmetic factor given by its signed norm. -/
@[simp]
theorem coe_automorphyFactor_scalar (k : Weight F) (a : Fˣ) (z : UpperHalfSpace F) :
    (automorphyFactor k (scalar F a) z : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k.top - 2) := by
  simp only [coe_automorphyFactor_apply, det₀_scalar, map_pow, Complex.ofReal_pow,
    coe_scalar, Matrix.GeneralLinearGroup.map_scalar, denom_scalar, Units.coe_map,
    MonoidHom.coe_ofClass]
  have hexp (w : InfinitePlace F) :
      2 * (k.k w + (k.m w : ℤ) - 1) + -k.k w = k.top - 2 := by
    have := k.k_add_two_mul_m w
    omega
  have hlocal (w : InfinitePlace F) :
      ((w.realEmbedding (a : F) : ℂ) ^ 2) ^ (k.k w + (k.m w : ℤ) - 1) *
        (w.realEmbedding (a : F) : ℂ) ^ (-k.k w) =
          (w.realEmbedding (a : F) : ℂ) ^ (k.top - 2) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀
      (Complex.ofReal_ne_zero.mpr ((map_ne_zero w.realEmbedding).mpr (Units.ne_zero a)))]
    norm_num only [Nat.cast_ofNat]
    rw [hexp]
  simp_rw [hlocal]
  rw [Finset.prod_zpow, ← Complex.ofReal_prod]
  have hnorm : ∏ w : InfinitePlace F, w.realEmbedding (a : F) =
      (Algebra.norm ℚ (a : F) : ℝ) := by
    -- The action allows an arbitrary Fintype instance on the infinite places.
    convert prod_realEmbedding_eq_norm (a : F)
  rw [hnorm, Complex.ofReal_ratCast]

/-- Scalars act through the signed norm, including on odd weights. -/
@[simp]
theorem slash_scalar (k : Weight F) (a : Fˣ) (f : UpperHalfSpace F → ℂ) :
    slash k (scalar F a) f = (Algebra.norm ℚ (a : F) : ℂ) ^ (k.top - 2) • f := by
  ext z
  simp [slash_apply, coe_automorphyFactor_scalar]

end Scalars

end TauCeti.HilbertModularForm
