/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Multiplier
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.ThetaSeries.BoundedAtCusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic

/-!
# Modular forms of half-integral weight

Let `θ(z) = ∑_{n ∈ ℤ} e(n² z) = jacobiTheta (2 * z)` and let `Γ` be a subgroup of `SL(2, ℤ)`.
A modular form of weight `k + 1/2` on `Γ` is a holomorphic function `f : ℍ → ℂ` with

* `f(γ z) θ(z)^{2k+1} = θ(γ z)^{2k+1} f(z)` for every `γ ∈ Γ` and `z ∈ ℍ`, and
* for every `A = (a b; c d) ∈ SL(2, ℤ)`, the function `z ↦ |f(A z)| / |c z + d|^{(2k+1)/2}` is
  bounded as `Im z → ∞`.

Since `θ` has no zero on `ℍ`, the first condition is Shimura's transformation law
`f(γ z) = j(γ, z)^{2k+1} f(z)` with `j(γ, z) = θ(γ z) / θ(z)` the theta automorphy factor
(`TauCeti.HalfIntegralForm.apply_smul`); for `Γ ≤ Γ₀(4)` it is the classical definition, and the
explicit form of `j` is `TauCeti.thetaAutomorphy_eq_of_mem_Gamma0`. The multiplied-out form needs
no choice of square root, and neither does the second condition, which is holomorphy at every
cusp stated through the absolute value of the automorphy factor `(c z + d)^{1/2}`.

This file defines the carrier `TauCeti.HalfIntegralForm k Γ` of such forms, its complex vector
space structure, restriction to a subgroup, transport along an equality of weights, and the
forms `θ^{2k+1}`. The bound for `θ` at every cusp comes from the even lattice `√2 ℤ²`, whose
theta series is `θ²` and is bounded at every cusp in weight `1`
(`ZLattice.IsEven.isBoundedAtImInfty_thetaSeries_slash`).

## Main definitions

* `TauCeti.HalfIntegralForm.BoundedAtCusps k f`: the cusp condition in weight `k + 1/2`.
* `TauCeti.HalfIntegralForm k Γ`: modular forms of weight `k + 1/2` on `Γ`, a complex vector space.
* `TauCeti.HalfIntegralForm.restrict`: restriction to a subgroup, as a linear map.
* `TauCeti.HalfIntegralForm.mcast`: transport along an equality of weights.
* `TauCeti.HalfIntegralForm.thetaPow k`: the form `θ^{2k+1}` of weight `k + 1/2`.

## Main results

* `TauCeti.HalfIntegralForm.apply_smul`: the law `f(γ z) = j(γ, z)^{2k+1} f(z)`.
* `TauCeti.HalfIntegralForm.boundedAtCusps_jacobiTheta_two_mul`: `θ` satisfies the cusp condition
  in weight `1/2`.
* `TauCeti.HalfIntegralForm.BoundedAtCusps.pow`: the cusp condition in weight `1/2` passes to
  `(2k+1)`-st powers in weight `k + 1/2`.
* `TauCeti.HalfIntegralForm.thetaPow_ne_zero`: `θ^{2k+1} ≠ 0`, so every space
  `HalfIntegralForm k Γ` is nontrivial.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §§1–2.
-/

public section

open Complex Filter UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Pointwise

namespace TauCeti

namespace HalfIntegralForm

/-! ### The cusp condition -/

/-- **Holomorphy at every cusp in weight `k + 1/2`**: for every `A = (a b; c d) ∈ SL(2, ℤ)`,
the function `z ↦ |f(A z)| / |c z + d|^{(2k+1)/2}` is bounded as `Im z → ∞`. -/
def BoundedAtCusps (k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ A : SL(2, ℤ), IsBoundedAtImInfty fun z : ℍ ↦
    ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)

variable {k : ℕ} {f g : ℍ → ℂ}

/-- The defining condition of `TauCeti.HalfIntegralForm.BoundedAtCusps`. -/
theorem boundedAtCusps_iff : BoundedAtCusps k f ↔ ∀ A : SL(2, ℤ), IsBoundedAtImInfty fun z : ℍ ↦
    ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) :=
  (Iff.rfl)

/-- The zero function satisfies the cusp condition. -/
theorem boundedAtCusps_zero : BoundedAtCusps k 0 := fun _ ↦ by
  simp only [Pi.zero_apply, norm_zero, zero_div]
  exact zero_form_isBoundedAtImInfty

/-- The cusp condition is stable under addition. -/
theorem BoundedAtCusps.add (hf : BoundedAtCusps k f) (hg : BoundedAtCusps k g) :
    BoundedAtCusps k (f + g) := fun A ↦ by
  refine (Asymptotics.isBigO_of_le _ fun z ↦ ?_).trans (BoundedAtFilter.add (hf A) (hg A))
  simp only [Pi.add_apply, ← add_div, norm_div, norm_norm]
  gcongr
  exact (norm_add_le _ _).trans (Real.le_norm_self _)

/-- The cusp condition is stable under multiplication by a complex constant. -/
theorem BoundedAtCusps.const_smul (hf : BoundedAtCusps k f) (c : ℂ) :
    BoundedAtCusps k (c • f) := fun A ↦ by
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le' (c := ‖c‖) _ fun z ↦ ?_) (hf A)
  rw [Pi.smul_apply, norm_smul, mul_div_assoc, norm_mul, norm_norm]

/-- The cusp condition is stable under negation. -/
theorem BoundedAtCusps.neg (hf : BoundedAtCusps k f) : BoundedAtCusps k (-f) := by
  simpa using hf.const_smul (-1)

/-- **Odd powers of weight-`1/2` functions.** If `f` satisfies the cusp condition in weight
`1/2`, then `f^{2k+1}` satisfies it in weight `k + 1/2`: the quotient for `f^{2k+1}` is the
`(2k+1)`-st power of the quotient for `f`. -/
theorem BoundedAtCusps.pow (hf : BoundedAtCusps 0 f) (k : ℕ) :
    BoundedAtCusps k (f ^ (2 * k + 1)) := fun A ↦ by
  have hq : (fun z : ℍ ↦ ‖(f ^ (2 * k + 1)) (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)) =
      (fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * (0 : ℕ) + 1 : ℝ) / 2)) ^ (2 * k + 1) := by
    ext z
    have he : ((2 * k + 1 : ℝ) / 2) = (2 * (0 : ℕ) + 1 : ℝ) / 2 * ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [Pi.pow_apply, Pi.pow_apply, norm_pow, he, Real.rpow_mul_natCast (norm_nonneg _), div_pow]
  rw [IsBoundedAtImInfty, hq]
  exact (boundedFilterSubalgebra ℝ atImInfty).pow_mem (hf A) _

/-- The weight-`1` slash of `θ²`, the theta series of `√2 ℤ²`, by `A = (a b; c d)` has norm
`|θ(A z)|² / |c z + d|`. -/
private theorem norm_thetaSeries_sqrt_two_slash (A : SL(2, ℤ)) (z : ℍ) :
    ‖(ZLattice.thetaSeries (√2 • Submodule.span ℤ
        (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) ∣[(1 : ℤ)] A) z‖ =
      ‖jacobiTheta (2 * ((A • z : ℍ) : ℂ))‖ ^ 2 / ‖denom A z‖ := by
  simp [ModularForm.SL_slash_apply, ZLattice.thetaSeries_smul_span_orthonormalBasis _
    (Real.sqrt_ne_zero'.mpr two_pos), div_eq_mul_inv]

/-- **The cusp condition for `θ`.** The function `θ(z) = jacobiTheta (2 * z)` satisfies the cusp
condition in weight `1/2`. Its square `θ²` is the theta series of the even lattice `√2 ℤ²` of rank
`2`, every `SL(2, ℤ)`-slash of which is bounded at infinity in weight `1`. -/
theorem boundedAtCusps_jacobiTheta_two_mul :
    BoundedAtCusps 0 fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) := fun A ↦ by
  have : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩
  obtain ⟨M, y, hM⟩ := isBoundedAtImInfty_iff.mp <|
    ZLattice.IsEven.isBoundedAtImInfty_thetaSeries_slash
      (ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ))
      (k := 1) (by simp) A
  refine isBoundedAtImInfty_iff.mpr ⟨√M, y, fun z hz ↦ Real.abs_le_sqrt ?_⟩
  rw [Nat.cast_zero, mul_zero, zero_add, ← Real.sqrt_eq_rpow]
  simpa [norm_thetaSeries_sqrt_two_slash, div_pow] using hM z hz

end HalfIntegralForm

/-! ### The carrier -/

/-- **Modular forms of weight `k + 1/2` on `Γ`.** A holomorphic function `f : ℍ → ℂ` with the
transformation law `f(γ z) θ(z)^{2k+1} = θ(γ z)^{2k+1} f(z)` for `γ ∈ Γ`, where
`θ(z) = jacobiTheta (2 * z)`, that satisfies the cusp condition
`TauCeti.HalfIntegralForm.BoundedAtCusps k`. The law is equivalent to
`f(γ z) = j(γ, z)^{2k+1} f(z)` for the theta automorphy factor `j = TauCeti.thetaAutomorphy`
(`TauCeti.HalfIntegralForm.apply_smul`); the classical theory takes `Γ ≤ Γ₀(4)`. -/
structure HalfIntegralForm (k : ℕ) (Γ : Subgroup SL(2, ℤ)) where
  /-- The underlying function on the upper half-plane. -/
  toFun : ℍ → ℂ
  holo' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  law' : ∀ γ ∈ Γ, ∀ z : ℍ, toFun (γ • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
    jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) ^ (2 * k + 1) * toFun z
  bdd' : HalfIntegralForm.BoundedAtCusps k toFun

namespace HalfIntegralForm

variable {k : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)}

instance : FunLike (HalfIntegralForm k Γ) ℍ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The underlying function of a form built from its fields. -/
@[simp]
theorem coe_mk (f : ℍ → ℂ) (holo law bdd) :
    ⇑(⟨f, holo, law, bdd⟩ : HalfIntegralForm k Γ) = f :=
  rfl

/-- The `toFun` field is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe (f : HalfIntegralForm k Γ) : f.toFun = ⇑f :=
  rfl

/-- Two forms are equal when their values agree at every point. -/
@[ext]
theorem ext {f g : HalfIntegralForm k Γ} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- A modular form of half-integral weight is holomorphic. -/
theorem holo (f : HalfIntegralForm k Γ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  f.holo'

/-- The multiplied-out transformation law `f(γ z) θ(z)^{2k+1} = θ(γ z)^{2k+1} f(z)`. -/
theorem law (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (z : ℍ) :
    f (γ • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
      jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) ^ (2 * k + 1) * f z :=
  f.law' γ hγ z

/-- A modular form of half-integral weight satisfies the cusp condition. -/
theorem bdd (f : HalfIntegralForm k Γ) : BoundedAtCusps k f :=
  f.bdd'

/-- **The transformation law with the theta automorphy factor**:
`f(γ z) = j(γ, z)^{2k+1} f(z)` for `γ ∈ Γ`, where `j(γ, z) = θ(γ z) / θ(z)`. -/
theorem apply_smul (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (z : ℍ) :
    f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z := by
  have h := f.law hγ z
  rw [jacobiTheta_two_mul_smul, mul_pow] at h
  refine mul_right_cancel₀ (pow_ne_zero (2 * k + 1) (jacobiTheta_two_mul_ne_zero z)) ?_
  rw [h]
  ring

/-- The transformation law extends to `±Γ` because `γ` and `-γ` act identically on `ℍ`
and have the same theta automorphy factor. -/
theorem apply_smul_adjoinNegOne_of_apply_smul {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.adjoinNegOne) (z : ℍ) :
    f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z := by
  rcases Subgroup.mem_adjoinNegOne_iff.mp hγ with h | h
  · exact hf _ h z
  · simpa only [ModularGroup.SL_neg_smul, thetaAutomorphy_neg] using hf _ h z

/-- A form on `Γ` satisfies the theta transformation law on `±Γ`. -/
theorem apply_smul_of_mem_adjoinNegOne (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ.adjoinNegOne) (z : ℍ) :
    f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z :=
  apply_smul_adjoinNegOne_of_apply_smul (fun _ ↦ f.apply_smul) hγ z

/-! ### The vector space structure -/

instance : Zero (HalfIntegralForm k Γ) :=
  ⟨{ toFun := 0
     holo' := fun _ ↦ mdifferentiableAt_const
     law' := fun _ _ _ ↦ by simp
     bdd' := boundedAtCusps_zero }⟩

instance : IsZeroApply (HalfIntegralForm k Γ) where

instance : Add (HalfIntegralForm k Γ) where
  add f g :=
    { toFun := f + g
      holo' := MDifferentiable.add f.holo g.holo
      law' := fun _ hγ z ↦ by
        simp only [Pi.add_apply]
        linear_combination f.law hγ z + g.law hγ z
      bdd' := f.bdd.add g.bdd }

instance : IsAddApply (HalfIntegralForm k Γ) where

instance {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ] : SMul α (HalfIntegralForm k Γ) where
  smul c f :=
    { toFun := c • ⇑f
      holo' := by
        rw [← smul_one_smul ℂ c ⇑f]
        exact MDifferentiable.const_smul _ f.holo
      law' := fun _ hγ z ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, f.law hγ z, mul_smul_comm]
      bdd' := by
        rw [← smul_one_smul ℂ c ⇑f]
        exact f.bdd.const_smul _ }

instance {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ] : IsSMulApply α (HalfIntegralForm k Γ) where

instance : Neg (HalfIntegralForm k Γ) where
  neg f :=
    { toFun := -f
      holo' := MDifferentiable.neg f.holo
      law' := fun _ hγ z ↦ by
        simp only [Pi.neg_apply]
        linear_combination -f.law hγ z
      bdd' := f.bdd.neg }

instance : IsNegApply (HalfIntegralForm k Γ) where

instance : Sub (HalfIntegralForm k Γ) where
  sub f g :=
    { toFun := f - g
      holo' := MDifferentiable.sub f.holo g.holo
      law' := fun _ hγ z ↦ by
        simp only [Pi.sub_apply]
        linear_combination f.law hγ z - g.law hγ z
      bdd' := by simpa only [sub_eq_add_neg] using f.bdd.add g.bdd.neg }

instance : IsSubApply (HalfIntegralForm k Γ) where

instance : AddCommGroup (HalfIntegralForm k Γ) := fast_instance% FunLike.addCommGroup

instance : Module ℂ (HalfIntegralForm k Γ) := fast_instance% FunLike.module

/-! ### Restriction to a subgroup -/

/-- **Restriction to a subgroup**: a form of weight `k + 1/2` on `Γ` is a form on every subgroup
`Γ' ≤ Γ`. -/
def restrict (h : Γ' ≤ Γ) : HalfIntegralForm k Γ →ₗ[ℂ] HalfIntegralForm k Γ' where
  toFun f :=
    { toFun := f
      holo' := f.holo
      law' := fun _ hγ ↦ f.law (h hγ)
      bdd' := f.bdd }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction does not change the underlying function. -/
@[simp]
theorem coe_restrict (h : Γ' ≤ Γ) (f : HalfIntegralForm k Γ) : ⇑(restrict h f) = f :=
  (rfl)

/-- Restriction is injective. -/
theorem restrict_injective (h : Γ' ≤ Γ) :
    Function.Injective (restrict (k := k) h) :=
  fun _ _ hfg ↦ ext fun z ↦ congr($hfg z)

/-! ### Transport along an equality of weights -/

/-- **Cast along an equality of weights**: a form of weight `k + 1/2` on `Γ` as a form of weight
`k' + 1/2` when `k = k'`, with the same underlying function. Useful for avoiding `HEq`s, as
`ModularForm.mcast` is for integral weight. -/
def mcast {k' : ℕ} (h : k = k') (f : HalfIntegralForm k Γ) : HalfIntegralForm k' Γ where
  toFun := f
  holo' := f.holo
  law' := h ▸ f.law'
  bdd' := h ▸ f.bdd

/-- Casting along an equality of weights does not change the underlying function. -/
@[simp]
theorem coe_mcast {k' : ℕ} (h : k = k') (f : HalfIntegralForm k Γ) : ⇑(mcast h f) = f :=
  (rfl)

/-- Casting along an equality of weights does not change the values. -/
theorem mcast_apply {k' : ℕ} (h : k = k') (f : HalfIntegralForm k Γ) (z : ℍ) :
    mcast h f z = f z :=
  (rfl)

/-! ### Odd powers of the theta function -/

/-- **The form `θ^{2k+1}` of weight `k + 1/2`**, where `θ(z) = jacobiTheta (2 * z)`. Its
transformation law holds for every `γ ∈ SL(2, ℤ)`, both sides being `θ(γ z)^{2k+1} θ(z)^{2k+1}`,
so it is a form on every subgroup `Γ`; the content is holomorphy and the cusp condition. For
`k = 0` it is `θ` itself. -/
noncomputable def thetaPow (k : ℕ) : HalfIntegralForm k Γ where
  toFun z := jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1)
  holo' := MDifferentiable.pow mdifferentiable_jacobiTheta_two_mul _
  law' := fun _ _ _ ↦ rfl
  bdd' := boundedAtCusps_jacobiTheta_two_mul.pow k

/-- The values of `TauCeti.HalfIntegralForm.thetaPow`. -/
@[simp]
theorem thetaPow_apply (k : ℕ) (z : ℍ) :
    (thetaPow k : HalfIntegralForm k Γ) z = jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) :=
  (rfl)

/-- The restriction of `θ^{2k+1}` to a subgroup is `θ^{2k+1}`. -/
@[simp]
theorem restrict_thetaPow (h : Γ' ≤ Γ) : restrict h (thetaPow k) = thetaPow k :=
  ext fun _ ↦ by simp

/-- `θ^{2k+1}` is not the zero form, since `θ` has no zero on `ℍ`. -/
theorem thetaPow_ne_zero (k : ℕ) : (thetaPow k : HalfIntegralForm k Γ) ≠ 0 := fun h ↦ by
  have h := congr($h UpperHalfPlane.I)
  rw [thetaPow_apply, zero_apply] at h
  exact pow_ne_zero _ (jacobiTheta_two_mul_ne_zero UpperHalfPlane.I) h

/-- Every space of forms of half-integral weight contains the nonzero form `θ^{2k+1}`. -/
instance : Nontrivial (HalfIntegralForm k Γ) :=
  ⟨⟨thetaPow k, 0, thetaPow_ne_zero k⟩⟩

end HalfIntegralForm

end TauCeti
