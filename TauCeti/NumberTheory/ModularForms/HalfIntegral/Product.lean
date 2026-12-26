/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
public import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# Products of modular forms of half-integral weight

Let `θ(z) = jacobiTheta (2 * z)` and `j(γ, z) = θ(γ z) / θ(z)`. If `f` has weight `k + 1/2` and
`g` has weight `l + 1/2` on `Γ`, then for `γ = (a b; c d) ∈ Γ ∩ Γ₀(4)`,

  `f(γ z) g(γ z) = j(γ, z)^{2(k+l+1)} f(z) g(z) = χ₄(d)^{k+l+1} (c z + d)^{k+l+1} f(z) g(z)`

by the theta multiplier square law `j(γ, z)² = χ₄(d) (c z + d)`. So `f g` transforms in integral
weight `k + l + 1` with the character `χ₄(d)^{k+l+1}`, which is trivial on `Γ₁(4)`, and its cusp
quotients are the products of those of `f` and `g`. Hence `f g` is a modular form of weight
`k + l + 1` on `Γ ∩ Γ₁(4)`.

Multiplying by `θ` itself (the case `g = θ`, `l = 0`) is an injective linear map from forms of
weight `k + 1/2` on `Γ` to modular forms of weight `k + 1` on `Γ ∩ Γ₁(4)`, injective because `θ`
has no zero on `ℍ`. When `Γ` has finite index in `SL(2, ℤ)`, so does `Γ ∩ Γ₁(4)`, and the
finite-dimensionality of integral-weight modular forms passes to `HalfIntegralForm k Γ`.

## Main definitions

* `TauCeti.HalfIntegralForm.mul`: the product of forms of weights `k + 1/2` and `l + 1/2` on `Γ`,
  a modular form of weight `k + l + 1` on `Γ ∩ Γ₁(4)`.
* `TauCeti.HalfIntegralForm.mulTheta`: multiplication by `θ`, a linear map to modular forms of
  weight `k + 1` on `Γ ∩ Γ₁(4)`.

## Main results

* `TauCeti.HalfIntegralForm.isZeroAtImInfty_cuspQuotient_iff_mul_self_slash`: a cusp quotient of
  `f` tends to `0` exactly when the corresponding slash of `f²` does.
* `TauCeti.HalfIntegralForm.mul_slash_of_mem_Gamma0`: the product law
  `(f g) ∣[k+l+1] γ = χ₄(d)^{k+l+1} f g` on `Γ ∩ Γ₀(4)`.
* `TauCeti.HalfIntegralForm.mulTheta_injective`: multiplication by `θ` is injective.
* `TauCeti.HalfIntegralForm.finiteDimensional`: `HalfIntegralForm k Γ` is finite-dimensional
  when `Γ` has finite index in `SL(2, ℤ)`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1.
-/

public section

open Complex Filter UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm

namespace TauCeti

namespace HalfIntegralForm

variable {k l : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### The cusp condition for products -/

/-- The norm of the weight-`k + l + 1` slash of a product is the product of the cusp quotients of
`TauCeti.HalfIntegralForm.BoundedAtCusps` in weights `k + 1/2` and `l + 1/2`. -/
theorem norm_mul_slash_apply (k l : ℕ) (f g : ℍ → ℂ) (A : SL(2, ℤ)) (z : ℍ) :
    ‖((f * g) ∣[(k + l + 1 : ℤ)] A) z‖ =
      ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) *
        (‖g (A • z)‖ / ‖denom A z‖ ^ ((2 * l + 1 : ℝ) / 2)) := by
  have hD : 0 < ‖denom A z‖ := norm_pos_iff.mpr (denom_ne_zero A z)
  rw [SL_slash_apply, div_mul_div_comm, ← Real.rpow_add hD, div_eq_mul_inv, ← Real.rpow_neg hD.le]
  simp only [Pi.mul_apply, norm_mul, norm_zpow, ← Real.rpow_intCast]
  congr 2
  push_cast
  ring

/-- **Cusp quotients through the square.** The cusp quotient `|f(A z)| / |c z + d|^{k+1/2}` tends
to `0` at `i∞` exactly when the weight-`2k+1` slash of `f²` by `A` does: by
`TauCeti.HalfIntegralForm.norm_mul_slash_apply`, the norm of the latter is the square of the
former. -/
theorem isZeroAtImInfty_cuspQuotient_iff_mul_self_slash (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    IsZeroAtImInfty (fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)) ↔
      IsZeroAtImInfty ((f * f) ∣[(k + k + 1 : ℤ)] A) := by
  set Q := fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)
  have hQ (z : ℍ) : 0 ≤ Q z := by positivity
  have hn : (fun z ↦ ‖((f * f) ∣[(k + k + 1 : ℤ)] A) z‖) = fun z ↦ Q z * Q z :=
    funext fun z ↦ norm_mul_slash_apply k k f f A z
  rw [IsZeroAtImInfty, ZeroAtFilter, IsZeroAtImInfty, ZeroAtFilter,
    tendsto_zero_iff_norm_tendsto_zero (f := (f * f) ∣[(k + k + 1 : ℤ)] A), hn]
  refine ⟨fun h ↦ by simpa using h.mul h, fun h ↦ ?_⟩
  simpa [Function.comp_def, Real.sqrt_mul_self (hQ _)] using
    (Real.continuous_sqrt.tendsto 0).comp h

/-- **Products satisfy the integral-weight cusp condition.** If `f` satisfies the cusp condition in
weight `k + 1/2` and `g` in weight `l + 1/2`, then every `SL(2, ℤ)`-translate of `f g` in weight
`k + l + 1` is bounded at `i∞`. -/
theorem BoundedAtCusps.isBoundedAtImInfty_mul_slash {f g : ℍ → ℂ} (hf : BoundedAtCusps k f)
    (hg : BoundedAtCusps l g) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty ((f * g) ∣[(k + l + 1 : ℤ)] A) := by
  refine (Asymptotics.isBigO_of_le _ fun z ↦ ?_).trans
    ((boundedAtCusps_iff.mp hf A).mul (boundedAtCusps_iff.mp hg A))
  rw [norm_mul_slash_apply k l]
  exact Real.le_norm_self _

/-! ### The transformation law of products -/

/-- **The transformation law of a product of functions.** Let `γ = (a b; c d) ∈ Γ₀(4)`. If
`f(γ z) = u j(γ, z)^{2k+1} f(z)` and `g(γ z) = v j(γ, z)^{2l+1} g(z)` for all `z ∈ ℍ`, then
`f g` transforms in weight `k + l + 1` with the factor `u v χ₄(d)^{k+l+1}`:
`(f g) ∣[k+l+1] γ = u v χ₄(d)^{k+l+1} f g`. -/
theorem mul_slash_of_apply_smul {f g : ℍ → ℂ} {γ : SL(2, ℤ)} (hγ₀ : γ ∈ Gamma0 4) {u v : ℂ}
    (hf : ∀ z, f (γ • z) = u * thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hg : ∀ z, g (γ • z) = v * thetaAutomorphy γ z ^ (2 * l + 1) * g z) :
    (f * g) ∣[(k + l + 1 : ℤ)] γ =
      (u * v * (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ (k + l + 1)) • (f * g) := by
  ext z
  have hD : denom γ z ≠ 0 := denom_ne_zero γ z
  have hj : thetaAutomorphy γ z ^ (2 * k + 1) * thetaAutomorphy γ z ^ (2 * l + 1) =
      (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ (k + l + 1) * denom γ z ^ (k + l + 1) := by
    rw [← pow_add, show 2 * k + 1 + (2 * l + 1) = 2 * (k + l + 1) by ring, pow_mul,
      thetaAutomorphy_sq_of_mem_Gamma0 hγ₀, mul_pow, ModularGroup.denom_apply]
  simp only [SL_slash_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hf, hg]
  rw [show u * thetaAutomorphy γ z ^ (2 * k + 1) * f z * (v * thetaAutomorphy γ z ^ (2 * l + 1) *
      g z) = u * v * (thetaAutomorphy γ z ^ (2 * k + 1) * thetaAutomorphy γ z ^ (2 * l + 1)) *
      (f z * g z) by ring, hj]
  push_cast [zpow_neg]
  field_simp
  norm_cast
  ring

/-- **The transformation law of a product.** For forms `f` of weight `k + 1/2` and `g` of weight
`l + 1/2` on `Γ` and `γ = (a b; c d) ∈ Γ ∩ Γ₀(4)`, the product `f g` transforms in weight
`k + l + 1` with the character `χ₄(d)^{k+l+1}`: `(f g) ∣[k+l+1] γ = χ₄(d)^{k+l+1} f g`. -/
theorem mul_slash_of_mem_Gamma0 (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (hγ₀ : γ ∈ Gamma0 4) :
    (⇑f * ⇑g) ∣[(k + l + 1 : ℤ)] γ = (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ (k + l + 1) • (⇑f * ⇑g) := by
  simpa using mul_slash_of_apply_smul hγ₀ (u := 1) (v := 1) (by simpa using f.apply_smul hγ)
    (by simpa using g.apply_smul hγ)

/-- On `Γ ∩ Γ₁(4)` the character of `TauCeti.HalfIntegralForm.mul_slash_of_mem_Gamma0` is
trivial: `(f g) ∣[k+l+1] γ = f g`. -/
theorem mul_slash_of_mem_Gamma1 (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (hγ₁ : γ ∈ Gamma1 4) :
    (⇑f * ⇑g) ∣[(k + l + 1 : ℤ)] γ = ⇑f * ⇑g := by
  rw [mul_slash_of_mem_Gamma0 f g hγ (Gamma1_le_Gamma0 4 hγ₁), ((Gamma1_mem 4 γ).mp hγ₁).2.1,
    map_one, Int.cast_one, one_pow, one_smul]

/-! ### The product as an integral-weight modular form -/

/-- **The product of two forms of half-integral weight.** For `f` of weight `k + 1/2` and `g` of
weight `l + 1/2` on `Γ`, the product `f g` is a modular form of integral weight `k + l + 1` on
`Γ ∩ Γ₁(4)` (`TauCeti.HalfIntegralForm.mul_slash_of_mem_Gamma1`). -/
noncomputable def mul (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ) :
    ModularForm (Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) (k + l + 1) where
  toFun := f * g
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    -- the slash action of `γ : SL(2, ℤ)` is by definition that of its image `mapGL ℝ γ`
    exact mul_slash_of_mem_Gamma1 f g (Subgroup.mem_inf.mp hγ).1 (Subgroup.mem_inf.mp hγ).2
  holo' := f.holo.mul g.holo
  bdd_at_cusps' hc :=
    (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
      fun A _ ↦ f.bdd.isBoundedAtImInfty_mul_slash g.bdd A

/-- The product modular form is the pointwise product. -/
@[simp]
theorem coe_mul (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ) : ⇑(f.mul g) = ⇑f * ⇑g :=
  (rfl)

/-- The values of `TauCeti.HalfIntegralForm.mul`. -/
theorem mul_apply (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ) (z : ℍ) :
    f.mul g z = f z * g z :=
  (rfl)

/-- `TauCeti.HalfIntegralForm.mul` is additive in the first factor. -/
protected theorem add_mul (f₁ f₂ : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ) :
    (f₁ + f₂).mul g = f₁.mul g + f₂.mul g :=
  ModularForm.ext fun z ↦ add_mul (f₁ z) (f₂ z) (g z)

/-- `TauCeti.HalfIntegralForm.mul` is additive in the second factor. -/
protected theorem mul_add (f : HalfIntegralForm k Γ) (g₁ g₂ : HalfIntegralForm l Γ) :
    f.mul (g₁ + g₂) = f.mul g₁ + f.mul g₂ :=
  ModularForm.ext fun z ↦ mul_add (f z) (g₁ z) (g₂ z)

/-- `TauCeti.HalfIntegralForm.mul` commutes with scalars in the first factor. -/
protected theorem smul_mul (c : ℂ) (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ) :
    (c • f).mul g = c • f.mul g :=
  ModularForm.ext fun z ↦ mul_assoc c (f z) (g z)

/-- `TauCeti.HalfIntegralForm.mul` commutes with scalars in the second factor. -/
protected theorem mul_smul (c : ℂ) (f : HalfIntegralForm k Γ) (g : HalfIntegralForm l Γ) :
    f.mul (c • g) = c • f.mul g :=
  ModularForm.ext fun z ↦ mul_left_comm (f z) c (g z)

/-- The product with the zero form on the left vanishes. -/
@[simp]
protected theorem zero_mul (g : HalfIntegralForm l Γ) : (0 : HalfIntegralForm k Γ).mul g = 0 :=
  ModularForm.ext fun z ↦ zero_mul (g z)

/-- The product with the zero form on the right vanishes. -/
@[simp]
protected theorem mul_zero (f : HalfIntegralForm k Γ) : f.mul (0 : HalfIntegralForm l Γ) = 0 :=
  ModularForm.ext fun z ↦ mul_zero (f z)

/-! ### Multiplication by `θ` and finite-dimensionality -/

/-- **Multiplication by `θ`**: the linear map `f ↦ f θ` from forms of weight `k + 1/2` on `Γ` to
modular forms of weight `k + 1` on `Γ ∩ Γ₁(4)`, where `θ(z) = jacobiTheta (2 * z)`. It is
`TauCeti.HalfIntegralForm.mul` with the weight-`1/2` form `θ`. -/
noncomputable def mulTheta :
    HalfIntegralForm k Γ →ₗ[ℂ] ModularForm (Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) (k + 1) where
  toFun f := ModularForm.mcast (by simp) (f.mul (thetaPow 0))
  map_add' f g := by
    ext z
    simp only [ModularForm.mcast_apply, HalfIntegralForm.add_mul, add_apply]
  map_smul' c f := by
    ext z
    simp only [ModularForm.mcast_apply, HalfIntegralForm.smul_mul, smul_apply,
      RingHom.id_apply]

/-- The values of `TauCeti.HalfIntegralForm.mulTheta`: `(f θ)(z) = f(z) θ(z)`. -/
@[simp]
theorem mulTheta_apply (f : HalfIntegralForm k Γ) (z : ℍ) :
    mulTheta f z = f z * jacobiTheta (2 * (z : ℂ)) := by
  simp only [mulTheta, LinearMap.coe_mk, AddHom.coe_mk, ModularForm.mcast_apply, mul_apply,
    thetaPow_apply]
  simp

/-- **Multiplication by `θ` is injective**, since `θ` has no zero on `ℍ`. -/
theorem mulTheta_injective : Function.Injective (mulTheta (k := k) (Γ := Γ)) := fun f g h ↦
  ext fun z ↦ mul_right_cancel₀ (jacobiTheta_two_mul_ne_zero z) <| by
    rw [← mulTheta_apply, ← mulTheta_apply, h]

/-- **Finite-dimensionality.** On a subgroup `Γ` of finite index in `SL(2, ℤ)`, the space of
modular forms of weight `k + 1/2` is finite-dimensional: multiplication by `θ` embeds it into the
finite-dimensional space of modular forms of weight `k + 1` on the finite-index subgroup
`Γ ∩ Γ₁(4)`. -/
instance finiteDimensional [Γ.FiniteIndex] : FiniteDimensional ℂ (HalfIntegralForm k Γ) :=
  Module.Finite.of_injective mulTheta mulTheta_injective

end HalfIntegralForm

end TauCeti
