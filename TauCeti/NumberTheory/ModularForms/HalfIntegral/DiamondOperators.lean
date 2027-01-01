/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# Diamond operators and nebentypus in half-integral weight

Let `θ(z) = jacobiTheta (2 * z)` and `j(γ, z) = θ(γ z) / θ(z)`. For `g ∈ SL(2, ℤ)` the
weight-`k + 1/2` slash operator is `(f ∣ g)(z) = f(g z) / j(g, z)^{2k+1}`
(`TauCeti.HalfIntegralForm.thetaSlash`); it is a right action because `j` is a cocycle. A form on
`Γ` is fixed by every `γ ∈ Γ`, and the functions fixed by `γ` are exactly those satisfying the
transformation law for `γ`. For `g ∈ Γ₀(4)` the multiplier satisfies
`|j(g, z)|² = |c z + d|`, so slashing by `g` preserves the cusp condition, and it carries forms on
`Γ` to forms on any `Γ'` with `g Γ' g⁻¹ ≤ Γ` (`TauCeti.HalfIntegralForm.translate`).

Let `4 ∣ N`. Since `Γ₁(N)` is normal in `Γ₀(N) ≤ Γ₀(4)` with quotient `(ZMod N)ˣ` through the
lower-right entry, slashing by any `g ∈ Γ₀(N)` with lower-right entry `d` is a well-defined linear
endomorphism `⟨d⟩` of the forms of weight `k + 1/2` on `Γ₁(N)`, the diamond operator, and
`d ↦ ⟨d⟩` is a monoid homomorphism. For a Dirichlet character `χ` modulo `N`, the space
`M_{k+1/2}(N, χ)` is the simultaneous `χ`-eigenspace of the diamond operators
(`TauCeti.HalfIntegralForm.charSpace`), and membership in it is Shimura's transformation law
`f(γ z) = χ(d) j(γ, z)^{2k+1} f(z)` for all `γ = (a b; c d) ∈ Γ₀(N)`. These spaces decompose the
forms on `Γ₁(N)` as an internal direct sum. Since `-1 ∈ Γ₀(N)` acts trivially on `ℍ` with
`j(-1, z) = 1`, the space is `0` for an odd character, and `θ^{2k+1}` has trivial character.

## Main definitions

* `TauCeti.HalfIntegralForm.thetaSlash k g f`: the slash operator `f(g z) / j(g, z)^{2k+1}`.
* `TauCeti.HalfIntegralForm.translate`: slashing by `g ∈ Γ₀(4)`, a linear map from forms on `Γ`
  to forms on any `Γ'` with `g Γ' g⁻¹ ≤ Γ`.
* `TauCeti.HalfIntegralForm.diamondOp`, `TauCeti.HalfIntegralForm.diamondOpHom`: the diamond
  operator `⟨d⟩` for `d ∈ (ZMod N)ˣ` on forms of weight `k + 1/2` on `Γ₁(N)`, `4 ∣ N`.
* `TauCeti.HalfIntegralForm.charSpace`: the nebentypus space `M_{k+1/2}(N, χ)`.

## Main results

* `TauCeti.HalfIntegralForm.thetaSlash_mul`, `TauCeti.HalfIntegralForm.thetaSlash_eq_self_iff`:
  the slash operator is a right action, and its fixed points are the functions satisfying the
  multiplied-out transformation law.
* `TauCeti.HalfIntegralForm.BoundedAtCusps.thetaSlash`: slashing by `g ∈ Γ₀(4)` preserves the
  cusp condition.
* `TauCeti.HalfIntegralForm.diamondOp_neg_one`: the diamond operator `⟨-1⟩` is the identity.
* `TauCeti.HalfIntegralForm.coe_diamondOp`: `⟨d⟩` is slashing by any `g ∈ Γ₀(N)` with lower-right
  entry `d` modulo `N`.
* `TauCeti.HalfIntegralForm.charSpace_one_eq_range`: `M_{k+1/2}(N, 1)` is the space of
  restrictions of forms on `Γ₀(N)`.
* `TauCeti.HalfIntegralForm.mem_charSpace_iff_nebentypus`: the nebentypus transformation law.
* `TauCeti.HalfIntegralForm.isInternal_charSpace`: the forms on `Γ₁(N)` are the internal direct
  sum of the spaces `M_{k+1/2}(N, χ)`.
* `TauCeti.HalfIntegralForm.iSup_inf_charSpace_of_invariant`: a diamond-invariant submodule is
  the supremum of its intersections with the spaces `M_{k+1/2}(N, χ)`.
* `TauCeti.HalfIntegralForm.charSpace_eq_bot_of_odd`: `M_{k+1/2}(N, χ) = 0` for odd `χ`.
* `TauCeti.HalfIntegralForm.thetaPow_mem_charSpace_one`: `θ^{2k+1} ∈ M_{k+1/2}(N, 1)`.

The construction of the diamond operators and nebentypus spaces follows the integral-weight
`TauCeti.diamondOp`, `TauCeti.diamondOpHom` and `TauCeti.modFormCharSpace` in
`TauCeti.NumberTheory.ModularForms.DiamondOperators`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §§1–3.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)}

/-! ### The slash operator in half-integral weight -/

/-- **The slash operator of weight `k + 1/2`**: `(f ∣ g)(z) = f(g z) / j(g, z)^{2k+1}` for
`g ∈ SL(2, ℤ)`, where `j(g, z) = θ(g z) / θ(z)` is the theta automorphy factor
`TauCeti.thetaAutomorphy`. -/
noncomputable def thetaSlash (k : ℕ) (g : SL(2, ℤ)) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ f (g • z) / thetaAutomorphy g z ^ (2 * k + 1)

/-- The values of `TauCeti.HalfIntegralForm.thetaSlash`. -/
theorem thetaSlash_apply (k : ℕ) (g : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    thetaSlash k g f z = f (g • z) / thetaAutomorphy g z ^ (2 * k + 1) :=
  (rfl)

/-- The slash operator is additive. -/
@[simp]
theorem thetaSlash_add (g : SL(2, ℤ)) (f₁ f₂ : ℍ → ℂ) :
    thetaSlash k g (f₁ + f₂) = thetaSlash k g f₁ + thetaSlash k g f₂ := by
  ext z
  simp [thetaSlash_apply, add_div]

/-- The slash operator commutes with scalar multiplication. -/
@[simp]
theorem thetaSlash_smul (g : SL(2, ℤ)) (c : ℂ) (f : ℍ → ℂ) :
    thetaSlash k g (c • f) = c • thetaSlash k g f := by
  ext z
  simp [thetaSlash_apply, mul_div_assoc]

/-- The slash of the zero function is zero. -/
@[simp]
theorem thetaSlash_zero (g : SL(2, ℤ)) : thetaSlash k g (0 : ℍ → ℂ) = 0 := by
  ext z
  simp [thetaSlash_apply]

/-- Slashing by the identity matrix is the identity. -/
@[simp]
theorem thetaSlash_one (f : ℍ → ℂ) : thetaSlash k 1 f = f := by
  ext z
  simp [thetaSlash_apply]

/-- **The slash operator is a right action**: `f ∣ (g h) = (f ∣ g) ∣ h`, by the cocycle law
`j(g h, z) = j(g, h z) j(h, z)`. -/
theorem thetaSlash_mul (g h : SL(2, ℤ)) (f : ℍ → ℂ) :
    thetaSlash k (g * h) f = thetaSlash k h (thetaSlash k g f) := by
  ext z
  simp only [thetaSlash_apply, mul_smul, thetaAutomorphy_mul, mul_pow, div_div]

/-- **Fixed points of the slash operator.** A function is fixed by slashing with `g` exactly when
it satisfies the multiplied-out transformation law `f(g z) θ(z)^{2k+1} = θ(g z)^{2k+1} f(z)`. -/
theorem thetaSlash_eq_self_iff {g : SL(2, ℤ)} {f : ℍ → ℂ} :
    thetaSlash k g f = f ↔ ∀ z : ℍ, f (g • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
      jacobiTheta (2 * ((g • z : ℍ) : ℂ)) ^ (2 * k + 1) * f z := by
  simp only [funext_iff, thetaSlash_apply,
    div_eq_iff (pow_ne_zero _ (thetaAutomorphy_ne_zero g _)), jacobiTheta_two_mul_smul g, mul_pow]
  refine forall_congr' fun z ↦ ?_
  rw [← mul_left_inj' (pow_ne_zero (2 * k + 1) (jacobiTheta_two_mul_ne_zero z))]
  constructor <;> intro h <;> linear_combination h

/-- A form on `Γ` is fixed by slashing with every `γ ∈ Γ`. -/
theorem thetaSlash_eq_self (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    thetaSlash k γ f = f :=
  thetaSlash_eq_self_iff.mpr (f.law hγ)

/-- Slashing a form on `Γ` depends only on the coset `Γ g`: if `g₁ g₂⁻¹ ∈ Γ` then
`f ∣ g₁ = f ∣ g₂`. -/
theorem thetaSlash_eq_of_mul_inv_mem (f : HalfIntegralForm k Γ) {g₁ g₂ : SL(2, ℤ)}
    (h : g₁ * g₂⁻¹ ∈ Γ) : thetaSlash k g₁ f = thetaSlash k g₂ f := by
  rw [show g₁ = g₁ * g₂⁻¹ * g₂ by group, thetaSlash_mul, thetaSlash_eq_self f h]

/-- Slashing preserves holomorphy, since `j(g, ·)` is holomorphic and has no zero on `ℍ`. -/
theorem _root_.MDifferentiable.thetaSlash {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (g : SL(2, ℤ)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaSlash k g f) :=
  (hf.comp (UpperHalfPlane.mdifferentiable_smul
      (by simp : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val))).div
    ((mdifferentiable_thetaAutomorphy g).pow _) fun z ↦ pow_ne_zero _ (thetaAutomorphy_ne_zero g z)

/-- **Cusp quotients of a slash.** For `g ∈ Γ₀(4)`, the cusp quotient of `f ∣ g` at
`A ∈ SL(2, ℤ)` is that of `f` at `g A`, because `|j(g, z)|² = |c z + d|` and `c z + d` is a
cocycle. -/
theorem norm_thetaSlash_smul_div {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4) (f : ℍ → ℂ) (A : SL(2, ℤ))
    (z : ℍ) :
    ‖thetaSlash k g f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) =
      ‖f ((g * A) • z)‖ / ‖denom (g * A : SL(2, ℤ)) z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
  -- `|j(g, w)|^{2k+1} = |c w + d|^{(2k+1)/2}`, from `|j(g, w)|² = |c w + d|`
  have hj : ‖thetaAutomorphy g (A • z)‖ ^ (2 * k + 1) =
      ‖denom g (A • z : ℍ)‖ ^ ((2 * k + 1 : ℝ) / 2) := by
    rw [ModularGroup.denom_apply, ← norm_thetaAutomorphy_sq_of_mem_Gamma0 hg,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hcoc : denom (g * A : SL(2, ℤ)) z = denom g (A • z : ℍ) * denom A z :=
    Matrix.SpecialLinearGroup.denom_mapGL_mul g A z
  rw [thetaSlash_apply, norm_div, norm_pow, hj, hcoc, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), div_div, mul_smul]

/-- **Slashing by `g ∈ Γ₀(4)` preserves the cusp condition**: the cusp quotient of `f ∣ g` at
`A ∈ SL(2, ℤ)` is that of `f` at `g A` (`TauCeti.HalfIntegralForm.norm_thetaSlash_smul_div`). -/
theorem BoundedAtCusps.thetaSlash {f : ℍ → ℂ} (hf : BoundedAtCusps k f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 4) : BoundedAtCusps k (thetaSlash k g f) := boundedAtCusps_iff.mpr fun A ↦ by
  simpa only [norm_thetaSlash_smul_div hg] using boundedAtCusps_iff.mp hf (g * A)

/-! ### Translation of forms -/

/-- **Translation by `g ∈ Γ₀(4)`**: if `g Γ' g⁻¹ ≤ Γ`, slashing by `g` carries forms of weight
`k + 1/2` on `Γ` to forms on `Γ'`, linearly. -/
noncomputable def translate {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4)
    (hΓ : ∀ δ ∈ Γ', g * δ * g⁻¹ ∈ Γ) : HalfIntegralForm k Γ →ₗ[ℂ] HalfIntegralForm k Γ' where
  toFun f :=
    { toFun := thetaSlash k g f
      holo' := f.holo.thetaSlash g
      law' := fun δ hδ ↦ thetaSlash_eq_self_iff.mp <| by
        rw [← thetaSlash_mul, thetaSlash_eq_of_mul_inv_mem f (hΓ δ hδ)]
      bdd' := f.bdd.thetaSlash hg }
  map_add' f₁ f₂ := DFunLike.coe_injective (thetaSlash_add g f₁ f₂)
  map_smul' c f := DFunLike.coe_injective (thetaSlash_smul g c f)

/-- The underlying function of a translate is the slash. -/
@[simp]
theorem coe_translate {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4) (hΓ : ∀ δ ∈ Γ', g * δ * g⁻¹ ∈ Γ)
    (f : HalfIntegralForm k Γ) : ⇑(translate hg hΓ f) = thetaSlash k g f :=
  (rfl)

/-! ### Diamond operators -/

variable {N : ℕ}

/-- **The diamond operator** `⟨d⟩` on forms of weight `k + 1/2` on `Γ₁(N)`, for `4 ∣ N` and
`d ∈ (ZMod N)ˣ`: slashing by any `g ∈ Γ₀(N)` with lower-right entry `d` modulo `N`
(`TauCeti.HalfIntegralForm.coe_diamondOp`). -/
noncomputable def diamondOp (hN : 4 ∣ N) (k : ℕ) (d : (ZMod N)ˣ) :
    HalfIntegralForm k (Gamma1 N) →ₗ[ℂ] HalfIntegralForm k (Gamma1 N) :=
  translate (Gamma0_le_Gamma0_of_dvd hN (Gamma0Map_toHomUnits_surjective d).choose.property)
    (Gamma0_normalizes_Gamma1 (Gamma0Map_toHomUnits_surjective d).choose)

/-- **Evaluation of the diamond operator**: for every `g ∈ Γ₀(N)` with lower-right entry `d`
modulo `N`, `⟨d⟩ f = f ∣ g`. -/
theorem coe_diamondOp (hN : 4 ∣ N) {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d) (f : HalfIntegralForm k (Gamma1 N)) :
    ⇑(diamondOp hN k d f) = thetaSlash k g f := by
  rw [diamondOp, coe_translate]
  exact thetaSlash_eq_of_mul_inv_mem f (mul_inv_mem_Gamma1_of_Gamma0Map_eq _ g
    (congrArg Units.val ((Gamma0Map_toHomUnits_surjective d).choose_spec.trans hg.symm)))

/-- The diamond operator `⟨1⟩` is the identity. -/
@[simp]
theorem diamondOp_one (hN : 4 ∣ N) : diamondOp hN k 1 = LinearMap.id := by
  ext f : 1
  exact DFunLike.coe_injective ((coe_diamondOp hN 1 (map_one _) f).trans (by simp))

/-- The diamond operator `⟨-1⟩` is the identity in half-integral weight: the lift `-I` fixes
`ℍ`, and its theta automorphy factor is `1`. -/
@[simp]
theorem diamondOp_neg_one (hN : 4 ∣ N) : diamondOp hN k (-1) = LinearMap.id := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_diamondOp hN (Gamma0.negOne N) Gamma0Map_toHomUnits_negOne]
  funext z
  simp [Gamma0.coe_negOne, thetaSlash_apply, thetaAutomorphy_neg, thetaAutomorphy_one]

/-- **Diamond operators compose**: `⟨d₁ d₂⟩ = ⟨d₁⟩ ∘ ⟨d₂⟩`. -/
theorem diamondOp_mul (hN : 4 ∣ N) (d₁ d₂ : (ZMod N)ˣ) :
    diamondOp hN k (d₁ * d₂) = (diamondOp hN k d₁).comp (diamondOp hN k d₂) := by
  obtain ⟨g₁, hg₁⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₁
  obtain ⟨g₂, hg₂⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₂
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_diamondOp hN (g₂ * g₁) (by rw [map_mul, hg₁, hg₂, mul_comm]), LinearMap.comp_apply,
    coe_diamondOp hN g₁ hg₁, coe_diamondOp hN g₂ hg₂, Subgroup.coe_mul, thetaSlash_mul]

/-- The diamond operators as a monoid homomorphism `(ZMod N)ˣ →* Module.End ℂ _`. -/
noncomputable def diamondOpHom (hN : 4 ∣ N) (k : ℕ) :
    (ZMod N)ˣ →* Module.End ℂ (HalfIntegralForm k (Gamma1 N)) where
  toFun := diamondOp hN k
  map_one' := diamondOp_one hN
  map_mul' := diamondOp_mul hN

/-- The values of `TauCeti.HalfIntegralForm.diamondOpHom`. -/
@[simp]
theorem diamondOpHom_apply (hN : 4 ∣ N) (d : (ZMod N)ˣ) :
    diamondOpHom hN k d = diamondOp hN k d :=
  (rfl)

/-! ### The nebentypus spaces -/

/-- **The nebentypus space** `M_{k+1/2}(N, χ)` for `4 ∣ N` and a Dirichlet character `χ`
modulo `N`: the forms of weight `k + 1/2` on `Γ₁(N)` on which every diamond operator `⟨d⟩` acts
by `χ(d)`. -/
noncomputable def charSpace (hN : 4 ∣ N) (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Submodule ℂ (HalfIntegralForm k (Gamma1 N)) :=
  ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpHom hN k d) (χ d)

/-- `TauCeti.HalfIntegralForm.charSpace` is the joint eigenspace of the diamond operators. -/
theorem charSpace_def (hN : 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    charSpace hN k χ = ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpHom hN k d) (χ d) :=
  (rfl)

/-- Membership in `M_{k+1/2}(N, χ)`: `⟨d⟩ f = χ(d) f` for every `d ∈ (ZMod N)ˣ`. -/
@[simp]
theorem mem_charSpace_iff (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} :
    f ∈ charSpace hN k χ ↔ ∀ d : (ZMod N)ˣ, diamondOp hN k d f = χ d • f := by
  simp [charSpace, Submodule.mem_iInf]

/-- Diamond operators act by `χ(d)` on `M_{k+1/2}(N, χ)`. -/
theorem diamondOp_apply_of_mem_charSpace (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ) (d : (ZMod N)ˣ) :
    diamondOp hN k d f = χ d • f :=
  (mem_charSpace_iff hN).mp hf d

/-- The trivial-character space consists exactly of restrictions of forms on `Γ₀(N)`.
This statement also applies to `N = 0`; no positive-level hypothesis is needed.

The integral-weight analogue is discussed in
[F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §4.3,
p. 119 and Exercise 4.3.3(a). Here the argument is adapted by replacing the integral-weight
slash action with the half-integral theta slash action and using `diamondOp` to record the
`Γ₀(N)` action on forms for `Γ₁(N)`. -/
theorem charSpace_one_eq_range (hN : 4 ∣ N) :
    charSpace hN k 1 = LinearMap.range (restrict (k := k) (Gamma1_le_Gamma0 N)) := by
  ext f
  constructor
  · intro hf
    refine ⟨⟨f, f.holo, fun γ hγ ↦ ?_, f.bdd⟩, ext fun _ ↦ by simp⟩
    refine thetaSlash_eq_self_iff.mp ?_
    rw [← coe_diamondOp hN ⟨γ, hγ⟩ rfl,
      diamondOp_apply_of_mem_charSpace hN hf, MulChar.one_apply_coe, one_smul]
  · rintro ⟨g, rfl⟩
    refine (mem_charSpace_iff hN).mpr fun d ↦ ?_
    obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
    apply DFunLike.coe_injective
    rw [coe_diamondOp hN γ hγ, MulChar.one_apply_coe, one_smul, coe_restrict]
    exact thetaSlash_eq_self g γ.property

/-- **The nebentypus transformation law.** A form of weight `k + 1/2` on `Γ₁(N)` lies in
`M_{k+1/2}(N, χ)` exactly when `f(γ z) = χ(d) j(γ, z)^{2k+1} f(z)` for every
`γ = (a b; c d) ∈ Γ₀(N)` and `z ∈ ℍ`. -/
theorem mem_charSpace_iff_nebentypus (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} :
    f ∈ charSpace hN k χ ↔ ∀ γ ∈ Gamma0 N, ∀ z : ℍ,
      f (γ • z) = χ (γ 1 1) * thetaAutomorphy γ z ^ (2 * k + 1) * f z := by
  have hslash (g : Gamma0 N) : diamondOp hN k ((Gamma0Map N).toHomUnits g) f =
      χ ((Gamma0Map N).toHomUnits g) • f ↔ ∀ z : ℍ, f ((g : SL(2, ℤ)) • z) =
        χ ((g : SL(2, ℤ)) 1 1) * thetaAutomorphy g z ^ (2 * k + 1) * f z := by
    rw [← DFunLike.coe_fn_eq, coe_diamondOp hN g rfl, funext_iff]
    refine forall_congr' fun z ↦ ?_
    simp only [thetaSlash_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    rw [div_eq_iff (pow_ne_zero _ (thetaAutomorphy_ne_zero _ z))]
    constructor <;> intro h <;> rw [h] <;> ring
  rw [mem_charSpace_iff]
  refine ⟨fun h γ hγ ↦ (hslash ⟨γ, hγ⟩).mp (h _), fun h d ↦ ?_⟩
  obtain ⟨g, rfl⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  exact (hslash g).mpr (h g g.property)

/-- **A nonzero form determines its nebentypus**: two Dirichlet characters modulo `N` whose
spaces share a nonzero form are equal. -/
theorem eq_of_mem_charSpace_of_ne_zero (hN : 4 ∣ N) {χ χ' : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ)
    (hf' : f ∈ charSpace hN k χ') (h0 : f ≠ 0) : χ = χ' :=
  MulChar.ext fun d ↦ smul_left_injective ℂ h0 <|
    (diamondOp_apply_of_mem_charSpace hN hf d).symm.trans
      (diamondOp_apply_of_mem_charSpace hN hf' d)

/-- **Odd characters give the zero space**: `M_{k+1/2}(N, χ) = 0` when `χ(-1) = -1`, because
`-1 ∈ Γ₀(N)` fixes every point of `ℍ` and `j(-1, z) = 1`. -/
theorem charSpace_eq_bot_of_odd (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) :
    charSpace hN k χ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ext fun z ↦ ?_
  have h := (mem_charSpace_iff_nebentypus hN).mp hf (-1) (by simp [Gamma0_mem]) z
  rw [ModularGroup.SL_neg_smul, one_smul, thetaAutomorphy_neg, thetaAutomorphy_one] at h
  have h1 : ((-1 : SL(2, ℤ)) 1 1 : ZMod N) = -1 := by simp
  rw [h1, hχ] at h
  rw [zero_apply]
  linear_combination h / 2

/-- **`θ^{2k+1}` has trivial character**: it lies in `M_{k+1/2}(N, 1)` for every `N` with
`4 ∣ N`. -/
theorem thetaPow_mem_charSpace_one (hN : 4 ∣ N) :
    (thetaPow k : HalfIntegralForm k (Gamma1 N)) ∈ charSpace hN k 1 := by
  rw [charSpace_one_eq_range hN]
  exact ⟨thetaPow k, restrict_thetaPow (Gamma1_le_Gamma0 N)⟩

/-! ### The character decomposition -/

/-- **Character decomposition of a diamond-invariant submodule**: a submodule `p` of the forms of
weight `k + 1/2` on `Γ₁(N)` that is stable under every diamond operator is the supremum of its
intersections with the nebentypus spaces, by simultaneous diagonalisation of the diamond operators
of the finite abelian group `(ZMod N)ˣ`. -/
theorem iSup_inf_charSpace_of_invariant (hN : 4 ∣ N)
    (p : Submodule ℂ (HalfIntegralForm k (Gamma1 N)))
    (hp : ∀ d : (ZMod N)ˣ, ∀ f ∈ p, diamondOpHom hN k d f ∈ p) :
    ⨆ χ : DirichletCharacter ℂ N, p ⊓ charSpace hN k χ = p := by
  have : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero (Monoid.exponent (ZMod N)ˣ : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  refine (MulChar.equivToUnitHom.iSup_congr fun χ ↦ ?_).trans
    (iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup (ρ := diamondOpHom hN k)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) p hp)
  simp only [charSpace_def, MulChar.coe_equivToUnitHom]

/-- **The nebentypus spaces span**: every form of weight `k + 1/2` on `Γ₁(N)` is a sum of forms
with characters. -/
theorem iSup_charSpace_eq_top (hN : 4 ∣ N) :
    ⨆ χ : DirichletCharacter ℂ N, charSpace hN k χ = ⊤ := by
  simpa only [top_inf_eq] using
    iSup_inf_charSpace_of_invariant (k := k) hN ⊤ fun _ _ _ ↦ Submodule.mem_top

/-- **The nebentypus spaces are independent.** -/
theorem iSupIndep_charSpace (hN : 4 ∣ N) : iSupIndep (charSpace (k := k) hN) := by
  have h := (iSupIndep_iInf_eigenspace_unitHom (ρ := diamondOpHom hN k)).comp
    MulChar.equivToUnitHom.injective
  have e : charSpace (k := k) hN = fun χ ↦ ⨅ d, (diamondOpHom hN k d).eigenspace (χ d) :=
    funext fun χ ↦ charSpace_def hN χ
  rw [e]
  simpa only [Function.comp_def, MulChar.coe_equivToUnitHom] using h

/-- **The character decomposition** `M_{k+1/2}(Γ₁(N)) = ⨁_χ M_{k+1/2}(N, χ)`, an internal direct
sum over the Dirichlet characters modulo `N`. -/
theorem isInternal_charSpace (hN : 4 ∣ N) [DecidableEq (DirichletCharacter ℂ N)] :
    DirectSum.IsInternal (charSpace (k := k) hN) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_charSpace hN)
    (iSup_charSpace_eq_top hN)

end HalfIntegralForm

end TauCeti
