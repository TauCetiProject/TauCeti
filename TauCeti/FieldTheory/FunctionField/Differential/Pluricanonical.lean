/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Automorphism
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Automorphisms on pluricanonical sections

Fix a nonzero Weil differential `ω` on a function field `F / k` with exact constants, and
write `W = (ω)`. An automorphism `σ` sends `ω` to a unique multiple `c(σ) · ω`. These
multipliers satisfy `c(στ) = c(σ) σ(c(τ))`, and their principal divisors are `σ W - W`.
Consequently `f ↦ c(σ)^n σ(f)` preserves `L(nW)` and defines a representation of
`Aut(F/k)` on the regular pluricanonical sections, expressed in the rational frame `ω^n`.
In genus at least two the `n`-canonical space has dimension `(2n - 1)(g - 1)` for
`n ≥ 2`; in particular, the tricanonical space has dimension `5g - 5`.

For `D = nW + div s`, the unit `pluricanonicalTwistUnit` is `c(σ)^n σ(s)/s`, with principal
divisor `σ D - D`. It defines `pluricanonicalTwist`, the linear action on `L(D)` used for
projective transformations of a pluricanonical model. Multiplication by `s` intertwines this
action with the action on `L(nW)` (`mul_coe_pluricanonicalTwist_apply`).

These constructions use Weil differentials, so they require neither perfect constants
nor a separating element. They follow Rosenlicht, *Automorphisms of function
fields* (1955), §2, first lemma, and Stichtenoth, *Algebraic Function Fields and Codes*,
§§1.5 and 1.7, for the one-dimensional space of Weil differentials and its divisor.
-/

public noncomputable section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  {ω : Module.Dual k ↥(repartitionSpace k F)}
  (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)

/-- The multiplier of a nonzero rational Weil differential under an automorphism:
`σ ω = c(σ) · ω`. -/
def weilDifferentialMultiplier (σ : F ≃ₐ[k] F) : F :=
  (exists_repartitionDualMul_eq hF hex hmem hω
    ((repartitionRepresentation_dual_mem_weilDifferentialSpace_iff σ).mpr hmem)).choose

/-- The defining transformation law for the multiplier. -/
@[simp]
theorem repartitionDualMul_weilDifferentialMultiplier (σ : F ≃ₐ[k] F) :
    repartitionDualMul hF (weilDifferentialMultiplier hF hex hmem hω σ) ω =
      (repartitionRepresentation k k F).dual σ ω :=
  (exists_repartitionDualMul_eq hF hex hmem hω
    ((repartitionRepresentation_dual_mem_weilDifferentialSpace_iff σ).mpr hmem)).choose_spec

/-- A multiplier is uniquely determined by its transformation law. -/
theorem eq_weilDifferentialMultiplier_iff (σ : F ≃ₐ[k] F) (c : F) :
    c = weilDifferentialMultiplier hF hex hmem hω σ ↔
      repartitionDualMul hF c ω = (repartitionRepresentation k k F).dual σ ω := by
  rw [← repartitionDualMul_weilDifferentialMultiplier hF hex hmem hω σ]
  have h := (repartitionDualMulRight_injective hF hω).eq_iff (a := c)
    (b := weilDifferentialMultiplier hF hex hmem hω σ)
  simpa only [repartitionDualMulRight_apply] using h.symm

/-- An automorphism has a nonzero differential multiplier. -/
theorem weilDifferentialMultiplier_ne_zero (σ : F ≃ₐ[k] F) :
    weilDifferentialMultiplier hF hex hmem hω σ ≠ 0 := by
  intro h
  have hz := repartitionDualMul_weilDifferentialMultiplier hF hex hmem hω σ
  rw [h, map_zero, LinearMap.zero_apply] at hz
  exact hω ((repartitionRepresentation_dual_eq_zero_iff σ).mp hz.symm)

/-- The identity automorphism has multiplier one. -/
@[simp]
theorem weilDifferentialMultiplier_one :
    weilDifferentialMultiplier hF hex hmem hω 1 = 1 := by
  symm
  apply (eq_weilDifferentialMultiplier_iff hF hex hmem hω 1 1).mpr
  simp only [map_one, one_apply_eq_self]

/-- The differential multipliers form a multiplicative cocycle. -/
theorem weilDifferentialMultiplier_mul (σ τ : F ≃ₐ[k] F) :
    weilDifferentialMultiplier hF hex hmem hω (σ * τ) =
      weilDifferentialMultiplier hF hex hmem hω σ *
        σ (weilDifferentialMultiplier hF hex hmem hω τ) := by
  symm
  apply (eq_weilDifferentialMultiplier_iff hF hex hmem hω (σ * τ) _).mpr
  rw [mul_comm, ← repartitionDualMul_repartitionDualMul,
    repartitionDualMul_weilDifferentialMultiplier,
    ← repartitionRepresentation_dual_repartitionDualMul,
    repartitionDualMul_weilDifferentialMultiplier, map_mul, mul_apply_eq_comp]

/-- The principal divisor of the multiplier measures the movement of the canonical divisor. -/
theorem principal_weilDifferentialMultiplier (σ : F ≃ₐ[k] F) :
    Divisor.principal hF (Units.mk0 _ (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ)) =
      σ • weilDifferentialDivisor hF hex hmem hω -
        weilDifferentialDivisor hF hex hmem hω := by
  ext P
  have h := weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hF hex
    ((repartitionRepresentation_dual_mem_weilDifferentialSpace_iff σ).mpr hmem)
    ((repartitionRepresentation_dual_eq_zero_iff σ).not.mpr hω) hmem hω
    (repartitionDualMul_weilDifferentialMultiplier hF hex hmem hω σ).symm P
  rw [weilDifferentialOrder_repartitionRepresentation_dual σ hF hex hmem hω] at h
  simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_smul]
  rw [← coeff_weilDifferentialDivisor, ← coeff_weilDifferentialDivisor] at h
  omega

/-- In the frame `ω^n`, the action of an automorphism preserves regular pluricanonical sections. -/
theorem weilDifferentialMultiplier_pow_mul_apply_mem_riemannRochSpace (n : ℕ)
    (σ : F ≃ₐ[k] F) {f : F}
    (hf : f ∈ riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
    weilDifferentialMultiplier hF hex hmem hω σ ^ n * σ f ∈
      riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω) :=
  Divisor.pow_mul_apply_mem_riemannRochSpace_nsmul σ hF
    (Units.mk0 _ (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ))
    (by rw [principal_weilDifferentialMultiplier, sub_sub_cancel]) n hf

/-- The action on rational `n`-canonical coefficients in the frame `ω^n`. -/
def rationalPluricanonicalRepresentation (n : ℕ) : Representation k (F ≃ₐ[k] F) F where
  toFun σ := (LinearMap.mulLeft k (weilDifferentialMultiplier hF hex hmem hω σ ^ n)).comp
    σ.toLinearMap
  map_one' := by
    ext f
    simp
  map_mul' σ τ := by
    ext f
    simp [weilDifferentialMultiplier_mul, mul_pow]

/-- The action on rational coefficients is the twisted field action. -/
@[simp]
theorem rationalPluricanonicalRepresentation_apply (n : ℕ) (σ : F ≃ₐ[k] F) (f : F) :
    rationalPluricanonicalRepresentation hF hex hmem hω n σ f =
      weilDifferentialMultiplier hF hex hmem hω σ ^ n * σ f :=
  (rfl)

/-- The automorphism representation on `L(n(ω))`, the regular `n`-canonical sections in the
rational frame `ω^n`. -/
def pluricanonicalRepresentation (n : ℕ) :
    Representation k (F ≃ₐ[k] F)
      ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :=
  (rationalPluricanonicalRepresentation hF hex hmem hω n).subrepresentation _
    fun σ _ hf ↦ by
      rw [Submodule.mem_comap, rationalPluricanonicalRepresentation_apply]
      exact weilDifferentialMultiplier_pow_mul_apply_mem_riemannRochSpace hF hex hmem hω n σ hf

/-- In a rational frame the pluricanonical action sends `f` to `c(σ)^n σ(f)`. -/
@[simp]
theorem coe_pluricanonicalRepresentation_apply (n : ℕ) (σ : F ≃ₐ[k] F)
    (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
    (pluricanonicalRepresentation hF hex hmem hω n σ f : F) =
      weilDifferentialMultiplier hF hex hmem hω σ ^ n * σ (f : F) := by
  rw [pluricanonicalRepresentation, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply, rationalPluricanonicalRepresentation_apply]

/-- The pluricanonical action preserves the order of a section measured in its local frame,
while moving the place by the automorphism. -/
theorem ord_pluricanonicalRepresentation_apply_add_coeff (n : ℕ) (σ : F ≃ₐ[k] F)
    (P : Place k F) (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))
    (hf : (f : F) ≠ 0) :
    (σ • P).ord (pluricanonicalRepresentation hF hex hmem hω n σ f : F) +
        (n • weilDifferentialDivisor hF hex hmem hω).coeff (σ • P) =
      P.ord (f : F) + (n • weilDifferentialDivisor hF hex hmem hω).coeff P := by
  have hc := congrArg (fun D : Divisor k F ↦ D.coeff (σ • P))
    (principal_weilDifferentialMultiplier hF hex hmem hω σ)
  simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_smul, inv_smul_smul] at hc
  rw [coe_pluricanonicalRepresentation_apply,
    (σ • P).ord_mul (pow_ne_zero _ (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ))
      (by simpa using σ.injective.ne hf), Place.ord_pow, Place.ord_smul_apply]
  simp only [WeilDivisor.coeff_nsmul]
  rw [hc]
  ring

/-- The actions on rational pluricanonical coefficients respect multiplication of forms. -/
theorem rationalPluricanonicalRepresentation_add_apply_mul (m n : ℕ) (σ : F ≃ₐ[k] F)
    (f g : F) :
    rationalPluricanonicalRepresentation hF hex hmem hω (m + n) σ (f * g) =
      rationalPluricanonicalRepresentation hF hex hmem hω m σ f *
        rationalPluricanonicalRepresentation hF hex hmem hω n σ g := by
  simp only [rationalPluricanonicalRepresentation_apply, pow_add, map_mul]
  ring

/-- Rescaling the rational differential changes its multiplier by the corresponding coboundary. -/
theorem weilDifferentialMultiplier_repartitionDualMul (a : Fˣ) (σ : F ≃ₐ[k] F) :
    weilDifferentialMultiplier hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF (a : F) hmem)
        (repartitionDualMul_ne_zero hF a.ne_zero hω) σ =
      σ (a : F) / (a : F) * weilDifferentialMultiplier hF hex hmem hω σ := by
  symm
  apply (eq_weilDifferentialMultiplier_iff hF hex
    (repartitionDualMul_mem_weilDifferentialSpace hF (a : F) hmem)
    (repartitionDualMul_ne_zero hF a.ne_zero hω) σ _).mpr
  rw [repartitionRepresentation_dual_repartitionDualMul,
    ← repartitionDualMul_weilDifferentialMultiplier hF hex hmem hω σ,
    repartitionDualMul_repartitionDualMul, repartitionDualMul_repartitionDualMul]
  congr 1
  field_simp

/-- Rescaling a rational differential translates its pluricanonical divisor by a principal
divisor. -/
theorem nsmul_weilDifferentialDivisor_repartitionDualMul (n : ℕ) (a : Fˣ) :
    n • weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF (a : F) hmem)
        (repartitionDualMul_ne_zero hF a.ne_zero hω) =
      n • weilDifferentialDivisor hF hex hmem hω -
        Divisor.principal hF (a ^ (-(n : ℤ))) := by
  rw [Divisor.principal_zpow, neg_smul, sub_neg_eq_add,
    weilDifferentialDivisor_repartitionDualMul, smul_add, natCast_zsmul]
  exact add_comm _ _

/-- Changing the rational frame from `ω^n` to `(aω)^n` divides the coefficient by `a^n`.
This identifies their automorphism representations on regular pluricanonical sections. -/
def pluricanonicalChangeFrame (n : ℕ) (a : Fˣ) :
    (pluricanonicalRepresentation hF hex hmem hω n).Equiv
      (pluricanonicalRepresentation hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF (a : F) hmem)
        (repartitionDualMul_ne_zero hF a.ne_zero hω) n) :=
  Representation.Equiv.mk
    ((riemannRochSpaceEquivSubPrincipal hF (a ^ (-(n : ℤ))) _).trans
      (LinearEquiv.ofEq _ _ (congrArg riemannRochSpace
        (nsmul_weilDifferentialDivisor_repartitionDualMul hF hex hmem hω n a).symm))) (by
      intro σ
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.coe_ofEq_apply, riemannRochSpaceEquivSubPrincipal_apply,
        coe_pluricanonicalRepresentation_apply]
      rw [weilDifferentialMultiplier_repartitionDualMul hF hex hmem hω a σ]
      simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        mul_pow, div_pow, map_mul, map_inv₀, map_pow]
      field_simp)

/-- Changing the rational frame divides each coefficient by the corresponding power. -/
@[simp]
theorem coe_pluricanonicalChangeFrame_apply (n : ℕ) (a : Fˣ)
    (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
    (pluricanonicalChangeFrame hF hex hmem hω n a f : F) = (a : F)⁻¹ ^ n * (f : F) := by
  rw [pluricanonicalChangeFrame, Representation.Equiv.mk_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    riemannRochSpaceEquivSubPrincipal_apply]
  simp

/-- Returning to the original rational frame multiplies coefficients by `a^n`. -/
@[simp]
theorem coe_pluricanonicalChangeFrame_symm_apply (n : ℕ) (a : Fˣ)
    (f : riemannRochSpace (n • weilDifferentialDivisor hF hex
      (repartitionDualMul_mem_weilDifferentialSpace hF (a : F) hmem)
      (repartitionDualMul_ne_zero hF a.ne_zero hω))) :
    ((pluricanonicalChangeFrame hF hex hmem hω n a).symm f : F) = (a : F) ^ n * (f : F) := by
  have h := congrArg Subtype.val
    ((pluricanonicalChangeFrame hF hex hmem hω n a).apply_symm_apply f)
  rw [coe_pluricanonicalChangeFrame_apply] at h
  calc
    _ = (a : F) ^ n * ((a : F)⁻¹ ^ n *
        ((pluricanonicalChangeFrame hF hex hmem hω n a).symm f : F)) := by
      simp
    _ = (a : F) ^ n * (f : F) := congrArg ((a : F) ^ n * ·) h

/-- Changing the rational differential intertwines the pluricanonical representations. -/
@[simp]
theorem pluricanonicalChangeFrame_equivariant (n : ℕ) (a : Fˣ) (σ : F ≃ₐ[k] F)
    (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
    pluricanonicalChangeFrame hF hex hmem hω n a
        (pluricanonicalRepresentation hF hex hmem hω n σ f) =
      pluricanonicalRepresentation hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF (a : F) hmem)
        (repartitionDualMul_ne_zero hF a.ne_zero hω) n σ
        (pluricanonicalChangeFrame hF hex hmem hω n a f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (pluricanonicalChangeFrame hF hex hmem hω n a).toIntertwiningMap σ f

/-- For `n ≥ 2`, the `n`-canonical representation has dimension `(2n - 1)(g - 1)`
in genus at least two. -/
theorem finrank_riemannRochSpace_nsmul_weilDifferentialDivisor (n : ℕ)
    (hn : 2 ≤ n) (hg : 2 ≤ genus k F) :
    Module.finrank k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) =
      (2 * n - 1) * (genus k F - 1) := by
  have hdeg := degree_weilDifferentialDivisor hF hex hmem hω
  have hbound : 2 * (genus k F : ℤ) - 1 ≤
      Divisor.degree (n • weilDifferentialDivisor hF hex hmem hω) := by
    rw [map_nsmul, nsmul_eq_mul, hdeg]
    nlinarith
  have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hF hex hbound
  rw [map_nsmul, nsmul_eq_mul, hdeg, Divisor.dim_def] at hdim
  have hn' : 1 ≤ 2 * n := by omega
  have hg' : 1 ≤ genus k F := by omega
  zify [hn', hg'] at *
  nlinarith

/-- The tricanonical representation has dimension `5g - 5` in genus at least two. -/
theorem finrank_riemannRochSpace_three_nsmul_weilDifferentialDivisor (hg : 2 ≤ genus k F) :
    Module.finrank k (riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω)) =
      5 * genus k F - 5 := by
  rw [finrank_riemannRochSpace_nsmul_weilDifferentialDivisor hF hex hmem hω 3 (by decide) hg]
  omega

/-! ### Divisors in a pluricanonical class -/

/-- The twisting unit `c(σ)^n σ(s) / s` of an automorphism on a divisor `n (ω) + div s` of the
`n`-canonical class: its divisor measures how far `σ` moves `n (ω) + div s`
(`TauCeti.principal_pluricanonicalTwistUnit`). -/
def pluricanonicalTwistUnit (n : ℕ) (s : Fˣ) (σ : F ≃ₐ[k] F) : Fˣ :=
  Units.mk0 _ (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ) ^ n *
    (Units.map (σ : F →* F) s / s)

/-- The twisting unit of `σ` is `c(σ)^n σ(s) / s`. -/
@[simp]
theorem coe_pluricanonicalTwistUnit (n : ℕ) (s : Fˣ) (σ : F ≃ₐ[k] F) :
    (pluricanonicalTwistUnit hF hex hmem hω n s σ : F) =
      weilDifferentialMultiplier hF hex hmem hω σ ^ n * (σ (s : F) / s) := by
  simp [pluricanonicalTwistUnit]

/-- The divisor of the twisting unit is the displacement `σ D - D` of
`D = n (ω) + div s`. -/
theorem principal_pluricanonicalTwistUnit (n : ℕ) (s : Fˣ) (σ : F ≃ₐ[k] F) :
    Divisor.principal hF (pluricanonicalTwistUnit hF hex hmem hω n s σ) =
      σ • (n • weilDifferentialDivisor hF hex hmem hω + Divisor.principal hF s) -
        (n • weilDifferentialDivisor hF hex hmem hω + Divisor.principal hF s) := by
  rw [pluricanonicalTwistUnit, Divisor.principal_mul, ← zpow_natCast, Divisor.principal_zpow,
    principal_weilDifferentialMultiplier, Divisor.principal_div, Divisor.principal_smul]
  simp only [natCast_zsmul, smul_add, smul_sub]
  rw [smul_comm σ n]
  abel

/-- An automorphism `σ` moves a divisor `D = n (ω) + div s` of the `n`-canonical class to
`σ D = D + div (c(σ)^n σ(s) / s)`. -/
theorem eq_smul_sub_principal_pluricanonicalTwistUnit {D : Divisor k F} {n : ℕ} {s : Fˣ}
    (hD : D = n • weilDifferentialDivisor hF hex hmem hω + Divisor.principal hF s)
    (σ : F ≃ₐ[k] F) :
    D = σ • D - Divisor.principal hF (pluricanonicalTwistUnit hF hex hmem hω n s σ) := by
  rw [principal_pluricanonicalTwistUnit, ← hD, sub_sub_cancel]

/-- The identity automorphism has twisting unit one. -/
@[simp]
theorem pluricanonicalTwistUnit_one (n : ℕ) (s : Fˣ) :
    pluricanonicalTwistUnit hF hex hmem hω n s 1 = 1 := by
  ext
  simp

/-- The twisting units form a multiplicative cocycle, like the differential multipliers. -/
theorem pluricanonicalTwistUnit_mul (n : ℕ) (s : Fˣ) (σ τ : F ≃ₐ[k] F) :
    pluricanonicalTwistUnit hF hex hmem hω n s (σ * τ) =
      pluricanonicalTwistUnit hF hex hmem hω n s σ *
        Units.map (σ : F →* F) (pluricanonicalTwistUnit hF hex hmem hω n s τ) := by
  ext
  have hs : σ (s : F) ≠ 0 := by simp
  simp only [coe_pluricanonicalTwistUnit, weilDifferentialMultiplier_mul, AlgEquiv.mul_apply,
    Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul, map_pow, map_div₀, mul_pow]
  field_simp

variable {D : Divisor k F} {n : ℕ} {s : Fˣ}
  (hD : D = n • weilDifferentialDivisor hF hex hmem hω + Divisor.principal hF s)

/-- **The automorphism group acts linearly on the sections of a pluricanonical divisor.** For a
divisor `D = n (ω) + div s` of the `n`-canonical class, `σ` acts on `L(D)` by
`f ↦ c(σ)^n σ(s) / s · σ(f)`, the twist of `L(D)` by `σ` and the twisting unit
(`TauCeti.Divisor.riemannRochSpaceTwistEquiv`). Multiplication by `s` carries it to the
action on rational `n`-canonical coefficients
(`TauCeti.mul_coe_pluricanonicalTwist_apply`). -/
def pluricanonicalTwist :
    (F ≃ₐ[k] F) →* (riemannRochSpace D ≃ₗ[k] riemannRochSpace D) where
  toFun σ := Divisor.riemannRochSpaceTwistEquiv σ hF (pluricanonicalTwistUnit hF hex hmem hω n s σ)
    (eq_smul_sub_principal_pluricanonicalTwistUnit hF hex hmem hω hD σ)
  map_one' := by
    ext f
    simp
  map_mul' σ τ := by
    ext f
    simp only [mul_apply_eq_comp, Divisor.coe_riemannRochSpaceTwistEquiv_apply,
      pluricanonicalTwistUnit_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
      AlgEquiv.mul_apply, map_mul]
    ring

/-- The action of `σ` on `L(n (ω) + div s)` is the twist by `σ` and its twisting unit. -/
theorem pluricanonicalTwist_apply (σ : F ≃ₐ[k] F) :
    pluricanonicalTwist hF hex hmem hω hD σ =
      Divisor.riemannRochSpaceTwistEquiv σ hF (pluricanonicalTwistUnit hF hex hmem hω n s σ)
        (eq_smul_sub_principal_pluricanonicalTwistUnit hF hex hmem hω hD σ) :=
  (rfl)

/-- On `L(n (ω) + div s)`, `σ` sends `f` to `c(σ)^n σ(s) / s · σ(f)`. -/
@[simp]
theorem coe_pluricanonicalTwist_apply (σ : F ≃ₐ[k] F) (f : riemannRochSpace D) :
    (pluricanonicalTwist hF hex hmem hω hD σ f : F) =
      weilDifferentialMultiplier hF hex hmem hω σ ^ n * (σ (s : F) / s) * σ (f : F) := by
  rw [pluricanonicalTwist_apply, Divisor.coe_riemannRochSpaceTwistEquiv_apply,
    coe_pluricanonicalTwistUnit]

/-- Multiplication by `s`, which identifies `L(n (ω) + div s)` with `L(n (ω))`, intertwines the
action on `L(n (ω) + div s)` with the action `g ↦ c(σ)^n σ(g)` on rational `n`-canonical
coefficients. -/
theorem mul_coe_pluricanonicalTwist_apply (σ : F ≃ₐ[k] F) (f : riemannRochSpace D) :
    (s : F) * (pluricanonicalTwist hF hex hmem hω hD σ f : F) =
      rationalPluricanonicalRepresentation hF hex hmem hω n σ ((s : F) * f) := by
  rw [coe_pluricanonicalTwist_apply, rationalPluricanonicalRepresentation_apply, map_mul]
  field_simp

end TauCeti
