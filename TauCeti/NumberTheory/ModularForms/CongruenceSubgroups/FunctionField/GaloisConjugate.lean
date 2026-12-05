/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Invariant
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Galois
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.CuspComplementDescent
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Galois conjugates of modular forms of level `N`

Let `σ` be an automorphism of `ℂ`; it need not be continuous. For a modular form
`f = ∑ aₙ qⁿ` of weight `k` on `Γ(N)`, expanded at `∞` in `q = exp (2 π i τ / N)`, there is a
modular form of weight `k` on `Γ(N)` with expansion `∑ σ(aₙ) qⁿ`
(`ModularForm.exists_qExpansion_eq_map`); if `f` is a cusp form, so is this conjugate
(`CuspForm.exists_qExpansion_eq_map`), and the same holds for weak forms, which may have poles at
the cusps (`TauCeti.IsWeakForm.exists_laurentQExpansion_eq_mapRingHom`). As `σ` is not continuous,
the conjugate is not computed from the values of `f`. It is obtained from the action of `σ` on
the field `ℂ(X(M))` of modular functions of level `M` through their Fourier coefficients
(`TauCeti.modularFunctionCoeffAction`), which preserves the functions without poles on `ℍ`
(`TauCeti.forall_ne_infty_modularFunctionCoeffAction_iff`).

**Construction.** Put `M = 12 N`. The quotient `u = f / η^{2k}` has weight zero and is invariant
under `Γ(M)`, on which `η^{2k}` is invariant in weight `k`; since `η` has no zeros on `ℍ`, `u` is
an element of `ℂ(X(M))` without poles on `ℍ`, and so is its conjugate `u^σ`. The conjugate of
`f` is `c η^{2k} u^σ`, holomorphic on `ℍ`. The constant `c` corrects the expansion of `η^{2k}`,
which `σ` multiplies by a twelfth root of unity: its twelfth power is the expansion of `Δ^k`,
whose coefficients are integers.

**Modularity.** Let `σ (ζ_M) = ζ_M ^ d` and, for `γ ∈ SL(2, ℤ)`, let
`γ' ≡ diag(1, d) γ diag(1, d)⁻¹` modulo `M`. The coefficient action is twisted by `diag(1, d)`
under fractional linear maps (`TauCeti.modularFunctionCoeffAction_unop_modularFunctionActionZMod`),
so the translate by `γ` of the conjugate of `f` is the conjugate of `f ∣[k] γ'`: the multiplier
`σ(ε(γ')^{2k})` that `σ` puts on `u` is the multiplier `ε(γ)^{2k}` of `η^{2k}`
(`TauCeti.ModularForm.etaMultiplier_sq_eq_of_mul_diagonal_eq`). For `γ ∈ Γ(N)` also `γ' ∈ Γ(N)`,
so the conjugate is invariant under `Γ(N)`; and its expansion at every cusp is the conjugate of an
expansion of `f` at another cusp, so it is bounded, or vanishes, at every cusp when `f` is. As
`f ∣[k] γ'` only depends on `γ'` modulo `N`, the translate laws are stated with `d` and the relation
between `γ` and `γ'` taken modulo `N`.

**Level `Γ₁(N)`.** For `γ ∈ Γ₀(N)` the partner `γ'` modulo `N` lies in `Γ₀(N)` and has the same
lower right entry modulo `N`. So the conjugate of a cusp form on `Γ₁(N)`, built on `Γ(N)`, is
again invariant under `Γ₁(N)`, and conjugation commutes with every diamond operator
(`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`), in the variable `q = exp (2 π i τ)`.

## Main results

* `TauCeti.IsWeakForm.exists_laurentQExpansion_eq_mapRingHom`: the conjugate of a weak form on
  `Γ(N)`.
* `ModularForm.exists_qExpansion_eq_map`: the conjugate of a modular form on `Γ(N)`.
* `CuspForm.exists_qExpansion_eq_map`: the conjugate of a cusp form on `Γ(N)`.
* `TauCeti.IsWeakForm.exists_laurentQExpansion_slash_eq_mapRingHom`,
  `ModularForm.exists_qExpansion_slash_eq_map`, `CuspForm.exists_qExpansion_slash_eq_map`: the
  translates of these conjugates, with the explicit relation between `γ` and `γ'` modulo `N` and
  the exponent `d` with `σ (ζ_N) = ζ_N ^ d`.
* `CuspForm.exists_qExpansion_diamondOpCusp_eq_map`: the conjugate of a cusp form on `Γ₁(N)`,
  with the expansions at `∞` of all its diamond translates.
* `ModularForm.qExpansion_slash_coeff_mem`, `ModularForm.isAlgebraic_qExpansion_slash_coeff`: a
  subfield of `ℂ` containing `ζ_N` and the coefficients at `∞` of a form on a group containing
  `Γ(N)` contains its coefficients at every cusp; in particular, algebraicity at `∞` propagates
  to every cusp.
* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map`: the conjugate of a cusp form of
  nebentypus `χ` has nebentypus `σ ∘ χ`.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §§6.1–6.2, for the action of `Aut(ℂ)` on modular functions of level
  `N` through their Fourier coefficients, which this file extends to forms of weight `k`.

The construction of the conjugates on `Γ(N)`, with their translate laws and supporting results,
is that of David Roe's (roed-math) Tau Ceti contribution
[#46675](https://github.com/TauCetiProject/TauCeti/pull/46675); the transfer to `Γ₁(N)` and the
diamond operators is new here.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient UpperHalfPlane Filter
open TauCeti.RiemannSurface Asymptotics OnePoint
open scoped MatrixGroups ModularForm Real Manifold Topology

namespace TauCeti

variable {N : ℕ} {k : ℤ} {f : ℍ → ℂ}

/-- `f / η ^ (2 k)` is holomorphic when `f` is. -/
private theorem mdifferentiable_div_eta_zpow (hf : MDiff f) :
    MDiff fun τ : ℍ ↦ f τ / η τ ^ (2 * k) := by
  have h := hf.mul (ModularForm.mdifferentiable_eta_zpow (-(2 * k)))
  convert h using 1
  funext τ
  rw [Pi.mul_apply, zpow_neg, div_eq_mul_inv]

/-- For a weak form `f` of weight `k` on `Γ(N)`, the translates of `f / η ^ (2 k)` grow at most
exponentially at `i∞`. -/
private theorem exists_isBigO_div_eta_zpow_smul (hf : IsWeakForm (Gamma N) k f) (γ : SL(2, ℤ)) :
    ∃ c : ℝ, (fun τ : ℍ ↦ f (γ • τ) / η (γ • τ : ℍ) ^ (2 * k)) =O[atImInfty]
      fun τ ↦ Real.exp (c * τ.im) := by
  obtain ⟨C, hC⟩ := hf.exists_isBigO_exp γ
  have h := (hC.mul (ModularForm.isBigO_eta_zpow_atImInfty (-(2 * k)))).const_mul_left
    (ModularForm.etaMultiplier γ ^ (2 * k))⁻¹
  refine ⟨C + -(π * ((-(2 * k) : ℤ) : ℝ) / 12), h.congr (fun τ ↦ ?_) fun τ ↦ ?_⟩
  · rw [ModularForm.div_eta_smul_zpow_two_mul, zpow_neg, div_eq_mul_inv]
  · rw [← Real.exp_add]
    ring_nf

variable [NeZero N]

variable (k) in
/-- **The modular function `f / η ^ (2 k)` of level `12 N`.** For a weak form `f` of weight `k`
on `Γ(N)`, the quotient `f / η ^ (2 k)` has weight zero and is invariant under `Γ(12 N)`, since
`η ^ (2 k)` is invariant there in weight `k`; it is holomorphic on the upper half-plane and of
exponential growth at every cusp. -/
private def divEtaZPow (hf : IsWeakForm (Gamma N) k f) :
    MeromorphicFunction ((Gamma (12 * N)).map sl2zToPSL2R).CompactifiedQuotient :=
  meromorphicFunctionOfGammaInvariant (fun τ ↦ f τ / η τ ^ (2 * k))
    (mdifferentiable_div_eta_zpow hf.mdifferentiable)
    (fun γ hγ τ ↦ by
      rw [ModularForm.div_eta_smul_zpow_two_mul,
        hf.slash_eq γ (Gamma_le_Gamma_of_dvd (dvd_mul_left N 12) hγ),
        ModularForm.etaMultiplier_zpow_eq_one_of_mem_Gamma (even_two_mul k)
          ⟨k * N, by push_cast; ring⟩ hγ, inv_one, one_mul])
    (exists_isBigO_div_eta_zpow_smul hf)

private theorem divEtaZPow_ofQuotient_mk (hf : IsWeakForm (Gamma N) k f) (τ : ℍ) :
    divEtaZPow k hf (ofQuotient (Quotient.mk _ τ)) = ((f τ / η τ ^ (2 * k) : ℂ) : OnePoint ℂ) :=
  meromorphicFunctionOfGammaInvariant_ofQuotient_mk _ _ _ τ

/-- **Fractional linear maps on `f / η ^ (2 k)`.** Composing `f / η ^ (2 k)` with `γ ∈ SL(2, ℤ)`
gives `ε(γ) ^ (-2 k)` times the quotient `(f ∣[k] γ) / η ^ (2 k)`. -/
private theorem unop_modularFunctionAction_divEtaZPow (hf : IsWeakForm (Gamma N) k f)
    (γ : SL(2, ℤ)) :
    unop (modularFunctionAction (12 * N) γ) (divEtaZPow k hf) =
      algebraMap ℂ _ (ModularForm.etaMultiplier γ ^ (2 * k))⁻¹ *
        divEtaZPow k (hf.slash_of_normal γ) :=
  meromorphicFunction_ext fun τ ↦ by
    rw [modularFunctionAction_apply_ofQuotient, divEtaZPow_ofQuotient_mk,
      MeromorphicFunction.mul_apply_of_eq_coe (by rw [MeromorphicFunction.coe_algebraMap])
        (divEtaZPow_ofQuotient_mk _ τ), ModularForm.div_eta_smul_zpow_two_mul]

/-- The conjugate `(f / η ^ (2 k))^σ` has no pole on the upper half-plane. -/
private theorem coeffAction_divEtaZPow_ne_infty (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f)
    (τ : ℍ) :
    modularFunctionCoeffAction (12 * N) σ (divEtaZPow k hf) (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  (forall_ne_infty_modularFunctionCoeffAction_iff σ _).2
    (fun τ ↦ by rw [divEtaZPow_ofQuotient_mk]; exact OnePoint.coe_ne_infty _) τ

variable (k) in
/-- The function `η ^ (2 k) (f / η ^ (2 k))^σ` on the upper half-plane, which is the conjugate of
`f` up to a twelfth root of unity. -/
private def conjAux (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f) (τ : ℍ) : ℂ :=
  η τ ^ (2 * k) * (modularFunctionCoeffAction (12 * N) σ (divEtaZPow k hf)).finitePart
    (ofQuotient (Quotient.mk _ τ))

private theorem conjAux_def (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f) :
    conjAux k σ hf = (fun τ : ℍ ↦ η τ ^ (2 * k)) * fun τ ↦
      (modularFunctionCoeffAction (12 * N) σ (divEtaZPow k hf)).finitePart
        (ofQuotient (Quotient.mk _ τ)) :=
  rfl

private theorem mdifferentiable_conjAux (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f) :
    MDiff (conjAux k σ hf) :=
  conjAux_def σ hf ▸ (ModularForm.mdifferentiable_eta_zpow (2 * k)).mul fun τ ↦
    (MeromorphicFunction.mdifferentiableAt_finitePart
      (coeffAction_divEtaZPow_ne_infty σ hf τ)).comp τ
        ((mdifferentiable_ofQuotient _).comp τ (Subgroup.mdifferentiable_quotientMk _ τ))

/-- **The translates of the conjugate.** Let `σ (ζ_{12N}) = ζ_{12N} ^ d` and let
`γ' diag(1, d) = diag(1, d) γ` modulo `12 N`. Then the translate by `γ` of the conjugate of `f` is
the conjugate of the translate `f ∣[k] γ'`: the twist `σ (ε(γ') ^ (2 k))` that `σ` puts on the
transformation of `f / η ^ (2 k)` is the factor `ε(γ) ^ (2 k)` of `η ^ (2 k)`. -/
private theorem conjAux_slash {σ : ℂ ≃+* ℂ} {d : (ZMod (12 * N))ˣ}
    (hσ : σ (ZMod.stdAddChar (1 : ZMod (12 * N))) = ZMod.stdAddChar (d : ZMod (12 * N)))
    (hf : IsWeakForm (Gamma N) k f) {γ γ' : SL(2, ℤ)}
    (h : ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ' :
        SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
          Matrix.diagonal ![1, (d : ZMod (12 * N))] =
        Matrix.diagonal ![1, (d : ZMod (12 * N))] *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ)) :
    conjAux k σ hf ∣[k] γ = conjAux k σ (hf.slash_of_normal γ') := by
  have hw (τ : ℍ) :
      (modularFunctionCoeffAction (12 * N) σ (divEtaZPow k hf)).finitePart
          (ofQuotient (Quotient.mk _ (γ • τ))) =
        (σ (ModularForm.etaMultiplier γ' ^ (2 * k)))⁻¹ *
          (modularFunctionCoeffAction (12 * N) σ (divEtaZPow k (hf.slash_of_normal γ'))).finitePart
            (ofQuotient (Quotient.mk _ τ)) := by
    refine MeromorphicFunction.finitePart_of_eq_coe ?_
    rw [← modularFunctionAction_apply_ofQuotient γ, ← modularFunctionActionZMod_map,
      ← modularFunctionCoeffAction_unop_modularFunctionActionZMod hσ h,
      modularFunctionActionZMod_map, unop_modularFunctionAction_divEtaZPow, map_mul,
      modularFunctionCoeffAction_algebraMap, map_inv₀]
    exact MeromorphicFunction.mul_apply_of_eq_coe (by rw [MeromorphicFunction.coe_algebraMap])
      (MeromorphicFunction.coe_finitePart (coeffAction_divEtaZPow_ne_infty σ _ τ)).symm
  have hε : ModularForm.etaMultiplier γ ^ (2 * k) =
      σ (ModularForm.etaMultiplier γ' ^ (2 * k)) := by
    rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, map_zpow₀,
      ModularForm.etaMultiplier_sq_eq_of_mul_diagonal_eq (dvd_mul_right 12 N)
        (σ := (σ : ℂ →+* ℂ)) hσ h, RingHom.coe_coe]
  ext τ
  have hden : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hε₀ : σ (ModularForm.etaMultiplier γ' ^ (2 * k)) ≠ 0 :=
    (map_ne_zero σ).2 (zpow_ne_zero _ (ModularForm.etaMultiplier_ne_zero γ'))
  rw [_root_.ModularForm.SL_slash_apply, conjAux, conjAux, hw, ModularForm.eta_smul_zpow_two_mul,
    hε, ModularGroup.denom_apply, zpow_neg]
  field_simp

/-! ### Laurent expansions at `∞` -/

omit [NeZero N] in
/-- `24 ∣ 2 k · 12 N`, so `η ^ (2 k)` has period `12 N` (`ModularForm.periodic_eta_zpow`). -/
private theorem dvd_two_mul_twelve_mul : (24 : ℤ) ∣ 2 * k * ((12 * N : ℕ) : ℤ) :=
  ⟨k * N, by push_cast; ring⟩

private theorem twelve_mul_pos : (0 : ℝ) < ((12 * N : ℕ) : ℝ) := by
  have := NeZero.pos N
  positivity

private theorem meromorphicAt_cuspFunction_finitePart_ofQuotient
    (F : MeromorphicFunction ((Gamma (12 * N)).map sl2zToPSL2R).CompactifiedQuotient) :
    _root_.MeromorphicAt (cuspFunction ((12 * N : ℕ) : ℝ)
      fun τ ↦ F.finitePart (ofQuotient (Quotient.mk _ τ))) 0 := by
  simpa using Subgroup.CompactifiedQuotient.meromorphicAt_cuspFunction_finitePart
    (cuspDatumInftyGamma (12 * N)) F

private theorem periodic_finitePart_ofQuotient
    (F : MeromorphicFunction ((Gamma (12 * N)).map sl2zToPSL2R).CompactifiedQuotient) :
    Function.Periodic ((fun τ ↦ F.finitePart (ofQuotient (Quotient.mk _ τ))) ∘ ofComplex)
      ((12 * N : ℕ) : ℝ) := by
  simpa using Subgroup.CompactifiedQuotient.periodic_finitePart (cuspDatumInftyGamma (12 * N)) F

private theorem finitePart_divEtaZPow (hf : IsWeakForm (Gamma N) k f) (τ : ℍ) :
    (divEtaZPow k hf).finitePart (ofQuotient (Quotient.mk _ τ)) = f τ / η τ ^ (2 * k) :=
  MeromorphicFunction.finitePart_of_eq_coe (divEtaZPow_ofQuotient_mk hf τ)

/-- A weak form on `Γ(N)` is the product of `η ^ (2 k)` and the pullback of `f / η ^ (2 k)`. -/
private theorem eq_eta_zpow_mul_finitePart (hf : IsWeakForm (Gamma N) k f) :
    f = (fun τ : ℍ ↦ η τ ^ (2 * k)) *
      fun τ ↦ (divEtaZPow k hf).finitePart (ofQuotient (Quotient.mk _ τ)) := by
  funext τ
  rw [Pi.mul_apply, finitePart_divEtaZPow,
    mul_div_cancel₀ _ (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))]

/-- The Laurent expansion at period `12 N` of a weak form on `Γ(N)` factors through
`f = η ^ (2 k) (f / η ^ (2 k))`. -/
private theorem laurentQExpansion_eq_mul (hf : IsWeakForm (Gamma N) k f) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) f =
      TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (fun τ : ℍ ↦ η τ ^ (2 * k)) *
        Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma (12 * N))
          (divEtaZPow k hf) := by
  conv_lhs => rw [eq_eta_zpow_mul_finitePart hf]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (ModularForm.meromorphicAt_cuspFunction_eta_zpow dvd_two_mul_twelve_mul)
    (meromorphicAt_cuspFunction_finitePart_ofQuotient _), laurentQExpansion_cuspDatumInftyGamma]

private theorem laurentQExpansion_conjAux (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (conjAux k σ hf) =
      TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (fun τ : ℍ ↦ η τ ^ (2 * k)) *
        HahnSeries.mapRingHom (σ : ℂ →+* ℂ)
          (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma (12 * N))
            (divEtaZPow k hf)) := by
  rw [← laurentQExpansion_modularFunctionCoeffAction, laurentQExpansion_cuspDatumInftyGamma,
    ← TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (ModularForm.meromorphicAt_cuspFunction_eta_zpow dvd_two_mul_twelve_mul)
      (meromorphicAt_cuspFunction_finitePart_ofQuotient _), conjAux_def]

private theorem meromorphicAt_cuspFunction_conjAux (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f) :
    _root_.MeromorphicAt (cuspFunction ((12 * N : ℕ) : ℝ) (conjAux k σ hf)) 0 :=
  conjAux_def σ hf ▸ UpperHalfPlane.meromorphicAt_cuspFunction_mul
    (ModularForm.meromorphicAt_cuspFunction_eta_zpow dvd_two_mul_twelve_mul)
    (meromorphicAt_cuspFunction_finitePart_ofQuotient _)

private theorem periodic_conjAux (σ : ℂ ≃+* ℂ) (hf : IsWeakForm (Gamma N) k f) :
    Function.Periodic (conjAux k σ hf ∘ ofComplex) ((12 * N : ℕ) : ℝ) :=
  conjAux_def σ hf ▸
    (ModularForm.periodic_eta_zpow dvd_two_mul_twelve_mul).mul (periodic_finitePart_ofQuotient _)

/-- **The conjugate of the expansion of `η ^ (2 k)`.** Applying `σ` to the coefficients of the
expansion of `η ^ (2 k)` at period `12 N` multiplies it by a constant: the twelfth power
of that expansion is the expansion of `Δ ^ k`, which has integer coefficients, so the ratio is a
twelfth root of unity. -/
private theorem exists_mapRingHom_laurentQExpansion_eta_zpow (σ : ℂ →+* ℂ) :
    ∃ c : ℂ, HahnSeries.mapRingHom σ
        (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) fun τ : ℍ ↦ η τ ^ (2 * k)) =
      HahnSeries.C c *
        TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) fun τ : ℍ ↦ η τ ^ (2 * k) := by
  set A := TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) fun τ : ℍ ↦ η τ ^ (2 * k)
  set Δ : ℍ → ℂ := ⇑CuspForm.discriminant
  set d : ℕ+ := ⟨12 * N, Nat.mul_pos (by norm_num) (NeZero.pos N)⟩
  have hΔan : AnalyticAt ℂ (cuspFunction 1 Δ) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL
  have hΔper : Function.Periodic ((Δ ^ k) ∘ ofComplex) 1 :=
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL).comp (· ^ k)
  have hpow : (fun τ : ℍ ↦ η τ ^ (2 * k)) ^ 12 = Δ ^ k := by
    funext τ
    simp only [Pi.pow_apply, Δ, CuspForm.coe_discriminant, ModularForm.discriminant]
    rw [← zpow_natCast, ← zpow_natCast _ 24, ← zpow_mul, ← zpow_mul]
    ring_nf
  -- `A ^ 12` is the expansion of `Δ ^ k`, which `σ` fixes
  have hA12 : A ^ 12 = TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (Δ ^ k) := by
    rw [← TauCeti.UpperHalfPlane.laurentQExpansion_pow
      (ModularForm.meromorphicAt_cuspFunction_eta_zpow dvd_two_mul_twelve_mul), hpow]
  have hΔk : TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (Δ ^ k) =
      LaurentSeries.expand ℂ d ((qExpansion 1 Δ : LaurentSeries ℂ) ^ k) := by
    -- `laurentQExpansion_pnat_mul` expands from period `1` to period `d * 1`, so the period
    -- `12 N` is first written in that form
    rw [show ((12 * N : ℕ) : ℝ) = ((d : ℕ) : ℝ) * 1 by simp [d],
      TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hΔper
        (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hΔan.meromorphicAt k),
      TauCeti.UpperHalfPlane.laurentQExpansion_zpow hΔan.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔan]
  have hq0 : (qExpansion 1 Δ : LaurentSeries ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : LaurentSeries ℂ ↦ x.coeff ((1 : ℕ) : ℤ)) h
    simp only [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at h1
    exact one_ne_zero (ModularForm.discriminant_qExpansion_coeff_one.symm.trans h1)
  have hA0 : A ≠ 0 := by
    intro h
    have := hA12.trans hΔk
    rw [h, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (LaurentSeries.expand_injective d)]
      at this
    exact zpow_ne_zero k hq0 this
  -- so `σ(A) / A` is a twelfth root of unity in the field of Laurent series
  have hroot : (HahnSeries.mapRingHom σ A / A) ^ 12 = 1 := by
    have hfix : HahnSeries.mapRingHom σ
        (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (Δ ^ k)) =
          TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (Δ ^ k) :=
      ModularForm.mapRingHom_laurentQExpansion_discriminant_zpow σ k
    rw [div_pow, ← map_pow, hA12, hfix, ← hA12, div_self (pow_ne_zero _ hA0)]
  have hprim : IsPrimitiveRoot (HahnSeries.C (Complex.exp (2 * π * Complex.I / (12 : ℕ))) :
      LaurentSeries ℂ) 12 :=
    (Complex.isPrimitiveRoot_exp 12 (by norm_num)).map_of_injective HahnSeries.C_injective
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hroot
  refine ⟨Complex.exp (2 * π * Complex.I / (12 : ℕ)) ^ i, ?_⟩
  rw [map_pow, hi, div_mul_cancel₀ _ hA0]

private theorem conjAux_congr (σ : ℂ ≃+* ℂ) {f₁ f₂ : ℍ → ℂ} (hf₁ : IsWeakForm (Gamma N) k f₁)
    (hf₂ : IsWeakForm (Gamma N) k f₂) (h : f₁ = f₂) : conjAux k σ hf₁ = conjAux k σ hf₂ := by
  subst h
  rfl

omit [NeZero N] in
/-- A weak form on `Γ(N)` has period `12 N`. -/
private theorem IsWeakForm.periodic_twelve_mul (hf : IsWeakForm (Gamma N) k f) :
    Function.Periodic (f ∘ ofComplex) ((12 * N : ℕ) : ℝ) := by
  simpa [mul_comm] using hf.periodic_level.nat_mul 12

/-- The cusp function of a weak form on `Γ(N)` at period `12 N` is meromorphic at `0`. -/
private theorem IsWeakForm.meromorphicAt_twelve_mul (hf : IsWeakForm (Gamma N) k f) :
    _root_.MeromorphicAt (cuspFunction ((12 * N : ℕ) : ℝ) f) 0 := by
  simpa using TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul
    (Nat.cast_pos.2 (NeZero.pos N)) hf.periodic_level hf.meromorphicAt_cuspFunction_level 12

/-- The Laurent expansion at period `12 N` of a weak form on `Γ(N)` is its expansion at period
`N` in the variable `q ^ 12`. -/
private theorem IsWeakForm.laurentQExpansion_twelve_mul (hf : IsWeakForm (Gamma N) k f) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) f =
      LaurentSeries.expand ℂ 12 (TauCeti.UpperHalfPlane.laurentQExpansion N f) := by
  simpa using
    TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hf.periodic_level
      hf.meromorphicAt_cuspFunction_level 12

/-- **Conjugates of weak forms, with their translates.** Let `σ (ζ_{12N}) = ζ_{12N} ^ d`. For a
weak form `f` of weight `k` on `Γ(N)`, some weak form `g` of weight `k` on `Γ(N)` has, whenever
`γ' diag(1, d) = diag(1, d) γ` modulo `12 N`, the `σ`-conjugate of the expansion of `f ∣[k] γ'` at
period `12 N` as the expansion of `g ∣[k] γ`. -/
private theorem IsWeakForm.exists_conj {σ : ℂ ≃+* ℂ} {d : (ZMod (12 * N))ˣ}
    (hd : σ (ZMod.stdAddChar (1 : ZMod (12 * N))) = ZMod.stdAddChar (d : ZMod (12 * N)))
    (hf : IsWeakForm (Gamma N) k f) :
    ∃ g : ℍ → ℂ, IsWeakForm (Gamma N) k g ∧ ∀ γ γ' : SL(2, ℤ),
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ' :
        SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
          Matrix.diagonal ![1, (d : ZMod (12 * N))] =
        Matrix.diagonal ![1, (d : ZMod (12 * N))] *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ) →
        TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (g ∣[k] γ) =
          HahnSeries.mapRingHom (σ : ℂ →+* ℂ)
            (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (f ∣[k] γ')) := by
  obtain ⟨c, hc⟩ :=
    exists_mapRingHom_laurentQExpansion_eta_zpow (N := N) (k := k) (σ : ℂ →+* ℂ)
  -- the conjugate of a weak form, normalized by `c`
  have hL {F : ℍ → ℂ} (hF : IsWeakForm (Gamma N) k F) :
      TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (c • conjAux k σ hF) =
        HahnSeries.mapRingHom (σ : ℂ →+* ℂ)
          (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) F) := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_smul (meromorphicAt_cuspFunction_conjAux σ hF),
      laurentQExpansion_conjAux, laurentQExpansion_eq_mul hF, map_mul, hc,
      ← HahnSeries.C_mul_eq_smul, mul_assoc]
  have hslash {γ γ' : SL(2, ℤ)}
      (h : ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ' :
          SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
            Matrix.diagonal ![1, (d : ZMod (12 * N))] =
          Matrix.diagonal ![1, (d : ZMod (12 * N))] *
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ)) :
      (c • conjAux k σ hf) ∣[k] γ = c • conjAux k σ (hf.slash_of_normal γ') := by
    rw [_root_.ModularForm.SL_smul_slash, conjAux_slash hd hf h]
  refine ⟨c • conjAux k σ hf, ⟨(mdifferentiable_conjAux σ hf).const_smul c, fun γ hγ ↦ ?_,
    fun γ ↦ ?_⟩, fun γ γ' h ↦ by rw [hslash h, hL]⟩
  · obtain ⟨γ', hmem, h⟩ := exists_map_mul_diagonal_eq (dvd_mul_left N 12) d γ
    rw [hslash h, conjAux_congr σ _ hf (hf.slash_eq γ' (hmem hγ))]
  · obtain ⟨γ', -, h⟩ := exists_map_mul_diagonal_eq (dvd_mul_left N 12) d γ
    rw [hslash h]
    exact UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction twelve_mul_pos
      ((periodic_conjAux σ _).smul c)
      (((meromorphicAt_cuspFunction_conjAux σ _).const_smul c).congr
        (UpperHalfPlane.cuspFunction_map_eventuallyEq (c • ·) _).symm)

/-! ### Conjugates of weak forms, modular forms and cusp forms -/

variable {F : Type*} [FunLike F ℍ ℂ]

/-- The Laurent expansions at every cusp, at period `12 N`, of a modular form on `Γ(N)` have no
negative powers. -/
private theorem orderTop_laurentQExpansion_slash_nonneg [ModularFormClass F (Gamma N) k] (f : F)
    (γ : SL(2, ℤ)) :
    0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (⇑f ∣[k] γ)).orderTop := by
  have hf := (ModularFormClass.isWeakForm f).slash_of_normal γ
  rw [TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hf.meromorphicAt_twelve_mul]
  exact (UpperHalfPlane.analyticAt_cuspFunction_zero twelve_mul_pos hf.periodic_twelve_mul
    hf.mdifferentiable (ModularFormClass.bdd_at_infty_slash f γ)).meromorphicOrderAt_nonneg

/-- The cusp functions at period `N` of the translates of a modular form on `Γ(N)` are analytic at
`0`. -/
private theorem analyticAt_cuspFunction_slash [ModularFormClass F (Gamma N) k] (f : F)
    (γ : SL(2, ℤ)) : AnalyticAt ℂ (cuspFunction N (⇑f ∣[k] γ)) 0 := by
  simpa only [CongruenceSubgroup.strictLevel_Gamma] using
    ModularFormClass.analyticAt_cuspFunction_slash (Γ := Gamma N) f γ

/-- **Conjugates of modular forms, with their translates.** The conjugate of a modular form of
level `N` is a modular form, and the expansion of its translate by `γ` at period `12 N` is the
conjugate of that of the translate of the original form by `γ'`, when
`γ' diag(1, d) = diag(1, d) γ` modulo `12 N`. -/
private theorem exists_conj_modularForm [ModularFormClass F (Gamma N) k] (f : F)
    {σ : ℂ ≃+* ℂ} {d : (ZMod (12 * N))ˣ}
    (hd : σ (ZMod.stdAddChar (1 : ZMod (12 * N))) = ZMod.stdAddChar (d : ZMod (12 * N))) :
    ∃ g : ModularForm (Gamma N) k, ∀ γ γ' : SL(2, ℤ),
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ' :
        SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
          Matrix.diagonal ![1, (d : ZMod (12 * N))] =
        Matrix.diagonal ![1, (d : ZMod (12 * N))] *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (12 * N))) γ) →
        TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (⇑g ∣[k] γ) =
          HahnSeries.mapRingHom (σ : ℂ →+* ℂ)
            (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (⇑f ∣[k] γ')) := by
  obtain ⟨g, hg, hγ⟩ := (ModularFormClass.isWeakForm f).exists_conj hd
  have hbdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (g ∣[k] γ) := by
    obtain ⟨γ', -, h⟩ := exists_map_mul_diagonal_eq (dvd_mul_left N 12) d γ
    have hg' := hg.slash_of_normal γ
    refine (TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero twelve_mul_pos
      hg'.periodic_twelve_mul hg'.meromorphicAt_twelve_mul ?_).isBigO_one ℝ
    rw [hγ γ γ' h, HahnSeries.orderTop_mapRingHom_of_injective _ σ.injective]
    exact orderTop_laurentQExpansion_slash_nonneg f γ'
  obtain ⟨G, rfl⟩ := (exists_modularForm_coe_eq_iff).2 ⟨hg, hbdd⟩
  exact ⟨G, hγ⟩

/-- **The twist modulo `N`.** If `σ (ζ_N) = ζ_N ^ d`, then `σ (ζ_{12N}) = ζ_{12N} ^ e` for a
unit `e` modulo `12 N` reducing to `d`. So when `γ' diag(1, d) = diag(1, d) γ` modulo `N`, some
`γ''` with `γ'' diag(1, e) = diag(1, e) γ` modulo `12 N` has `γ'⁻¹ γ'' ∈ Γ(N)` and therefore
translates weak forms on `Γ(N)` as `γ'` does. -/
private theorem exists_twist_twelve_mul {σ : ℂ ≃+* ℂ} {d : (ZMod N)ˣ}
    (hd : σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d : ZMod N)) :
    ∃ e : (ZMod (12 * N))ˣ,
      σ (ZMod.stdAddChar (1 : ZMod (12 * N))) = ZMod.stdAddChar (e : ZMod (12 * N)) ∧
      ∀ γ γ' : SL(2, ℤ),
        ((γ' : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
            Matrix.diagonal ![1, (d : ZMod N)] =
          Matrix.diagonal ![1, (d : ZMod N)] * (γ : SL(2, ZMod N)) →
        ∃ γ'' : SL(2, ℤ),
          ((γ'' : SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
              Matrix.diagonal ![1, (e : ZMod (12 * N))] =
            Matrix.diagonal ![1, (e : ZMod (12 * N))] * (γ : SL(2, ZMod (12 * N))) ∧
          γ'⁻¹ * γ'' ∈ Gamma N := by
  obtain ⟨e, he⟩ := ZMod.exists_map_stdAddChar_one_eq (N := 12 * N) σ
  let ρ := ZMod.castHom (dvd_mul_left N 12) (ZMod N)
  -- `ζ_N = ζ_{12N} ^ 12`, so `e` reduces to `d` modulo `N`
  have hρ (x : ZMod (12 * N)) : ZMod.stdAddChar (ρ x) = ZMod.stdAddChar x ^ 12 := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hed : Units.map (ρ : ZMod (12 * N) →* ZMod N) e = d :=
    Units.ext <| ZMod.injective_stdAddChar <| by
      rw [Units.coe_map, MonoidHom.coe_ofClass, hρ, ← he, ← map_pow, ← hρ, map_one, hd]
  refine ⟨e, he, fun γ γ' h ↦ ?_⟩
  obtain ⟨γ'', -, h''⟩ := exists_map_mul_diagonal_eq (dvd_mul_left N 12) e γ
  refine ⟨γ'', h'', ?_⟩
  -- modulo `N`, both `γ''` and `γ'` are the conjugate of `γ` by `diag(1, d)`
  have hγ : (γ'' : SL(2, ZMod N)) = γ' := by
    rw [← Matrix.SpecialLinearGroup.map_intCast_coe ρ γ'',
      ← (Matrix.SpecialLinearGroup.conjDiagonal_eq_iff e).2 h'',
      Matrix.SpecialLinearGroup.map_conjDiagonal, hed, Matrix.SpecialLinearGroup.map_intCast_coe,
      (Matrix.SpecialLinearGroup.conjDiagonal_eq_iff d).2 h]
  exact Gamma_mem'.2 (by rw [map_mul, map_inv, hγ, inv_mul_cancel])

/-- Transfer the translate law from period `12 N` to period `N`, replacing a lifted partner
by any partner with the same slash action on weak forms of level `N`. -/
private theorem laurentQExpansion_slash_eq_mapRingHom_of_twelve_mul {g : ℍ → ℂ}
    (hf : IsWeakForm (Gamma N) k f) (hg : IsWeakForm (Gamma N) k g)
    {σ : ℂ →+* ℂ} {e : (ZMod (12 * N))ˣ} (γ γ' : SL(2, ℤ))
    (htwist : ∃ γ'' : SL(2, ℤ),
      ((γ'' : SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
          Matrix.diagonal ![1, (e : ZMod (12 * N))] =
        Matrix.diagonal ![1, (e : ZMod (12 * N))] * (γ : SL(2, ZMod (12 * N))) ∧
      γ'⁻¹ * γ'' ∈ Gamma N)
    (hγ : ∀ γ'' : SL(2, ℤ),
      ((γ'' : SL(2, ZMod (12 * N))) : Matrix (Fin 2) (Fin 2) (ZMod (12 * N))) *
          Matrix.diagonal ![1, (e : ZMod (12 * N))] =
        Matrix.diagonal ![1, (e : ZMod (12 * N))] * (γ : SL(2, ZMod (12 * N))) →
      TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (g ∣[k] γ) =
        HahnSeries.mapRingHom σ
          (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (f ∣[k] γ''))) :
    TauCeti.UpperHalfPlane.laurentQExpansion N (g ∣[k] γ) =
      HahnSeries.mapRingHom σ
        (TauCeti.UpperHalfPlane.laurentQExpansion N (f ∣[k] γ')) := by
  obtain ⟨γ'', h'', hmem⟩ := htwist
  have hslash : f ∣[k] γ'' = f ∣[k] γ' := by
    calc f ∣[k] γ'' = (f ∣[k] γ') ∣[k] (γ'⁻¹ * γ'') := by
          rw [← SlashAction.slash_mul, mul_inv_cancel_left]
      _ = f ∣[k] γ' := (hf.slash_of_normal γ').slash_eq _ hmem
  apply LaurentSeries.expand_injective (R := ℂ) 12
  rw [← hslash, ← (hg.slash_of_normal γ).laurentQExpansion_twelve_mul, hγ γ'' h'',
    (hf.slash_of_normal γ'').laurentQExpansion_twelve_mul, LaurentSeries.mapRingHom_expand]

/-- **Galois conjugates of weak forms, with their translates.** Let `σ` be an automorphism of `ℂ`,
which need not be continuous, with `σ (ζ_N) = ζ_N ^ d` for `ζ_N = exp (2 π i / N)`.
For a weak form `f` of weight `k` on `Γ(N)` there is a weak form `g` of weight `k` on `Γ(N)` such
that, whenever `γ' diag(1, d) = diag(1, d) γ` modulo `N`, the Laurent expansion of `g ∣[k] γ`
at `∞`, in `q = exp (2 π i τ / N)`, is obtained by applying `σ` to every coefficient of that of
`f ∣[k] γ'`. -/
theorem IsWeakForm.exists_laurentQExpansion_slash_eq_mapRingHom {σ : ℂ ≃+* ℂ}
    {d : (ZMod N)ˣ}
    (hd : σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d : ZMod N))
    (hf : IsWeakForm (Gamma N) k f) :
    ∃ g : ℍ → ℂ, IsWeakForm (Gamma N) k g ∧ ∀ γ γ' : SL(2, ℤ),
      ((γ' : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          Matrix.diagonal ![1, (d : ZMod N)] =
        Matrix.diagonal ![1, (d : ZMod N)] * (γ : SL(2, ZMod N)) →
        TauCeti.UpperHalfPlane.laurentQExpansion N (g ∣[k] γ) =
          HahnSeries.mapRingHom (σ : ℂ →+* ℂ)
            (TauCeti.UpperHalfPlane.laurentQExpansion N (f ∣[k] γ')) := by
  obtain ⟨e, he, htwist⟩ := exists_twist_twelve_mul hd
  obtain ⟨g, hg, hγ⟩ := hf.exists_conj he
  exact ⟨g, hg, fun γ γ' h ↦
    laurentQExpansion_slash_eq_mapRingHom_of_twelve_mul hf hg γ γ' (htwist γ γ' h) (hγ γ)⟩

/-- **Galois conjugates of weak forms.** For a weak form `f` of weight `k` on `Γ(N)` and an
automorphism `σ` of `ℂ`, which need not be continuous, there is a weak form of weight `k` on
`Γ(N)` whose Laurent expansion at `∞`, in `q = exp (2 π i τ / N)`, is obtained by applying `σ` to
every coefficient of that of `f`. -/
theorem IsWeakForm.exists_laurentQExpansion_eq_mapRingHom (hf : IsWeakForm (Gamma N) k f)
    (σ : ℂ ≃+* ℂ) :
    ∃ g : ℍ → ℂ, IsWeakForm (Gamma N) k g ∧
      TauCeti.UpperHalfPlane.laurentQExpansion N g =
        HahnSeries.mapRingHom (σ : ℂ →+* ℂ) (TauCeti.UpperHalfPlane.laurentQExpansion N f) := by
  obtain ⟨d, hd⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
  obtain ⟨g, hg, h⟩ := hf.exists_laurentQExpansion_slash_eq_mapRingHom hd
  exact ⟨g, hg, by simpa only [SlashAction.slash_one] using h 1 1 (by simp)⟩

end TauCeti

namespace ModularForm

open TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Galois conjugates of modular forms of level `N`, with their translates.** Let `σ` be an
automorphism of `ℂ`, which need not be continuous, with `σ (ζ_N) = ζ_N ^ d` for
`ζ_N = exp (2 π i / N)`. For a modular form `f` of weight `k` on `Γ(N)` there is a modular
form `g` of weight `k` on `Γ(N)` such that, whenever `γ' diag(1, d) = diag(1, d) γ` modulo
`N`, the `q`-expansion of `g ∣[k] γ` at `∞`, in `q = exp (2 π i τ / N)`, is obtained by
applying `σ` to every coefficient of that of `f ∣[k] γ'`. -/
theorem exists_qExpansion_slash_eq_map (f : ModularForm (Gamma N) k) {σ : ℂ ≃+* ℂ}
    {d : (ZMod N)ˣ}
    (hd : σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d : ZMod N)) :
    ∃ g : ModularForm (Gamma N) k, ∀ γ γ' : SL(2, ℤ),
      ((γ' : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          Matrix.diagonal ![1, (d : ZMod N)] =
        Matrix.diagonal ![1, (d : ZMod N)] * (γ : SL(2, ZMod N)) →
        qExpansion N (⇑g ∣[k] γ) = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N (⇑f ∣[k] γ')) := by
  obtain ⟨e, he, htwist⟩ := exists_twist_twelve_mul hd
  obtain ⟨g, hγ⟩ := exists_conj_modularForm f he
  refine ⟨g, fun γ γ' h ↦ ?_⟩
  exact (TauCeti.UpperHalfPlane.qExpansion_eq_map_iff_laurentQExpansion_eq_mapRingHom _
    (analyticAt_cuspFunction_slash f γ') (analyticAt_cuspFunction_slash g γ)).2
    (laurentQExpansion_slash_eq_mapRingHom_of_twelve_mul
      (ModularFormClass.isWeakForm f) (ModularFormClass.isWeakForm g) γ γ'
      (htwist γ γ' h) (hγ γ))

/-- **Galois conjugates of modular forms of level `N`.** For a modular form `f` of weight `k` on
`Γ(N)` and an automorphism `σ` of `ℂ`, which need not be continuous, there is a modular form of
weight `k` on `Γ(N)` whose `q`-expansion at `∞`, in `q = exp (2 π i τ / N)`, is obtained by
applying `σ` to every coefficient of that of `f`. -/
theorem exists_qExpansion_eq_map (f : ModularForm (Gamma N) k) (σ : ℂ ≃+* ℂ) :
    ∃ g : ModularForm (Gamma N) k,
      qExpansion N g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N f) := by
  obtain ⟨d, hd⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
  obtain ⟨g, h⟩ := f.exists_qExpansion_slash_eq_map hd
  exact ⟨g, by simpa only [SlashAction.slash_one] using h 1 1 (by simp)⟩

section CoefficientField

variable {Γ : Subgroup (GL (Fin 2) ℝ)}

/-- If the coefficients at `∞` of a form on a group containing `Γ(N)` lie in a subfield
containing the standard primitive `N`-th root of unity, then so do all the coefficients of its
slashes by `SL₂(ℤ)`, read at the common period `N`. -/
theorem qExpansion_slash_coeff_mem (f : ModularForm Γ k)
    (hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) (K : Subfield ℂ)
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K)
    (hf : ∀ n, (qExpansion N f).coeff n ∈ K) (γ : SL(2, ℤ)) (n : ℕ) :
    (qExpansion N (⇑f ∣[k] γ)).coeff n ∈ K := by
  -- An automorphism of `ℂ` fixing `K` fixes the expansion at `∞` and the root of unity, so it
  -- fixes the form, and the translate law shows that it fixes every cusp coefficient. The fixed
  -- field of these automorphisms is `K`. No automorphism is applied to analytic values.
  suffices h : (qExpansion N (⇑f ∣[k] γ)).coeff n ∈ Set.range (algebraMap K ℂ) by
    obtain ⟨x, hx⟩ := h
    exact hx ▸ x.property
  refine (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
  have hfix {x : ℂ} (hx : x ∈ K) : σ x = x := σ.commutes ⟨x, hx⟩
  -- Work on `Γ(N)` with the restriction of `f`, which has the same underlying function.
  obtain ⟨g, hg⟩ := (restrict hΓ f).exists_qExpansion_slash_eq_map (σ := σ.toRingEquiv) (d := 1)
    (by simpa using hfix hζ)
  have hgf : g = restrict hΓ f := by
    refine (qExpansion_inj (Nat.cast_pos.mpr (NeZero.pos N))
      (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)).mp ?_
    have h := hg 1 1 (by simp)
    simp only [SlashAction.slash_one] at h
    rw [h]
    ext i
    simpa only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
      coe_restrict] using hfix (hf i)
  have h := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n)
    (hg γ γ (by simp only [Units.val_one, Matrix.diagonal_vec2, ← Matrix.one_fin_two,
      mul_one, one_mul]))
  simpa only [hgf, coe_restrict, PowerSeries.coeff_map, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv] using h.symm

/-- Algebraicity of the expansion at `∞` of a form on a group containing `Γ(N)` implies
algebraicity at every cusp, using the common period `N`. -/
theorem isAlgebraic_qExpansion_slash_coeff (f : ModularForm Γ k)
    (hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion N f).coeff n)) (γ : SL(2, ℤ)) (n : ℕ) :
    IsAlgebraic ℚ ((qExpansion N (⇑f ∣[k] γ)).coeff n) :=
  -- The field of algebraic numbers contains the needed roots of unity.
  mem_algebraicClosure_iff.mp (f.qExpansion_slash_coeff_mem hΓ
    (algebraicClosure ℚ ℂ).toSubfield
    (mem_algebraicClosure_iff.mpr
      (((ZMod.isPrimitiveRoot_stdAddChar_one N).isIntegral (NeZero.pos N)).tower_top
        (A := ℚ)).isAlgebraic)
    (fun n ↦ mem_algebraicClosure_iff.mpr (hf n)) γ n)

end CoefficientField

end ModularForm

namespace CuspForm

open TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Galois conjugates of cusp forms of level `N`, with their translates.** Let `σ` be an
automorphism of `ℂ`, which need not be continuous, with `σ (ζ_N) = ζ_N ^ d` for
`ζ_N = exp (2 π i / N)`. For a cusp form `f` of weight `k` on `Γ(N)` there is a cusp form
`g` of weight `k` on `Γ(N)` such that, whenever `γ' diag(1, d) = diag(1, d) γ` modulo `N`, the
`q`-expansion of `g ∣[k] γ` at `∞`, in `q = exp (2 π i τ / N)`, is obtained by applying `σ` to
every coefficient of that of `f ∣[k] γ'`. -/
theorem exists_qExpansion_slash_eq_map (f : CuspForm (Gamma N) k) {σ : ℂ ≃+* ℂ}
    {d : (ZMod N)ˣ}
    (hd : σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d : ZMod N)) :
    ∃ g : CuspForm (Gamma N) k, ∀ γ γ' : SL(2, ℤ),
      ((γ' : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          Matrix.diagonal ![1, (d : ZMod N)] =
        Matrix.diagonal ![1, (d : ZMod N)] * (γ : SL(2, ZMod N)) →
        qExpansion N (⇑g ∣[k] γ) = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N (⇑f ∣[k] γ')) := by
  obtain ⟨e, he, htwist⟩ := exists_twist_twelve_mul hd
  obtain ⟨G, hγ⟩ := exists_conj_modularForm f he
  -- the constant term of the conjugate at every cusp is the conjugate of a constant term of `f`
  have hzero (γ : SL(2, ℤ)) : IsZeroAtImInfty (⇑G ∣[k] γ) := by
    obtain ⟨γ', -, h⟩ := exists_map_mul_diagonal_eq (dvd_mul_left N 12) e γ
    have hG' := (ModularFormClass.isWeakForm G).slash_of_normal γ
    have hf' := (ModularFormClass.isWeakForm f).slash_of_normal γ'
    have h₀ : (TauCeti.UpperHalfPlane.laurentQExpansion ((12 * N : ℕ) : ℝ) (⇑f ∣[k] γ')).coeff 0 =
        0 :=
      tendsto_nhds_unique (TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
        twelve_mul_pos hf'.periodic_twelve_mul hf'.meromorphicAt_twelve_mul
        (orderTop_laurentQExpansion_slash_nonneg f γ')) (CuspFormClass.zero_at_infty_slash f γ')
    have ht := TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero twelve_mul_pos
      hG'.periodic_twelve_mul hG'.meromorphicAt_twelve_mul
      (orderTop_laurentQExpansion_slash_nonneg G γ)
    rwa [hγ γ γ' h, HahnSeries.coeff_mapRingHom, h₀, map_zero] at ht
  let g : CuspForm (Gamma N) k :=
    { toSlashInvariantForm := G.toSlashInvariantForm
      holo' := G.holo'
      zero_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ hzero γ }
  -- `g` and `G` share their underlying slash-invariant form, so they have the same coercion
  have hg : ⇑g = ⇑G := ModularForm.toSlashInvariantForm_coe G
  refine ⟨g, fun γ γ' h ↦ ?_⟩
  rw [hg]
  exact (TauCeti.UpperHalfPlane.qExpansion_eq_map_iff_laurentQExpansion_eq_mapRingHom _
    (analyticAt_cuspFunction_slash f γ') (analyticAt_cuspFunction_slash G γ)).2
    (laurentQExpansion_slash_eq_mapRingHom_of_twelve_mul
      (ModularFormClass.isWeakForm f) (ModularFormClass.isWeakForm G) γ γ'
      (htwist γ γ' h) (hγ γ))

/-- **Galois conjugates of cusp forms of level `N`.** For a cusp form `f` of weight `k` on `Γ(N)`
and an automorphism `σ` of `ℂ`, which need not be continuous, there is a cusp form of weight `k`
on `Γ(N)` whose `q`-expansion at `∞`, in `q = exp (2 π i τ / N)`, is obtained by applying `σ` to
every coefficient of that of `f`. -/
theorem exists_qExpansion_eq_map (f : CuspForm (Gamma N) k) (σ : ℂ ≃+* ℂ) :
    ∃ g : CuspForm (Gamma N) k,
      qExpansion N g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N f) := by
  obtain ⟨d, hd⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
  obtain ⟨g, h⟩ := f.exists_qExpansion_slash_eq_map hd
  exact ⟨g, by simpa only [SlashAction.slash_one] using h 1 1 (by simp)⟩

end CuspForm

/-! ### Cusp forms on `Γ₁(N)` and the diamond operators -/

namespace CuspForm

open TauCeti Matrix.SpecialLinearGroup

variable {N : ℕ} {k : ℤ}

variable [NeZero N]

/-- For a cusp form on `Γ₁(N)`, the `q`-expansion at period `N` is the expansion at period `1`
in the variable `q ^ N`. -/
private theorem qExpansion_natCast_eq_expand (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpansion N f = PowerSeries.expand N (NeZero.ne N) (qExpansion 1 f) := by
  have h := TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map N))
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma1_map N))
  rwa [mul_one] at h

/-- **Galois conjugates of cusp forms on `Γ₁(N)`, with the diamond operators.** For a cusp form
`f` of weight `k` on `Γ₁(N)` and an automorphism `σ` of `ℂ`, which need not be continuous, there
is a cusp form `g` of weight `k` on `Γ₁(N)` such that for every unit `e` modulo `N` the
`q`-expansion of `⟨e⟩ g` at `∞` is obtained by applying `σ` to every coefficient of that of
`⟨e⟩ f`. -/
theorem exists_qExpansion_diamondOpCusp_eq_map (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (σ : ℂ ≃+* ℂ) :
    ∃ g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, ∀ e : (ZMod N)ˣ,
      qExpansion 1 (diamondOpCusp k e g) =
        PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 (diamondOpCusp k e f)) := by
  obtain ⟨d, hd⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
  set F := _root_.CuspForm.restrict (Subgroup.map_mono (Gamma_le_Gamma1 N)) f
  have hF : ⇑F = ⇑f := _root_.CuspForm.coe_restrict _ f
  obtain ⟨G, hG⟩ := F.exists_qExpansion_slash_eq_map hd
  have hN : (N : ℝ) ∈ ((Gamma N).map (mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  -- `G` is invariant under `Γ₁(N)`: the partner of `γ ∈ Γ₁(N)` lies in `Γ₁(N)` and fixes `f`
  have hinv (δ : GL (Fin 2) ℝ) (hδ : δ ∈ (Gamma1 N).map (mapGL ℝ)) : ⇑G ∣[k] δ = ⇑G := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hδ
    obtain ⟨γ', hγ'γ, h⟩ := exists_mem_Gamma0_mul_diagonal_eq d ⟨γ, Gamma1_le_Gamma0 N hγ⟩
    have hγ' : (γ' : SL(2, ℤ)) ∈ Gamma1 N := by
      refine (Gamma1_mem N _).2 ((Gamma1_to_Gamma0_mem γ').1 (Gamma1_mem'.2 ?_))
      rw [hγ'γ]
      exact ((Gamma1_mem N γ).1 hγ).2.1
    have hfγ' : ⇑F ∣[k] (γ' : SL(2, ℤ)) = ⇑F := by
      rw [hF, ModularForm.SL_slash]
      exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ')
    have h₁ := hG γ γ' h
    have h₀ := hG 1 1 (by simp)
    rw [hfγ'] at h₁
    rw [SlashAction.slash_one, SlashAction.slash_one, ← h₁] at h₀
    have := ModularFormClass.coe_eq_of_qExpansion_eq (Nat.cast_pos.2 (NeZero.pos N)) hN hN
      (f := ModularForm.gammaSlashₗ γ (G : ModularForm ((Gamma N).map (mapGL ℝ)) k))
      (g := (G : ModularForm ((Gamma N).map (mapGL ℝ)) k))
      (by rw [ModularForm.coe_gammaSlashₗ]; exact h₀.symm)
    simpa using this
  let g := ofSlashInvariant (fun c hc ↦ Subgroup.IsArithmetic.isCusp_of_isCusp c hc) G hinv
  refine ⟨g, fun e ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective e
  obtain ⟨γ', hγ'e, h⟩ := exists_mem_Gamma0_mul_diagonal_eq d γ
  have hγ' : (Gamma0Map N).toHomUnits γ' = e := by
    rw [← hγ]
    exact Units.ext hγ'e
  have hexp : qExpansion N (diamondOpCusp k e g) =
      PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N (diamondOpCusp k e f)) := by
    rw [coe_diamondOpCusp k e γ hγ, coe_diamondOpCusp k e γ' hγ', coe_ofSlashInvariant, ← hF]
    exact hG γ γ' h
  rw [qExpansion_natCast_eq_expand, qExpansion_natCast_eq_expand, PowerSeries.map_expand] at hexp
  ext n
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (N * n)) hexp

end CuspForm

namespace TauCeti

open Matrix.SpecialLinearGroup

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The conjugate of a form of nebentypus `χ` has nebentypus `σ ∘ χ`.** For `f ∈ S_k(N, χ)` and
an automorphism `σ` of `ℂ`, some `g ∈ S_k(N, σ ∘ χ)` has the `q`-expansion of `f` with `σ`
applied to every coefficient. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) (σ : ℂ ≃+* ℂ) :
    ∃ g ∈ cuspFormCharSpace k ((Units.map σ.toMonoidHom).comp χ),
      qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) := by
  obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f σ
  have hg₁ : qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) := by
    simpa only [diamondOpCusp_one, LinearMap.id_apply] using hg 1
  refine ⟨g, (mem_cuspFormCharSpace_iff k _ g).mpr fun d ↦ ?_, hg₁⟩
  have h1 := one_mem_strictPeriods_Gamma1_map N
  refine CuspForm.qExpansion_injective one_pos h1 ?_
  simp only [diamondOpCuspHom_apply, hg d, diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1, hg₁]
  ext n
  simp

end TauCeti
