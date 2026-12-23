/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.OrthogonalSum
import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Periods over a block subgroup of a definite unitary group

Let `V` be a definite space over a CM field (all signs `1`), so that its archimedean group `G_∞` is
compact, and `V′` any framed hermitian space. Let `ψ` be an algebraic modular form on `V ⊕ V′` of
coefficients `ρ`, restricted to `V` along `h ↦ diag(h, u)` for a finite adelic point `u` of
`U(V′)`, and let `π` be a representation of `G_∞` on `W₀`. If every linear map that intertwines
`z ↦ ρ(diag(z, 1))` with `π` is a multiple of one map `A` (branching with multiplicity one), then
the integral over `Γ_V \ G` of an automorphic function `Φ(z, g) = L_g(π(z) c)` against the
restriction of `ψ_ℓ` is `C / [K₀ : K]` times the class integral of `g ↦ L_g(A ψ(diag(g, u)))`, with
`C` depending only on `ℓ` and `c`. Integrating over `G_∞` produces the Haar average of
`w ↦ ℓ(w) c`, which intertwines the two representations and is therefore `C • A`; the integral
over the finite adelic points is the class integral of
`TauCeti.FramedHermitianSpace.integral_mul_adelicFunction_eq_classIntegral_of_average`.

That the restriction of `ψ_ℓ` is automorphic on `V` is
`TauCeti.FramedHermitianSpace.isAutomorphicFunction_adelicFunction_sumHom`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_integral_mul_adelicFunction_sumHom_eq_classIntegral`: the
  period over a block subgroup, for a branching map `A` with multiplicity one.

## Attribution

Adapted from `New.Seesaw.exists_eq_smul_of_intertwines` and
`New.Seesaw.integral_algFormCoeff_blockEmb` in `src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean`
of <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6`
(Apache 2.0), which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the coefficients are Weyl modules, both spaces are standard
and definite, and the second summand has rank one; here the coefficients are arbitrary
finite-dimensional representations and the second summand is any framed hermitian space.
-/

public section

open MeasureTheory Measure Module NumberField Representation

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s' : κ → ℤˣ}
  (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (V' : FramedHermitianSpace E s')
  {W W₀ : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]

local notation "H" => infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)
local notation "Gf" => finiteAdelicUnitaryGroup E ι
local notation "G" => adelicUnitaryGroup E (1 : ι → ℤˣ)
local notation "K₀" => integralAdelicUnitaryGroup E ι
local notation "quotHaar" => V.rationalPoints.cutoffMeasure (prodHaar E 1 (haarProb H))
local notation "diagInf" => infiniteAdelicUnitaryGroup.sumHom E (1 : ι → ℤˣ) s'
local notation "diagFin" => finiteAdelicUnitaryGroup.sumHom E ι κ

/-- **Periods over a block subgroup.** Let `ρ` be a finite-dimensional strongly continuous
representation of the archimedean group of `V ⊕ V′` on `W`, `π` one of `G_∞(V)` on `W₀`, and
`A : W → W₀` a linear map such that every linear map intertwining `z ↦ ρ(diag(z, 1))` with `π` is a
multiple of `A`. For a linear form `ℓ` on `W` and `c ∈ W₀` there is `C ∈ ℂ` such that for every
algebraic modular form `ψ` of coefficients `ρ` on `V ⊕ V′`, every finite adelic point `u` of
`U(V′)`, every automorphic `Φ` on `G` of the form `Φ(z, g) = L_g(π(z) c)` that is invariant under
right translation by an open subgroup of `G_f`, and every level `K`,
`∫_{Γ_V \ G} Φ(h) ψ_ℓ(diag(h, u)) dh = C / [K₀ : K] · I_{Γ_{V,f},K}(g ↦ L_g(A ψ(diag(g, u))))`. -/
theorem exists_integral_mul_adelicFunction_sumHom_eq_classIntegral
    (ρ : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim (1 : ι → ℤˣ) s')) W)
    (hρ : ∀ w, Continuous fun z ↦ ρ z w) (π : ContRepresentation ℂ H W₀)
    (hπ : ∀ w, Continuous fun z ↦ π z w) {A : W →ₗ[ℂ] W₀}
    (hA : ∀ T : W →ₗ[ℂ] W₀, (∀ z w, T (ρ (diagInf (z, 1)) w) = π z (T w)) →
      ∃ C : ℂ, T = C • A)
    (ℓ : W →ₗ[ℂ] ℂ) (c : W₀) :
    ∃ C : ℂ, ∀ {ψ : coindV (V.sum V').finiteRationalEmbedding
        ((V.sum V').coefficientRep ρ.toRepresentation)},
      ψ ∈ (V.sum V').algebraicModularForms ρ.toRepresentation →
      ∀ (u : finiteAdelicUnitaryGroup E κ) {Φ : G → ℂ},
      V.IsAutomorphicFunction Φ → ∀ {L : Gf → W₀ →ₗ[ℂ] ℂ},
      (∀ g, Φ g = L (finitePart E 1 g) (π (infinitePart E 1 g) c)) →
      ∀ {J : Subgroup Gf}, IsOpen (J : Set Gf) → (∀ g, ∀ k ∈ J, Φ (g * ofFinite E 1 k) = Φ g) →
      ∀ {K : Subgroup Gf}, IsUnitaryLevel K →
      ∫ h, Φ h * adelicFunction ρ.toRepresentation ℓ ψ.val
          (sumHom E 1 s' (h, ofFinite E s' u)) ∂quotHaar =
        C / K.relIndex K₀ * classIntegral V.finiteRationalPoints K
          fun g ↦ L g (A (ψ.val (diagFin (g, u)))) := by
  -- The restriction `z ↦ ρ(diag(z, 1))`; its underlying representation is the coefficient
  -- representation of `restrictLeft` by definition.
  let σ : ContRepresentation ℂ H W :=
    .ofMonoidHom (ρ.toMonoidHom.comp (MonoidHom.comp diagInf (MonoidHom.inl _ _)))
  have hσ (w : W) : Continuous fun z ↦ σ z w :=
    (hρ w).comp (infiniteAdelicUnitaryGroup.continuous_sumHom.comp
      (continuous_id.prodMk continuous_const))
  -- The Haar average `T` of `w ↦ ℓ(w) c` intertwines `σ` with `π`, so it is `C • A`; here
  -- `σ z w` is `ρ (diag(z, 1)) w` by definition.
  let : NormedSpace ℝ W₀ := NormedSpace.restrictScalars ℝ ℂ W₀
  let T : W →L[ℂ] W₀ :=
    ContRepresentation.averageOperator σ hσ π hπ (ℓ.toContinuousLinearMap.smulRight c)
  obtain ⟨C, hC⟩ := hA T (ContRepresentation.averageOperator_isIntertwining σ hσ π hπ _)
  have hT (L' : W₀ →ₗ[ℂ] ℂ) (w : W) :
      ∫ z, L' (π z c) * ℓ (σ z⁻¹ w) ∂haarProb H = L' ((C • A) w) := by
    rw [← hC, ContinuousLinearMap.coe_coe]
    refine Eq.trans ?_ (ContRepresentation.apply_averageOperator_apply σ hσ π hπ
      L'.toContinuousLinearMap (ℓ.toContinuousLinearMap.smulRight c) w).symm
    rw [← integral_inv_eq_self _ (haarProb H)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [inv_inv, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smulRight_apply,
      map_smul, smul_eq_mul]
    ring
  refine ⟨C, fun {ψ} hψ u {Φ} hΦ {L} hΦL {J} hJ hΦJ {K} hK ↦ ?_⟩
  have hres := V.restrictLeft_mem_algebraicModularForms V' u hψ
  have h_fun : (fun g ↦ L g ((C • A) ((V.restrictLeft V' ρ.toRepresentation u ψ).val g))) =
      C • fun g ↦ L g (A (ψ.val (diagFin (g, u)))) := by
    ext g
    simp [restrictLeft_apply]
  simp only [← V.adelicFunction_restrictLeft V' ℓ u ψ]
  -- The coefficients of the restriction are `σ` by definition.
  refine (V.integral_mul_adelicFunction_eq_classIntegral_of_average σ hσ π ℓ c hT
    hres hΦ hΦL (V.isOpen_rightTranslationStabilizer_of_average σ π ℓ c hT hres hΦL hJ hΦJ)
    hK).trans ?_
  rw [h_fun, classIntegral_smul, smul_eq_mul]
  ring

end TauCeti.FramedHermitianSpace
