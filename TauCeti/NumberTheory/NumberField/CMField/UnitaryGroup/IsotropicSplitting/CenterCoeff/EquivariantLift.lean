/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.EquivariantLift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.CenterCoeff.Uniqueness
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ShearAtPlaces

/-!
# Fourier coefficients of equivariant lifts along the centre of a radical

Let `X` be a hermitian space of rank `m` over a CM field `E`, `S` a finite set of finite places that
contains no place together with its conjugate, and `𝒟` an equivariant lift
(`TauCeti.FramedHermitianSpace.IsEquivariantLift`): a linear map from a space `M` of functions on
the `m × b` matrices over `E_S` to automorphic functions on `U(X)`, which carries translations of
the matrices to right translations. The coefficient of `𝒟 Ψ` at a point `x`, along the centre of the
unipotent radical of an isotropic splitting of `X`, is then a linear functional of `Ψ`. A shear of
`Ψ` along the frame of the splitting, seen from `x`, is a translation by the conjugate under `x` of
an element of the centre, so it multiplies this functional by an additive character.

## Main results

* `TauCeti.FramedHermitianSpace.IsEquivariantLift.exists_linearMap_eq_centerCoeff`: the linear
  functional, and its behaviour under shears.

## Attribution

Adapted from `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff` and
`New.Exchange.IsEquivariantLift.centreCoeff_shear` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace.IsEquivariantLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {m b n₀ p : Type*} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : m → ℤˣ} {s₀ : n₀ → ℤˣ}
  {X : FramedHermitianSpace E s} {X₀ : FramedHermitianSpace E s₀}
  {S : Set (HeightOneSpectrum (𝓞 E))} {ξ : HeckeCharacter E} {M : Submodule ℂ
    (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ)}
  {𝒟 : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
    adelicUnitaryGroup E s → ℂ}

/-- **The Fourier coefficients of an equivariant lift.** Let `𝒟` be an equivariant lift on `M`, `D`
an isotropic splitting of `X` along `p`, `T ∈ M_p(E)` and `x ∈ G(X)`. There is a linear functional
`L` on all functions with `L Ψ = (𝒟 Ψ)_{D,T}(x)` for `Ψ ∈ M`. For `z ∈ M_p(E_S)` the shear
`Ψ'(y) = Ψ(y + (x⁻¹ k)_S z (lCoord x)_S y)` of `Ψ ∈ M` lies in `M`, and
`L Ψ' = ψ_S(tr(T_S z)) L Ψ`, with `ψ_S` the additive character at `S`. -/
theorem exists_linearMap_eq_centerCoeff (h : X.IsEquivariantLift S ξ M 𝒟) (hSf : S.Finite)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (D : IsotropicSplitting X.gram X₀.gram p) (T : Matrix p p E) (x : adelicUnitaryGroup E s) :
    ∃ L : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ] ℂ,
      ∀ Ψ ∈ M, L Ψ = D.centerCoeff T (𝒟 Ψ) x ∧
        ∀ (z : Matrix p p (∀ w : S, w.val.adicCompletion E))
          (Ψ' : LocallyConstant.compactlySupported ℂ
            (m × b → ∀ w : S, w.val.adicCompletion E) ℂ),
          (∀ y : Matrix m b (∀ w : S, w.val.adicCompletion E),
            Ψ'.val (fun q ↦ y q.1 q.2) = Ψ.val fun q ↦
              (y + (((adelicUnitaryGroup.finitePart E s x : GL m 𝔸ᶠ[E])⁻¹).val *
                  D.finiteSplitting.k).map (restrictAt E S) * (z *
                ((D.finiteSplitting.lCoord *
                  (adelicUnitaryGroup.finitePart E s x : GL m 𝔸ᶠ[E]).val).map (restrictAt E S) *
                    y))) q.1 q.2) →
          Ψ' ∈ M ∧ L Ψ' = (readsAt_restrictAt hSf).addChar (finiteAdeleAddChar E)
            ((T.map (algebraMap E 𝔸ᶠ[E])).map (restrictAt E S) * z).trace * L Ψ := by
  obtain ⟨L, hL⟩ := D.exists_linearMap_eq_centerCoeff (fun Ψ hΨ ↦ h.isAutomorphicFunction hΨ) T x
  refine ⟨L, fun Ψ hΨ ↦ ⟨hL Ψ hΨ, fun z Ψ' hΨ' ↦ ?_⟩⟩
  obtain ⟨g, hg, hmap, hdet, hcoeff⟩ :=
    D.exists_mem_supportedOn_centerCoeff_mul_ofFinite_inv (readsAt_restrictAt hSf) hS T x z
  have hg' : g⁻¹ ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ :=
    finiteAdelicUnitaryGroup.mem_integralOn_iff.2 fun w hw ↦ by
      rw [map_inv, finiteAdelicUnitaryGroup.mem_supportedOn_iff.1 hg w hw, inv_one]
      exact one_mem _
  -- `Ψ'` is the translate of `Ψ` by `g⁻¹`.
  have hΨg : Ψ' = compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
      (kroneckerHom (GeneralLinearGroup.map (restrictAt E S)
        ((g⁻¹ : finiteAdelicUnitaryGroup E m) : GL m 𝔸ᶠ[E]), 1)) Ψ := by
    refine LocallyConstant.compactlySupported.ext fun y ↦ ?_
    rw [compactlySupportedRep_apply_coe, ← map_inv, Prod.inv_mk, inv_one, Subgroup.coe_inv,
      map_inv, inv_inv]
    refine (hΨ' (of (Function.curry y))).trans (congrArg Ψ.val ?_)
    funext q
    have h₁ := congrFun (congrFun (of_curry_kroneckerHom_smul
      (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E])) (1 : GL b _) y) q.1) q.2
    rw [Units.val_one, transpose_one, Matrix.mul_one, hmap, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc] at h₁
    exact h₁.symm
  have hΨM : Ψ' ∈ M := hΨg ▸ h.translate_mem hΨ hg'
  refine ⟨hΨM, ?_⟩
  have h𝒟 : 𝒟 Ψ' = fun y ↦ 𝒟 Ψ (y * adelicUnitaryGroup.ofFinite E s g⁻¹) := by
    funext y
    rw [hΨg, h.map_translate hΨ hg', Subgroup.coe_inv, map_inv, map_inv, hdet, inv_one, map_one,
      Units.val_one, one_mul]
  rw [hL Ψ' hΨM, hL Ψ hΨ, h𝒟, D.centerCoeff_comp_mul_right,
    hcoeff _ fun _ hγ ↦ (h.isAutomorphicFunction hΨ).rationalPoint_mul hγ]

end TauCeti.FramedHermitianSpace.IsEquivariantLift
