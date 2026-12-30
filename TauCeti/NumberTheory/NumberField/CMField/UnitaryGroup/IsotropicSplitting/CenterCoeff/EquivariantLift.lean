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
contains no place together with its conjugate, `E_S = ∏_{v ∈ S} E_v`, and `𝒟` an equivariant lift
(`TauCeti.FramedHermitianSpace.IsEquivariantLift`): a linear map from a space `M` of functions on
the `m × b` matrices over `E_S` to automorphic functions on `U(X)`, which carries the translation
of a function by `g_S`, for `g ∈ U(X)(𝔸_f)` integral outside `S ∪ conj S`, to the right translation
by `g`, up to a Hecke character of `det g_S`.

For an isotropic splitting `D` of `X` along `p`, write `f_{D,T}` for the Fourier coefficient of a
function `f` on `U(X)` at `T ∈ M_p(E)` along the centre of the unipotent radical of `D`
(`TauCeti.IsotropicSplitting.centerCoeff`), `k` for the finite adelic frame of `D` and `lCoord` for
its dual coordinates. The coefficient `(𝒟 Ψ)_{D,T}(x)` at a point `x` is a linear functional of
`Ψ`. A shear of `Ψ` along `k`, seen from `x`, is the translation by the conjugate under `x` of an
element of the centre. Such an element has determinant `1`, so the Hecke character does not
contribute, and the shear multiplies the functional by the value of `ψ_S`, the character of `E_S`
induced by the standard additive character of the finite adeles.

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

/-- **The Fourier coefficients of an equivariant lift.** Let `S` be a finite set of finite places
containing no place together with its conjugate, `E_S = ∏_{v ∈ S} E_v`, `𝒟` an equivariant lift on
`M`, `D` an isotropic splitting of `X` along `p`, `T ∈ M_p(E)` and `x ∈ G(X)`. There is a linear
functional `L` on all functions with `L Ψ = (𝒟 Ψ)_{D,T}(x)` for `Ψ ∈ M`. For `Ψ ∈ M` and
`z ∈ M_p(E_S)` the shear `Ψ'(y) = Ψ(y + (x⁻¹ k)_S z (lCoord x)_S y)` lies in `M`, and
`L Ψ' = ψ_S(tr(T_S z)) L Ψ`, with `ψ_S` the character of `E_S` induced by the standard additive
character of the finite adeles. -/
theorem exists_linearMap_eq_centerCoeff (h : X.IsEquivariantLift S ξ M 𝒟) (hSf : S.Finite)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (D : IsotropicSplitting X.gram X₀.gram p) (T : Matrix p p E) (x : adelicUnitaryGroup E s) :
    ∃ L : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ] ℂ,
      ∀ Ψ ∈ M, L Ψ = D.centerCoeff T (𝒟 Ψ) x ∧
        ∀ z : Matrix p p (∀ w : S, w.val.adicCompletion E), ∃ Ψ' ∈ M,
          (∀ y : Matrix m b (∀ w : S, w.val.adicCompletion E),
            Ψ'.val (fun q ↦ y q.1 q.2) = Ψ.val fun q ↦
              (y + (((adelicUnitaryGroup.finitePart E s x : GL m 𝔸ᶠ[E])⁻¹).val *
                  D.finiteSplitting.k).map (restrictAt E S) * (z *
                ((D.finiteSplitting.lCoord *
                  (adelicUnitaryGroup.finitePart E s x : GL m 𝔸ᶠ[E]).val).map (restrictAt E S) *
                    y))) q.1 q.2) ∧
          L Ψ' = (readsAt_restrictAt hSf).addChar (finiteAdeleAddChar E)
            ((T.map (algebraMap E 𝔸ᶠ[E])).map (restrictAt E S) * z).trace * L Ψ := by
  obtain ⟨L, hL⟩ := D.exists_linearMap_eq_centerCoeff (fun Ψ hΨ ↦ h.isAutomorphicFunction hΨ) T x
  refine ⟨L, fun Ψ hΨ ↦ ⟨hL Ψ hΨ, fun z ↦ ?_⟩⟩
  obtain ⟨g, hg, hmap, hdet, hcoeff⟩ :=
    D.exists_mem_supportedOn_centerCoeff_mul_ofFinite_inv (readsAt_restrictAt hSf) hS T x z
  have hg' : g⁻¹ ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ :=
    finiteAdelicUnitaryGroup.mem_integralOn_iff.2 fun w hw ↦ by
      rw [map_inv, finiteAdelicUnitaryGroup.mem_supportedOn_iff.1 hg w hw, inv_one]
      exact one_mem _
  -- The shear of `Ψ` is its translate by `g⁻¹`.
  refine ⟨compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
      (kroneckerHom (GeneralLinearGroup.map (restrictAt E S)
        ((g⁻¹ : finiteAdelicUnitaryGroup E m) : GL m 𝔸ᶠ[E]), 1)) Ψ,
    h.translate_mem hΨ hg', fun y ↦ ?_, ?_⟩
  · rw [compactlySupportedRep_apply_coe, ← map_inv, Prod.inv_mk, inv_one, Subgroup.coe_inv,
      map_inv, inv_inv]
    refine congrArg Ψ.val (funext fun q ↦ ?_)
    -- `y`, read as a family on `m × b` and back as a matrix, is `y` again.
    have hy : of (Function.curry fun q : m × b ↦ y q.1 q.2) = y := by
      ext i j
      simp only [of_apply, Function.curry_apply]
    have h₁ := of_curry_kroneckerHom_smul
      (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E])) (1 : GL b _) fun q ↦ y q.1 q.2
    rw [hy, Units.val_one, transpose_one, Matrix.mul_one, hmap, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc] at h₁
    -- the entry `(q.1, q.2)` of the matrix of a family `Y` on `m × b` is `Y q`
    simpa only [of_apply, Function.curry_apply, Prod.mk.eta] using
      congrFun (congrFun h₁ q.1) q.2
  · rw [hL _ (h.translate_mem hΨ hg'), hL Ψ hΨ]
    have h𝒟 : 𝒟 (compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
        (kroneckerHom (GeneralLinearGroup.map (restrictAt E S)
          ((g⁻¹ : finiteAdelicUnitaryGroup E m) : GL m 𝔸ᶠ[E]), 1)) Ψ) =
        fun y ↦ 𝒟 Ψ (y * adelicUnitaryGroup.ofFinite E s g⁻¹) := by
      funext y
      rw [h.map_translate hΨ hg', Subgroup.coe_inv, map_inv, map_inv, hdet, inv_one, map_one,
        Units.val_one, one_mul]
    rw [h𝒟, D.centerCoeff_comp_mul_right,
      hcoeff _ fun _ hγ ↦ (h.isAutomorphicFunction hΨ).rationalPoint_mul hγ]

end TauCeti.FramedHermitianSpace.IsEquivariantLift
