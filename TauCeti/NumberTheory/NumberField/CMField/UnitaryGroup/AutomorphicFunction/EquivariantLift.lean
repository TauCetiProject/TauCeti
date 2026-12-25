/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition

/-!
# Equivariant lifts of functions at a set of finite places

Let `X` be a hermitian space over a CM field `E` and `S` a set of finite places. An equivariant lift
is a linear map from functions on the `m × b` matrices over `∏_{v ∈ S} E_v` to automorphic functions
on `U(X)` that carries the translation of a function by `g_S` to the right translation by `g`, up to
a character of `det g_S`, for the finite points `g` integral outside `S ∪ conj S`. Differences of
theta integrals of matched functions are of this kind.

## Main definitions

* `TauCeti.FramedHermitianSpace.IsEquivariantLift`: equivariant lifts on a space of functions.

## Main results

* `TauCeti.FramedHermitianSpace.IsEquivariantLift.add`, `.sub`, `.smul`: equivariant lifts are
  closed under sums, differences and constant multiples.
* `TauCeti.FramedHermitianSpace.IsEquivariantLift.apply_mul_ofFinite_eq`: their values are right
  invariant under the finite points integral outside `S ∪ conj S` and trivial at `S`.

## Attribution

Adapted from `New.Exchange.IsEquivariantLift` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There `g` is
supported on `S ∪ conj S`, the invariance under integral points is a separate condition, and `ξ`
is a power of the splitting character of the Weil data times a power of the norm; here `g` is any
point integral outside `S ∪ conj S`, which contains the invariance, and `ξ` is any Hecke
character.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b] {s : m → ℤˣ}

namespace FramedHermitianSpace

/-- **Equivariant lifts.** Let `X` be a hermitian space of rank `m`, `S` a set of finite places with
`E_S = ∏_{v ∈ S} E_v`, `ξ` a Hecke character of `E` and `M` a space of locally constant functions
with compact support on the `m × b` matrices over `E_S`. A linear map `𝒟` from such functions to
functions on the adelic points of `U(X)` is an equivariant lift on `M` if the functions in `M` are
supported on the left invertible matrices, `𝒟` has automorphic values on `M`, and for every finite
point `g` integral at the places outside `S ∪ conj S` the space `M` is stable under
`Ψ ↦ Ψ(g_S⁻¹ ·)` and `𝒟(Ψ(g_S⁻¹ ·))(x) = ξ(det g_S) 𝒟(Ψ)(x g)`. Here `ξ(det g_S)` is the value of
`ξ` at the finite idele equal to `det g` at the places of `S` and to `1` elsewhere. -/
structure IsEquivariantLift (X : FramedHermitianSpace E s) (S : Set (HeightOneSpectrum (𝓞 E)))
    (ξ : HeckeCharacter E)
    (M : Submodule ℂ
      (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ))
    (𝒟 : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      adelicUnitaryGroup E s → ℂ) : Prop where
  /-- The functions in `M` are supported on the left invertible matrices. -/
  mem_unimodularFrames {Ψ} (hΨ : Ψ ∈ M) {y} (hy : Ψ.val y ≠ 0) :
    of (Function.curry y) ∈ unimodularFrames (∀ w : S, w.val.adicCompletion E) m b
  /-- The values of `𝒟` on `M` are automorphic. -/
  isAutomorphicFunction {Ψ} (hΨ : Ψ ∈ M) : X.IsAutomorphicFunction (𝒟 Ψ)
  /-- `M` is stable under `Ψ ↦ Ψ(g_S⁻¹ ·)`. -/
  translate_mem {Ψ} (hΨ : Ψ ∈ M) {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ) :
    compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
      (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]), 1)) Ψ ∈ M
  /-- `𝒟` carries `Ψ ↦ Ψ(g_S⁻¹ ·)` to right translation by `g`, up to `ξ(det g_S)`. -/
  map_translate {Ψ} (hΨ : Ψ ∈ M) {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ)
    (x : adelicUnitaryGroup E s) :
    𝒟 (compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
        (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]), 1)) Ψ) x =
      (ξ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) : ℂ) *
        𝒟 Ψ (x * adelicUnitaryGroup.ofFinite E s g)

namespace IsEquivariantLift

variable {X : FramedHermitianSpace E s} {S : Set (HeightOneSpectrum (𝓞 E))}
  {ξ : HeckeCharacter E} {M : Submodule ℂ
    (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ)}
  {𝒟 𝒟' : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
    adelicUnitaryGroup E s → ℂ}

/-- A sum of equivariant lifts on `M` is one. -/
theorem add (h : X.IsEquivariantLift S ξ M 𝒟) (h' : X.IsEquivariantLift S ξ M 𝒟') :
    X.IsEquivariantLift S ξ M (𝒟 + 𝒟') where
  mem_unimodularFrames := h.mem_unimodularFrames
  isAutomorphicFunction hΨ := by
    rw [LinearMap.add_apply]
    exact (h.isAutomorphicFunction hΨ).map₂ (h'.isAutomorphicFunction hΨ) continuous_add
  translate_mem := h.translate_mem
  map_translate hΨ g hg x := by
    simp only [LinearMap.add_apply, Pi.add_apply, h.map_translate hΨ hg, h'.map_translate hΨ hg]
    ring

/-- A difference of equivariant lifts on `M` is one. -/
theorem sub (h : X.IsEquivariantLift S ξ M 𝒟) (h' : X.IsEquivariantLift S ξ M 𝒟') :
    X.IsEquivariantLift S ξ M (𝒟 - 𝒟') where
  mem_unimodularFrames := h.mem_unimodularFrames
  isAutomorphicFunction hΨ := by
    rw [LinearMap.sub_apply]
    exact (h.isAutomorphicFunction hΨ).map₂ (h'.isAutomorphicFunction hΨ) continuous_sub
  translate_mem := h.translate_mem
  map_translate hΨ g hg x := by
    simp only [LinearMap.sub_apply, Pi.sub_apply, h.map_translate hΨ hg, h'.map_translate hΨ hg]
    ring

/-- A constant multiple of an equivariant lift on `M` is one. -/
theorem smul (h : X.IsEquivariantLift S ξ M 𝒟) (c : ℂ) : X.IsEquivariantLift S ξ M (c • 𝒟) where
  mem_unimodularFrames := h.mem_unimodularFrames
  isAutomorphicFunction hΨ := by
    rw [LinearMap.smul_apply]
    exact (h.isAutomorphicFunction hΨ).map (continuous_const_smul c)
  translate_mem := h.translate_mem
  map_translate hΨ g hg x := by
    simp only [LinearMap.smul_apply, Pi.smul_apply, h.map_translate hΨ hg, smul_eq_mul]
    ring

/-- **Invariance under integral points.** An equivariant lift on `M` takes the functions in `M` to
functions right invariant under the finite points `g` integral outside `S ∪ conj S` whose image in
`GL_m(E_S)` is `1`. -/
theorem apply_mul_ofFinite_eq (h : X.IsEquivariantLift S ξ M 𝒟) {Ψ} (hΨ : Ψ ∈ M)
    {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ)
    (hgS : GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]) = 1)
    (x : adelicUnitaryGroup E s) : 𝒟 Ψ (x * adelicUnitaryGroup.ofFinite E s g) = 𝒟 Ψ x := by
  -- The cut of `g` along `S` is `1`: its components at `S` are those of `g_S = 1`.
  have hcut : (isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]) = 1 := by
    refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun v ↦ ?_
    rw [IsIdempotentElem.val_cutGL]
    by_cases hv : v ∈ S
    · have h1 := congrArg (fun k : GL m (∀ w : S, w.val.adicCompletion E) ↦ k.val i j ⟨v, hv⟩) hgS
      simp only [GeneralLinearGroup.map_apply, restrictAt_apply] at h1
      simp [hv, h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · simp [hv]
  have h' := h.map_translate hΨ hg x
  simp only [hgS, hcut, Prod.mk_one_one, map_one, one_apply_eq_self, Units.val_one,
    one_mul] at h'
  exact h'.symm

end IsEquivariantLift

end FramedHermitianSpace

end TauCeti
