/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

/-!
# Galois action on the pretilt of `𝓞_ℂ_[p]`

This file lifts the Galois action of `Gal(PadicAlgCl p / K)` on `𝓞_ℂ_[p]`
(`TauCeti.PadicComplexInt.galoisEquiv`) functorially to a `MulSemiringAction` on
`PreTilt 𝓞_ℂ_[p] p` (`TauCeti.PadicComplexInt.galoisPreTiltAction`).

## Main results

* `TauCeti.PadicComplexInt.galoisPreTiltAction`: the `MulSemiringAction` of
  `PadicAlgCl p ≃ₐ[K] PadicAlgCl p` on `PreTilt 𝓞_ℂ_[p] p`.
* `TauCeti.PadicComplexInt.galoisPreTiltAction_smul`: evaluates `s • x` as
  `PreTilt.map p (galoisEquiv s).toRingHom x`.
* `TauCeti.PadicComplexInt.galoisPreTiltAction_toRingHom`: identifies
  `MulSemiringAction.toRingHom` with `PreTilt.map p (galoisEquiv s).toRingHom`.
* `TauCeti.PadicComplexInt.toRingHom_wittVector_eq_map`: `σ ∈ Gal(PadicAlgCl p / K)` acts on
  `W(𝓞_ℂ_[p]♭)`, through its action on `𝓞_ℂ_[p]` (`WittVector.mulSemiringAction`), by the map
  induced by `galoisEquiv σ`.
* `TauCeti.PadicComplexInt.map_galoisEquiv_eq_smul`: its pointwise form, rewriting the induced map
  to the action of `σ`.
-/

public section

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The Galois action of `Gal(PadicAlgCl p / K)` on `PreTilt 𝓞_ℂ_[p] p` via `PreTilt.map`. -/
@[instance_reducible]
noncomputable def galoisPreTiltAction :
    MulSemiringAction (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) :=
  MulSemiringAction.compHom (PreTilt 𝓞_ℂ_[p] p)
    { toFun := fun s ↦ PreTilt.mapEquiv p (galoisEquiv s)
      map_one' := RingEquiv.ext fun x ↦ by
        simp [galoisEquiv_one]
      map_mul' := fun s t ↦ RingEquiv.ext fun x ↦ by
        simp [PreTilt.map_comp] }

section

attribute [local instance] galoisPreTiltAction

/-- The Galois action on `PreTilt 𝓞_ℂ_[p] p` acts by `PreTilt.map p (galoisEquiv s).toRingHom`. -/
@[simp]
theorem galoisPreTiltAction_smul (s : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : PreTilt 𝓞_ℂ_[p] p) :
    s • x = PreTilt.map p (galoisEquiv s).toRingHom x := by
  simp [MulAction.compHom_smul_def, RingAut.smul_def]

/-- `MulSemiringAction.toRingHom` for `galoisPreTiltAction` is
`PreTilt.map p (galoisEquiv s).toRingHom`. -/
@[simp]
theorem galoisPreTiltAction_toRingHom (s : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) s =
      PreTilt.map p (galoisEquiv s).toRingHom :=
  RingHom.ext fun x ↦ galoisPreTiltAction_smul s x

end

/-- `σ ∈ Gal(PadicAlgCl p / K)` acts on `W(𝓞_ℂ_[p]♭)` by the map induced by its action
`galoisEquiv σ` on `𝓞_ℂ_[p]`. -/
@[simp]
theorem toRingHom_wittVector_eq_map (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
        (WittVector p (PreTilt 𝓞_ℂ_[p] p)) σ =
      WittVector.map (PreTilt.map p (galoisEquiv σ).toRingHom) := by
  have h : MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p] σ =
      (galoisEquiv σ).toRingHom := RingHom.ext fun x ↦ smul_eq_galoisEquiv σ x
  ext1 x
  rw [MulSemiringAction.toRingHom_apply, WittVector.smul_def, PreTilt.toRingHom_eq_map, h]

/-- The map induced on `W(𝓞_ℂ_[p]♭)` by `σ ∈ Gal(PadicAlgCl p / K)` is the action of `σ`. -/
theorem map_galoisEquiv_eq_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) x = σ • x := by
  rw [← RingEquiv.toRingHom_eq_coe, ← toRingHom_wittVector_eq_map,
    MulSemiringAction.toRingHom_apply]

end TauCeti.PadicComplexInt
