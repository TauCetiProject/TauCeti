/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.RealData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData

/-!
# Real slices and theta functionals of product data

The identity of periods over `[U(X₁)]` is the step from the constancy of the large theta integral
in Determinants 3.5 (b) towards the exchange identity of Determinants 3.5 (c). It compares theta
functionals of real slices of Fock vectors on product data. This file provides the real slices
and the factorisation of the theta functional of a product datum.

* `IsotropicSplitting.IsBaseAdapted.realSlice`: the value `v[M]` of a Fock vector `v` of
  `Hom(X', T)` at the real coordinates of a `k × b` matrix `M` over `E_∞`, in the real mixed model
  of the splitting of `Hom(X', T)` over `Hom(X₁, T)` induced by `D`.
* `WeilData.thetaOnRealData_sumHom_boxProd_eq_mul`: the theta functional on real data of a
  product datum at `(g, y ⊕ l)` and rows `(x; 0)` factors as the theta functional of the first
  factor at `(g, y)` times the second functional at `(g, l)`.

`realSlice` is adapted from `New.Exchange.realSlice` in
`src/New/Determinant/Exchange/RealVectors.lean`, and `thetaOnRealData_sumHom_boxProd_eq_mul` from
the product step of `New.Exchange.exists_integral_thetaTerm_eq_of_periods` in
`src/New/Determinant/Exchange/LargeTriple.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  {n' n₁ b k : Type*} [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype b]
  [DecidableEq b] [Fintype k] [DecidableEq k]
  {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {X' : FramedHermitianSpace E s'} {X₁ : FramedHermitianSpace E s₁}
  {D : IsotropicSplitting X'.gram X₁.gram b} (hD : IsotropicSplitting.IsBaseAdapted X' X₁ D)

namespace IsotropicSplitting.IsBaseAdapted

/-- The **real slice** `v[M]`: the value of the Fock vector `v` of `Hom(X', T)` at the real
coordinates of the `k × b` matrix `M` over `E_∞`, in the real mixed model of the splitting of
`Hom(X', T)` over `Hom(X₁, T)` induced by `D`, for the slices of the forms `θ`, `θ₀`. -/
def realSlice {t : k → ℤˣ} (T : FramedHermitianSpace E t)
    (μ : Measure (((k × b → InfiniteAdeleRing E) × (k × b → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (k × b)).rationalVectors.range)) [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X'.hom T).rationalVectors θ)
    {θ₀ : W.spaceOfData (pairSigns t s₁) →L[ℂ] ℂ}
    {ν₀ : Measure (((k × n₁ → InfiniteAdeleRing E) × (k × n₁ → 𝔸ᶠ[E])) ⧸
      (X₁.hom T).rationalVectors.range)} [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
    (hθ₀ : IsThetaFunctional (X₁.hom T).rationalVectors ν₀ θ₀)
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0) (M : Matrix k b (InfiniteAdeleRing E)) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s')) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s₁)) :=
  ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice
      (W.realCoord.symm (adelicUncurry E k b (M, 0)).1)

end IsotropicSplitting.IsBaseAdapted

omit [Fintype n₁] [DecidableEq n₁] [Fintype b] [DecidableEq b] in
/-- The signs `t ⊕ r` read along the identity are `t ⊕ r`. -/
theorem sumElim_comp_refl {ι : Type*} (t : b → ι) (r : n₁ → ι) :
    Sum.elim t r ∘ Equiv.refl (b ⊕ n₁) = Sum.elim t r :=
  rfl

namespace WeilData

/-- The theta functional on real data of a product at `(g, y ⊕ l)` with the rows `(x; 0)`: the case
`e = refl` of `thetaOnRealData_boxProd_eq_mul`. -/
theorem thetaOnRealData_sumHom_boxProd_eq_mul {c : Type*} [Fintype c] [DecidableEq c]
    {s : c → ℤˣ} {t : b → ℤˣ} {r : n₁ → ℤˣ} {θ : W.spaceOfData (pairSigns (Sum.elim t r) s) →L[ℂ] ℂ}
    {θ₁ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns r s) →L[ℂ] ℂ}
    {c₀ : ℂ} (hθ : ∀ f₁ f₂, θ (W.boxProd
      (pairSigns_comp_sumProdDistrib (sumElim_comp_refl t r) s) f₁ f₂) = c₀ * θ₁ f₁ * θ₂ f₂)
    (α γ₁ γ₂ : normOneAutomorphicCharacters E) (f : W.spaceOfData (pairSigns t s))
    (F : W.spaceOfData (pairSigns r s)) (x : Matrix b c (InfiniteAdeleRing E) × Matrix b c 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) (y : adelicUnitaryGroup E t) (l : adelicUnitaryGroup E r)
    (φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns r s))) :
    W.thetaOnRealData h₄ h₇ θ α (γ₁ * γ₂)
        (W.boxProd (pairSigns_comp_sumProdDistrib (sumElim_comp_refl t r) s) f F)
        (fromRows x.1 0, fromRows x.2 0) (g, adelicUnitaryGroup.sumHom E t r (y, l))
        (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _
          (pairSigns_comp_sumProdDistrib (sumElim_comp_refl t r) s)) φ v) =
      c₀ * W.thetaOnRealData h₄ h₇ θ₁ α γ₁ f x (g, y) φ *
        θ₂ (W.pairWeilRep s r α γ₂ h₄ h₇ (g, l) (W.realIntegrated (pairSigns r s) v F)) := by
  have hh : (adelicUnitaryGroup.sumHom E t r (y, l) :
      GL (b ⊕ n₁) (InfiniteAdeleRing E) × GL (b ⊕ n₁) 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E (Equiv.refl _) (Sum.elim t r)
        (adelicUnitaryGroup.sumHom E t r (y, l)) := by
    rw [adelicUnitaryGroup.coe_reindexEquiv]
    ext <;> simp
  have hx : (adelicSplitEquiv E ((Equiv.sumProdDistrib b n₁ c).symm.trans
      ((Equiv.refl (b ⊕ n₁)).prodCongr (.refl c)))).symm (adelicUncurry E (b ⊕ n₁) c
        (fromRows x.1 0, fromRows x.2 0)) = (adelicUncurry E b c x, 0) := by
    ext ⟨i, j⟩ <;> simp [adelicUncurry_apply, vec]
  rw [thetaOnRealData_apply, thetaOnRealData_apply, ← boxProd_realIntegrated,
    W.pairWeilRep_boxProd_of_target_blocks h₄ h₇ (sumElim_comp_refl t r) _ _ _ _ hh,
    dataHeisenbergRep_boxProd, hx, hθ]
  simp only [HeisenbergDatum.Representation.zero_apply]

end WeilData

end TauCeti
