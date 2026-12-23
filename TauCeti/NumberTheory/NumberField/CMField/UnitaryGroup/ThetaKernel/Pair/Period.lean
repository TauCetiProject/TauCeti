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
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange

/-!
# The identity of periods (Determinants 3.5 (b))

The comparison of large and small theta integrals in Determinants 3.5 (b) integrates the theta
functional of a product datum over `[U(X₁)]`. This file states the period identity it needs.

* `IsotropicSplitting.IsBaseAdapted.realSlice`: the value `v[M]` of a Fock vector `v` of
  `Hom(X', T)` at the real coordinates of a `k × b` matrix `M` over `E_∞`, in the real mixed model
  of the splitting of `Hom(X', T)` over `Hom(X₁, T)` induced by `D` (the source's `realSlice`).
* `WeilData.thetaOnRealData_sumHom_boxProd_eq_mul`: the theta functional on real data of a
  product datum at `(g, y ⊕ l)` and rows `(x; 0)` factors as the theta functional of the first
  factor at `(g, y)` times the second functional at `(g, l)`.
* `WeilData.IsPeriodIdentity`: the source's `New.Exchange.IsPeriodIdentity`.

Ported from `New.Exchange.IsPeriodIdentity` in `src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the finite vector of `(W₁, W₁)` is
`namedVector W₁ W₁ (stdColDatum 𝔠.semilocalChar 1)`, the character is the one of a split tame
character and only the real part of the translating point `p` is used; here the finite datum `F₁`
and the character `ν` are parameters and `p` is a point at the infinite places.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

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

namespace WeilData

variable {u : b → ℤˣ} (U : FramedHermitianSpace E u)
  (μL : Measure ((((b ⊕ n₁) × b → InfiniteAdeleRing E) × ((b ⊕ n₁) × b → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E ((b ⊕ n₁) × b)).rationalVectors.range))
  [μL.IsAddRightInvariant]
  {θL : W.spaceOfData (pairSigns (Sum.elim u s₁) s') →L[ℂ] ℂ}
  (hθL : IsLatticeInvariant (X'.hom (U.sum X₁)).rationalVectors θL)
  {θL₀ : W.spaceOfData (pairSigns (Sum.elim u s₁) s₁) →L[ℂ] ℂ}
  {νL₀ : Measure ((((b ⊕ n₁) × n₁ → InfiniteAdeleRing E) × ((b ⊕ n₁) × n₁ → 𝔸ᶠ[E])) ⧸
    (X₁.hom (U.sum X₁)).rationalVectors.range)} [IsFiniteMeasure νL₀] [νL₀.IsAddRightInvariant]
  (hθL₀ : IsThetaFunctional (X₁.hom (U.sum X₁)).rationalVectors νL₀ θL₀)
  (hL0 : (D.homSource (U.sum X₁)).slice W μL θL θL₀ 0 ≠ 0)
  (μS : Measure (((b × b → InfiniteAdeleRing E) × (b × b → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (b × b)).rationalVectors.range))
  [μS.IsAddRightInvariant]
  {θS : W.spaceOfData (pairSigns u s') →L[ℂ] ℂ}
  (hθS : IsLatticeInvariant (X'.hom U).rationalVectors θS)
  {θS₀ : W.spaceOfData (pairSigns u s₁) →L[ℂ] ℂ}
  {νS₀ : Measure (((b × n₁ → InfiniteAdeleRing E) × (b × n₁ → 𝔸ᶠ[E])) ⧸
    (X₁.hom U).rationalVectors.range)} [IsFiniteMeasure νS₀] [νS₀.IsAddRightInvariant]
  (hθS₀ : IsThetaFunctional (X₁.hom U).rationalVectors νS₀ θS₀)
  (hS0 : (D.homSource U).slice W μS θS θS₀ 0 ≠ 0)
  [MeasurableSpace (adelicUnitaryGroup E s₁)] (μ₁ : Measure (adelicUnitaryGroup E s₁))

/-- The **identity of periods** over `[U(X₁)]` for a character `ν` of weight `μw`, a finite datum
`F₁` of `(X₁, X₁)` and vectors `v` of `(X', U ⊕ X₁)`, `v'` of `(X', U)`, with weight function `ρ`
and period `I₀`. For each real point `h` of `U(U ⊕ X₁)` there is a real point `p` of
`U(U) × U(X₁)` such that, for all invertible `B` over `E_∞`, characters `β`, data `f`, matrices
`x` and points `g`, `y`: the slice of `v` at `(p h)⁻¹ (B; 0)`, moved by `p h` in the real Weil
representation with weights `#n₁/2 - μw` and `0`, has theta functional for the datum `f ⊠ F₁` at
`(x; 0)` and `(g, y ⊕ l)`, with characters `γ` and `γ β`, whose integral over `l ∈ [U(X₁)]` is
`ρ h I₀ / (ν_E(z) |z|^{#n₁/2})` times the theta functional for `f` at `x` and `(g, y)`, with
characters `γ` and `β`, of the slice of `v'` at `B`. Here `z` is the idele with infinite part
`det B` and finite part `1`, `ν_E` the base change of `ν` and `γ = ν⁻¹ υ₁^{⌊#n₁/2⌋}`. -/
def IsPeriodIdentity (ν : normOneAutomorphicCharacters E) (μw : InfinitePlace E → ℤ)
    (F₁ : W.spaceOfData (pairSigns s₁ s₁))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (Sum.elim u s₁) s')))
    (v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s')))
    (ρ : infiniteAdelicUnitaryGroup E (Sum.elim u s₁) → ℝ) (I₀ : ℂ) : Prop :=
  let γ := ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n₁ / 2)
  ∀ h : infiniteAdelicUnitaryGroup E (Sum.elim u s₁),
    ∃ p : infiniteAdelicUnitaryGroup E u × infiniteAdelicUnitaryGroup E s₁,
      ∀ (B : GL b (InfiniteAdeleRing E)) (β : normOneAutomorphicCharacters E)
        (f : W.spaceOfData (pairSigns u s₁))
        (x : Matrix b n₁ (InfiniteAdeleRing E) × Matrix b n₁ 𝔸ᶠ[E])
        (g : adelicUnitaryGroup E s₁) (y : adelicUnitaryGroup E u),
        ∫ l, W.thetaOnRealData h₄ h₇ θL₀ γ (γ * β)
            (W.boxProd (pairSigns_comp_sumProdDistrib (sumElim_comp_refl u s₁) s₁) f F₁)
            (fromRows x.1 0, fromRows x.2 0) (g, adelicUnitaryGroup.sumHom E u s₁ (y, l))
            (realPairWeil Φ s₁ (Sum.elim u s₁) (fun w ↦ (Fintype.card n₁ / 2 : ℤ) - μw w) 0
              (1, infiniteAdelicUnitaryGroup.sumHom E u s₁ p * h)
              (hD.realSlice W h₄ h₇ (U.sum X₁) μL hθL hθL₀ hL0
                (((((infiniteAdelicUnitaryGroup.sumHom E u s₁ p * h)⁻¹ :
                    infiniteAdelicUnitaryGroup E (Sum.elim u s₁)) :
                      GL (b ⊕ n₁) (InfiniteAdeleRing E)) :
                    Matrix (b ⊕ n₁) (b ⊕ n₁) (InfiniteAdeleRing E)) *
                  fromRows (B : Matrix b b (InfiniteAdeleRing E)) (0 : Matrix n₁ b _)) v))
            ∂(X₁.rationalPoints.cutoffMeasure μ₁) =
          ρ h * I₀ / (((ofNormOneHom ν) (IdeleGroup.ofInfiniteIdele (𝓞 E) E
                (GeneralLinearGroup.det B)) : ℂ) *
              (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
                (GeneralLinearGroup.det B)) : ℝ≥0) : ℝ) : ℂ) ^ Fintype.card n₁) *
            W.thetaOnRealData h₄ h₇ θS₀ γ β f x (g, y)
              (hD.realSlice W h₄ h₇ U μS hθS hθS₀ hS0 B v')

end WeilData

end TauCeti
