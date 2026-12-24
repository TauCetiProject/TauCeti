/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Landherr
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.MovedFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RationalInvariance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdelicAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace.RationalVectors
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SignedTheta

/-!
# Canonical normalization of theta functionals

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `Φ` a
CM type of `E`, and `W` Weil data for `Φ`. Fix a finite adele `ν` with `conj ν * ν = -1` and a
rank-one theta functional `θ₁ ε` of the signed space `Σ_ε = FramedHermitianSpace.signed E ν hν`
for each sign `ε ∈ {±1}`.

For every hermitian space `V` with an adelic frame of signs `s` (`TauCeti.FramedHermitianSpace`),
Landherr's theorem
(`TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isPrimitiveRoot`) supplies
`g ∈ G(s)` carrying the rational vectors `Λ_{Σ_s}` into `Λ_V`, and any two such elements differ on
the left by an element of `Γ_V`
(`TauCeti.FramedHermitianSpace.mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors`). By rational
invariance (`TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_of_mem_rationalPoints`),
any `Λ_V`-invariant bounded form takes the same values on `ω_V(g) f` for all such `g`
(`TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_eq_of_mapsTo_rationalVectors`).

There is therefore a unique theta functional `θ_V = W.canonicalTheta` of `V` satisfying
`θ_V(ω_V(g) ϱ(y) vac) = ∏ i, θ₁ (s i) (ϱ(y_i) vac)` for one, equivalently every, `g ∈ G(s)`
carrying `Λ_{Σ_s}` into `Λ_V`. With this normalization:

* `θ_U(f) = θ_V(ω_V(g) f)` whenever `g ∈ G(s)` carries `Λ_U` into `Λ_V`
  (`TauCeti.WeilData.canonicalTheta_apply_eq_canonicalTheta_dataWeilRep`), and in particular
  `θ_{V · γ}(f) = θ_V(ω_V(γ) f)` for moved frames (`TauCeti.WeilData.canonicalTheta_smul`);
* `θ_V(ϱ(y) vac) = ∏ i, θ₁ (s i) (ϱ(y_i) vac)` whenever `Λ_{Σ_s} ≤ Λ_V`
  (`TauCeti.WeilData.canonicalTheta_dataHeisenbergRep_dataVacuum_of_le`);
* `θ_{Σ_ε} = θ₁ ε` on the rank-one signed spaces
  (`TauCeti.WeilData.canonicalTheta_signed_const`);
* `θ_V(f₁ ⊠ f₂) = θ_{V₁}(f₁) θ_{V₂}(f₂)` for products of data along a splitting carrying
  `Λ_{V₁} × Λ_{V₂}` into `Λ_V` (`TauCeti.WeilData.canonicalTheta_boxProd`).

## Main definitions

* `TauCeti.WeilData.canonicalTheta`: the normalized theta functional `θ_V` of `V` determined by a
  choice of rank-one theta functionals `θ₁` on the signed spaces of signs `±1`.

## Main results

* `TauCeti.WeilData.isThetaFunctional_canonicalTheta`,
  `TauCeti.WeilData.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum`,
  `TauCeti.WeilData.eq_canonicalTheta_of_mapsTo_rationalVectors`: characterization and uniqueness
  of `W.canonicalTheta`.
* `TauCeti.WeilData.canonicalTheta_apply_eq_canonicalTheta_dataWeilRep`,
  `TauCeti.WeilData.canonicalTheta_smul`,
  `TauCeti.WeilData.canonicalTheta_dataHeisenbergRep_dataVacuum_of_le`,
  `TauCeti.WeilData.canonicalTheta_signed_const`,
  `TauCeti.WeilData.canonicalTheta_boxProd`: transport, moved-frame, vacuum-translate, rank-one and
  product laws for `W.canonicalTheta`.

## Provenance

Adapted from `New.Space.theta_omega_rho_vacElem_eq_prod_lineTheta`,
`New.Space.theta_eq_theta_omega`, `New.Space.theta_move`,
`New.Space.vacElem_apply_eq_prod_lineTheta`, and `New.Space.theta_boxProd` in
`src/Lib/Weil/Construction/CanonicalTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis (revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
rank-one theta functionals and finite adele `ν` are explicit parameters.
-/

public section
noncomputable section

open Matrix MeasureTheory MulOpposite NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Splitting along a bijection `n₁ ⊕ n₂ ≃ n` -/

/-- If `g₁` carries `Λ_{Σ_{s₁}}` into `Λ_{V₁}` and `g₂` carries `Λ_{Σ_{s₂}}` into `Λ_{V₂}`, and the
splitting along `e` carries `Λ_{V₁} × Λ_{V₂}` into `Λ_V`, then the block-diagonal element
`diag(g₁, g₂)` of `G(s)` carries `Λ_{Σ_s}` into `Λ_V`. -/
private theorem exists_blocks_mapsTo_rationalVectors_signed {ν : 𝔸ᶠ[E]} (hν : star ν * ν = -1)
    {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
    (hs : s ∘ e = Sum.elim s₁ s₂) {V : FramedHermitianSpace E s}
    {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}
    (hsplit : ∀ p : (n₁ → E) × (n₂ → E),
      adelicSplitEquiv E e (V₁.rationalVectors p.1, V₂.rationalVectors p.2) ∈
        V.rationalVectors.range)
    {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}
    (hg₁ : Set.MapsTo (g₁ • ·)
      ((FramedHermitianSpace.signed E ν hν s₁).rationalVectors.range :
        Set ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])))
      V₁.rationalVectors.range)
    (hg₂ : Set.MapsTo (g₂ • ·)
      ((FramedHermitianSpace.signed E ν hν s₂).rationalVectors.range :
        Set ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])))
      V₂.rationalVectors.range) :
    ∃ g : adelicUnitaryGroup E s,
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
        adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
          (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)) ∧
      Set.MapsTo (g • ·)
        ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
          Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
        V.rationalVectors.range := by
  obtain rfl : s = Sum.elim s₁ s₂ ∘ e.symm := (Equiv.eq_comp_symm e _ _).2 hs
  refine ⟨adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
    (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)), rfl, ?_⟩
  rintro _ ⟨γ, rfl⟩
  obtain ⟨p, rfl⟩ := ((Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans
    (Equiv.arrowCongr e (Equiv.refl E))).surjective γ
  obtain ⟨v₁, hv₁⟩ := hg₁ ⟨p.1, rfl⟩
  obtain ⟨v₂, hv₂⟩ := hg₂ ⟨p.2, rfl⟩
  dsimp only at hv₁ hv₂ ⊢
  rw [FramedHermitianSpace.rationalVectors_signed_split hν e hs p,
    adelicUnitaryGroup.smul_adelicSplitEquiv_of_blocks rfl, ← hv₁, ← hv₂]
  exact hsplit (v₁, v₂)

omit [IsCMField E] in
/-- A coordinatewise product over `n` splits along `e : n₁ ⊕ n₂ ≃ n`: if the factor at `i` is a
function `F` of the sign `s i` and the coordinates at `i` of an adelic vector, the product at the
vector with parts `y₁`, `y₂` is the product over `n₁` at `y₁` times the product over `n₂` at
`y₂`. -/
private theorem prod_adelicSplitEquiv {k n n₁ n₂ : Type*} [Fintype n] [Fintype n₁] [Fintype n₂]
    {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₂)
    (F : ℤˣ → (k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E]) → ℂ)
    (y₁ : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]))
    (y₂ : (n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) :
    ∏ i : n, F (s i) (fun _ ↦ (adelicSplitEquiv E e (y₁, y₂)).1 i,
        fun _ ↦ (adelicSplitEquiv E e (y₁, y₂)).2 i) =
      (∏ i : n₁, F (s₁ i) (fun _ ↦ y₁.1 i, fun _ ↦ y₁.2 i)) *
        ∏ i : n₂, F (s₂ i) (fun _ ↦ y₂.1 i, fun _ ↦ y₂.2 i) := by
  have hs' (j : n₁ ⊕ n₂) : s (e j) = Sum.elim s₁ s₂ j := congrFun hs j
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp [hs', adelicSplitEquiv_apply]

/-! ### Canonical theta functional -/

section Canonical

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {ν : 𝔸ᶠ[E]} (hν : star ν * ν = -1)
  {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
  {ν₁ : ∀ ε : ℤˣ, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors.range)}
  [∀ ε, IsProbabilityMeasure (ν₁ ε)] [∀ ε, (ν₁ ε).IsAddRightInvariant]
  {θ₁ : ∀ ε : ℤˣ, W.spaceOfData (fun _ : k ↦ ε) →L[ℂ] ℂ}
  (hθ₁ : ∀ ε, IsThetaFunctional
    (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors (ν₁ ε) (θ₁ ε))

include h₄ h₇ hν hk hθ₁

/-- **Existence and uniqueness of the normalized theta functional**: for every hermitian space `V`
of signs `s`, there is a unique theta functional `θ` of `V` such that
`θ(ω_V(g) ϱ(y) vac) = ∏ i, θ₁ (s i) (ϱ(y_i) vac)` for every `g ∈ G(s)` carrying `Λ_{Σ_s}` into
`Λ_V`. -/
theorem existsUnique_isThetaFunctional_normalized {n : Type*} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : FramedHermitianSpace E s)
    {νV : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure νV] [νV.IsAddRightInvariant] :
    ∃! θ : W.spaceOfData s →L[ℂ] ℂ,
      IsThetaFunctional V.rationalVectors νV θ ∧
      ∀ (g : adelicUnitaryGroup E s),
        Set.MapsTo (g • ·)
          ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
            Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
          V.rationalVectors.range →
        ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
          θ (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s))) =
            ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
              (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  let S := FramedHermitianSpace.signed E ν hν s
  obtain ⟨g₀, hg₀⟩ :=
    FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isPrimitiveRoot h₄ h₇ S V
  let νS : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ S.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure νS := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨θS, hθS, hθS_val⟩ :=
    W.exists_isThetaFunctional_signed_apply_dataHeisenbergRep_dataVacuum hν hk hθ₁ (νs := νS)
  let θ : W.spaceOfData s →L[ℂ] ℂ := θS.comp (W.dataWeilRep s h₄ h₇ g₀⁻¹)
  have hθ : IsThetaFunctional V.rationalVectors νV θ :=
    W.isThetaFunctional_comp_dataWeilRep_of_mapsTo h₄ h₇ hθS
      (FramedHermitianSpace.mapsTo_rationalVectors_inv hg₀) νV
  have hθ_val (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
      θ (W.dataWeilRep s h₄ h₇ g₀ (W.dataHeisenbergRep s y (W.dataVacuum s))) =
        ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
          (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
    -- `ω(g₀⁻¹) ω(g₀) = 1`.
    have h := W.dataWeilRep_dataWeilRep_inv h₄ h₇ g₀⁻¹
      (W.dataHeisenbergRep s y (W.dataVacuum s))
    rw [inv_inv] at h
    rw [ContinuousLinearMap.comp_apply, h, hθS_val]
  refine ⟨θ, ⟨hθ, fun g hg y ↦ ?_⟩, fun θ' ⟨_, hθ'_val⟩ ↦ ?_⟩
  · rw [hθ.isLatticeInvariant.apply_dataWeilRep_eq_of_mapsTo_rationalVectors W h₄ h₇ hg hg₀]
    exact hθ_val y
  · exact W.hom_ext_dataWeilRep h₄ h₇ g₀ fun y ↦ (hθ'_val g₀ hg₀ y).trans (hθ_val y).symm

/-- The **canonical (normalized) theta functional** `θ_V` of a hermitian space `V` with an adelic
frame of signs `s`, fixed by a choice of rank-one theta functionals `θ₁` on the signed spaces of
signs `±1`. -/
def canonicalTheta {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) : W.spaceOfData s →L[ℂ] ℂ :=
  let νV : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure νV := ⟨Measure.addHaarMeasure_self⟩
  (W.existsUnique_isThetaFunctional_normalized h₄ h₇ hν hk hθ₁ V (νV := νV)).choose

/-- **Characterizing values of `canonicalTheta`**: for every `g ∈ G(s)` carrying `Λ_{Σ_s}` into
`Λ_V` and every `y ∈ 𝔸^n`,
`θ_V(ω_V(g) ϱ(y) vac) = ∏ i, θ₁ (s i) (ϱ(y_i) vac)`. -/
theorem canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum {n : Type*} [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s) {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
        Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ V
        (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s))) =
      ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
        (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  let νV : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure νV := ⟨Measure.addHaarMeasure_self⟩
  exact
    (W.existsUnique_isThetaFunctional_normalized h₄ h₇ hν hk hθ₁ V (νV := νV)).choose_spec.1.2
      g hg y

/-- **Uniqueness of `canonicalTheta`**: any bounded linear form agreeing with the product formula
at one `g ∈ G(s)` carrying `Λ_{Σ_s}` into `Λ_V` equals `W.canonicalTheta`. -/
theorem eq_canonicalTheta_of_mapsTo_rationalVectors {n : Type*} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : FramedHermitianSpace E s) {θ : W.spaceOfData s →L[ℂ] ℂ}
    {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
        Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range)
    (hval : ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
      θ (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s))) =
        ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
          (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _))) :
    θ = W.canonicalTheta h₄ h₇ hν hk hθ₁ V :=
  W.hom_ext_dataWeilRep h₄ h₇ g fun y ↦ by
    rw [hval y, W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V hg y]

/-- `W.canonicalTheta` is a theta functional of `V`, for every right-invariant probability measure
on `𝔸^n / Λ_V`. -/
theorem isThetaFunctional_canonicalTheta {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s)
    {νV : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure νV] [νV.IsAddRightInvariant] :
    IsThetaFunctional V.rationalVectors νV (W.canonicalTheta h₄ h₇ hν hk hθ₁ V) := by
  obtain ⟨θ, ⟨hθ, hval⟩, -⟩ :=
    W.existsUnique_isThetaFunctional_normalized h₄ h₇ hν hk hθ₁ V (νV := νV)
  obtain ⟨g, hg⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isPrimitiveRoot h₄ h₇
    (FramedHermitianSpace.signed E ν hν s) V
  rwa [← W.eq_canonicalTheta_of_mapsTo_rationalVectors h₄ h₇ hν hk hθ₁ V hg (hval g hg)]

/-- **Transport of `canonicalTheta`**: whenever `g ∈ G(s)` carries `Λ_U` into `Λ_V`,
`θ_U(f) = θ_V(ω_V(g) f)` for all `f ∈ 𝒮(U)`. -/
theorem canonicalTheta_apply_eq_canonicalTheta_dataWeilRep {n : Type*} [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} {U V : FramedHermitianSpace E s} {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      (U.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range)
    (f : W.spaceOfData s) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ U f =
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V (W.dataWeilRep s h₄ h₇ g f) := by
  obtain ⟨g₀, hg₀⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isPrimitiveRoot h₄ h₇
    (FramedHermitianSpace.signed E ν hν s) U
  have hgg₀ : Set.MapsTo ((g * g₀) • ·)
      ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
        Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range := by
    intro x hx
    dsimp only
    rw [mul_smul]
    exact hg (hg₀ hx)
  have hEq : (W.canonicalTheta h₄ h₇ hν hk hθ₁ V).comp (W.dataWeilRep s h₄ h₇ g) =
      W.canonicalTheta h₄ h₇ hν hk hθ₁ U := by
    refine W.eq_canonicalTheta_of_mapsTo_rationalVectors h₄ h₇ hν hk hθ₁ U hg₀ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul]
    exact W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V hgg₀ y
  exact (DFunLike.congr_fun hEq f).symm

/-- **Moved frame law for `canonicalTheta`**: for `γ ∈ G(s)`,
`θ_{V · γ}(f) = θ_V(ω_V(γ) f)`. -/
theorem canonicalTheta_smul {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) (γ : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ (op γ • V) f =
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V (W.dataWeilRep s h₄ h₇ γ f) := by
  refine W.canonicalTheta_apply_eq_canonicalTheta_dataWeilRep h₄ h₇ hν hk hθ₁ ?_ f
  rintro _ ⟨v, rfl⟩
  exact ⟨v, by simp [FramedHermitianSpace.rationalVectors_smul, smul_inv_smul]⟩

/-- **Vacuum-translate values of `canonicalTheta`**: whenever `Λ_{Σ_s} ≤ Λ_V` (for instance when
`V` and `Σ_s` have the same rational vectors),
`θ_V(ϱ(y) vac) = ∏ i, θ₁ (s i) (ϱ(y_i) vac)`. -/
theorem canonicalTheta_dataHeisenbergRep_dataVacuum_of_le {n : Type*} [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s)
    (hsub : (FramedHermitianSpace.signed E ν hν s).rationalVectors.range ≤
      V.rationalVectors.range)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ V (W.dataHeisenbergRep s y (W.dataVacuum s)) =
      ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
        (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  have h1 : Set.MapsTo ((1 : adelicUnitaryGroup E s) • ·)
      ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
        Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range := fun x hx ↦ by
    simpa only [one_smul, SetLike.mem_coe] using hsub hx
  simpa only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
    W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V h1 y

/-- **`canonicalTheta` recovers its normalizing data**: on the rank-one signed space of sign `ε`
it is the chosen theta functional `θ₁ ε`. -/
@[simp]
theorem canonicalTheta_signed_const (ε : ℤˣ) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ (FramedHermitianSpace.signed E ν hν fun _ : k ↦ ε) = θ₁ ε := by
  symm
  -- Uniqueness at `g = 1`; the product over `k` has a single factor.
  refine W.eq_canonicalTheta_of_mapsTo_rationalVectors h₄ h₇ hν hk hθ₁ _ (g := 1)
    (fun x hx ↦ by simpa only [one_smul] using hx) fun y ↦ ?_
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hk
  have hy : ((fun _ ↦ y.1 default, fun _ ↦ y.2 default) :
      (k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) = y := by
    ext i <;> simp [Subsingleton.elim i default]
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    Fintype.prod_unique, hy]

/-- **Product law for `canonicalTheta`**: for a splitting `e : n₁ ⊕ n₂ ≃ n` with
`s ∘ e = Sum.elim s₁ s₂` carrying `Λ_{V₁} × Λ_{V₂}` into `Λ_V`,
`θ_V(f₁ ⊠ f₂) = θ_{V₁}(f₁) θ_{V₂}(f₂)` for all `f₁ ∈ 𝒮(V₁)` and `f₂ ∈ 𝒮(V₂)`. -/
theorem canonicalTheta_boxProd {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
    {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₂)
    {V : FramedHermitianSpace E s} {V₁ : FramedHermitianSpace E s₁}
    {V₂ : FramedHermitianSpace E s₂}
    (hsplit : ∀ p : (n₁ → E) × (n₂ → E),
      adelicSplitEquiv E e (V₁.rationalVectors p.1, V₂.rationalVectors p.2) ∈
        V.rationalVectors.range)
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ V (W.boxProd hs f₁ f₂) =
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V₁ f₁ * W.canonicalTheta h₄ h₇ hν hk hθ₁ V₂ f₂ := by
  -- Step 1: pick `g₁, g₂` carrying `Λ_{Σ_{s₁}}, Λ_{Σ_{s₂}}` into `Λ_{V₁}, Λ_{V₂}` and combine
  -- them into a block-diagonal `g ∈ G(s)` carrying `Λ_{Σ_s}` into `Λ_V`.
  obtain ⟨g₁, hg₁⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isPrimitiveRoot h₄ h₇
    (FramedHermitianSpace.signed E ν hν s₁) V₁
  obtain ⟨g₂, hg₂⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isPrimitiveRoot h₄ h₇
    (FramedHermitianSpace.signed E ν hν s₂) V₂
  obtain ⟨g, hg_coe, hg⟩ := exists_blocks_mapsTo_rationalVectors_signed hν hs hsplit hg₁ hg₂
  -- Step 2: establish the identity for `f₂ = ω(g₂) ϱ(y₂) vac` by `hom_ext_dataWeilRep` in `f₁`.
  have h_for_gen (y₂ : (n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) (u₁ : W.spaceOfData s₁) :
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V
          (W.boxProd hs u₁ (W.dataWeilRep s₂ h₄ h₇ g₂
            (W.dataHeisenbergRep s₂ y₂ (W.dataVacuum s₂)))) =
        W.canonicalTheta h₄ h₇ hν hk hθ₁ V₁ u₁ *
          W.canonicalTheta h₄ h₇ hν hk hθ₁ V₂
            (W.dataWeilRep s₂ h₄ h₇ g₂ (W.dataHeisenbergRep s₂ y₂ (W.dataVacuum s₂))) := by
    let L₁ : W.spaceOfData s₁ →L[ℂ] ℂ :=
      (W.canonicalTheta h₄ h₇ hν hk hθ₁ V).comp
        ((W.boxProd hs).flip (W.dataWeilRep s₂ h₄ h₇ g₂
          (W.dataHeisenbergRep s₂ y₂ (W.dataVacuum s₂))))
    let R₁ : W.spaceOfData s₁ →L[ℂ] ℂ :=
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V₂
          (W.dataWeilRep s₂ h₄ h₇ g₂ (W.dataHeisenbergRep s₂ y₂ (W.dataVacuum s₂))) •
        W.canonicalTheta h₄ h₇ hν hk hθ₁ V₁
    have hEq₁ : L₁ = R₁ := W.hom_ext_dataWeilRep h₄ h₇ g₁ fun y₁ ↦ by
      simp only [L₁, R₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        _root_.smul_apply, smul_eq_mul]
      rw [← W.dataWeilRep_boxProd h₄ h₇ hs hg_coe, W.boxProd_dataHeisenbergRep,
        W.boxProd_dataVacuum,
        W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V hg,
        W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V₁ hg₁,
        W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V₂ hg₂,
        prod_adelicSplitEquiv hs fun ε z ↦
          θ₁ ε (W.dataHeisenbergRep (fun _ : k ↦ ε) z (W.dataVacuum _)),
        mul_comm]
    simpa only [L₁, R₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      _root_.smul_apply, smul_eq_mul, mul_comm] using DFunLike.congr_fun hEq₁ u₁
  -- Step 3: extend from `f₂ = ω(g₂) ϱ(y₂) vac` to all `f₂` by `hom_ext_dataWeilRep` in `f₂`.
  let L₂ : W.spaceOfData s₂ →L[ℂ] ℂ :=
    (W.canonicalTheta h₄ h₇ hν hk hθ₁ V).comp (W.boxProd hs f₁)
  let R₂ : W.spaceOfData s₂ →L[ℂ] ℂ :=
    W.canonicalTheta h₄ h₇ hν hk hθ₁ V₁ f₁ • W.canonicalTheta h₄ h₇ hν hk hθ₁ V₂
  have hEq₂ : L₂ = R₂ := W.hom_ext_dataWeilRep h₄ h₇ g₂ fun y₂ ↦ h_for_gen y₂ f₁
  exact DFunLike.congr_fun hEq₂ f₂

end Canonical

end WeilData

end TauCeti
