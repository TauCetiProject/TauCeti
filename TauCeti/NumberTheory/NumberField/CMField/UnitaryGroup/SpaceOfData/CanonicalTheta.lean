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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdelicAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.RationalVectors

/-!
# Canonical normalization of theta functionals

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `Φ` a
CM type of `E`, and `W` Weil data for `Φ`. Fix a finite adele `ν` with `conj ν * ν = -1` and a
rank-one theta functional `θ₁ ε` of the signed space `Σ_ε = FramedHermitianSpace.signed E ν hν`
for each sign `ε ∈ {±1}`.

For every hermitian space `V` with an adelic frame of signs `s` (`TauCeti.FramedHermitianSpace`),
Landherr's theorem (`TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors`) supplies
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
  (`TauCeti.WeilData.canonicalTheta_eq_comp_dataWeilRep`), and in particular
  `θ_{V · γ}(f) = θ_V(ω_V(γ) f)` for moved frames (`TauCeti.WeilData.canonicalTheta_smul`);
* `θ_V(ϱ(y) vac) = ∏ i, θ₁ (s i) (ϱ(y_i) vac)` whenever `Λ_{Σ_s} ≤ Λ_V`
  (`TauCeti.WeilData.canonicalTheta_dataHeisenbergRep_dataVacuum_of_le`);
* `θ_V(f₁ ⊠ f₂) = θ_{V₁}(f₁) θ_{V₂}(f₂)` for products of data along a splitting carrying
  `Λ_{V₁} × Λ_{V₂}` into `Λ_V` (`TauCeti.WeilData.canonicalTheta_boxProd`);
* for any change of coordinates `D_φ` with isometric involutive twist `σ` and `g ∈ G(s)` carrying
  `φ⁻¹(Λ_{V₁})` into `Λ_V`, any theta functionals `θ`, `θ₁` of `V`, `V₁` satisfy
  `θ₁(f) = c · σ(θ(ω_V(g) D_φ f))` for some `c ∈ ℂ` with `‖c‖ = 1`
  (`TauCeti.WeilData.CoordChange.exists_norm_eq_one_apply_dataWeilRep_map`).

## Main definitions

* `TauCeti.WeilData.canonicalTheta`: the normalized theta functional `θ_V` of `V` determined by a
  choice of rank-one theta functionals `θ₁` on the signed spaces of signs `±1`.

## Main results

* `TauCeti.WeilData.CoordChange.exists_norm_eq_one_apply_dataWeilRep_map`: comparison of theta
  functionals under a change of coordinates `D_φ` and a Weil operator `ω_V(g)`.
* `TauCeti.WeilData.exists_isThetaFunctional_signed_apply_dataHeisenbergRep_dataVacuum`: product
  theta functional on the signed space `Σ_s`.
* `TauCeti.WeilData.isThetaFunctional_canonicalTheta`,
  `TauCeti.WeilData.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum`,
  `TauCeti.WeilData.eq_canonicalTheta_of_mapsTo_rationalVectors`: characterization and uniqueness
  of `W.canonicalTheta`.
* `TauCeti.WeilData.canonicalTheta_eq_comp_dataWeilRep`, `TauCeti.WeilData.canonicalTheta_smul`,
  `TauCeti.WeilData.canonicalTheta_dataHeisenbergRep_dataVacuum_of_le`,
  `TauCeti.WeilData.canonicalTheta_boxProd`: transport, moved-frame, vacuum-translate, and product
  laws for `W.canonicalTheta`.

## Provenance

Adapted from `New.CoordChange.exists_theta_omega_map`,
`New.Space.theta_omega_eq_of_mapsTo_ratVectors`,
`New.Space.theta_omega_rho_vacElem_eq_prod_lineTheta`, `New.Space.theta_eq_theta_omega`,
`New.Space.theta_move`, `New.Space.vacElem_apply_eq_prod_lineTheta`, and `New.Space.theta_boxProd`
in `src/Lib/Weil/Construction/CanonicalTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis (revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
rank-one theta functionals and finite adele `ν` are explicit parameters, and the
change-of-coordinates comparison is stated for arbitrary theta functionals.
-/

public section
noncomputable section

open Matrix MeasureTheory MulOpposite NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Change of coordinates -/

namespace CoordChange

variable [DecidableEq (InfinitePlace E)] {n n₁ : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {σ : ℂ →+* ℂ}
  [RingHomIsometric σ] [RingHomInvPair σ σ]

/-- **Change of coordinates for theta functionals**: for a change of coordinates `D` with isometric
involutive twist `σ` and `g ∈ G(s)` carrying `φ⁻¹(Λ_{V₁})` into `Λ_V`, any theta functionals `θ`,
`θ₁` of `V`, `V₁` satisfy `θ₁(f) = c · σ(θ(ω_V(g) D_φ f))` for some `c ∈ ℂ` with `‖c‖ = 1`. -/
theorem exists_norm_eq_one_apply_dataWeilRep_map {W : WeilData Φ}
    (D : W.CoordChange s s₁ σ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {V : FramedHermitianSpace E s} {V₁ : FramedHermitianSpace E s₁}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsThetaFunctional V.rationalVectors ν θ)
    {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ} (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    {g : adelicUnitaryGroup E s}
    (hg : ∀ x, D.equiv x ∈ V₁.rationalVectors.range → g • x ∈ V.rationalVectors.range) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : W.spaceOfData s₁,
      θ₁ f = c * σ (θ (W.dataWeilRep s h₄ h₇ g (D.map f))) := by
  let σCLM : ℂ →SL[σ] ℂ :=
    { toLinearMap := σ.toSemilinearMap
      cont := (Isometry.of_dist_eq fun x y ↦ by
        simp [dist_eq_norm, ← map_sub, RingHomIsometric.norm_map]).continuous }
  let θ' : W.spaceOfData s₁ →L[ℂ] ℂ :=
    σCLM.comp ((θ.comp (W.dataWeilRep s h₄ h₇ g)).comp D.map)
  let a : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]) →+
      (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
    (DistribSMul.toAddMonoidHom _ g).comp D.equiv.symm.toAddMonoidHom
  have hθ' : IsThetaFunctional V₁.rationalVectors ν₁ θ' := by
    refine hθ.transport (σ := σ) (T := fun f ↦ W.dataWeilRep s h₄ h₇ g (D.map f))
      (a := a) (W.isSelfDualLattice_rationalVectors V) ν₁ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl)
    · have hg_cont : Continuous fun x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) ↦ g • x :=
        (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
      exact hg_cont.comp D.equiv.symm.continuous
    · intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine ⟨D.equiv (g⁻¹ • x), ?_⟩
      simp [a, smul_inv_smul]
    · intro γ
      have hmem : D.equiv (D.equiv.symm (V₁.rationalVectors γ)) ∈ V₁.rationalVectors.range := by
        rw [D.equiv.apply_symm_apply]
        exact ⟨γ, rfl⟩
      exact hg _ hmem
    · intro x f
      rw [← W.dataHeisenbergRep_eq s₁, ← W.dataHeisenbergRep_eq s]
      have hmap : D.map (W.dataHeisenbergRep s₁ x f) =
          W.dataHeisenbergRep s (D.equiv.symm x) (D.map f) := by
        have h := D.map_dataHeisenbergRep (D.equiv.symm x) f
        simpa only [ContinuousAddEquiv.apply_symm_apply] using h
      rw [hmap, W.dataWeilRep_dataHeisenbergRep h₄ h₇ g]
      rfl
    · rw [W.innerSL_dataWeilRep h₄ h₇ g, ← W.dataVacuum_eq s₁, D.map_dataVacuum, W.dataVacuum_eq s,
        innerSL_vacuum, vacuum_apply_zero]
  obtain ⟨c, hc, hEq⟩ :=
    (hθ'.isThetaFunctional_iff_exists_smul (W.isSelfDualLattice_rationalVectors V₁)).1 hθ₁
  refine ⟨c, hc, fun f ↦ ?_⟩
  rw [hEq]
  rfl

end CoordChange

/-! ### Factorization of theta functionals on signed spaces -/

section Signed

variable {n : Type*} [Fintype n] [DecidableEq n] {ν : 𝔸ᶠ[E]} (hν : star ν * ν = -1)

/-- **Theta functionals of a signed space factor over any splitting** `e : n₁ ⊕ n₂ ≃ n` with
`s ∘ e = Sum.elim s₁ s₂`, up to a scalar of modulus one. -/
theorem exists_norm_eq_one_apply_boxProd_signed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
    (e : n₁ ⊕ n₂ ≃ n) (hs : s ∘ e = Sum.elim s₁ s₂)
    {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s₁).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s₁).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s₂).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData s₂ →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s₂).rationalVectors ν₂ θ₂)
    {νs : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s).rationalVectors.range)}
    [IsProbabilityMeasure νs] [νs.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = u * θ₁ f₁ * θ₂ f₂ :=
  hθ.exists_norm_eq_one_apply_boxProd hs
    ((Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E)))
    (FramedHermitianSpace.rationalVectors_signed_split hν e hs) hθ₁ hθ₂

/-- Every theta functional of the signed space `FramedHermitianSpace.signed E ν hν s` agrees on
Heisenberg translates of the vacuum with a unit-modulus multiple of the coordinatewise product of
rank-one theta functionals `θ₁ (s i)`. -/
theorem exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_signed
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : ∀ ε : ℤˣ, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors.range)}
    [∀ ε, IsProbabilityMeasure (ν₁ ε)] [∀ ε, (ν₁ ε).IsAddRightInvariant]
    {θ₁ : ∀ ε : ℤˣ, W.spaceOfData (fun _ : k ↦ ε) →L[ℂ] ℂ}
    (hθ₁ : ∀ ε, IsThetaFunctional
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors (ν₁ ε) (θ₁ ε))
    {s : n → ℤˣ}
    {νs : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s).rationalVectors.range)}
    [IsProbabilityMeasure νs] [νs.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
      θ (W.dataHeisenbergRep s y (W.dataVacuum s)) =
        u * ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
          (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  -- Induct on `Fintype.card n` by peeling off one coordinate `i₀` at each step.
  generalize hm : Fintype.card n = m
  induction m generalizing n with
  | zero =>
    -- Base case: `n` is empty, so `y = 0` and `‖θ vac‖ = 1` from the unit-norm integral.
    have : IsEmpty n := Fintype.card_eq_zero_iff.1 hm
    have hnorm : ‖θ (W.dataVacuum s)‖ = 1 := by
      have h1 := hθ.integral_norm_sq_eq_one
      have h0 (q : ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
          (FramedHermitianSpace.signed E ν hν s).rationalVectors.range) :
          Quotient.out q = 0 := Subsingleton.elim _ _
      simp only [h0, HeisenbergDatum.Representation.zero_apply, ← dataVacuum_eq,
        integral_const, probReal_univ, one_smul] at h1
      nlinarith [norm_nonneg (θ (W.dataVacuum s))]
    exact ⟨θ (W.dataVacuum s), hnorm, fun y ↦ by
      simp [Subsingleton.elim y 0, dataHeisenbergRep_eq]⟩
  | succ m ih =>
    -- Inductive step: split `n` as `k ⊕ {j // j ≠ i₀}` and apply the box-product factorization.
    have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    let i₀ : n := Classical.arbitrary n
    let n' := {j : n // j ≠ i₀}
    have hcard' : Fintype.card n' = m := by
      simp only [n', ne_eq, Fintype.card_subtype_compl, hm, Fintype.card_unique, Nat.add_sub_cancel]
    obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.1 hk
    let ek : k ≃ {j : n // j = i₀} :=
      { toFun := fun _ ↦ ⟨i₀, rfl⟩, invFun := fun _ ↦ a₀,
        left_inv := fun x ↦ (ha₀ x).symm, right_inv := fun x ↦ Subtype.ext x.property.symm }
    let e : k ⊕ n' ≃ n := (ek.sumCongr (Equiv.refl n')).trans (Equiv.sumCompl (· = i₀))
    have he_inl (a : k) : e (Sum.inl a) = i₀ := by
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, ek, Equiv.coe_fn_mk]
      exact Equiv.sumCompl_apply_inl (p := (· = i₀)) ⟨i₀, rfl⟩
    have he_inr (j : n') : e (Sum.inr j) = j.val := by
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      exact Equiv.sumCompl_apply_inr (p := (· = i₀)) j
    let s' : n' → ℤˣ := fun j ↦ s j.val
    have hs : s ∘ e = Sum.elim (fun _ : k ↦ s i₀) s' := by
      funext x
      cases x with
      | inl a => simp [he_inl]
      | inr j => simp [he_inr, s']
    let ν' : Measure (((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])) ⧸
        (FramedHermitianSpace.signed E ν hν s').rationalVectors.range) := Measure.addHaarMeasure ⊤
    have : IsProbabilityMeasure ν' := ⟨Measure.addHaarMeasure_self⟩
    obtain ⟨θ', hθ'⟩ : ∃ θ' : W.spaceOfData s' →L[ℂ] ℂ,
        IsThetaFunctional (FramedHermitianSpace.signed E ν hν s').rationalVectors ν' θ' :=
      exists_isThetaFunctional
        (W.isSelfDualLattice_rationalVectors (FramedHermitianSpace.signed E ν hν s'))
    obtain ⟨u₁, hu₁, hbox⟩ :=
      W.exists_norm_eq_one_apply_boxProd_signed hν e hs (hθ₁ (s i₀)) hθ' hθ
    obtain ⟨u₂, hu₂, hprod'⟩ := ih hθ' hcard'
    refine ⟨u₁ * u₂, by rw [norm_mul, hu₁, hu₂, one_mul], fun y ↦ ?_⟩
    have h1 : ((adelicSplitEquiv E e).symm y).1 = (fun _ ↦ y.1 i₀, fun _ ↦ y.2 i₀) := by
      rw [adelicSplitEquiv_symm_apply]
      ext <;> simp [he_inl]
    have h2 : ((adelicSplitEquiv E e).symm y).2 = (fun j ↦ y.1 j.val, fun j ↦ y.2 j.val) := by
      rw [adelicSplitEquiv_symm_apply]
      ext <;> simp [he_inr]
    have hsplit : θ (W.dataHeisenbergRep s y (W.dataVacuum s)) =
        u₁ * θ₁ (s i₀) (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm y).1 (W.dataVacuum _)) *
          θ' (W.dataHeisenbergRep s' ((adelicSplitEquiv E e).symm y).2 (W.dataVacuum s')) := by
      rw [← W.boxProd_dataVacuum (hs := hs), W.dataHeisenbergRep_boxProd, hbox]
    rw [hsplit, h1, h2, hprod', Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    ring

/-- **Product theta functional on a signed space**: given rank-one theta functionals `θ₁ ε` of
`FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)` (`#k = 1`), there is a theta functional `θ`
of `FramedHermitianSpace.signed E ν hν s` whose values on Heisenberg translates of the vacuum are
the exact coordinatewise products of those of `θ₁`. -/
theorem exists_isThetaFunctional_signed_apply_dataHeisenbergRep_dataVacuum
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : ∀ ε : ℤˣ, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors.range)}
    [∀ ε, IsProbabilityMeasure (ν₁ ε)] [∀ ε, (ν₁ ε).IsAddRightInvariant]
    {θ₁ : ∀ ε : ℤˣ, W.spaceOfData (fun _ : k ↦ ε) →L[ℂ] ℂ}
    (hθ₁ : ∀ ε, IsThetaFunctional
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors (ν₁ ε) (θ₁ ε))
    {s : n → ℤˣ}
    {νs : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s).rationalVectors.range)}
    [IsProbabilityMeasure νs] [νs.IsAddRightInvariant] :
    ∃ θ : W.spaceOfData s →L[ℂ] ℂ,
      IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ ∧
      ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
        θ (W.dataHeisenbergRep s y (W.dataVacuum s)) =
          ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
            (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : W.spaceOfData s →L[ℂ] ℂ,
      IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ₀ :=
    exists_isThetaFunctional
      (W.isSelfDualLattice_rationalVectors (FramedHermitianSpace.signed E ν hν s))
  obtain ⟨u, hu, hprod⟩ :=
    W.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_signed hν hk hθ₁ hθ₀
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨u⁻¹ • θ₀, hθ₀.smul (by rw [norm_inv, hu, inv_one]), fun y ↦ ?_⟩
  simp only [_root_.smul_apply, smul_eq_mul, hprod, inv_mul_cancel_left₀ hu_ne]

end Signed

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
  obtain ⟨g₀, hg₀⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇ S V
  let νS : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ S.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure νS := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨θS, hθS, hθS_val⟩ :=
    W.exists_isThetaFunctional_signed_apply_dataHeisenbergRep_dataVacuum hν hk hθ₁ (νs := νS)
  let θ : W.spaceOfData s →L[ℂ] ℂ := θS.comp (W.dataWeilRep s h₄ h₇ g₀⁻¹)
  have hθ : IsThetaFunctional V.rationalVectors νV θ := by
    let νM : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
        (op g₀⁻¹ • S).rationalVectors.range) := Measure.addHaarMeasure ⊤
    have : IsProbabilityMeasure νM := ⟨Measure.addHaarMeasure_self⟩
    have hmoved : IsThetaFunctional (op g₀⁻¹ • S).rationalVectors νM θ :=
      W.isThetaFunctional_comp_dataWeilRep h₄ h₇ S hθS g₀⁻¹ νM
    refine hmoved.transport (σ := RingHom.id ℂ) (T := id) (a := AddMonoidHom.id _)
      (W.isSelfDualLattice_rationalVectors (op g₀⁻¹ • S)) νV continuous_id
      QuotientAddGroup.mk_surjective ?_ (fun _ _ ↦ rfl)
      (by simp only [id_eq, innerSL_vacuum, vacuum_apply_zero]) (fun _ ↦ rfl)
    intro γ
    obtain ⟨δ, hδ⟩ := FramedHermitianSpace.mapsTo_rationalVectors_inv hg₀ ⟨γ, rfl⟩
    refine ⟨δ, ?_⟩
    simp only [AddMonoidHom.id_apply, FramedHermitianSpace.rationalVectors_smul, unop_op, inv_inv]
    exact (inv_smul_eq_iff.mp hδ.symm).symm
  refine ⟨θ, ⟨hθ, fun g hg y ↦ ?_⟩, fun θ' ⟨_, hθ'_val⟩ ↦ ?_⟩
  · rw [hθ.isLatticeInvariant.apply_dataWeilRep_eq_of_mapsTo_rationalVectors W h₄ h₇ hg hg₀]
    rw [ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply (W.dataWeilRep s h₄ h₇ g₀⁻¹),
      ← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact hθS_val y
  · exact W.hom_ext_dataWeilRep h₄ h₇ g₀ fun y ↦ by
      rw [hθ'_val g₀ hg₀ y]
      rw [ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply (W.dataWeilRep s h₄ h₇ g₀⁻¹),
        ← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      exact (hθS_val y).symm

/-- The **canonical (normalized) theta functional** `θ_V` of a hermitian space `V` with an adelic
frame of signs `s`, fixed by a choice of rank-one theta functionals `θ₁` on the signed spaces of
signs `±1`. -/
def canonicalTheta {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) : W.spaceOfData s →L[ℂ] ℂ :=
  let νV : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure νV := ⟨Measure.addHaarMeasure_self⟩
  (W.existsUnique_isThetaFunctional_normalized h₄ h₇ hν hk hθ₁ V (νV := νV)).choose

/-- `W.canonicalTheta` is a theta functional of `V` for the normalized Haar probability measure
on `𝔸^n / Λ_V`. -/
theorem isThetaFunctional_canonicalTheta {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) :
    IsThetaFunctional V.rationalVectors (Measure.addHaarMeasure ⊤)
      (W.canonicalTheta h₄ h₇ hν hk hθ₁ V) := by
  let νV : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure νV := ⟨Measure.addHaarMeasure_self⟩
  exact (W.existsUnique_isThetaFunctional_normalized h₄ h₇ hν hk hθ₁ V (νV := νV)).choose_spec.1.1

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

/-- **Transport of `canonicalTheta`**: whenever `g ∈ G(s)` carries `Λ_U` into `Λ_V`,
`θ_U(f) = θ_V(ω_V(g) f)` for all `f ∈ 𝒮(U)`. -/
theorem canonicalTheta_eq_comp_dataWeilRep {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {U V : FramedHermitianSpace E s} {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      (U.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range)
    (f : W.spaceOfData s) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ U f =
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V (W.dataWeilRep s h₄ h₇ g f) := by
  obtain ⟨g₀, hg₀⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇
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
    rw [ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply (W.dataWeilRep s h₄ h₇ g),
      ← ContinuousLinearMap.mul_def, ← map_mul]
    exact W.canonicalTheta_dataWeilRep_dataHeisenbergRep_dataVacuum h₄ h₇ hν hk hθ₁ V hgg₀ y
  exact (DFunLike.congr_fun hEq f).symm

/-- **Moved frame law for `canonicalTheta`**: for `γ ∈ G(s)`,
`θ_{V · γ}(f) = θ_V(ω_V(γ) f)`. -/
theorem canonicalTheta_smul {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) (γ : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.canonicalTheta h₄ h₇ hν hk hθ₁ (op γ • V) f =
      W.canonicalTheta h₄ h₇ hν hk hθ₁ V (W.dataWeilRep s h₄ h₇ γ f) := by
  refine W.canonicalTheta_eq_comp_dataWeilRep h₄ h₇ hν hk hθ₁ ?_ f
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
  obtain ⟨g₁, hg₁⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇
    (FramedHermitianSpace.signed E ν hν s₁) V₁
  obtain ⟨g₂, hg₂⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇
    (FramedHermitianSpace.signed E ν hν s₂) V₂
  let g0 : adelicUnitaryGroup E (Sum.elim s₁ s₂ ∘ e.symm) :=
    adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
      (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂))
  have hs' : Sum.elim s₁ s₂ ∘ e.symm = s := by
    funext i
    simpa [Function.comp_apply] using (congrFun hs (e.symm i)).symm
  let g : adelicUnitaryGroup E s := ⟨g0.val, hs' ▸ g0.property⟩
  have hg_coe : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)) := rfl
  have hg : Set.MapsTo (g • ·)
      ((FramedHermitianSpace.signed E ν hν s).rationalVectors.range :
        Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range := by
    rintro _ ⟨γ, rfl⟩
    let ψ : (n₁ → E) × (n₂ → E) ≃ (n → E) :=
      (Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E))
    obtain ⟨p, rfl⟩ := ψ.surjective γ
    dsimp only
    rw [FramedHermitianSpace.rationalVectors_signed_split hν e hs p,
      adelicUnitaryGroup.smul_adelicSplitEquiv_of_blocks hg_coe]
    obtain ⟨v₁, hv₁⟩ := hg₁ ⟨p.1, rfl⟩
    obtain ⟨v₂, hv₂⟩ := hg₂ ⟨p.2, rfl⟩
    dsimp only at hv₁ hv₂ ⊢
    rw [← hv₁, ← hv₂]
    exact hsplit (v₁, v₂)
  have hterm {ε₁ ε₂ : ℤˣ} (hε : ε₁ = ε₂)
      {z₁ z₂ : (k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])} (hz : z₁ = z₂) :
      θ₁ ε₁ (W.dataHeisenbergRep (fun _ : k ↦ ε₁) z₁ (W.dataVacuum _)) =
        θ₁ ε₂ (W.dataHeisenbergRep (fun _ : k ↦ ε₂) z₂ (W.dataVacuum _)) := by
    subst hε
    subst hz
    rfl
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
        mul_comm, ← Equiv.prod_comp e, Fintype.prod_sum_type]
      congr 1
      · refine Fintype.prod_congr _ _ fun i₁ ↦ hterm ?_ ?_
        · simpa only [Function.comp_apply, Sum.elim_inl] using congrFun hs (Sum.inl i₁)
        · simp [adelicSplitEquiv_apply]
      · refine Fintype.prod_congr _ _ fun i₂ ↦ hterm ?_ ?_
        · simpa only [Function.comp_apply, Sum.elim_inr] using congrFun hs (Sum.inr i₂)
        · simp [adelicSplitEquiv_apply]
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
