/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.RationalVectors
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.Analysis.HeisenbergModel.ThetaFunctional.OrthogonalSum

/-!
# Theta functionals on the space of data

Let `V = (J, x)` be a hermitian space with an adelic frame of signs `s` over a CM field `E`
(`TauCeti.FramedHermitianSpace`), with rational vectors `Λ_V = x⁻¹ E^ι` in `𝔸^ι = E_∞^ι × 𝔸_f^ι`
(`TauCeti.FramedHermitianSpace.rationalVectors`). On the space of data `𝒮(V)`
(`TauCeti.WeilData.spaceOfData`) the Heisenberg datum is the adelic datum
`β_s(x, y) = ψ(½ j · y* ε_s x)` of `t = j/2`, and `Λ_V` is a self-dual lattice of it.

So the abstract theory of theta functionals of `TauCeti.Analysis.HeisenbergModel.ThetaFunctional`
applies to `Λ_V` on `𝒮(V)`: after rewriting with `TauCeti.WeilData.dataHeisenbergRep_eq` and
`TauCeti.WeilData.dataVacuum_eq`, theta functionals exist
(`TauCeti.ReproducingModel.exists_isThetaFunctional`) and every invariant bounded form is a
multiple of one (`TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`), the summation formula holds
(`TauCeti.ReproducingModel.IsLatticeInvariant.hasSum_mul_innerSL`,
`TauCeti.ReproducingModel.IsThetaFunctional.hasSum_innerSL`), the inner product is the mean of the
theta functions (`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`), and a vector is
determined by its theta function
(`TauCeti.ReproducingModel.IsThetaFunctional.injective_apply_heisenbergRep`), each with
`TauCeti.WeilData.isSelfDualLattice_rationalVectors` supplying the self-duality.

Theta functionals factor over products of data `f₁ ⊠ f₂` (`TauCeti.WeilData.boxProd`): if the
splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n` carries `Λ_{V₁} × 0` and `0 × Λ_{V₂}` into a lattice `Λ` of
`𝔸^n` (only this inclusion is assumed), then for theta functionals `θ`, `θ₁`, `θ₂` of `Λ`,
`Λ_{V₁}`, `Λ_{V₂}` there is `c ≠ 0` with `θ(f₁ ⊠ f₂) = c · θ₁(f₁) · θ₂(f₂)`, by the abstract
`TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_tmul`. For the orthogonal sum
`V₁ ⊕ V₂` (`TauCeti.FramedHermitianSpace.sum`), whose rational vectors are `Λ_{V₁} × Λ_{V₂}`
(`TauCeti.FramedHermitianSpace.rationalVectors_sum`), moreover `‖c‖ = 1`.

Theta functionals also transport along a change of coordinates `D`
(`TauCeti.WeilData.CoordChange`), with twist `σ` the identity or complex conjugation, whose
isomorphism `φ : 𝔸^n ≃ 𝔸^{n₁}` takes some rational vector of `Λ_V` to each rational vector of
`Λ_{V₁}`: for theta functionals `θ` of `Λ_V` and `θ₁` of `Λ_{V₁}` there is `z` with `‖z‖ = 1` and
`σ(θ(D f)) = z θ₁(f)`, by the abstract
`TauCeti.ReproducingModel.IsThetaFunctional.transport` and the uniqueness of theta functionals up
to a phase.

## Main results

* `TauCeti.WeilData.isSelfDualLattice_rationalVectors`: `Λ_V` is a self-dual lattice of the
  Heisenberg datum of the space of data.
* `TauCeti.WeilData.exists_isProbabilityMeasure_isThetaFunctional`: `𝒮(V)` has a theta functional
  for some right-invariant probability measure on `𝔸^ι / Λ_V`.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_boxProd`,
  `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd`,
  `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum`: theta
  functionals factor over products of data.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_coordChange_map`: theta
  functionals transport along a change of coordinates whose image of `Λ_V` contains `Λ_{V₁}`, up
  to a phase.

## Attribution

The factorisation is adapted from `New.Space.theta_boxProd` in
`src/Lib/Weil/Construction/CanonicalTheta.lean` and from `New.theta_boxProd_target` and
`New.theta_boxProd_source` in `src/Lib/Weil/DualPair/FiniteAction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There it is an exact equality for the canonical theta
functionals, stated for spaces and spaces of maps; here the theta functionals are arbitrary, so
uniqueness gives a constant `c`. The transport along a change of coordinates,
`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_coordChange_map`, generalises
`New.exists_theta_flipCoords_map_eq_mul` in `src/Lib/Weil/DualPair/Flip.lean` of the same
repository at `bc0e48a9c6` from the flip to an arbitrary change of coordinates. It follows
`New.CoordChange.exists_theta_omega_map` in `src/Lib/Weil/Construction/CanonicalTheta.lean` of the
same repository at `bc0e48a9c6`, the transport of the canonical theta functional along a change of
coordinates composed with the Weil action of a group element; here the group element is the
identity and the theta functionals are arbitrary normalized ones.
-/

public section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational vectors `Λ_V` are a self-dual lattice of the Heisenberg datum
`β_s(x, y) = ψ(½ j · y* ε_s x)` of the space of data. -/
theorem isSelfDualLattice_rationalVectors :
    (adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s).IsSelfDualLattice
      V.rationalVectors :=
  V.isSelfDualLattice_rationalVectors _ _ (div_ne_zero W.j_ne_zero two_ne_zero)

/-- The space of data `𝒮(V)` has a theta functional for some right-invariant probability measure
on `𝔸^ι / Λ_V`. -/
theorem exists_isProbabilityMeasure_isThetaFunctional :
    ∃ (ν : Measure (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range))
      (θ : W.spaceOfData s →L[ℂ] ℂ), IsProbabilityMeasure ν ∧ ν.IsAddRightInvariant ∧
        ReproducingModel.IsThetaFunctional V.rationalVectors ν θ := by
  let ν : Measure (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : W.spaceOfData s →L[ℂ] ℂ,
      ReproducingModel.IsThetaFunctional V.rationalVectors ν θ :=
    ReproducingModel.exists_isThetaFunctional (W.isSelfDualLattice_rationalVectors V)
  exact ⟨ν, θ, inferInstance, inferInstance, hθ⟩

end TauCeti.WeilData

namespace TauCeti.ReproducingModel.IsThetaFunctional

open WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
  {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}
  {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range)}
  {ν₂ : Measure (((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ⧸ V₂.rationalVectors.range)}
  [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant] [IsProbabilityMeasure ν₂]
  [ν₂.IsAddRightInvariant] {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ} {θ₂ : W.spaceOfData s₂ →L[ℂ] ℂ}

/-- **Theta functionals factor over products of data.** If the splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n`
of `e` carries `Λ_{V₁} × 0` and `0 × Λ_{V₂}` into the lattice `Λ = φ(I)`, and `θ`, `θ₁`, `θ₂`
are theta functionals of `Λ`, `Λ_{V₁}`, `Λ_{V₂}`, then `θ(f₁ ⊠ f₂) = c · θ₁(f₁) · θ₂(f₂)` for a
nonzero constant `c`. -/
theorem exists_apply_boxProd {I : Type*} [AddCommGroup I]
    {φ : I →+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)}
    {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsThetaFunctional φ ν θ) (hs : s ∘ e = Sum.elim s₁ s₂)
    (h₁ : ∀ γ, adelicSplitEquiv E e (V₁.rationalVectors γ, 0) ∈ φ.range)
    (h₂ : ∀ γ, adelicSplitEquiv E e (0, V₂.rationalVectors γ) ∈ φ.range)
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ := by
  simp_rw [← splitOrthogonalSum_equiv W hs] at h₁ h₂
  simpa only [boxProd_eq] using hθ.exists_apply_tmul (W.splitOrthogonalSum hs) h₁ h₂
    (W.isSelfDualLattice_rationalVectors V₁) (W.isSelfDualLattice_rationalVectors V₂) hθ₁ hθ₂

/-- **Theta functionals factor with a unit constant over a matching splitting.** If the splitting
`𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n` of `e` identifies `Λ_{V₁} × Λ_{V₂}` with the lattice `Λ = φ(I)` via an
equivalence `ψ`, and `θ`, `θ₁`, `θ₂` are theta functionals of `Λ`, `Λ_{V₁}`, `Λ_{V₂}`, then
`θ(f₁ ⊠ f₂) = c · θ₁(f₁) · θ₂(f₂)` for a constant `c` with `‖c‖ = 1`. -/
theorem exists_norm_eq_one_apply_boxProd {I : Type*} [AddCommGroup I]
    {φ : I →+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    [CompactSpace (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)]
    [OpensMeasurableSpace (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)]
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)]
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsThetaFunctional φ ν θ) (hs : s ∘ e = Sum.elim s₁ s₂)
    (ψ : (n₁ → E) × (n₂ → E) ≃ I)
    (hψ : ∀ p, φ (ψ p) = adelicSplitEquiv E e (V₁.rationalVectors p.1, V₂.rationalVectors p.2))
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ := by
  simp_rw [← splitOrthogonalSum_equiv W hs] at hψ
  simpa only [boxProd_eq] using hθ.exists_norm_eq_one_apply_tmul (W.splitOrthogonalSum hs) ψ hψ
    (W.isSelfDualLattice_rationalVectors V₁) (W.isSelfDualLattice_rationalVectors V₂) hθ₁ hθ₂

/-- **Theta functionals factor over the orthogonal sum of spaces**, with a unit constant: for
theta functionals `θ`, `θ₁`, `θ₂` of the rational vectors of `V₁ ⊕ V₂`, `V₁`, `V₂`,
`θ(f₁ ⊠ f₂) = c · θ₁(f₁) · θ₂(f₂)` with `‖c‖ = 1`. -/
theorem exists_norm_eq_one_apply_boxProd_sum
    {ν : Measure (((n₁ ⊕ n₂ → InfiniteAdeleRing E) × (n₁ ⊕ n₂ → 𝔸ᶠ[E])) ⧸
      (V₁.sum V₂).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (Sum.elim s₁ s₂) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V₁.sum V₂).rationalVectors ν θ)
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f₁ f₂,
      θ (W.boxProd (s := Sum.elim s₁ s₂) (e := Equiv.refl _) rfl f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ :=
  hθ.exists_norm_eq_one_apply_boxProd (e := Equiv.refl _) rfl
    (Equiv.sumArrowEquivProdArrow _ _ _).symm (fun p ↦ V₁.rationalVectors_sum V₂ p.1 p.2) hθ₁ hθ₂

/-- **Theta functionals transport along a change of coordinates, up to a phase.** Let `D` be a
change of coordinates from the signs `s` to the signs `s₁`, with twist an isometric ring
endomorphism `σ` of `ℂ`, whose isomorphism `φ : 𝔸^n ≃ 𝔸^{n₁}` has every rational vector of `V₁` as
the image of a rational vector of `V`. For theta functionals `θ` of `Λ_V` and `θ₁` of `Λ_{V₁}`
there is `z` with `‖z‖ = 1` and `σ(θ(D f)) = z θ₁(f)` for all data `f`, where `D f` is the
transport of data along `D`. -/
theorem exists_norm_eq_one_apply_coordChange_map [DecidableEq (InfinitePlace E)]
    {V : FramedHermitianSpace E s}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ)
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁) {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (D : W.CoordChange s s₁ σ)
    (hD : ∀ γ₁, ∃ γ, D.equiv (V.rationalVectors γ) = V₁.rationalVectors γ₁) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f, σ (θ (D.map f)) = z * θ₁ f := by
  -- `σ` is the identity or complex conjugation, so `f ↦ σ (θ (D f))` is `ℂ`-linear.
  obtain ⟨θ', hθ'⟩ : ∃ θ' : W.spaceOfData s₁ →L[ℂ] ℂ, ∀ f, θ' f = σ (θ (D.map f)) := by
    rcases Complex.ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with rfl | rfl
    · exact ⟨θ ∘L D.map, fun _ ↦ rfl⟩
    · exact ⟨(starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp (θ.comp D.map), fun _ ↦ by simp⟩
  have h := hθ.transport (σ := σ) (T := D.map)
    (a := D.equiv.symm.toAddEquiv.toAddMonoidHom) (W.isSelfDualLattice_rationalVectors _) ν₁
    D.equiv.symm.continuous ?_ ?_ ?_ ?_ hθ'
  · obtain ⟨z, hz, h_eq⟩ := (hθ₁.isThetaFunctional_iff_exists_smul
      (W.isSelfDualLattice_rationalVectors _)).mp h
    exact ⟨z, hz, fun f ↦ by simpa [hθ'] using congrArg (fun L ↦ L f) h_eq⟩
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨D.equiv x, by simp⟩
  · intro γ₁
    obtain ⟨γ, hγ⟩ := hD γ₁
    exact ⟨γ, by rw [← hγ]; exact (D.equiv.symm_apply_apply _).symm⟩
  · intro x f
    rw [← W.dataHeisenbergRep_eq, ← W.dataHeisenbergRep_eq]
    simpa using D.map_dataHeisenbergRep (D.equiv.symm x) f
  · rw [← W.dataVacuum_eq, D.map_dataVacuum, W.dataVacuum_eq, innerSL_vacuum, vacuum_apply_zero]

end TauCeti.ReproducingModel.IsThetaFunctional
