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

## Main results

* `TauCeti.WeilData.isSelfDualLattice_rationalVectors`: `Λ_V` is a self-dual lattice of the
  Heisenberg datum of the space of data.
* `TauCeti.WeilData.isLatticeInvariant_rationalVectors_iff`: invariance under `Λ_V` in terms of the
  Heisenberg representation of the space of data.
* `TauCeti.WeilData.exists_isProbabilityMeasure_isThetaFunctional`: `𝒮(V)` has a theta functional
  for some right-invariant probability measure on `𝔸^ι / Λ_V`.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_boxProd`,
  `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd`,
  `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_of_blocks`,
  `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum`: theta
  functionals factor over products of data.
* `TauCeti.WeilData.CoordChange.isThetaFunctional_comp_map`: theta functionals are transported
  along a change of coordinates whose inverse carries the rational vectors into rational vectors.

## Attribution

The factorisation is adapted from `New.Space.theta_boxProd` in
`src/Lib/Weil/Construction/CanonicalTheta.lean` and from `New.theta_boxProd_target` and
`New.theta_boxProd_source` in `src/Lib/Weil/DualPair/FiniteAction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There it is an exact equality for the canonical theta
functionals, stated for spaces and spaces of maps; here the theta functionals are arbitrary, so
uniqueness gives a constant `c`.

The transport along a change of coordinates generalises the transport step of
`New.CoordChange.exists_theta_omega_map` in `grh/src/Lib/Weil/Construction/CanonicalTheta.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC). Here it is
stated for an arbitrary isometric twist `σ` and derived from `IsThetaFunctional.transport`.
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

/-- A bounded form `θ` on the space of data is invariant under the lattice `Λ_V` iff
`θ (ϱ (x⁻¹ γ) f) = θ f` for every `γ ∈ E^ι` and `f`. -/
theorem isLatticeInvariant_rationalVectors_iff {θ : W.spaceOfData s →L[ℂ] ℂ} :
    ReproducingModel.IsLatticeInvariant V.rationalVectors θ ↔
      ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f := by
  rw [ReproducingModel.isLatticeInvariant_iff, dataHeisenbergRep_eq]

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

/-- **Theta functionals factor along a splitting of the frame**, with a unit constant: if the frame
of `V` is that of `V₁ ⊕ V₂` reindexed along `e : n₁ ⊕ n₂ ≃ n`, theta functionals `θ`, `θ₁`, `θ₂` of
the rational vectors of `V`, `V₁`, `V₂` satisfy `θ(f₁ ⊠ f₂) = c · θ₁(f₁) · θ₂(f₂)` with
`‖c‖ = 1`. -/
theorem exists_norm_eq_one_apply_boxProd_of_blocks {V : FramedHermitianSpace E s}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ) (hs : s ∘ e = Sum.elim s₁ s₂)
    (hV : V.frame = ((V₁.sum V₂).reindex e).frame)
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ :=
  hθ.exists_norm_eq_one_apply_boxProd hs
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (e.arrowCongr (.refl E)))
    (fun p ↦ FramedHermitianSpace.rationalVectors_of_blocks hV p.1 p.2) hθ₁ hθ₂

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
  hθ.exists_norm_eq_one_apply_boxProd_of_blocks (e := Equiv.refl _) rfl (by simp) hθ₁ hθ₂

end TauCeti.ReproducingModel.IsThetaFunctional

namespace TauCeti.WeilData.CoordChange

open ReproducingModel

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} {W : WeilData Φ} {n n₁ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁]
  [DecidableEq n₁] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {σ : ℂ →+* ℂ} [RingHomIsometric σ]

/-- **Theta functionals transported along a change of coordinates**: if `φ⁻¹` carries the rational
vectors of `V₁` into those of `V`, and `θ` is a theta functional of `Λ_V`, then every form `θ₁`
with `θ₁ f = σ (θ (D_φ f))` is a theta functional of `Λ_{V₁}`, for every right-invariant
probability measure on `𝔸^{n₁} / Λ_{V₁}`. -/
theorem isThetaFunctional_comp_map (D : W.CoordChange s s₁ σ) {V : FramedHermitianSpace E s}
    {V₁ : FramedHermitianSpace E s₁}
    (hD : ∀ γ₁, D.equiv.symm (V₁.rationalVectors γ₁) ∈ V.rationalVectors.range)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ)
    (ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range))
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant] {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ}
    (hθ₁ : ∀ f, θ₁ f = σ (θ (D.map f))) : IsThetaFunctional V₁.rationalVectors ν₁ θ₁ := by
  refine hθ.transport (T := D.map) (a := D.equiv.symm.toAddMonoidHom)
    (W.isSelfDualLattice_rationalVectors V) ν₁ D.equiv.symm.continuous ?_ hD ?_ ?_ hθ₁
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨D.equiv x, congrArg QuotientAddGroup.mk (D.equiv.symm_apply_apply x)⟩
  · -- `D_φ (ϱ(y) f) = ϱ(φ⁻¹ y) D_φ f`, from the intertwining at `x = φ⁻¹ y`.
    intro y f
    rw [← dataHeisenbergRep_eq, ← dataHeisenbergRep_eq]
    conv_lhs => rw [← D.equiv.apply_symm_apply y]
    exact D.map_dataHeisenbergRep _ f
  · rw [← dataVacuum_eq, map_dataVacuum, dataVacuum_eq, innerSL_vacuum, vacuum_apply_zero]

end TauCeti.WeilData.CoordChange
