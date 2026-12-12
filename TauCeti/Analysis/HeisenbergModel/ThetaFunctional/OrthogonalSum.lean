/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.Analysis.HeisenbergModel.Wiener

/-!
# Theta functionals on orthogonal sums

Let `S` be an orthogonal sum of Heisenberg data with vacua
(`TauCeti.HeisenbergDatum.OrthogonalSum`), with splitting `S.equiv : W₁ × W₂ ≃ W` and tensor
product `v ⊗ w` of model vectors, and let `Λ = φ(I)`, `Λ₁ = φ₁(I₁)`, `Λ₂ = φ₂(I₂)` be lattices of
`W`, `W₁`, `W₂` with `S.equiv (Λ₁ × 0) ⊆ Λ` and `S.equiv (0 × Λ₂) ⊆ Λ`. This file proves that
theta functionals factor over the tensor product: for theta functionals `θ₁`, `θ₂` of the
self-dual lattices `Λ₁`, `Λ₂`, every bounded form `ℓ` invariant under `Λ` satisfies
`ℓ (v ⊗ w) = c · θ₁ v · θ₂ w` for a constant `c`, and `c ≠ 0` when `ℓ` is a theta functional of `Λ`.

Fixing `w`, the form `v ↦ ℓ (v ⊗ w)` is invariant under `Λ₁`, since `ϱ (λ₁) v ⊗ w` is
`ϱ (S.equiv (λ₁, 0)) (v ⊗ w)`, so it is a multiple of `θ₁` by uniqueness
(`TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`); the same holds in `w`. The constant is
nonzero because `ϱ x e = ϱ x₁ e₁ ⊗ ϱ x₂ e₂`, so `c = 0` would make the theta function of the vacuum
vanish, against the normalisation of `ℓ`.

## Main results

* `TauCeti.HeisenbergDatum.OrthogonalSum.isSelfDualLattice`: if `Λ = S.equiv (Λ₁ × Λ₂)` with
  `Λ₁`, `Λ₂` self-dual, then `Λ` is self-dual.
* `TauCeti.ReproducingModel.IsLatticeInvariant.exists_apply_tmul`: invariant forms factor over the
  tensor product.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_tmul`: theta functionals factor over
  the tensor product, with a nonzero constant; only `Λ ⊇ S.equiv (Λ₁ × Λ₂)` is assumed.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_tmul`: if
  `Λ = S.equiv (Λ₁ × Λ₂)`, the constant has norm `1`, by comparing the summation formulas.

## Attribution

Adapted from `New.Space.theta_boxProd` in `src/Lib/Weil/Construction/CanonicalTheta.lean` and
from `New.theta_boxProd_target` and `New.theta_boxProd_source` in
`src/Lib/Weil/DualPair/FiniteAction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the equality is exact, for the canonical theta
functionals of spaces and of spaces of maps; here the theta functionals are arbitrary, so
uniqueness gives a constant, and the data are an orthogonal sum of any Heisenberg data.
-/

public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {W W₁ W₂ : Type*} [AddCommGroup W] [TopologicalSpace W] [AddCommGroup W₁]
  [TopologicalSpace W₁] [AddCommGroup W₂] [TopologicalSpace W₂]
  {β : HeisenbergDatum W} {β₁ : HeisenbergDatum W₁} {β₂ : HeisenbergDatum W₂}
  {e : W → ℂ} {e₁ : W₁ → ℂ} {e₂ : W₂ → ℂ} {I I₁ I₂ : Type*} [AddCommGroup I] [AddCommGroup I₁]
  [AddCommGroup I₂] {φ : I →+ W} {φ₁ : I₁ →+ W₁} {φ₂ : I₂ →+ W₂}

/-- **Orthogonal sums of self-dual lattices are self-dual.** If `ψ : I₁ × I₂ ≃ I` reads the
lattice `Λ = φ(I)` as `S.equiv (Λ₁ × Λ₂)`, and `Λ₁`, `Λ₂` are self-dual, then so is `Λ`. -/
theorem HeisenbergDatum.OrthogonalSum.isSelfDualLattice (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂) (ψ : I₁ × I₂ ≃ I)
    (hψ : ∀ p, φ (ψ p) = S.equiv (φ₁ p.1, φ₂ p.2)) : β.IsSelfDualLattice φ := by
  have hψ₀ : ψ 0 = 0 := by
    obtain ⟨q, hq⟩ := ψ.surjective 0
    have h : S.equiv (φ₁ q.1, φ₂ q.2) = S.equiv 0 := by rw [← hψ, hq, map_zero, map_zero]
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 (S.equiv.injective h)
    rwa [show q = 0 from Prod.ext (hφ₁.eq_zero_of_forall _ fun _ ↦ by simp [h₁])
      (hφ₂.eq_zero_of_forall _ fun _ ↦ by simp [h₂])] at hq
  refine ⟨fun a b ↦ ?_, fun x hx ↦ ?_, fun γ hγ ↦ ?_, fun K hK ↦ ?_⟩
  · rw [← ψ.apply_symm_apply a, ← ψ.apply_symm_apply b, hψ, hψ, S.apply_equiv_equiv,
      hφ₁.apply_eq_one, hφ₂.apply_eq_one, one_mul]
  · obtain ⟨⟨x₁, x₂⟩, rfl⟩ := S.equiv.surjective x
    obtain ⟨a, rfl⟩ := hφ₁.mem_range_of_forall x₁ fun γ ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hx (ψ (γ, 0))
    obtain ⟨b, rfl⟩ := hφ₂.mem_range_of_forall x₂ fun γ ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hx (ψ (0, γ))
    exact ⟨ψ (a, b), hψ _⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := ψ.surjective γ
    have ha := hφ₁.eq_zero_of_forall a fun x ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hγ (S.equiv (x, 0))
    have hb := hφ₂.eq_zero_of_forall b fun x ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hγ (S.equiv (0, x))
    rw [ha, hb, ← hψ₀, Prod.mk_zero_zero]
  · -- `φ⁻¹(K)` lies in the image under `ψ` of the product of the preimages of the projections.
    have hK' := hK.image S.equiv.symm.continuous
    refine (((hφ₁.finite_preimage _ (hK'.image continuous_fst)).prod
      (hφ₂.finite_preimage _ (hK'.image continuous_snd))).image ψ).subset fun γ hγ ↦ ?_
    have h := hψ (ψ.symm γ)
    rw [ψ.apply_symm_apply] at h
    exact ⟨ψ.symm γ, ⟨⟨_, ⟨_, hγ, rfl⟩, by simp [h]⟩, ⟨_, ⟨_, hγ, rfl⟩, by simp [h]⟩⟩,
      ψ.apply_symm_apply γ⟩

namespace ReproducingModel

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁] [SecondCountableTopology W₁]
  [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂] [SecondCountableTopology W₂]
  {μ : Measure W} {μ₁ : Measure W₁} {μ₂ : Measure W₂} [μ.IsAddHaarMeasure]
  [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] [β.IsVacuum μ e] [β₁.IsVacuum μ₁ e₁]
  [β₂.IsVacuum μ₂ e₂] (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)

namespace IsLatticeInvariant

variable {ℓ : ReproducingModel β μ e →L[ℂ] ℂ}

/-- If `S.equiv (Λ₁ × 0) ⊆ Λ`, then for a form `ℓ` invariant under `Λ` and a vector `w`, the form
`v ↦ ℓ (v ⊗ w)` is invariant under `Λ₁`. -/
theorem comp_flip_tmul (hℓ : IsLatticeInvariant φ ℓ)
    (h₁ : ∀ γ, S.equiv (φ₁ γ, 0) ∈ φ.range) (w : ReproducingModel β₂ μ₂ e₂) :
    IsLatticeInvariant φ₁ (ℓ ∘L (S.tmul (μ₁ := μ₁) μ).flip w) :=
  isLatticeInvariant_iff.2 fun γ v ↦ by
  obtain ⟨γ', hγ'⟩ := h₁ γ
  have h := S.heisenbergRep_tmul (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂) v w (S.equiv (φ₁ γ, 0))
  rw [S.equiv.symm_apply_apply, HeisenbergDatum.Representation.zero_apply, ← hγ'] at h
  simp [← h, hℓ.apply_heisenbergRep]

/-- If `S.equiv (0 × Λ₂) ⊆ Λ`, then for a form `ℓ` invariant under `Λ` and a vector `v`, the form
`w ↦ ℓ (v ⊗ w)` is invariant under `Λ₂`. -/
theorem comp_tmul (hℓ : IsLatticeInvariant φ ℓ)
    (h₂ : ∀ γ, S.equiv (0, φ₂ γ) ∈ φ.range) (v : ReproducingModel β₁ μ₁ e₁) :
    IsLatticeInvariant φ₂ (ℓ ∘L S.tmul (μ₂ := μ₂) μ v) :=
  isLatticeInvariant_iff.2 fun γ w ↦ by
  obtain ⟨γ', hγ'⟩ := h₂ γ
  have h := S.heisenbergRep_tmul (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂) v w (S.equiv (0, φ₂ γ))
  rw [S.equiv.symm_apply_apply, HeisenbergDatum.Representation.zero_apply, ← hγ'] at h
  simp [← h, hℓ.apply_heisenbergRep]

variable [LocallyCompactSpace W₁] [T2Space W₁] [CompactSpace (W₁ ⧸ φ₁.range)]
  [OpensMeasurableSpace (W₁ ⧸ φ₁.range)] [MeasurableAdd (W₁ ⧸ φ₁.range)]
  {ν₁ : Measure (W₁ ⧸ φ₁.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  [LocallyCompactSpace W₂] [T2Space W₂] [CompactSpace (W₂ ⧸ φ₂.range)]
  [OpensMeasurableSpace (W₂ ⧸ φ₂.range)] [MeasurableAdd (W₂ ⧸ φ₂.range)]
  {ν₂ : Measure (W₂ ⧸ φ₂.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  {θ₁ : ReproducingModel β₁ μ₁ e₁ →L[ℂ] ℂ} {θ₂ : ReproducingModel β₂ μ₂ e₂ →L[ℂ] ℂ}

/-- **Invariant forms factor over orthogonal sums.** If `S.equiv (Λ₁ × 0) ⊆ Λ` and
`S.equiv (0 × Λ₂) ⊆ Λ`,
and `θ₁`, `θ₂` are theta functionals of the self-dual lattices `Λ₁`, `Λ₂`, then a form `ℓ`
invariant under `Λ` satisfies `ℓ (v ⊗ w) = c · θ₁ v · θ₂ w` for a constant `c`. -/
theorem exists_apply_tmul (hℓ : IsLatticeInvariant φ ℓ)
    (h₁ : ∀ γ, S.equiv (φ₁ γ, 0) ∈ φ.range) (h₂ : ∀ γ, S.equiv (0, φ₂ γ) ∈ φ.range)
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂)
    (hθ₁ : IsThetaFunctional φ₁ ν₁ θ₁) (hθ₂ : IsThetaFunctional φ₂ ν₂ θ₂) :
    ∃ c : ℂ, ∀ v w, ℓ (S.tmul μ v w) = c * θ₁ v * θ₂ w := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hθ₁.ne_zero
  -- In each variable, the form is a multiple of the theta functional.
  have hv (w : ReproducingModel β₂ μ₂ e₂) : ∃ a : ℂ, ℓ ∘L (S.tmul μ).flip w = a • θ₁ :=
    ⟨_, hθ₁.eq_smul hφ₁ (hℓ.comp_flip_tmul S h₁ w)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, ℓ ∘L S.tmul μ u = b • θ₂ :=
    ⟨_, hθ₂.eq_smul hφ₂ (hℓ.comp_tmul S h₂ u)⟩
  refine ⟨b / θ₁ u, fun v w ↦ ?_⟩
  obtain ⟨a, ha⟩ := hv w
  have hav := congr($ha v)
  have hau := congr($ha u)
  have hbw := congr($hb w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.smul_apply, smul_eq_mul] at hav hau hbw
  rw [hav, ← mul_div_cancel_right₀ a hu, ← hau, hbw]
  ring

end IsLatticeInvariant

namespace IsThetaFunctional

variable [LocallyCompactSpace W₁] [T2Space W₁] [CompactSpace (W₁ ⧸ φ₁.range)]
  [OpensMeasurableSpace (W₁ ⧸ φ₁.range)] [MeasurableAdd (W₁ ⧸ φ₁.range)]
  {ν₁ : Measure (W₁ ⧸ φ₁.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  [LocallyCompactSpace W₂] [T2Space W₂] [CompactSpace (W₂ ⧸ φ₂.range)]
  [OpensMeasurableSpace (W₂ ⧸ φ₂.range)] [MeasurableAdd (W₂ ⧸ φ₂.range)]
  {ν₂ : Measure (W₂ ⧸ φ₂.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  {ν : Measure (W ⧸ φ.range)} {θ : ReproducingModel β μ e →L[ℂ] ℂ}
  {θ₁ : ReproducingModel β₁ μ₁ e₁ →L[ℂ] ℂ} {θ₂ : ReproducingModel β₂ μ₂ e₂ →L[ℂ] ℂ}

/-- **Theta functionals factor over orthogonal sums.** If `S.equiv (Λ₁ × 0) ⊆ Λ` and
`S.equiv (0 × Λ₂) ⊆ Λ`,
and `θ`, `θ₁`, `θ₂` are theta functionals of `Λ` and of the self-dual lattices `Λ₁`, `Λ₂`, then
`θ (v ⊗ w) = c · θ₁ v · θ₂ w` for a nonzero constant `c`. -/
theorem exists_apply_tmul (hθ : IsThetaFunctional φ ν θ)
    (h₁ : ∀ γ, S.equiv (φ₁ γ, 0) ∈ φ.range) (h₂ : ∀ γ, S.equiv (0, φ₂ γ) ∈ φ.range)
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂)
    (hθ₁ : IsThetaFunctional φ₁ ν₁ θ₁) (hθ₂ : IsThetaFunctional φ₂ ν₂ θ₂) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v w, θ (S.tmul μ v w) = c * θ₁ v * θ₂ w := by
  obtain ⟨c, hc⟩ := hθ.isLatticeInvariant.exists_apply_tmul S h₁ h₂ hφ₁ hφ₂ hθ₁ hθ₂
  refine ⟨c, fun h ↦ ?_, hc⟩
  -- If `c = 0`, the theta function of the vacuum vanishes, so its mean square is `0`, not `1`.
  have h_zero (x : W) : θ (heisenbergRep x vacuum) = 0 := by
    obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
    rw [S.heisenbergRep_equiv_vacuum (μ₁ := μ₁) (μ₂ := μ₂), hc, h, zero_mul, zero_mul]
  simpa [h_zero] using hθ.integral_norm_sq_eq_one

/-- **Theta functionals factor over orthogonal sums, with a unit constant.** If `ψ : I₁ × I₂ ≃ I`
reads the lattice `Λ = φ(I)` as `S.equiv (Λ₁ × Λ₂)`, and `θ`, `θ₁`, `θ₂` are theta functionals of
`Λ` and of the self-dual lattices `Λ₁`, `Λ₂`, then `θ (v ⊗ w) = c · θ₁ v · θ₂ w` with
`‖c‖ = 1`. -/
theorem exists_norm_eq_one_apply_tmul [LocallyCompactSpace W] [T2Space W]
    [CompactSpace (W ⧸ φ.range)] [OpensMeasurableSpace (W ⧸ φ.range)]
    [MeasurableAdd (W ⧸ φ.range)] [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (hθ : IsThetaFunctional φ ν θ) (ψ : I₁ × I₂ ≃ I)
    (hψ : ∀ p, φ (ψ p) = S.equiv (φ₁ p.1, φ₂ p.2))
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂)
    (hθ₁ : IsThetaFunctional φ₁ ν₁ θ₁) (hθ₂ : IsThetaFunctional φ₂ ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v w, θ (S.tmul μ v w) = c * θ₁ v * θ₂ w := by
  obtain ⟨c, -, hc⟩ := hθ.exists_apply_tmul S (fun γ ↦ ⟨ψ (γ, 0), by rw [hψ, map_zero]⟩)
    (fun γ ↦ ⟨ψ (0, γ), by rw [hψ, map_zero]⟩) hφ₁ hφ₂ hθ₁ hθ₂
  refine ⟨c, ?_, hc⟩
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hθ₁.ne_zero
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hθ₂.ne_zero
  -- Read over `Λ₁ × Λ₂`, the summation formula of `θ` at `v ⊗ w` is a product of two series.
  have h := (ψ.hasSum_iff.2 (hθ.hasSum_innerSL (S.isSelfDualLattice hφ₁ hφ₂ ψ hψ)
    (S.tmul μ v w) (S.tmul μ v w))).tsum_eq
  simp_rw [Function.comp_apply, hψ, S.heisenbergRep_tmul (μ₁ := μ₁) (μ₂ := μ₂),
    S.equiv.symm_apply_apply, S.innerSL_tmul] at h
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_innerSL hφ₁.finite_preimage v v)
    (summable_norm_innerSL hφ₂.finite_preimage w w), (hθ₁.hasSum_innerSL hφ₁ v v).tsum_eq,
    (hθ₂.hasSum_innerSL hφ₂ w w).tsum_eq, hc] at h
  have hcc : c * conj c = 1 := by
    refine mul_right_cancel₀ (b := θ₁ v * conj (θ₁ v) * (θ₂ w * conj (θ₂ w)))
      (by simpa using ⟨hv, hw⟩) ?_
    rw [map_mul, map_mul] at h
    linear_combination -h
  rw [Complex.mul_conj'] at hcc
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (by exact_mod_cast hcc)

end IsThetaFunctional

end ReproducingModel

end TauCeti
