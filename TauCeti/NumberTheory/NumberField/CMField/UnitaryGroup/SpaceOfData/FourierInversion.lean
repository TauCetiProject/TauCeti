/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.EntireTheta
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FourierInversion
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator

/-!
# Fourier inversion on the standard space of data

Let `E` be a CM field with CM type `Φ` and Weil data `W = (j, α, υ)`, and let `n` be a finite
index set. In `FourierInversion.lean`, for any finite-integral `δ ∈ E` with `δ * star δ = N` and
any entire function `F` on `ℂ^{Φ × n}` fixed by the signed translations along `star δ • 𝔞₀ⁿ`, the
scaled function `N ^ #(InfinitePlace E × n) • F` is expanded as a finite linear combination of
translates `T_{-y_i} G` of any nonzero `G ∈ (W.thetaDatum n).thetaSpace` (giving a finite expansion
of `F` itself when `N ≠ 0`). In `SpaceOfData/EntireTheta.lean`, for any continuous linear
form `θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ` invariant under the rational vectors of the
standard space, `W.entireTheta θ` intertwines `ϱ(finVec (α⁻¹ γ))` with `T_{-γ}` and
`ϱ_f(α⁻¹ γ)` with `S_{-γ}`, and sends `W.dataVacuum 1` into `(W.thetaDatum n).thetaSpace`.

Combining these two results transfers Fourier inversion from functions on `ℂ^{Φ × n}` to vectors
in the standard space of data `W.spaceOfData (1 : n → ℤˣ)`:

* `TauCeti.WeilData.exists_smul_dataVacuum_eq_sum_finHeisenbergOp`: for representative systems
  `y` of `δ⁻¹ 𝔞₀ⁿ / (δ⁻¹ 𝔞₀ⁿ ∩ 𝔞₀ⁿ)` and `γ` of `𝔞₀ⁿ / star δ • 𝔞₀ⁿ`, if `W.entireThetaHom θ`
  is injective and `Θ_φ` is entire and fixed by the signed translations along `star δ • 𝔞₀ⁿ`,
  there are `c : Y → ℂ` with `c i • vac = ∑ j, ϱ_f(α⁻¹ γ_j) (ϱ(finVec (-α⁻¹ y_i)) φ)` and
  `∑ i, c i • ϱ(finVec (α⁻¹ y_i)) vac = N ^ r • φ`, where `r = #(InfinitePlace E × n)`.
* `TauCeti.WeilData.exists_mem_finitePart_entireTheta_eq`: for any nonzero `δ : E` and
  `Θ_vac ≠ 0`, every entire function `F` fixed by the signed translations along `star δ • 𝔞₀ⁿ`
  equals `Θ_φ` for some `φ ∈ W.finitePart 1`.
* `TauCeti.WeilData.exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp`: existential form indexed
  by `Fin (N ^ r)` producing `y, γ` with `δ • y i ∈ 𝔞₀ⁿ`, `γ j ∈ 𝔞₀ⁿ`, and `c` satisfying the
  two Fourier inversion identities.
* `TauCeti.WeilData.exists_smul_dataVacuum_eq_sum_semichar_smul`: for `N ≠ 0` and `φ ≠ 0`, some
  `c • vac` with `c ≠ 0` is a sum of `N ^ r` signed finite translates of `φ`.

## Provenance

Adapted from `New.Space.fourier_inversion`, `New.Space.exists_entireTheta_eq_of_isThetaFunction`,
and `New.Space.exists_fourier_coefficients` in `grh/src/Lib/Weil/Construction/FourierInversion.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). Here `θ` is an arbitrary lattice-invariant continuous linear form
(with `Θ_vac ≠ 0` or `W.entireThetaHom θ` injective) rather than a fixed theta functional,
`exists_mem_finitePart_entireTheta_eq` holds for any nonzero `δ : E`, and the existential
inversion theorem is indexed directly by `Fin (N ^ #(InfinitePlace E × n))` without requiring
`N ≠ 0`.

`exists_smul_dataVacuum_eq_sum_semichar_smul` is adapted from a step of the proof of
`New.Parameters.exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser (1983).
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section
noncomputable section

open NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Fourier inversion on the standard space of data**: for `δ ∈ E` finite-integral with
`δ * star δ = N`, finite systems of representatives `y` of `δ⁻¹ 𝔞₀ⁿ / (δ⁻¹ 𝔞₀ⁿ ∩ 𝔞₀ⁿ)` and `γ`
of `𝔞₀ⁿ / star δ • 𝔞₀ⁿ`, and a lattice-invariant form `θ` with `W.entireThetaHom θ` injective, if
`Θ_φ` is entire and fixed by the signed translations along `star δ • 𝔞₀ⁿ`, then there are
`c : Y → ℂ` with `c i • vac = ∑ j, ϱ_f(α⁻¹ γ_j) (ϱ(finVec (-α⁻¹ y_i)) φ)` for all `i` and
`∑ i, c i • ϱ(finVec (α⁻¹ y_i)) vac = N ^ #(InfinitePlace E × n) • φ`. -/
theorem exists_smul_dataVacuum_eq_sum_finHeisenbergOp
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ))
    {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ))
    {φ : W.spaceOfData 1} (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • W.dataVacuum 1 =
        ∑ j : Γ, W.finHeisenbergOp 1 (W.finImage (γ j : n → E))
          (W.dataHeisenbergRep 1 (W.finVec (W.finImage (-(y i : n → E)))) φ)) ∧
      ∑ i : Y, c i • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i : n → E)))
          (W.dataVacuum 1) =
        ((N ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) • φ := by
  have hvac_ne : W.entireTheta θ (W.dataVacuum 1) ≠ 0 := by
    rw [← entireThetaHom_apply]
    exact (map_ne_zero_iff (W.entireThetaHom θ) hinj).2 (W.dataVacuum_ne_zero 1)
  obtain ⟨c, havg, hinv⟩ := W.exists_smul_eq_sum_semichar_smul_twistedTranslate hδ hN hy hγ
    (W.entireTheta_dataVacuum_mem_thetaSpace hθ) hvac_ne hφ_diff hφ_inv
  refine ⟨c, fun i ↦ hinj ?_, hinj ?_⟩
  · simp only [map_sum, map_smul, entireThetaHom_apply, W.entireTheta_finHeisenbergOp_finImage hθ,
      W.entireTheta_dataHeisenbergRep_finVec_finImage hθ, map_neg, neg_neg]
    simpa only [map_neg] using havg i
  · simp only [map_sum, map_smul, entireThetaHom_apply,
      W.entireTheta_dataHeisenbergRep_finVec_finImage hθ]
    simpa only [map_neg] using hinv

/-- **Every sublattice theta function comes from the finite part**: for any nonzero `δ : E` and
a lattice-invariant form `θ` with `Θ_vac ≠ 0`, every entire function `F` on `ℂ^{Φ × n}` fixed by
the signed translations along `star δ • 𝔞₀ⁿ` equals `W.entireTheta θ φ` for some
`φ ∈ W.finitePart 1`. -/
theorem exists_mem_finitePart_entireTheta_eq
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hne : W.entireTheta θ (W.dataVacuum 1) ≠ 0)
    {δ : E} (hδ : δ ≠ 0)
    {F : (InfinitePlace E × n → ℂ) → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F) :
    ∃ φ ∈ W.finitePart 1, W.entireTheta θ φ = F := by
  obtain ⟨m, hm_ne, hq_adele⟩ :=
    NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles
      (algebraMap E 𝔸ᶠ[E] (star δ)⁻¹)
  rw [← map_natCast (algebraMap E 𝔸ᶠ[E]), ← map_mul] at hq_adele
  have hm_adele : algebraMap E 𝔸ᶠ[E] (m : E) ∈ integralAdeles (𝓞 E) E := by
    rw [map_natCast]
    exact natCast_mem _ m
  have hN_ne : m * m ≠ 0 := mul_ne_zero hm_ne hm_ne
  have hN : (m : E) * star (m : E) = ((m * m : ℕ) : E) := by simp
  have hF_inv' : ∀ z ∈ star (m : E) • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F := by
    intro z hz
    refine hF_inv z ?_
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨((m : E) * (star δ)⁻¹) • v,
        W.smul_idealLattice_le hq_adele (Submodule.smul_mem_pointwise_smul v _ _ hv), ?_⟩
    rw [smul_smul, mul_left_comm, mul_inv_cancel₀ (star_ne_zero.2 hδ), mul_one, star_natCast]
  obtain ⟨y, γ, hy, hγ⟩ := W.exists_fin_bijective_quotient_idealLattice (n := n) hm_adele
    (pow_ne_zero _ hN_ne) hN
  obtain ⟨c, -, hinv⟩ := W.exists_smul_eq_sum_semichar_smul_twistedTranslate hm_adele hN hy hγ
    (W.entireTheta_dataVacuum_mem_thetaSpace hθ) hne hF_diff hF_inv'
  have hpow : (((m * m) ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ hN_ne)
  refine ⟨(((m * m) ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ)⁻¹ •
      ∑ i, c i • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i : n → E))) (W.dataVacuum 1),
    ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
    rw [W.dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp]
    exact Submodule.smul_mem _ _ (W.finHeisenbergOp_vacuum_mem_finitePart 1 _)
  · rw [← entireThetaHom_apply, map_smul, map_sum]
    simp only [map_smul, entireThetaHom_apply, W.entireTheta_dataHeisenbergRep_finVec_finImage hθ]
    simpa only [map_neg, inv_smul_smul₀ hpow] using congrArg
      ((((m * m) ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ)⁻¹ • ·) hinv

/-- **Existential Fourier inversion on the standard space of data**: for `δ ∈ E` finite-integral
with `δ * star δ = N` and a lattice-invariant form `θ` with `W.entireThetaHom θ` injective, if
`Θ_φ` is entire and fixed by the signed translations along `star δ • 𝔞₀ⁿ`, then there are
families `y, γ : Fin (N ^ r) → n → E` and scalars `c : Fin (N ^ r) → ℂ` (where
`r = #(InfinitePlace E × n)`) with `δ • y i ∈ 𝔞₀ⁿ`, `γ j ∈ 𝔞₀ⁿ`,
`c i • vac = ∑ j, ϱ_f(α⁻¹ γ_j) (ϱ(finVec (-α⁻¹ y_i)) φ)`, and
`∑ i, c i • ϱ(finVec (α⁻¹ y_i)) vac = N ^ r • φ`. -/
theorem exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ))
    {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {φ : W.spaceOfData 1} (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ) :
    ∃ (y γ : Fin (N ^ Fintype.card (InfinitePlace E × n)) → n → E)
      (c : Fin (N ^ Fintype.card (InfinitePlace E × n)) → ℂ),
      (∀ i, δ • y i ∈ W.idealLattice n) ∧
      (∀ j, γ j ∈ W.idealLattice n) ∧
      (∀ i, c i • W.dataVacuum 1 =
        ∑ j, W.finHeisenbergOp 1 (W.finImage (γ j))
          (W.dataHeisenbergRep 1 (W.finVec (W.finImage (-y i))) φ)) ∧
      ∑ i, c i • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i))) (W.dataVacuum 1) =
        ((N ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) • φ := by
  rcases eq_or_ne (N ^ Fintype.card (InfinitePlace E × n)) 0 with hpow | hpow
  · have : IsEmpty (Fin (N ^ Fintype.card (InfinitePlace E × n))) := by
      rw [hpow]; infer_instance
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      by simp only [Finset.univ_eq_empty, Finset.sum_empty, hpow, Nat.cast_zero, zero_smul]⟩
  · obtain ⟨y, γ, hy, hγ⟩ := W.exists_fin_bijective_quotient_idealLattice (n := n) hδ hpow hN
    obtain ⟨c, havg, hinv⟩ :=
      W.exists_smul_dataVacuum_eq_sum_finHeisenbergOp hθ hinj hδ hN hy hγ hφ_diff hφ_inv
    refine ⟨fun i ↦ (y i : n → E), fun j ↦ (γ j : n → E), c, fun i ↦ ?_,
      fun j ↦ (Submodule.mem_toAddSubgroup _).mp (γ j).property, havg, hinv⟩
    rcases eq_or_ne δ 0 with rfl | hδ_ne
    · simp
    · have hyi : (y i : n → E) ∈ δ⁻¹ • (W.idealLattice n : Set (n → E)) := by
        have hmem := (Submodule.mem_toAddSubgroup _).mp (y i).property
        rwa [← SetLike.mem_coe, Submodule.coe_pointwise_smul] at hmem
      exact SetLike.mem_coe.mp ((Set.mem_inv_smul_set_iff₀ hδ_ne _ _).mp hyi)

/-- **A multiple of the vacuum from Fourier inversion.** Let `θ` be lattice invariant with
injective entire theta map, `δ` integral with `δ * star δ = N ≠ 0`, and `φ ≠ 0` a datum whose
entire theta function is a theta function for `star δ • 𝔞₀ⁿ`. Then a nonzero multiple of the
vacuum is a sum of `N ^ r` signed translates `semichar (a j) • ϱ(finVec (a j)) ϱ(finVec b) φ`,
with one `b`, where `r = #(InfinitePlace E × n)`. -/
theorem exists_smul_dataVacuum_eq_sum_semichar_smul
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ)) {δ : E} {N : ℕ} (hN0 : N ≠ 0)
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {φ : W.spaceOfData 1} (hφ0 : φ ≠ 0) (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ (a : Fin (N ^ Fintype.card (InfinitePlace E × n)) → n → 𝔸ᶠ[E])
      (b : n → 𝔸ᶠ[E]), c • W.dataVacuum 1 = ∑ j, (W.semichar (a j) : ℂ) •
        W.dataHeisenbergRep 1 (W.finVec (a j)) (W.dataHeisenbergRep 1 (W.finVec b) φ) := by
  obtain ⟨y, γ, c, -, -, havg, hinv⟩ :=
    W.exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp hθ hinj hδ hN hφ_diff hφ_inv
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    simp only [h, zero_smul, Finset.sum_const_zero] at hinv
    exact hφ0 ((smul_eq_zero.mp hinv.symm).resolve_left (by exact_mod_cast pow_ne_zero _ hN0))
  refine ⟨c i, hi, fun j ↦ W.finImage (γ j), W.finImage (-y i), ?_⟩
  rw [havg i]
  simp only [finHeisenbergOp_apply]

end TauCeti.WeilData
