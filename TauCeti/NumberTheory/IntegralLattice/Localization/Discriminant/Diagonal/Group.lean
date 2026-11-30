/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.GroupTheory.Rank
public import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Additive structure of the `p`-primary discriminant group from a diagonal Jordan form

Given an orthogonal basis `b` of `L_p` with `B(bᵢ, bᵢ) = uᵢ pᵏⁱ` (`uᵢ ∈ ℤ_pˣ`), `[p^{-kᵢ} bᵢ]`
identifies `∏ᵢ ℤ/pᵏⁱ ≃+ (A_L)_p`, giving `AddGroup.rank (A_L)_p = #{i | kᵢ ≠ 0}` and `kᵢ ≠ 0`
when `finrank ℤ L = AddGroup.rank (A_L)_p`.

## Main results

* `TauCeti.IntegralLattice.piZModPowEquivPrimaryComponent`,
  `TauCeti.IntegralLattice.piZModPowEquivPrimaryComponent_intCast`,
  `TauCeti.IntegralLattice.piZModPowEquivPrimaryComponent_symm_mk`
* `TauCeti.IntegralLattice.rank_primaryComponent_discriminantGroup_eq_card_filter`
* `TauCeti.IntegralLattice.jordanExponent_ne_zero_of_finrank_eq_rank`
-/

public section

open Module TensorProduct AddCommGroup Finset

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} [L.IsNondegenerate]
  {p : ℕ} [Fact p.Prime] {ι : Type*} {b : Basis ι ℤ_[p] (L.LocalCarrier p)} {u : ι → ℤ_[p]ˣ}
  {k : ι → ℕ} {y : ι → L.LocalDualCarrier p}

/-! ### The additive equivalence `∏ᵢ ℤ/pᵏⁱ ≃+ (A_L)_p` -/

/-- The `p`-primary class of the dual vector `p^{-kᵢ} bᵢ` is killed by `pᵏⁱ`. -/
theorem pow_nsmul_symm_mk_eq_zero
    (hy : ∀ i, L.localizationDualToCompletion p (y i) =
      ((p : ℚ_[p]) ^ k i)⁻¹ • L.localizationToCompletion p (b i)) (i : ι) :
    p ^ k i • (L.primaryComponentEquivLocalDiscriminantGroup p).symm
      (Submodule.Quotient.mk (y i)) = 0 := by
  rw [← map_nsmul, ← Submodule.Quotient.mk_smul, pow_nsmul_eq_localCarrierToDual hy,
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ (b i)), map_zero]

private noncomputable def diagonalDualBasis [Fintype ι] [DecidableEq ι]
    (u : ι → ℤ_[p]ˣ) (b : Basis ι ℤ_[p] (L.LocalCarrier p)) :
    Basis ι ℤ_[p] (L.LocalDualCarrier p) :=
  (b.dualBasis.unitsSMul u).map (L.localDualPairingEquiv p).symm

private noncomputable def localDiscriminantGroupEquivPiZModPow [Fintype ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) :
    L.LocalDiscriminantGroup p ≃+ ∀ i, ZMod (p ^ k i) := by
  classical
  let bDual := diagonalDualBasis u b
  let bN : Basis ι ℤ_[p] (LinearMap.range (L.localCarrierToDual p)) :=
    b.map (LinearEquiv.ofInjective (L.localCarrierToDual p) (L.localCarrierToDual_injective p))
  have hdiag (i : ι) : (bN i : L.LocalDualCarrier p) = ((p : ℤ_[p]) ^ k i) • bDual i := by
    apply (L.localDualPairingEquiv p).injective
    refine b.ext fun j ↦ ?_
    simp only [bN, bDual, diagonalDualBasis, Basis.map_apply, LinearEquiv.ofInjective_apply,
      localDualPairingEquiv_localCarrierToDual, map_smul, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, Basis.unitsSMul_apply, Basis.dualBasis_apply_self, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp [hbu, Units.smul_def, mul_comm]
    · simp [hij.symm, LinearMap.BilinForm.iIsOrtho_def.mp hb i j hij]
  exact ((LinearMap.range (L.localCarrierToDual p)).quotientEquivPiSpanOfBasis
      bDual bN (fun i ↦ (p : ℤ_[p]) ^ k i) hdiag).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i ↦ (PadicInt.quotientSpanPowEquivZMod (k i)).toAddEquiv)

/-- **Additive structure of `(A_L)_p` from a diagonal Jordan form.** For any prime `p` (including
`p = 2`) and any orthogonal basis `b` of `L_p` with `B(bᵢ, bᵢ) = uᵢ pᵏⁱ` (`uᵢ ∈ ℤ_pˣ`), the dual
classes of `p^{-kᵢ} bᵢ` give an additive isomorphism `∏ᵢ ℤ/pᵏⁱ ≃+ (A_L)_p`. -/
noncomputable def piZModPowEquivPrimaryComponent [Fintype ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) :
    (∀ i, ZMod (p ^ k i)) ≃+ primaryComponent L.DiscriminantGroup p :=
  (localDiscriminantGroupEquivPiZModPow hb hbu).symm.trans
    (L.primaryComponentEquivLocalDiscriminantGroup p).symm

/-- The inverse of `piZModPowEquivPrimaryComponent` recovers the `i`-th coordinate of the
`p`-primary class of a dual vector `z` by reducing `L.localDualPairingEquiv p z (b i) * ↑(u i)⁻¹`
modulo `p ^ k i`. -/
@[simp]
theorem piZModPowEquivPrimaryComponent_symm_mk [Fintype ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i)
    (z : L.LocalDualCarrier p) (i : ι) :
    (L.piZModPowEquivPrimaryComponent hb hbu).symm
        ((L.primaryComponentEquivLocalDiscriminantGroup p).symm (Submodule.Quotient.mk z)) i =
      PadicInt.toZModPow (k i) (L.localDualPairingEquiv p z (b i) * (↑(u i)⁻¹ : ℤ_[p])) := by
  classical
  simp [piZModPowEquivPrimaryComponent, localDiscriminantGroupEquivPiZModPow,
    diagonalDualBasis, PadicInt.quotientSpanPowEquivZMod_mk, Units.smul_def, mul_comm]

/-- Evaluating `piZModPowEquivPrimaryComponent` on an integer tuple `(n i : ZMod (p ^ k i))`
gives the corresponding `ℤ`-linear combination of the dual classes `[diagonalDualVec hb hbu i]`. -/
theorem piZModPowEquivPrimaryComponent_intCast [Fintype ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) (n : ι → ℤ) :
    piZModPowEquivPrimaryComponent hb hbu (fun i ↦ (n i : ZMod (p ^ k i))) =
      ∑ i, n i • (L.primaryComponentEquivLocalDiscriminantGroup p).symm
        (Submodule.Quotient.mk (diagonalDualVec hb hbu i)) := by
  classical
  apply (L.piZModPowEquivPrimaryComponent hb hbu).symm.injective
  ext j
  simp only [AddEquiv.symm_apply_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
    piZModPowEquivPrimaryComponent_symm_mk, localDualPairingEquiv_diagonalDualVec]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- **Generator count (`AddGroup.rank`) of `(A_L)_p` from a diagonal Jordan form.** For any prime
`p` and any orthogonal basis `b` of `L_p` with `B(bᵢ, bᵢ) = uᵢ pᵏⁱ` (`uᵢ ∈ ℤ_pˣ`), the rank of
`(A_L)_p` equals `#{i | kᵢ ≠ 0}`. -/
theorem rank_primaryComponent_discriminantGroup_eq_card_filter [Fintype ι]
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) :
    AddGroup.rank (primaryComponent L.DiscriminantGroup p) = #{i | k i ≠ 0} :=
  (AddGroup.rank_congr (L.piZModPowEquivPrimaryComponent hb hbu).symm).trans
    (AddCommGroup.rank_pi_zmod_pow k)

/-- If a nondegenerate lattice achieves the minimal rank `finrank ℤ L = AddGroup.rank (A_L)_p`,
then every diagonal Jordan exponent `kᵢ` is nonzero. -/
theorem jordanExponent_ne_zero_of_finrank_eq_rank
    (L : IntegralLattice V) [L.IsNondegenerate] {p : ℕ} [Fact p.Prime]
    {ι : Type*} {b : Basis ι ℤ_[p] (L.LocalCarrier p)} {u : ι → ℤ_[p]ˣ}
    {k : ι → ℕ} (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i)
    (hLrank : finrank ℤ L = AddGroup.rank (primaryComponent L.DiscriminantGroup p))
    (i : ι) : k i ≠ 0 := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = finrank ℤ L := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_baseChange]
  have hk_all : ({j : ι | k j ≠ 0} : Finset ι) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard, hLrank,
        L.rank_primaryComponent_discriminantGroup_eq_card_filter hb hbu])
  exact (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp hk_all i)).2

end TauCeti.IntegralLattice
