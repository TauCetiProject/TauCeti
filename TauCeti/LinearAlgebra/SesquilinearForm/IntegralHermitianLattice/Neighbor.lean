/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Residual
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Invariants
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.IsotropicCount
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.LocalRing.CovBy

/-!
# Neighbours of self-dual hermitian lattices

Let `R` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K` with an
involution preserving `R`, and let `V` be a nondegenerate hermitian space over `K` of dimension
`n`. A *neighbour* of an integral lattice `L` in `V` is an `R`-submodule `M ⊇ L` with `𝔪 M ⊆ M^∨`
and `M ⧸ L` of length `⌊n / 2⌋`. For a self-dual `L` with an adapted basis `e₁, …, eₙ`, in which the
form has the antidiagonal Gram matrix, an example is the lattice obtained from `L` by scaling the
first `⌊n / 2⌋` basis vectors by `ϖ⁻¹`, for a uniformizer `ϖ`. This is a relation between lattices
of two different types, unlike Kneser's `p`-neighbour relation between unimodular lattices
(`TauCeti.IntegralLattice.IsNeighbor`).

If `M` is a neighbour of the self-dual lattice `L`, then `𝔪 L ⊆ 𝔪 M ⊆ L`, and `𝔪 M ⧸ 𝔪 L` is a
maximal isotropic subspace of the residual hermitian space `L ⧸ 𝔪 L`. Every maximal isotropic
subspace arises from exactly one neighbour. When the residue field has `q²` elements and the
involution acts on it by `x ↦ x ^ q`, the count of maximal isotropic subspaces therefore counts the
neighbours of `L`.

For two self-dual lattices `L` and `L'`, a submodule is a neighbour of both exactly when it is a
neighbour of `L` containing `L + L'`. There is none unless `𝔪 L' ⊆ L`. If `𝔪 L' ⊆ L` and
`(L + L') ⧸ L` has length `δ`, then the common neighbours correspond to the maximal isotropic
subspaces through a fixed isotropic subspace of dimension `δ`, so they are as many as the maximal
isotropic subspaces of a residual hermitian space of dimension `n - 2 δ`:
`∏_{i=1}^{k} (q ^ (2 i - 1) + 1)` if `n - 2 δ = 2 k`, and `∏_{i=1}^{k} (q ^ (2 i + 1) + 1)` if
`n - 2 δ = 2 k + 1`. These numbers are the matrix coefficients, between `L` and `L'`, of the
composite of the two correspondences between self-dual lattices and their neighbours.

## Main definitions

* `TauCeti.IntegralHermitianLattice.IsNeighbor`: `M` is a neighbour of `L`.

## Main results

* `TauCeti.IntegralHermitianLattice.IsSelfDual.natCard_isNeighbor`: the number of neighbours of a
  self-dual lattice.
* `TauCeti.IntegralHermitianLattice.IsSelfDual.natCard_isNeighbor_and_le`: the number of those
  containing a given lattice.
* `TauCeti.IntegralHermitianLattice.IsNeighbor.of_carrier_le`: a neighbour of one self-dual
  lattice is a neighbour of every self-dual lattice it contains.
* `TauCeti.IntegralHermitianLattice.IsSelfDual.natCard_isNeighbor_and_isNeighbor`: the number of
  common neighbours of two self-dual lattices, which is `0` unless `𝔪 L' ⊆ L`
  (`TauCeti.IntegralHermitianLattice.IsSelfDual.natCard_isNeighbor_and_isNeighbor_eq_zero`).

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang and X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition B.2.3 and Lemma B.2.4.
-/

public section

open Finset IsLocalRing Module Submodule
open scoped Pointwise TensorProduct

namespace TauCeti.IntegralHermitianLattice

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {R : Subring K}
  {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K} [IsDiscreteValuationRing R]
  {L L' : IntegralHermitianLattice R H} {M S : Submodule R V}

/-- `M` is a **neighbour** of the integral Hermitian lattice `L` in a space of dimension `n`: it
contains `L` with `M ⧸ L` of length `⌊n / 2⌋`, and `𝔪 M` lies in the dual of `M`. For a self-dual
`L` this means that `𝔪 M ⧸ 𝔪 L` is a maximal isotropic subspace of `L ⧸ 𝔪 L`. -/
structure IsNeighbor (L : IntegralHermitianLattice R H) (M : Submodule R V) : Prop where
  /-- A neighbour of `L` contains `L`. -/
  carrier_le : L.carrier ≤ M
  /-- The form takes values in `𝔪⁻¹` on a neighbour. -/
  maximalIdeal_smul_le :
    maximalIdeal R • M ≤ H.dualSubmodule L.starRingEnd_algebraMap_mem_one M
  /-- The index of `L` in a neighbour is `⌊n / 2⌋`. -/
  lengthIndex_eq : lengthIndex M L.carrier = (finrank K V / 2 : ℕ)

/-- If `S ⊇ L` and `𝔪 S ⊆ S^∨` for a self-dual lattice `L`, then `𝔪 S ⊆ L`. -/
theorem IsSelfDual.maximalIdeal_smul_le_carrier (hL : L.IsSelfDual) (hLS : L.carrier ≤ S)
    (hS : maximalIdeal R • S ≤ H.dualSubmodule L.starRingEnd_algebraMap_mem_one S) :
    maximalIdeal R • S ≤ L.carrier := by
  rw [← L.isSelfDual_iff.1 hL, L.dual_def]
  exact hS.trans (H.dualSubmodule_anti _ hLS)

/-- For `L ≤ S` and `𝔪 S ≤ L`, the submodule `𝔪 S` defines a subspace of the residue space. -/
private theorem mem_Icc (hLS : L.carrier ≤ S) (hS : maximalIdeal R • S ≤ L.carrier) :
    maximalIdeal R • S ∈ Set.Icc (maximalIdeal R • L.carrier) L.carrier :=
  ⟨smul_mono_right _ hLS, hS⟩

/-- The subspace `𝔪 S ⧸ 𝔪 L` of the residue space has the dimension of `S ⧸ L`. -/
private theorem finrank_iccOrderIsoResidueSubmodule (hLS : L.carrier ≤ S)
    (hS : maximalIdeal R • S ≤ L.carrier) :
    (finrank (ResidueField R) (iccOrderIsoResidueSubmodule L.carrier ⟨_, mem_Icc hLS hS⟩) : ℤ) =
      lengthIndex S L.carrier := by
  obtain ⟨-, π, -, -, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  have h := congrArg ENat.toNat <| length_quotient_maximalIdeal_smul_eq_length_residue
    (L := L.carrier) ⟨_, mem_Icc hLS hS⟩
  rw [Module.toNat_length_eq_finrank] at h
  rw [← h, ← lengthIndex_of_le (smul_mono_right _ hLS), h𝔪, h𝔪, Units.smul_def, Units.smul_def,
    pointwise_smul_def, pointwise_smul_def, lengthIndex_map (smul_right_injective V π.ne_zero)]

/-- The subspace `𝔪 S ⧸ 𝔪 L` of the residue space is isotropic exactly when `𝔪 S ⊆ S^∨`. -/
private theorem le_orthogonalBilin_iccOrderIsoResidueSubmodule_iff (hLS : L.carrier ≤ S)
    (hS : maximalIdeal R • S ≤ L.carrier) :
    iccOrderIsoResidueSubmodule L.carrier ⟨_, mem_Icc hLS hS⟩ ≤
        (iccOrderIsoResidueSubmodule L.carrier ⟨_, mem_Icc hLS hS⟩).orthogonalBilin
          L.residualForm ↔
      maximalIdeal R • S ≤ H.dualSubmodule L.starRingEnd_algebraMap_mem_one S := by
  obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  have hπ' : (π : K) = ϖ := hπ
  have hsurj := TensorProduct.mk_surjective R L.carrier (ResidueField R) residue_surjective
  have hres (x y : L.carrier) : L.residualForm (1 ⊗ₜ x) (1 ⊗ₜ y) = 0 ↔
      ∃ r : R, H x y = ϖ * r := by
    rw [residualForm_one_tmul, residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact exists_congr fun r ↦ by rw [← Subtype.coe_inj]; simp
  constructor
  · refine fun h x hx ↦ LinearMap.mem_dualSubmodule.2 fun t ht ↦ ?_
    have hy : (π : K) • t ∈ maximalIdeal R • S := h𝔪 S ▸ smul_mem_pointwise_smul t π S ht
    obtain ⟨r, hr⟩ := (hres ⟨x, hS hx⟩ ⟨_, hS hy⟩).1 <| mem_orthogonalBilin.1
      (h ((one_tmul_mem_iccOrderIsoResidueSubmodule_iff _ ⟨_, hS hy⟩).2 hy)) _
      ((one_tmul_mem_iccOrderIsoResidueSubmodule_iff _ ⟨x, hS hx⟩).2 hx)
    rw [map_smul, smul_eq_mul, hπ'] at hr
    rw [mul_left_cancel₀ (hπ' ▸ π.ne_zero) hr]
    exact Submodule.mem_one.2 ⟨r, rfl⟩
  · intro h v hv u hu
    obtain ⟨y, rfl⟩ := hsurj v
    obtain ⟨x, rfl⟩ := hsurj u
    have hx := (one_tmul_mem_iccOrderIsoResidueSubmodule_iff _ x).1 hu
    have hy := (one_tmul_mem_iccOrderIsoResidueSubmodule_iff _ y).1 hv
    refine (hres x y).2 ?_
    simp only [h𝔪] at hy
    obtain ⟨t, ht, hty⟩ := hy
    have hty : (ϖ : K) • t = y := by rw [← hπ']; exact hty
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (LinearMap.mem_dualSubmodule.1 (h hx) t ht)
    exact ⟨r, by rw [← hty, map_smul, ← hr]; rfl⟩

/-- **The number of neighbours through a given lattice.** Let `L` be a self-dual lattice in a space
of dimension `n`, let the residue field have `q²` elements with involution `x ↦ x ^ q`, and let
`S ⊇ L` satisfy `𝔪 S ⊆ S^∨`. If `S ⧸ L` has length `δ`, the neighbours of `L` containing `S` number
`∏_{i < ⌊n / 2⌋ - δ} (q ^ (2 i + 1 + 2 ε) + 1)`, where `ε ∈ {0, 1}` is the parity of `n`. -/
theorem IsSelfDual.natCard_isNeighbor_and_le [IsFractionRing R K] (hL : L.IsSelfDual) {q : ℕ}
    (hq : Nat.card (ResidueField R) = q ^ 2) (hσ : ∀ x, L.residueStar x = x ^ q)
    (hLS : L.carrier ≤ S)
    (hS : maximalIdeal R • S ≤ H.dualSubmodule L.starRingEnd_algebraMap_mem_one S) :
    Nat.card {M : Submodule R V // L.IsNeighbor M ∧ S ≤ M} =
      ∏ i ∈ range (finrank K V / 2 - (lengthIndex S L.carrier).toNat),
        (q ^ (2 * i + 1 + 2 * (finrank K V % 2)) + 1) := by
  have hS' := hL.maximalIdeal_smul_le_carrier hLS hS
  have : Module.Finite R L.carrier := IsLattice.finite (A := K) L.carrier
  have hdim := IsFullLattice.finrank_residueField_tensorProduct K L.carrier
  have hU := (le_orthogonalBilin_iccOrderIsoResidueSubmodule_iff hLS hS').2 hS
  rw [← residualSpace_form hL] at hU
  have hcount := (L.residualSpace hL).natCard_le_isotropic_finrank_div_two hq hσ hU
  rw [hdim] at hcount
  rw [← finrank_iccOrderIsoResidueSubmodule hLS hS', Int.toNat_natCast, ← hcount]
  let f : {M : Submodule R V // L.IsNeighbor M ∧ S ≤ M} →
      {W : Submodule (ResidueField R) (ResidueField R ⊗[R] L.carrier) //
        iccOrderIsoResidueSubmodule L.carrier ⟨_, mem_Icc hLS hS'⟩ ≤ W ∧
          finrank (ResidueField R) W = finrank K V / 2 ∧
          W ≤ W.orthogonalBilin (L.residualSpace hL).form} := fun M ↦
    have hM := hL.maximalIdeal_smul_le_carrier M.property.1.carrier_le
      M.property.1.maximalIdeal_smul_le
    ⟨iccOrderIsoResidueSubmodule L.carrier ⟨_, mem_Icc M.property.1.carrier_le hM⟩,
      (OrderIso.le_iff_le _).2 (smul_mono_right _ M.property.2),
      Int.ofNat_inj.1 ((finrank_iccOrderIsoResidueSubmodule M.property.1.carrier_le hM).trans
        M.property.1.lengthIndex_eq),
      by
        rw [residualSpace_form]
        exact (le_orthogonalBilin_iccOrderIsoResidueSubmodule_iff M.property.1.carrier_le hM).2
          M.property.1.maximalIdeal_smul_le⟩
  obtain ⟨-, π, -, -, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun M M' h ↦ ?_, fun W ↦ ?_⟩)
  · have h := congrArg Subtype.val ((iccOrderIsoResidueSubmodule L.carrier).injective
      (congrArg Subtype.val h))
    simp only [h𝔪] at h
    exact Subtype.ext (MulAction.injective π h)
  · obtain ⟨W, hUW, hW, hWW⟩ := W
    obtain ⟨⟨N, hN⟩, rfl⟩ := (iccOrderIsoResidueSubmodule L.carrier).surjective W
    obtain ⟨M, rfl⟩ : ∃ M, maximalIdeal R • M = N := ⟨π⁻¹ • N, by rw [h𝔪, smul_inv_smul]⟩
    have hmono {A B : Submodule R V} (h : maximalIdeal R • A ≤ maximalIdeal R • B) : A ≤ B := by
      rw [h𝔪, h𝔪] at h
      exact pointwise_smul_le_pointwise_smul_iff.1 h
    have hLM := hmono hN.1
    rw [residualSpace_form] at hWW
    exact ⟨⟨M, ⟨hLM, (le_orthogonalBilin_iccOrderIsoResidueSubmodule_iff hLM hN.2).1 hWW,
      (finrank_iccOrderIsoResidueSubmodule hLM hN.2).symm.trans (congrArg _ hW)⟩,
      hmono (Subtype.coe_le_coe.2 ((OrderIso.le_iff_le _).1 hUW))⟩, rfl⟩

/-- **The number of neighbours of a self-dual lattice.** If the residue field has `q²` elements with
involution `x ↦ x ^ q`, a self-dual lattice in a space of dimension `n` has
`∏_{i < ⌊n / 2⌋} (q ^ (2 i + 1 + 2 ε) + 1)` neighbours, where `ε ∈ {0, 1}` is the parity of `n`. -/
theorem IsSelfDual.natCard_isNeighbor [IsFractionRing R K] (hL : L.IsSelfDual) {q : ℕ}
    (hq : Nat.card (ResidueField R) = q ^ 2) (hσ : ∀ x, L.residueStar x = x ^ q) :
    Nat.card {M : Submodule R V // L.IsNeighbor M} =
      ∏ i ∈ range (finrank K V / 2), (q ^ (2 * i + 1 + 2 * (finrank K V % 2)) + 1) := by
  have h := hL.natCard_isNeighbor_and_le hq hσ le_rfl
    (smul_le_right.trans (L.carrier_le_dual.trans L.dual_def.le))
  rw [lengthIndex_self, Int.toNat_zero, Nat.sub_zero] at h
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun M ↦ (and_iff_left_of_imp (·.carrier_le)).symm)

/-- If a neighbour of the self-dual lattice `L` contains `L'`, then `𝔪 L' ⊆ L`. -/
theorem IsNeighbor.maximalIdeal_smul_carrier_le (hL : L.IsSelfDual) (h : L.IsNeighbor M)
    (h' : L'.carrier ≤ M) : maximalIdeal R • L'.carrier ≤ L.carrier :=
  (smul_mono_right _ h').trans
    (hL.maximalIdeal_smul_le_carrier h.carrier_le h.maximalIdeal_smul_le)

/-- A neighbour of a self-dual lattice is a full lattice, since `L ⊆ M ⊆ ϖ⁻¹ L`. -/
theorem IsNeighbor.isFullLattice (hL : L.IsSelfDual) (h : L.IsNeighbor M) : M.IsFullLattice K := by
  have hM := hL.maximalIdeal_smul_le_carrier h.carrier_le h.maximalIdeal_smul_le
  obtain ⟨-, π, -, -, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  have hM' : π • M ≤ π • π⁻¹ • L.carrier := by rwa [smul_inv_smul, ← h𝔪]
  have : M.IsLattice K := IsLattice.mono K (pointwise_smul_le_pointwise_smul_iff.1 hM')
  exact IsFullLattice.of_le K h.carrier_le

/-- A neighbour of a self-dual lattice is a neighbour of every self-dual lattice it contains. -/
theorem IsNeighbor.of_carrier_le [IsFractionRing R K] (hL : L.IsSelfDual) (hL' : L'.IsSelfDual)
    (h : L.IsNeighbor M) (h' : L'.carrier ≤ M) : L'.IsNeighbor M := by
  refine ⟨h', h.maximalIdeal_smul_le, ?_⟩
  have hH := hL.separatingLeft
  have := h.isFullLattice hL
  have h₁ := lengthIndex_add_lengthIndex K M L.carrier L'.carrier
  have h₂ := valuation_sub_valuation_eq_two_mul_lengthIndex hH L' L
  rw [(isSelfDual_iff_valuation_eq_zero hH).1 hL, (isSelfDual_iff_valuation_eq_zero hH).1 hL'] at h₂
  have h₃ := h.lengthIndex_eq
  omega

/-- For self-dual lattices `L` and `L'`, if `𝔪 L' ⊆ L` then also `𝔪 L ⊆ L'`. -/
theorem IsSelfDual.maximalIdeal_smul_carrier_le_symm (hL' : L'.IsSelfDual)
    (h : maximalIdeal R • L'.carrier ≤ L.carrier) : maximalIdeal R • L.carrier ≤ L'.carrier := by
  refine smul_le.2 fun a ha x hx ↦ ?_
  rw [← L'.isSelfDual_iff.1 hL', mem_dual_iff]
  intro y hy
  have ha' : L.coeffStar a ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun hu ↦ ha (by simpa using hu.map L.coeffStar)
  have := L.integral x hx _ (h (smul_mem_smul ha' hy))
  simpa [Subring.smul_def, starRingEnd_apply] using this

/-- **The number of common neighbours.** Let the residue field have `q²` elements with involution
`x ↦ x ^ q`, and let `L` and `L'` be self-dual lattices in a space of dimension `n`
with `𝔪 L' ⊆ L`. If `(L + L') ⧸ L` has length `δ`, then `L` and `L'` have
`∏_{i < ⌊n / 2⌋ - δ} (q ^ (2 i + 1 + 2 ε) + 1)` common neighbours, where `ε ∈ {0, 1}` is the parity
of `n`. This is the number of maximal isotropic subspaces of a nondegenerate hermitian space of
dimension `n - 2 δ` over the residue field
(`TauCeti.SignedHermitianSpace.natCard_isotropic_finrank_div_two`). -/
theorem IsSelfDual.natCard_isNeighbor_and_isNeighbor [IsFractionRing R K] (hL : L.IsSelfDual)
    (hL' : L'.IsSelfDual) {q : ℕ}
    (hq : Nat.card (ResidueField R) = q ^ 2) (hσ : ∀ x, L.residueStar x = x ^ q)
    (h : maximalIdeal R • L'.carrier ≤ L.carrier) :
    Nat.card {M : Submodule R V // L.IsNeighbor M ∧ L'.IsNeighbor M} =
      ∏ i ∈ range (finrank K V / 2 - (lengthIndex (L.carrier ⊔ L'.carrier) L.carrier).toNat),
        (q ^ (2 * i + 1 + 2 * (finrank K V % 2)) + 1) := by
  rw [← hL.natCard_isNeighbor_and_le hq hσ le_sup_left]
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun M ↦ and_congr_right fun hM ↦
      ⟨fun hM' ↦ sup_le hM.carrier_le hM'.carrier_le,
        fun hM' ↦ hM.of_carrier_le hL hL' (le_sup_right.trans hM')⟩)
  · have h' := hL'.maximalIdeal_smul_carrier_le_symm h
    rw [LinearMap.dualSubmodule_sup, ← L.dual_def, ← L'.dual_def, L.isSelfDual_iff.1 hL,
      L'.isSelfDual_iff.1 hL', Submodule.smul_sup]
    exact le_inf (sup_le smul_le_right h) (sup_le h' smul_le_right)

/-- Self-dual lattices `L` and `L'` without `𝔪 L' ⊆ L` have no common neighbour. -/
theorem IsSelfDual.natCard_isNeighbor_and_isNeighbor_eq_zero (hL : L.IsSelfDual)
    (h : ¬ maximalIdeal R • L'.carrier ≤ L.carrier) :
    Nat.card {M : Submodule R V // L.IsNeighbor M ∧ L'.IsNeighbor M} = 0 :=
  have : IsEmpty {M : Submodule R V // L.IsNeighbor M ∧ L'.IsNeighbor M} :=
    ⟨fun M ↦ h (M.property.1.maximalIdeal_smul_carrier_le hL M.property.2.carrier_le)⟩
  Nat.card_of_isEmpty

end TauCeti.IntegralHermitianLattice
