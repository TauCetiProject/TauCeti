/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Folding.EvenTypeA.Model
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Realization
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Folding even type-`A` root systems under diagram reversal

For any finite reduced crystallographic root system `P` of Cartan type `A (2 * n)` over a
characteristic-zero field `K` with base `b`, Bourbaki labelling `e : b.support ≃ Fin (2 * n)`, and
diagram-reversing automorphism `σ : P.Aut`, the folded orbit-sum pairing
`RootPairing.evenTypeAFoldedPairing` on `P.foldedIndices σ` and
`LinearMap.fixedSubmodule σ.weightMap` is a finite reduced crystallographic root system of Cartan
type `B n` (equivalently `A 1` when `n = 1`) with `2 * n ^ 2` roots. Its base
`RootPairing.Base.evenTypeAFoldedBase` has simple roots equal to the `σ`-orbit sums of
`b.support`, and its `k`-th simple coroot restricts `P.coroot' (e.symm k)` scaled by `1` off the
middle node (`k + 1 < n`) and by `2` at the middle node (`k + 1 = n`).

Mathematically, this realizes the folded system on the `σ`-invariant weight space for
invariant-weight transport, dominant-chamber preservation, and simple-coroot integrality (via the
short-root parity criterion and positive lifts to fixed and paired orbits).

## Main definitions

* `RootPairing.Base.evenTypeAFoldedSimpleIndex`: the `k`-th Bourbaki-numbered folded simple root,
  given by the orbit sum of `e.symm k`.
* `RootPairing.evenTypeAFoldedPairing`: the folded root system on `P.foldedIndices σ` and
  `LinearMap.fixedSubmodule σ.weightMap`.
* `RootPairing.Base.typeBBaseChangeEquivEvenTypeAFolded`: canonical equivalence from
  `TauCeti.DynkinType.typeBBaseChangeRootSystem K n` to `evenTypeAFoldedPairing`.
* `RootPairing.Base.evenTypeAFoldedBase`: the folded base of `evenTypeAFoldedPairing`.
* `RootPairing.Base.evenTypeAOrbitSumRealization`: bundled `OrbitSumRealization` of `(P, b, σ)`.

## Main results

* `RootPairing.natCard_foldedIndices_evenTypeA`: `P.foldedIndices σ` has cardinality `2 * n ^ 2`.
* `RootPairing.Base.hasCartanType_evenTypeAFoldedBase` and
  `RootPairing.Base.hasCartanType_evenTypeAFoldedBase_of_eq_one`: `evenTypeAFoldedBase` has Cartan
  type `B n`, and `A 1` when `n = 1`.
* `RootPairing.Base.coroot'_evenTypeAFoldedPairing_simpleIndex`,
  `RootPairing.Base.coroot'_evenTypeAFoldedPairing_simpleIndex_of_lt`, and
  `RootPairing.Base.coroot'_evenTypeAFoldedPairing_simpleIndex_of_eq`: simple-coroot evaluation on
  fixed weights scales by `1` off the middle node and by `2` at it.
* `RootPairing.Base.isPos_evenTypeAFoldedBase_iff`: folded positivity matches orbit sums of
  `b`-positive roots.
* `RootPairing.Base.mem_dominantChamber_evenTypeAFoldedPairing_iff` and
  `RootPairing.Base.mem_openDominantChamber_evenTypeAFoldedPairing_iff`: closed and open dominant
  chambers of `evenTypeAFoldedPairing` agree with those of `b` on fixed weights.
* `RootPairing.Base.forall_two_dvd_pairingIn_evenTypeAFoldedPairing_iff`,
  `RootPairing.Base.exists_fixed_pos_lift_evenTypeAFoldedBase`,
  `RootPairing.Base.exists_paired_pos_lift_evenTypeAFoldedBase`, and the short-simple lifts: parity
  characterization of short folded roots and their positive lifts to fixed and period-two orbits.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates I--II.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, page 1.
-/

public section

namespace RootPairing

open Finset Function TauCeti TauCeti.DynkinType

section SimpleIndex

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] {n : ℕ}

/-- The `k`-th Bourbaki-numbered folded simple root, given by the orbit sum of `e.symm ⟨k, _⟩`. -/
noncomputable def Base.evenTypeAFoldedSimpleIndex
    (b : P.Base) (σ : P.Aut) (e : b.support ≃ Fin (2 * n)) (k : Fin n) : P.foldedIndices σ :=
  ⟨P.orbitSum σ (e.symm ⟨k, by have := k.isLt; omega⟩), P.orbitSum_mem_foldedIndices σ _⟩

/-- Coercing `evenTypeAFoldedSimpleIndex` to `M` gives `P.orbitSum σ (e.symm ⟨k, _⟩)`. -/
@[simp] theorem Base.coe_evenTypeAFoldedSimpleIndex
    (b : P.Base) (σ : P.Aut) (e : b.support ≃ Fin (2 * n)) (k : Fin n) :
    ((b.evenTypeAFoldedSimpleIndex σ e k : P.foldedIndices σ) : M) =
      P.orbitSum σ (e.symm ⟨k, by have := k.isLt; omega⟩) := (rfl)

omit [Finite ι] in
private lemma exists_fin_of_mem_support
    (b : P.Base) (σ : P.Aut) (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
    (e : b.support ≃ Fin (2 * n)) (hrev : ∀ i j : b.support, σ.indexEquiv i = j → e j = (e i).rev)
    {j : ι} (hj : j ∈ b.support) :
    ∃ k : Fin n, (e.symm ⟨k, by have := k.isLt; omega⟩ : ι) = j ∨
      (e.symm ⟨k, by have := k.isLt; omega⟩ : ι) = σ.indexEquiv j :=
  let m := e ⟨j, hj⟩
  if hlt : (m : ℕ) < n then ⟨⟨m, hlt⟩, Or.inl (congrArg Subtype.val (e.symm_apply_apply _))⟩
  else ⟨⟨m.rev, by have := m.isLt; rw [Fin.val_rev]; omega⟩, Or.inr <| congrArg Subtype.val <|
    e.symm_apply_eq.mpr (hrev ⟨j, hj⟩ ⟨σ.indexEquiv j, hσ j hj⟩ rfl).symm⟩

end SimpleIndex

section Folding

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (b : P.Base) (σ : P.Aut) {n : ℕ}

private noncomputable def evenTypeAToZeroSumEquiv (e : b.support ≃ Fin (2 * n))
    (he : ∀ i j, b.cartanMatrix i j = (DynkinType.A (2 * n)).cartanMatrix (e i) (e j)) :
    P.Equiv (typeAZeroSumRootPairing K (2 * n)) :=
  b.equivOfCartanMatrixEq (typeAZeroSumBase K (2 * n))
    (e.trans (typeAZeroSumSimpleEquiv K (2 * n))) fun i j ↦ by simp [he, DynkinType.cartanMatrix_A]

private lemma indexEquiv_evenTypeAToZeroSumEquiv_support (e : b.support ≃ Fin (2 * n))
    (he : ∀ i j, b.cartanMatrix i j = (DynkinType.A (2 * n)).cartanMatrix (e i) (e j))
    (j : b.support) :
    (evenTypeAToZeroSumEquiv P b e he).indexEquiv j = typeAZeroSumSimplePair (2 * n) (e j) := by
  simp [evenTypeAToZeroSumEquiv]

variable (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) (e : b.support ≃ Fin (2 * n))
  (he : ∀ i j, b.cartanMatrix i j = (DynkinType.A (2 * n)).cartanMatrix (e i) (e j))
  (hrev : ∀ i j : b.support, σ.indexEquiv i = j → e j = (e i).rev)

include hσ he hrev

private lemma autCongr_evenTypeAToZeroSumEquiv :
    (evenTypeAToZeroSumEquiv P b e he).autCongr σ = typeAZeroSumRevAut K (2 * n) := by
  set Φ := evenTypeAToZeroSumEquiv P b e he; set b₀ := typeAZeroSumBase K (2 * n)
  have hsupp (j : b₀.support) :
      (Φ.autCongr σ).indexEquiv j = (typeAZeroSumRevAut K (2 * n)).indexEquiv j := by
    let i : b.support := (e.trans (typeAZeroSumSimpleEquiv K (2 * n))).symm j
    have hj_eq : (j : TypeAIndex (2 * n)) = typeAZeroSumSimplePair (2 * n) (e i) := by
      simp [i, ← coe_typeAZeroSumSimpleEquiv K]
    have hi : Φ.indexEquiv.symm j = i := Φ.indexEquiv.symm_apply_eq.mpr
      ((indexEquiv_evenTypeAToZeroSumEquiv_support P b e he i).trans hj_eq.symm).symm
    rw [Equiv.indexEquiv_autCongr_apply, hi, indexEquiv_evenTypeAToZeroSumEquiv_support P b e he
      ⟨σ.indexEquiv i, hσ i.val i.property⟩, hrev i ⟨_, hσ i.val i.property⟩ rfl,
      ← indexEquiv_typeAZeroSumRevAut_typeAZeroSumSimplePair K (2 * n) (e i), ← hj_eq]
  exact Equiv.weightHom_injective _ <| LinearEquiv.toLinearMap_injective <| b₀.toWeightBasis.ext
    fun j ↦ by simp only [Equiv.weightHom_apply, LinearEquiv.coe_coe, Equiv.weightEquiv_apply,
      b₀.toWeightBasis_apply, Hom.root_weightMap_apply, hsupp j]

private noncomputable def evenTypeAWeightEquiv :
    LinearMap.fixedSubmodule σ.weightMap ≃ₗ[K] (Fin n → K) :=
  ((evenTypeAToZeroSumEquiv P b e he).weightEquiv.fixedSubmoduleCongr <| LinearMap.ext fun x ↦ by
    have h := Equiv.autCongr_smul (evenTypeAToZeroSumEquiv P b e he) σ x
    rw [autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev] at h; exact h.symm).trans
    (evenTypeAFixedCoordEquiv K n)

private lemma mem_range_root_typeB_iff_mem_foldedIndices
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    evenTypeAWeightEquiv P b σ hσ e he hrev x ∈ Set.range (typeBBaseChangeRootSystem K n).root ↔
      (x : M) ∈ P.foldedIndices σ := by
  dsimp only [evenTypeAWeightEquiv, LinearEquiv.trans_apply]
  rw [mem_range_root_typeBBaseChangeRootSystem_iff_mem_foldedIndices,
    LinearEquiv.fixedSubmoduleCongr_apply, Subtype.coe_mk, Equiv.weightEquiv_apply,
    Equiv.mem_foldedIndices_weightMap_iff _ (autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev)]

private noncomputable def evenTypeAIndexEquiv : Fin (2 * n ^ 2) ≃ P.foldedIndices σ :=
  Equiv.ofBijective (fun k ↦ ⟨_, (mem_range_root_typeB_iff_mem_foldedIndices P b σ hσ e he hrev
    ((evenTypeAWeightEquiv P b σ hσ e he hrev).symm ((typeBBaseChangeRootSystem K n).root k))).mp
      (by rw [LinearEquiv.apply_symm_apply]; exact Set.mem_range_self k)⟩)
    ⟨fun _ _ hk ↦ (typeBBaseChangeRootSystem K n).root.injective
      ((evenTypeAWeightEquiv P b σ hσ e he hrev).symm.injective (Subtype.ext (Subtype.mk.inj hk))),
      fun ⟨_, hv⟩ ↦ by
        obtain ⟨k, hk⟩ := (mem_range_root_typeB_iff_mem_foldedIndices P b σ hσ e he hrev
          ⟨_, P.orbitSum_mem_fixedSubmodule σ (mem_foldedIndices.mp hv).choose⟩).mpr
            (P.orbitSum_mem_foldedIndices σ _)
        exact ⟨k, Subtype.ext <| by
          dsimp only; rw [hk]
          exact (congrArg Subtype.val ((evenTypeAWeightEquiv P b σ hσ e he hrev).symm_apply_apply
            ⟨_, _⟩)).trans (mem_foldedIndices.mp hv).choose_spec⟩⟩

/-- **The folded root system of `(P, b, σ)` of type `A (2 * n)` under diagram reversal.** -/
noncomputable def evenTypeAFoldedPairing :
    RootPairing (P.foldedIndices σ) K (LinearMap.fixedSubmodule σ.weightMap)
      (Module.Dual K (LinearMap.fixedSubmodule σ.weightMap)) :=
  (typeBBaseChangeRootSystem K n).map (evenTypeAIndexEquiv P b σ hσ e he hrev)
    (evenTypeAWeightEquiv P b σ hσ e he hrev).symm
    ((_root_.dotProductEquiv K (Fin n)).trans (evenTypeAWeightEquiv P b σ hσ e he hrev).dualMap)

/-- `evenTypeAFoldedPairing` is a root system. -/
instance instIsRootSystemEvenTypeAFoldedPairing :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).IsRootSystem :=
  inferInstanceAs ((typeBBaseChangeRootSystem K n).map _ _ _).IsRootSystem

/-- `evenTypeAFoldedPairing` is reduced. -/
instance instIsReducedEvenTypeAFoldedPairing :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).IsReduced :=
  inferInstanceAs ((typeBBaseChangeRootSystem K n).map _ _ _).IsReduced

/-- `evenTypeAFoldedPairing` is crystallographic. -/
instance instIsCrystallographicEvenTypeAFoldedPairing :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).IsCrystallographic :=
  inferInstanceAs ((typeBBaseChangeRootSystem K n).map _ _ _).IsCrystallographic

/-- The bilinear pairing of `evenTypeAFoldedPairing` is dual evaluation `x ↦ φ ↦ φ x`. -/
@[simp] theorem toLinearMap_evenTypeAFoldedPairing (x : LinearMap.fixedSubmodule σ.weightMap)
    (φ : Module.Dual K (LinearMap.fixedSubmodule σ.weightMap)) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).toLinearMap x φ = φ x := by
  delta evenTypeAFoldedPairing
  rw [toLinearMap_map, LinearEquiv.symm_symm, toLinearMap_typeBBaseChangeRootSystem,
    dotProduct_comm, ← dotProductEquiv_apply_apply, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; simp

/-- Each root of `evenTypeAFoldedPairing` coerces in `M` to its index `(v : M)`. -/
@[simp] theorem coe_root_evenTypeAFoldedPairing (v : P.foldedIndices σ) :
    (((P.evenTypeAFoldedPairing b σ hσ e he hrev).root v :
      LinearMap.fixedSubmodule σ.weightMap) : M) = (v : M) := by
  delta evenTypeAFoldedPairing; rw [root_map]
  exact congrArg Subtype.val ((evenTypeAIndexEquiv P b σ hσ e he hrev).apply_symm_apply v)

/-- `P.foldedIndices σ` of even `A (2 * n)` under reversal has cardinality `2 * n ^ 2`. -/
theorem natCard_foldedIndices_evenTypeA : Nat.card (P.foldedIndices σ) = 2 * n ^ 2 := by
  rw [Nat.card_congr (evenTypeAIndexEquiv P b σ hσ e he hrev).symm, Nat.card_fin]

/-- No double `2 • (v : M)` of a folded root is an orbit sum, ruling out `BCₙ`. -/
theorem two_smul_notMem_foldedIndices_evenTypeA (v : P.foldedIndices σ) :
    (2 : K) • (v : M) ∉ P.foldedIndices σ := fun hmem ↦ by
  let P' := P.evenTypeAFoldedPairing b σ hσ e he hrev
  have : HasUniqueDiv (LinearMap.fixedSubmodule σ.weightMap) := .of_isTorsionFree K _
  refine P'.nsmul_notMem_range_root (n := 2) (i := v) ⟨⟨(2 : K) • (v : M), hmem⟩, Subtype.ext ?_⟩
  rw [coe_root_evenTypeAFoldedPairing, Submodule.coe_smul_of_tower,
    coe_root_evenTypeAFoldedPairing, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]

/-- The folded pairing depends only on `(P, σ)`, not on the choice of base or diagram labelling. -/
theorem evenTypeAFoldedPairing_congr
    (b₂ : P.Base) {n₂ : ℕ} (hσ₂ : ∀ i ∈ b₂.support, σ.indexEquiv i ∈ b₂.support)
    (e₂ : b₂.support ≃ Fin (2 * n₂))
    (he₂ : ∀ i j, b₂.cartanMatrix i j = (DynkinType.A (2 * n₂)).cartanMatrix (e₂ i) (e₂ j))
    (hrev₂ : ∀ i j : b₂.support, σ.indexEquiv i = j → e₂ j = (e₂ i).rev) :
    P.evenTypeAFoldedPairing b σ hσ e he hrev =
      P.evenTypeAFoldedPairing b₂ σ hσ₂ e₂ he₂ hrev₂ :=
  IsRootSystem.ext (by ext; simp) (by ext : 1; exact Subtype.ext (by simp))

private lemma indexEquiv_evenTypeAToZeroSumEquiv_comp_aut (r : ι) :
    (evenTypeAToZeroSumEquiv P b e he).indexEquiv (σ.indexEquiv r) =
      finDistinctPairsRevSwap (2 * n + 1) ((evenTypeAToZeroSumEquiv P b e he).indexEquiv r) :=
  by simp [(evenTypeAToZeroSumEquiv P b e he).indexEquiv_apply_of_autCongr_eq
    (autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev) r]

/-- Diagram reversal `σ` of even type `A (2 * n)` acts as an involution on root indices. -/
theorem indexEquiv_indexEquiv_evenTypeA (j : ι) : σ.indexEquiv (σ.indexEquiv j) = j := by
  apply (evenTypeAToZeroSumEquiv P b e he).indexEquiv.injective
  rw [indexEquiv_evenTypeAToZeroSumEquiv_comp_aut P b σ hσ e he hrev,
    indexEquiv_evenTypeAToZeroSumEquiv_comp_aut P b σ hσ e he hrev,
    finDistinctPairsRevSwap_finDistinctPairsRevSwap]

/-- Every root `j` of even type `A (2 * n)` under diagram reversal is fixed by `σ`, orthogonal to
`σ.indexEquiv j`, or adjacent with `P.pairingIn ℤ (σ.indexEquiv j) j = -1`. -/
theorem indexEquiv_eq_self_or_pairingIn_eq_zero_or_neg_one_evenTypeA (j : ι) :
    σ.indexEquiv j = j ∨ P.pairingIn ℤ (σ.indexEquiv j) j = 0 ∨
      P.pairingIn ℤ (σ.indexEquiv j) j = -1 := by
  set Φ := evenTypeAToZeroSumEquiv P b e he; set p := Φ.indexEquiv j
  have hq : Φ.indexEquiv (σ.indexEquiv j) = finDistinctPairsRevSwap (2 * n + 1) p :=
    indexEquiv_evenTypeAToZeroSumEquiv_comp_aut P b σ hσ e he hrev j
  have hpair : P.pairing (σ.indexEquiv j) j = (if p.val.2.rev = p.val.1 then (1 : K) else 0) -
      (if p.val.2.rev = p.val.2 then 1 else 0) - (if p.val.1.rev = p.val.1 then 1 else 0) +
      (if p.val.1.rev = p.val.2 then 1 else 0) := by
    rw [← Φ.toHom.pairing, hq, ← root_coroot_eq_pairing, toLinearMap_typeAZeroSumRootPairing,
      root_typeAZeroSumRootPairing, coroot_typeAZeroSumRootPairing,
      typeAZeroSumVec_dotProduct_typeAZeroSumVec, finDistinctPairsRevSwap_apply_val]; ring
  by_cases hfix : p.val.2.rev = p.val.1
  · exact Or.inl <| Φ.indexEquiv.injective <| hq.trans
      ((finDistinctPairsRevSwap_eq_self_iff_snd_eq_rev p).mpr (by rw [← hfix, Fin.rev_rev]))
  · right; have hfix' : p.val.1.rev ≠ p.val.2 := fun h ↦ hfix (by rw [← h, Fin.rev_rev])
    rw [ite_eq_right hfix, ite_eq_right hfix'] at hpair
    by_cases h2 : p.val.2.rev = p.val.2 <;> by_cases h1 : p.val.1.rev = p.val.1
    · exact absurd ((rev_eq_self_iff_eq_evenTypeAMidIdx.mp h1).trans
        (rev_eq_self_iff_eq_evenTypeAMidIdx.mp h2).symm) p.property
    · exact Or.inr <| P.pairingIn_eq_of_pairing_eq_intCast (by simp [hpair, h2, h1])
    · exact Or.inr <| P.pairingIn_eq_of_pairing_eq_intCast (by simp [hpair, h2, h1])
    · exact Or.inl <| P.pairingIn_eq_of_pairing_eq_intCast (by simp [hpair, h2, h1])

private lemma evenTypeAIndexEquiv_typeBSimpleIndex (k : Fin n) :
    evenTypeAIndexEquiv P b σ hσ e he hrev (typeBSimpleIndex n k) =
      b.evenTypeAFoldedSimpleIndex σ e k := Subtype.ext <| by
  set Ψ := evenTypeAWeightEquiv P b σ hσ e he hrev; set Φ := evenTypeAToZeroSumEquiv P b e he
  let jk : b.support := e.symm ⟨k, by have := k.isLt; omega⟩
  have hΨ : Ψ ⟨P.orbitSum σ jk, P.orbitSum_mem_fixedSubmodule σ jk⟩ =
      (typeBBaseChangeRootSystem K n).root (typeBSimpleIndex n k) := by
    rw [← evenTypeAFixedCoordEquiv_orbitSum_typeAZeroSumSimplePair K n k]
    refine congrArg (evenTypeAFixedCoordEquiv K n) (Subtype.ext ?_)
    simp only [LinearEquiv.coe_coe, LinearEquiv.fixedSubmoduleCongr_apply, Equiv.weightEquiv_apply]
    rw [Φ.weightMap_orbitSum_of_autCongr (autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev),
      indexEquiv_evenTypeAToZeroSumEquiv_support]; simp [jk]
  change ((Ψ.symm ((typeBBaseChangeRootSystem K n).root (typeBSimpleIndex n k)) :
    LinearMap.fixedSubmodule σ.weightMap) : M) = _
  rw [Base.coe_evenTypeAFoldedSimpleIndex, ← hΨ, Ψ.symm_apply_apply]

section BaseConstruction

variable {P}

/-- Canonical equivalence from `typeBBaseChangeRootSystem K n` to `evenTypeAFoldedPairing`. -/
noncomputable def Base.typeBBaseChangeEquivEvenTypeAFolded :
    (typeBBaseChangeRootSystem K n).Equiv (P.evenTypeAFoldedPairing b σ hσ e he hrev) :=
  (typeBBaseChangeRootSystem K n).equivMap (evenTypeAIndexEquiv P b σ hσ e he hrev)
    (evenTypeAWeightEquiv P b σ hσ e he hrev).symm
    ((_root_.dotProductEquiv K (Fin n)).trans (evenTypeAWeightEquiv P b σ hσ e he hrev).dualMap)

/-- `typeBBaseChangeEquivEvenTypeAFolded` maps `typeBSimpleIndex n k` to
`b.evenTypeAFoldedSimpleIndex σ e k`. -/
@[simp] theorem Base.indexEquiv_typeBBaseChangeEquivEvenTypeAFolded_typeBSimpleIndex (k : Fin n) :
    (b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev).indexEquiv (typeBSimpleIndex n k) =
      b.evenTypeAFoldedSimpleIndex σ e k := by
  rw [typeBBaseChangeEquivEvenTypeAFolded, indexEquiv_equivMap,
    evenTypeAIndexEquiv_typeBSimpleIndex]

/-- Inverse weight map of `typeBBaseChangeEquivEvenTypeAFolded` evaluates scaled simple coroots. -/
@[simp] theorem Base.weightEquiv_symm_typeBBaseChangeEquivEvenTypeAFolded_apply (k : Fin n)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev).weightEquiv.symm x k =
      (if (k : ℕ) + 1 = n then 2 else 1) *
        P.coroot' (e.symm ⟨k, by have := k.isLt; omega⟩) (x : M) := by
  have hk := k.isLt; set Φ := evenTypeAToZeroSumEquiv P b e he
  rw [show (b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev).weightEquiv =
      (evenTypeAWeightEquiv P b σ hσ e he hrev).symm from weightEquiv_equivMap ..,
    LinearEquiv.symm_symm]
  dsimp only [evenTypeAWeightEquiv, LinearEquiv.trans_apply]
  rw [evenTypeAFixedCoordEquiv_apply, LinearEquiv.fixedSubmoduleCongr_apply, Subtype.coe_mk,
    Equiv.weightEquiv_apply, show typeAZeroSumSimplePair (2 * n) ⟨k, by omega⟩ =
      Φ.indexEquiv (e.symm ⟨k, by omega⟩) by rw [indexEquiv_evenTypeAToZeroSumEquiv_support]; simp,
    Hom.coroot'_weightMap]

/-- **The folded base of `(P, b, σ)`,** of Cartan type `B n`. -/
noncomputable def Base.evenTypeAFoldedBase : (P.evenTypeAFoldedPairing b σ hσ e he hrev).Base :=
  (typeBBaseChangeBase K n).map (b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev)

/-- `typeBBaseChangeEquivEvenTypeAFolded` sends `typeBBaseChangeBase K n` to
`evenTypeAFoldedBase`. -/
@[simp] theorem Base.map_typeBBaseChangeBase_typeBBaseChangeEquivEvenTypeAFolded :
    (typeBBaseChangeBase K n).map (b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev) =
      b.evenTypeAFoldedBase σ hσ e he hrev := (rfl)

/-- Bourbaki node equivalence `Fin n ≃ (b.evenTypeAFoldedBase σ hσ e he hrev).support`. -/
noncomputable def Base.evenTypeAFoldedSimpleEquiv :
    Fin n ≃ (b.evenTypeAFoldedBase σ hσ e he hrev).support := by classical
  let Ψ := b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev
  refine _root_.Equiv.ofBijective (fun k ↦ ⟨b.evenTypeAFoldedSimpleIndex σ e k, by
      rw [← b.map_typeBBaseChangeBase_typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev,
        Base.support_map_eq, mem_image,
        ← b.indexEquiv_typeBBaseChangeEquivEvenTypeAFolded_typeBSimpleIndex σ hσ e he hrev k]
      exact ⟨typeBSimpleIndex n k, by simp, rfl⟩⟩)
    ⟨fun _ _ h ↦ typeBSimpleIndex_injective (Ψ.indexEquiv.injective (by
        simpa [Ψ] using congrArg Subtype.val h)),
      fun ⟨_, hv⟩ ↦ by
        rw [← b.map_typeBBaseChangeBase_typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev,
          Base.support_map_eq, mem_image] at hv
        obtain ⟨m, hm, rfl⟩ := hv; have hm' := (mem_support_typeBBaseChangeBase_iff K n m).mp hm
        exact ⟨⟨m, hm'⟩, Subtype.ext <| by dsimp only; rw [
          ← b.indexEquiv_typeBBaseChangeEquivEvenTypeAFolded_typeBSimpleIndex σ hσ e he hrev
            ⟨m, hm'⟩, show typeBSimpleIndex n ⟨m, hm'⟩ = m from Fin.ext (by simp)]⟩⟩

/-- Coercing `evenTypeAFoldedSimpleEquiv` gives `evenTypeAFoldedSimpleIndex`. -/
@[simp] theorem Base.coe_evenTypeAFoldedSimpleEquiv (k : Fin n) :
    (b.evenTypeAFoldedSimpleEquiv σ hσ e he hrev k : P.foldedIndices σ) =
      b.evenTypeAFoldedSimpleIndex σ e k := (rfl)

/-- `b.evenTypeAFoldedSimpleIndex σ e k` belongs to the support of `evenTypeAFoldedBase`. -/
theorem Base.evenTypeAFoldedSimpleIndex_mem_support (k : Fin n) :
    b.evenTypeAFoldedSimpleIndex σ e k ∈ (b.evenTypeAFoldedBase σ hσ e he hrev).support :=
  (b.evenTypeAFoldedSimpleEquiv σ hσ e he hrev k).property

/-- `v ∈ (evenTypeAFoldedBase).support` iff `v` is one of `evenTypeAFoldedSimpleIndex`. -/
theorem Base.mem_support_evenTypeAFoldedBase_iff_exists_fin (v : P.foldedIndices σ) :
    v ∈ (b.evenTypeAFoldedBase σ hσ e he hrev).support ↔
      ∃ k : Fin n, v = b.evenTypeAFoldedSimpleIndex σ e k :=
  ⟨fun hv ↦ ⟨(b.evenTypeAFoldedSimpleEquiv σ hσ e he hrev).symm ⟨v, hv⟩, congrArg Subtype.val
      ((b.evenTypeAFoldedSimpleEquiv σ hσ e he hrev).apply_symm_apply ⟨v, hv⟩).symm⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ b.evenTypeAFoldedSimpleIndex_mem_support σ hσ e he hrev k⟩

/-- **Simple roots of the folded base:** orbit sums of simple roots of `b`. -/
theorem Base.mem_support_evenTypeAFoldedBase_iff (v : P.foldedIndices σ) :
    v ∈ (b.evenTypeAFoldedBase σ hσ e he hrev).support ↔
      ∃ j ∈ b.support, P.orbitSum σ j = (v : M) := by
  rw [b.mem_support_evenTypeAFoldedBase_iff_exists_fin σ hσ e he hrev]
  exact ⟨by rintro ⟨k, rfl⟩; exact ⟨_, (e.symm ⟨k, by have := k.isLt; omega⟩).property, rfl⟩,
    fun ⟨j, hj, hv⟩ ↦ let ⟨k, hk⟩ := exists_fin_of_mem_support b σ hσ e hrev hj
      ⟨k, Subtype.ext <| by rcases hk with rfl | h <;> simp [*, P.orbitSum_indexEquiv]⟩⟩

/-- **Bundled orbit-sum realization** of `(P, b, σ)` from `evenTypeAFoldedPairing`. -/
@[expose] noncomputable def Base.evenTypeAOrbitSumRealization : P.OrbitSumRealization b σ :=
  ⟨P.evenTypeAFoldedPairing b σ hσ e he hrev, b.evenTypeAFoldedBase σ hσ e he hrev,
    inferInstance, inferInstance, inferInstance, toLinearMap_evenTypeAFoldedPairing P b σ hσ e he
    hrev, coe_root_evenTypeAFoldedPairing P b σ hσ e he hrev,
    b.mem_support_evenTypeAFoldedBase_iff σ hσ e he hrev⟩

/-- The `.pairing` projection of `evenTypeAOrbitSumRealization` is `evenTypeAFoldedPairing`. -/
@[simp] theorem Base.pairing_evenTypeAOrbitSumRealization :
    (b.evenTypeAOrbitSumRealization σ hσ e he hrev).pairing =
      P.evenTypeAFoldedPairing b σ hσ e he hrev := (rfl)

/-- The `.base` projection of `evenTypeAOrbitSumRealization` is `evenTypeAFoldedBase`. -/
@[simp] theorem Base.base_evenTypeAOrbitSumRealization :
    ((b.evenTypeAOrbitSumRealization σ hσ e he hrev).base :
      (P.evenTypeAFoldedPairing b σ hσ e he hrev).Base) =
      b.evenTypeAFoldedBase σ hσ e he hrev := (rfl)

end BaseConstruction

/-- Evaluating the folded coroot functional at `v = P.orbitSum σ j` scales `P.coroot' j x` by `2`
if `P.pairingIn ℤ (σ.indexEquiv j) j = -1` and by `1` otherwise. -/
theorem coroot'_evenTypeAFoldedPairing {v : P.foldedIndices σ} {j : ι}
    (hv : P.orbitSum σ j = (v : M)) (x : LinearMap.fixedSubmodule σ.weightMap) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).coroot' v x =
      (if P.pairingIn ℤ (σ.indexEquiv j) j = -1 then 2 else 1) * P.coroot' j (x : M) := by
  obtain rfl : v = ⟨P.orbitSum σ j, P.orbitSum_mem_foldedIndices σ j⟩ := Subtype.ext hv.symm
  let F := b.evenTypeAOrbitSumRealization σ hσ e he hrev
  have hinv := indexEquiv_indexEquiv_evenTypeA P b σ hσ e he hrev j
  rcases P.indexEquiv_eq_self_or_pairingIn_eq_zero_or_neg_one_evenTypeA b σ hσ e he hrev j with
    hfix | h0 | hneg
  · rw [ite_eq_right (by rw [hfix, P.pairingIn_same]; decide), one_mul]
    exact F.coroot'_orbitSum_of_pairwise
      (P.pairwise_isOrthogonal_orbitIndices_of_indexEquiv_eq σ hfix) x
  · rw [ite_eq_right (by rw [h0]; decide), one_mul]
    exact F.coroot'_orbitSum_of_pairwise
      (P.pairwise_isOrthogonal_orbitIndices_of_apply_apply σ hinv
        (P.pairing_eq_zero_of_pairingIn_eq_zero h0)) x
  · rw [ite_eq_left hneg]
    exact F.coroot'_orbitSum_of_pairing_eq_neg_one hinv
      (P.pairing_eq_neg_one_of_pairingIn_eq_neg_one hneg) x

/-- Pairing of folded roots `u` and `v = P.orbitSum σ j` in terms of `P.coroot' j (u : M)`. -/
theorem pairing_evenTypeAFoldedPairing {u v : P.foldedIndices σ} {j : ι}
    (hv : P.orbitSum σ j = (v : M)) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairing u v =
      (if P.pairingIn ℤ (σ.indexEquiv j) j = -1 then 2 else 1) * P.coroot' j (u : M) := by
  rw [← root_coroot'_eq_pairing, coroot'_evenTypeAFoldedPairing P b σ hσ e he hrev hv,
    coe_root_evenTypeAFoldedPairing]

/-- Integer-valued pairing of folded roots `u = P.orbitSum σ i` and `v = P.orbitSum σ j`. -/
theorem pairingIn_evenTypeAFoldedPairing {u v : P.foldedIndices σ} {i j : ι}
    (hu : P.orbitSum σ i = (u : M)) (hv : P.orbitSum σ j = (v : M)) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ u v =
      (if P.pairingIn ℤ (σ.indexEquiv j) j = -1 then 2 else 1) *
        ∑ r ∈ P.orbitIndices σ i, P.pairingIn ℤ r j := by
  refine FaithfulSMul.algebraMap_injective ℤ K ?_
  rw [algebraMap_pairingIn, pairing_evenTypeAFoldedPairing P b σ hσ e he hrev hv, ← hu,
    coroot'_orbitSum, map_mul, map_sum, apply_ite (algebraMap ℤ K)]
  simp only [map_ofNat, map_one, algebraMap_pairingIn]

variable {P}

/-- The Cartan matrix of `evenTypeAFoldedBase` along `evenTypeAFoldedSimpleEquiv` is `B n`. -/
@[simp] theorem Base.cartanMatrix_evenTypeAFoldedBase (i j : Fin n) :
    (b.evenTypeAFoldedBase σ hσ e he hrev).cartanMatrix
      (b.evenTypeAFoldedSimpleEquiv σ hσ e he hrev i)
      (b.evenTypeAFoldedSimpleEquiv σ hσ e he hrev j) = CartanMatrix.B n i j := by
  refine FaithfulSMul.algebraMap_injective ℤ K ?_
  rw [Base.cartanMatrix, Base.cartanMatrixIn_def, algebraMap_pairingIn,
    Base.coe_evenTypeAFoldedSimpleEquiv, Base.coe_evenTypeAFoldedSimpleEquiv,
    ← b.indexEquiv_typeBBaseChangeEquivEvenTypeAFolded_typeBSimpleIndex σ hσ e he hrev i,
    ← b.indexEquiv_typeBBaseChangeEquivEvenTypeAFolded_typeBSimpleIndex σ hσ e he hrev j,
    (b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev).toHom.pairing,
    ← root_coroot_eq_pairing]; simp

/-- `evenTypeAFoldedBase` has Cartan type `B n`. -/
theorem Base.hasCartanType_evenTypeAFoldedBase :
    HasCartanType (P.evenTypeAFoldedPairing b σ hσ e he hrev)
      (b.evenTypeAFoldedBase σ hσ e he hrev) (.B n) := (hasCartanType_typeBBaseChangeBase K n).map _

/-- In rank `n = 1` (`A₂` under reversal), the folded base has Cartan type `A 1` (`= B 1`). -/
theorem Base.hasCartanType_evenTypeAFoldedBase_of_eq_one (hn : n = 1) :
    HasCartanType (P.evenTypeAFoldedPairing b σ hσ e he hrev)
      (b.evenTypeAFoldedBase σ hσ e he hrev) (.A 1) := by
  subst hn; obtain ⟨f, _⟩ := (hasCartanType_iff _ _).mp
    (b.hasCartanType_evenTypeAFoldedBase σ hσ e he hrev)
  refine (hasCartanType_iff _ _).mpr ⟨f, fun i j ↦ ?_⟩
  obtain rfl : i = j := f.injective <| Fin.ext <| by simp
  simp [DynkinType.cartanMatrix_A, CartanMatrix.A]

/-- **Simple-coroot evaluation on fixed weights:** scales by `1` or `2` at the middle. -/
theorem Base.coroot'_evenTypeAFoldedPairing_simpleIndex (k : Fin n)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).coroot'
        (b.evenTypeAFoldedSimpleIndex σ e k) x =
      (if (k : ℕ) + 1 = n then 2 else 1) *
        P.coroot' (e.symm ⟨k, by have := k.isLt; omega⟩) (x : M) := by
  let Φ := b.typeBBaseChangeEquivEvenTypeAFolded σ hσ e he hrev
  have hx : Φ.toHom.weightMap (Φ.weightEquiv.symm x) = x := Φ.weightEquiv.apply_symm_apply x
  conv_lhs => rw [← hx]
  rw [← b.indexEquiv_typeBBaseChangeEquivEvenTypeAFolded_typeBSimpleIndex σ hσ e he hrev k,
    Φ.toHom.coroot'_weightMap, coroot'_typeBBaseChangeRootSystem_simpleIndex,
    b.weightEquiv_symm_typeBBaseChangeEquivEvenTypeAFolded_apply]

/-- Off the middle orbit (`k + 1 < n`), the folded simple coroot restricts without scaling. -/
theorem Base.coroot'_evenTypeAFoldedPairing_simpleIndex_of_lt {k : Fin n}
    (hk : (k : ℕ) + 1 < n) (x : LinearMap.fixedSubmodule σ.weightMap) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).coroot'
        (b.evenTypeAFoldedSimpleIndex σ e k) x = P.coroot' (e.symm ⟨k, by omega⟩) (x : M) := by
  rw [b.coroot'_evenTypeAFoldedPairing_simpleIndex σ hσ e he hrev, ite_eq_right (by omega), one_mul]

/-- At the middle orbit (`k + 1 = n`), the folded simple coroot scales the middle coroot by `2`. -/
theorem Base.coroot'_evenTypeAFoldedPairing_simpleIndex_of_eq {k : Fin n}
    (hk : (k : ℕ) + 1 = n) (x : LinearMap.fixedSubmodule σ.weightMap) :
    (P.evenTypeAFoldedPairing b σ hσ e he hrev).coroot'
        (b.evenTypeAFoldedSimpleIndex σ e k) x = 2 * P.coroot' (e.symm ⟨k, by omega⟩) (x : M) := by
  rw [b.coroot'_evenTypeAFoldedPairing_simpleIndex σ hσ e he hrev, ite_eq_left hk]

/-- **Positive roots of the folded base:** orbit sums of positive roots of `b`. -/
theorem Base.isPos_evenTypeAFoldedBase_iff (v : P.foldedIndices σ) :
    (b.evenTypeAFoldedBase σ hσ e he hrev).IsPos v ↔
      ∃ j, b.IsPos j ∧ P.orbitSum σ j = (v : M) :=
  (b.evenTypeAOrbitSumRealization σ hσ e he hrev).isPos_iff_exists_isPos hσ v

/-- **Forward simple-coroot integrality on fixed weights.** -/
theorem Base.exists_int_coroot'_evenTypeAFoldedPairing (x : LinearMap.fixedSubmodule σ.weightMap)
    (hint : ∀ j ∈ b.support, ∃ z : ℤ, P.coroot' j (x : M) = z) :
    ∀ v ∈ (b.evenTypeAFoldedBase σ hσ e he hrev).support,
      ∃ z : ℤ, (P.evenTypeAFoldedPairing b σ hσ e he hrev).coroot' v x = z := fun v hv ↦ by
  obtain ⟨k, rfl⟩ := (b.mem_support_evenTypeAFoldedBase_iff_exists_fin σ hσ e he hrev v).mp hv
  obtain ⟨z, hz⟩ := hint _ (e.symm ⟨k, by have := k.isLt; omega⟩).property
  exact ⟨(if (k : ℕ) + 1 = n then 2 else 1) * z, by
    rw [b.coroot'_evenTypeAFoldedPairing_simpleIndex σ hσ e he hrev, hz]; split_ifs <;> simp⟩

private lemma indexEquiv_ne_and_pairingIn_ne_neg_one_of_dotProduct_eq_four
    (φ : P.Equiv (typeAZeroSumRootPairing K (2 * n)))
    (hφ : φ.autCongr σ = typeAZeroSumRevAut K (2 * n)) {r : ι}
    (hdot : ((φ.weightMap (P.orbitSum σ r) :
      singleParityCheckCode K (Fin (2 * n + 1))) : Fin (2 * n + 1) → K) ⬝ᵥ
      (φ.weightMap (P.orbitSum σ r) : Fin (2 * n + 1) → K) = 4) :
    σ.indexEquiv r ≠ r ∧ P.pairingIn ℤ (σ.indexEquiv r) r ≠ -1 := by
  set q := φ.indexEquiv r
  have hinv := indexEquiv_indexEquiv_evenTypeA P b σ hσ e he hrev r
  refine ⟨fun hfix ↦ ?_, fun hneg ↦ ?_⟩
  · rw [φ.weightMap_orbitSum_of_autCongr hφ r, orbitSum_eq_root_of_indexEquiv_eq
      (by rw [← φ.indexEquiv_apply_of_autCongr_eq hφ, hfix]), root_typeAZeroSumRootPairing,
      typeAZeroSumVec_dotProduct_self K q.property] at hdot; norm_num at hdot
  · rw [P.orbitSum_eq_add_of_apply_apply hinv (P.ne_of_pairingIn_ne_two (by rw [hneg]; decide)),
      map_add, Hom.root_weightMap_apply, Hom.root_weightMap_apply] at hdot
    have hp1 := P.pairing_eq_neg_one_of_pairingIn_eq_neg_one hneg
    have hp2 := (σ.pairing_indexEquiv_comm_of_apply_apply hinv).trans hp1
    simp only [Submodule.coe_add, add_dotProduct, dotProduct_add,
      root_dotProduct_root_typeAZeroSumRootPairing, pairing_same,
      φ.toHom.pairing.trans hp1, φ.toHom.pairing.trans hp2] at hdot; norm_num at hdot

private lemma not_short_of_mem_long_orbit (φ : P.Equiv (typeAZeroSumRootPairing K (2 * n)))
    (hφ : φ.autCongr σ = typeAZeroSumRevAut K (2 * n)) {v : P.foldedIndices σ}
    (hv_short : ∀ w, 2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w v)
    {i j : Fin n} (hij : i ≠ j) {x : singleParityCheckCode K (Fin (2 * n + 1))}
    (hx : φ.weightMap (v : M) = x)
    (hsum : x = evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨ x = evenTypeABasisVec K n i -
        evenTypeABasisVec K n j ∨ x = -evenTypeABasisVec K n i + evenTypeABasisVec K n j ∨
        x = -evenTypeABasisVec K n i - evenTypeABasisVec K n j) : False := by
  subst hx; let P' := P.evenTypeAFoldedPairing b σ hσ e he hrev
  obtain ⟨r, hr⟩ := mem_foldedIndices.mp v.property; let q := φ.indexEquiv r
  obtain ⟨hne, hc_ne⟩ := indexEquiv_ne_and_pairingIn_ne_neg_one_of_dotProduct_eq_four
    b σ hσ e he hrev φ hφ (hr.symm ▸ evenTypeABasisVec_signed_add_dotProduct_self K hij hsum)
  have hx_add : φ.weightMap (v : M) = (typeAZeroSumRootPairing K (2 * n)).root q +
      (typeAZeroSumRootPairing K (2 * n)).root ((typeAZeroSumRevAut K (2 * n)).indexEquiv q) := by
    rw [← hr, P.orbitSum_eq_add_of_apply_apply
      (indexEquiv_indexEquiv_evenTypeA P b σ hσ e he hrev r) hne, map_add,
      Hom.root_weightMap_apply, Hom.root_weightMap_apply, φ.indexEquiv_apply_of_autCongr_eq hφ]
  let w : P.foldedIndices σ := (φ.foldedIndicesCongr hφ).symm ⟨evenTypeABasisVec K n i,
    (evenTypeAFixedShortLift_spec K n i).2.2 ▸ orbitSum_mem_foldedIndices ..⟩
  obtain ⟨z, hz⟩ := hv_short w
  have hpair_val : P'.pairing w v = (evenTypeABasisVec K n i : Fin (2 * n + 1) → K) ⬝ᵥ
      ((typeAZeroSumRootPairing K (2 * n)).root q : Fin (2 * n + 1) → K) := by
    dsimp [w]; rw [pairing_evenTypeAFoldedPairing P b σ hσ e he hrev hr, ite_eq_right hc_ne,
      one_mul, ← φ.toHom.coroot'_weightMap r, ← Equiv.weightEquiv_apply,
      Equiv.coe_foldedIndicesCongr_symm_apply, LinearEquiv.apply_symm_apply,
      coroot'_typeAZeroSumRootPairing, root_typeAZeroSumRootPairing, coe_typeAZeroSumVec]
    simp [dotProduct_sub, dotProduct_single, q]
  have hsym := (typeAZeroSumRootPairing K (2 * n)).coroot'_indexEquiv_of_mem_fixedSubmodule
    (typeAZeroSumRevAut K (2 * n)) q (evenTypeABasisVec_mem_fixedSubmodule K n i)
  simp only [RootPairing.coroot', LinearMap.flip_apply, toLinearMap_typeAZeroSumRootPairing,
    coroot_typeAZeroSumRootPairing, ← root_typeAZeroSumRootPairing] at hsym
  have h4 := evenTypeABasisVec_dotProduct_signed_add K hij hsum
  rw [hx_add, Submodule.coe_add, dotProduct_add, hsym, ← two_mul, ← hpair_val,
    ← P'.algebraMap_pairingIn ℤ, hz] at h4
  simp only [eq_intCast] at h4; rcases h4 with h4 | h4 <;> norm_cast at h4 <;> omega

private lemma two_dvd_pairingIn_of_weightMap_eq {v : P.foldedIndices σ}
    (φ : P.Equiv (typeAZeroSumRootPairing K (2 * n)))
    (hφ : φ.autCongr σ = typeAZeroSumRevAut K (2 * n)) {i : Fin n}
    (hv : φ.weightMap (v : M) = evenTypeABasisVec K n i) (w : P.foldedIndices σ) :
    2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w v := by
  let p := evenTypeAPairedShortLift n i; let j := φ.indexEquiv.symm p
  have hvj : P.orbitSum σ j = (v : M) := φ.weightEquiv.injective <| by simp [j, p,
    φ.weightMap_orbitSum_of_autCongr hφ, (evenTypeAPairedShortLift_spec K n i).2.2, hv]
  have hp_neg : (typeAZeroSumRootPairing K (2 * n)).pairingIn ℤ
      ((typeAZeroSumRevAut K (2 * n)).indexEquiv p) p = -1 := pairingIn_eq_of_pairing_eq_intCast _
    (by have := i.isLt; rw [← root_coroot_eq_pairing, toLinearMap_typeAZeroSumRootPairing,
          root_typeAZeroSumRootPairing, coroot_typeAZeroSumRootPairing,
          typeAZeroSumVec_dotProduct_typeAZeroSumVec, indexEquiv_typeAZeroSumRevAut,
          finDistinctPairsRevSwap_apply_val, evenTypeAPairedShortLift_val, rev_evenTypeAMidIdx]
        rw [ite_eq_right (by simp [Fin.ext_iff]; omega), ite_eq_left rfl,
          ite_eq_right (by simp [Fin.ext_iff]; omega),
          ite_eq_right (by simp [Fin.ext_iff]; omega)]; norm_num)
  have hneg : P.pairingIn ℤ (σ.indexEquiv j) j = -1 := by
    rw [← φ.toHom.pairingIn_indexEquiv ℤ (σ.indexEquiv j) j,
      φ.indexEquiv_apply_of_autCongr_eq hφ j, _root_.Equiv.apply_symm_apply, hp_neg]
  rw [pairingIn_evenTypeAFoldedPairing P b σ hσ e he hrev
    (mem_foldedIndices.mp w.property).choose_spec hvj, ite_eq_left hneg]
  exact dvd_mul_right 2 _

/-- Along an intertwining equivalence `φ : P.Equiv (typeAZeroSumRootPairing K (2 * n))`, a folded
root `v` satisfies `∀ w, 2 ∣ P'.pairingIn ℤ w v` iff `φ.weightMap (v : M) = ±fᵢ`. -/
theorem Base.forall_two_dvd_pairingIn_evenTypeAFoldedPairing_iff {v : P.foldedIndices σ}
    (φ : P.Equiv (typeAZeroSumRootPairing K (2 * n)))
    (hφ : φ.autCongr σ = typeAZeroSumRevAut K (2 * n)) :
    (∀ w : P.foldedIndices σ,
        2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w v) ↔
      ∃ i : Fin n, φ.weightMap (v : M) = evenTypeABasisVec K n i ∨
        φ.weightMap (v : M) = -evenTypeABasisVec K n i := by
  refine ⟨fun hv_short ↦ ?_, ?_⟩
  · rcases (mem_foldedIndices_typeAZeroSumRevAut_iff K n (φ.weightMap (v : M))).mp
        (φ.mem_foldedIndices_weightMap hφ v) with ⟨i, hi⟩ | ⟨i, j, hij, hsum⟩
    · exact ⟨i, hi⟩
    · exact absurd hsum (not_short_of_mem_long_orbit b σ hσ e he hrev φ hφ hv_short hij rfl)
  · rintro ⟨i, hi | hi⟩ w
    · exact two_dvd_pairingIn_of_weightMap_eq b σ hσ e he hrev φ hφ hi w
    · rw [← dvd_neg, ← pairingIn_reflectionPerm_self_right]
      exact two_dvd_pairingIn_of_weightMap_eq b σ hσ e he hrev φ hφ (i := i)
        (by rw [← b.pairing_evenTypeAOrbitSumRealization σ hσ e he hrev,
          (b.evenTypeAOrbitSumRealization σ hσ e he hrev).coe_reflectionPerm_self,
          map_neg, hi, neg_neg]) w

private lemma exists_pos_lift_of_short {v : P.foldedIndices σ}
    (hv_pos : (b.evenTypeAFoldedBase σ hσ e he hrev).IsPos v)
    (hv_short : ∀ w, 2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w v) (m : ℕ)
    (hm : ∀ i : Fin n, ∃ p : TypeAIndex (2 * n), (typeAZeroSumBase K (2 * n)).IsPos p ∧
        #((typeAZeroSumRootPairing K (2 * n)).orbitIndices (typeAZeroSumRevAut K (2 * n)) p) = m ∧
        (typeAZeroSumRootPairing K (2 * n)).orbitSum (typeAZeroSumRevAut K (2 * n)) p =
          evenTypeABasisVec K n i) :
    ∃ j, b.IsPos j ∧ #(P.orbitIndices σ j) = m ∧ P.orbitSum σ j = (v : M) := by
  let P' := P.evenTypeAFoldedPairing b σ hσ e he hrev; set Φ := evenTypeAToZeroSumEquiv P b e he
  have hφ := autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev
  have hb_map : b.map Φ = typeAZeroSumBase K (2 * n) := TauCeti.map_equivOfCartanMatrixEq ..
  rcases (b.forall_two_dvd_pairingIn_evenTypeAFoldedPairing_iff σ hσ e he hrev Φ hφ).mp
      hv_short with ⟨i, hi | hneg⟩
  · obtain ⟨p, hp_pos, hp_card, hp_sum⟩ := hm i
    refine ⟨Φ.indexEquiv.symm p, (b.isPos_map_iff Φ _).mp (by simpa [hb_map] using hp_pos),
      ?_, Φ.weightEquiv.injective <| by simp [Φ.weightMap_orbitSum_of_autCongr hφ, hp_sum, hi]⟩
    have hcard := congrArg Finset.card (map_orbitIndices (σ := σ)
      (τ := typeAZeroSumRevAut K (2 * n)) Φ (Φ.indexEquiv_apply_of_autCongr_eq hφ)
      (Φ.indexEquiv.symm p))
    rw [Finset.card_map, _root_.Equiv.apply_symm_apply] at hcard; exact hcard.trans hp_card
  · obtain ⟨hp_pos, _, hp_sum⟩ := evenTypeAFixedShortLift_spec K n i
    exact absurd ((mem_posRoots P' _ _).mpr <| (b.isPos_evenTypeAFoldedBase_iff σ hσ e he hrev
      _).mpr ⟨Φ.indexEquiv.symm (evenTypeAFixedShortLift n i),
        (b.isPos_map_iff Φ _).mp (by simpa [hb_map] using hp_pos),
        (Φ.weightEquiv.injective <| by simp [Φ.weightMap_orbitSum_of_autCongr hφ, hp_sum,
          hneg]).trans ((b.evenTypeAOrbitSumRealization σ hσ e he hrev).coe_reflectionPerm_self
            v).symm⟩)
      (reflectionPerm_self_notMem_posRoots P' _ ((mem_posRoots P' _ v).mpr hv_pos))

/-- Every positive short folded root lifts to a `σ`-fixed positive root of `b`. -/
theorem Base.exists_fixed_pos_lift_evenTypeAFoldedBase {v : P.foldedIndices σ}
    (hv_pos : (b.evenTypeAFoldedBase σ hσ e he hrev).IsPos v)
    (hv_short : ∀ w, 2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w v) :
    ∃ j, b.IsPos j ∧ #(P.orbitIndices σ j) = 1 ∧ P.orbitSum σ j = (v : M) :=
  exists_pos_lift_of_short b σ hσ e he hrev hv_pos hv_short 1
    fun i ↦ ⟨evenTypeAFixedShortLift n i, evenTypeAFixedShortLift_spec K n i⟩

/-- Every positive short folded root lifts to a positive root of `b` of orbit size `2`. -/
theorem Base.exists_paired_pos_lift_evenTypeAFoldedBase {v : P.foldedIndices σ}
    (hv_pos : (b.evenTypeAFoldedBase σ hσ e he hrev).IsPos v)
    (hv_short : ∀ w, 2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w v) :
    ∃ j, b.IsPos j ∧ #(P.orbitIndices σ j) = 2 ∧ P.orbitSum σ j = (v : M) :=
  exists_pos_lift_of_short b σ hσ e he hrev hv_pos hv_short 2
    fun i ↦ ⟨evenTypeAPairedShortLift n i, evenTypeAPairedShortLift_spec K n i⟩

private lemma two_dvd_pairingIn_simpleIndex {k : Fin n} (hk : (k : ℕ) + 1 = n) :
    ∀ w : P.foldedIndices σ, 2 ∣ (P.evenTypeAFoldedPairing b σ hσ e he hrev).pairingIn ℤ w
      (b.evenTypeAFoldedSimpleIndex σ e k) :=
  two_dvd_pairingIn_of_weightMap_eq b σ hσ e he hrev (evenTypeAToZeroSumEquiv P b e he)
    (autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev) (by
      have h0 := orbitSum_typeAZeroSumRevAut_typeAZeroSumSimplePair K n k
      rw [dite_eq_right (by omega)] at h0
      simpa [Base.coe_evenTypeAFoldedSimpleIndex,
        (evenTypeAToZeroSumEquiv P b e he).weightMap_orbitSum_of_autCongr
          (autCongr_evenTypeAToZeroSumEquiv P b σ hσ e he hrev),
        indexEquiv_evenTypeAToZeroSumEquiv_support] using h0)

/-- The short simple folded root (`k + 1 = n`) lifts to a `σ`-fixed positive root of `b`. -/
theorem Base.exists_fixed_pos_lift_shortSimple_evenTypeAFoldedBase {k : Fin n}
    (hk : (k : ℕ) + 1 = n) :
    ∃ j, b.IsPos j ∧ #(P.orbitIndices σ j) = 1 ∧
      P.orbitSum σ j = (b.evenTypeAFoldedSimpleIndex σ e k : M) :=
  b.exists_fixed_pos_lift_evenTypeAFoldedBase σ hσ e he hrev
    ((b.evenTypeAFoldedBase σ hσ e he hrev).isPos_of_mem_support
      (b.evenTypeAFoldedSimpleIndex_mem_support σ hσ e he hrev k))
    (two_dvd_pairingIn_simpleIndex b σ hσ e he hrev hk)

/-- The short simple folded root (`k + 1 = n`) lifts to a positive root of `b` of orbit size `2`. -/
theorem Base.exists_paired_pos_lift_shortSimple_evenTypeAFoldedBase {k : Fin n}
    (hk : (k : ℕ) + 1 = n) :
    ∃ j, b.IsPos j ∧ #(P.orbitIndices σ j) = 2 ∧
      P.orbitSum σ j = (b.evenTypeAFoldedSimpleIndex σ e k : M) :=
  b.exists_paired_pos_lift_evenTypeAFoldedBase σ hσ e he hrev
    ((b.evenTypeAFoldedBase σ hσ e he hrev).isPos_of_mem_support
      (b.evenTypeAFoldedSimpleIndex_mem_support σ hσ e he hrev k))
    (two_dvd_pairingIn_simpleIndex b σ hσ e he hrev hk)

end Folding

section OrderedField

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
  (b : P.Base) (σ : P.Aut) {n : ℕ} (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
  (e : b.support ≃ Fin (2 * n))
  (he : ∀ i j, b.cartanMatrix i j = (DynkinType.A (2 * n)).cartanMatrix (e i) (e j))
  (hrev : ∀ i j : b.support, σ.indexEquiv i = j → e j = (e i).rev)

include hσ he hrev in
private lemma mem_chamber_evenTypeAFoldedPairing_iff {R : K → Prop}
    (hR : ∀ {a c : K}, 0 < a → (R (a * c) ↔ R c)) (x : LinearMap.fixedSubmodule σ.weightMap) :
    (∀ v ∈ (b.evenTypeAFoldedBase σ hσ e he hrev).support,
        R ((P.evenTypeAFoldedPairing b σ hσ e he hrev).coroot' v x)) ↔
      ∀ j ∈ b.support, R (P.coroot' j (x : M)) := by
  refine ⟨fun hx j hj ↦ ?_, fun hx v hv ↦ ?_⟩
  · obtain ⟨k, hkj⟩ := exists_fin_of_mem_support b σ hσ e hrev hj
    have hv := hx _ (b.evenTypeAFoldedSimpleIndex_mem_support σ hσ e he hrev k)
    rw [b.coroot'_evenTypeAFoldedPairing_simpleIndex σ hσ e he hrev,
      hR (by split_ifs <;> norm_num)] at hv
    rcases hkj with rfl | h <;> [exact hv;
      rwa [← LinearMap.mem_fixedSubmodule_iff.mp x.property, h, Hom.coroot'_weightMap] at hv]
  · obtain ⟨k, rfl⟩ := (b.mem_support_evenTypeAFoldedBase_iff_exists_fin σ hσ e he hrev v).mp hv
    rw [b.coroot'_evenTypeAFoldedPairing_simpleIndex σ hσ e he hrev, hR (by split_ifs <;> norm_num)]
    exact hx _ (e.symm ⟨k, by have := k.isLt; omega⟩).property

/-- `x` lies in the closed dominant chamber of `evenTypeAFoldedPairing` iff `(x : M)` does. -/
theorem Base.mem_dominantChamber_evenTypeAFoldedPairing_iff
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    x ∈ (P.evenTypeAFoldedPairing b σ hσ e he hrev).dominantChamber
        (b.evenTypeAFoldedBase σ hσ e he hrev) ↔ (x : M) ∈ P.dominantChamber b := by
  simpa only [mem_dominantChamber] using mem_chamber_evenTypeAFoldedPairing_iff b σ hσ e he hrev
    (fun hc ↦ mul_nonneg_iff_of_pos_left hc) x

/-- `x` lies in the open dominant chamber of `evenTypeAFoldedPairing` iff `(x : M)` does. -/
theorem Base.mem_openDominantChamber_evenTypeAFoldedPairing_iff
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    x ∈ (P.evenTypeAFoldedPairing b σ hσ e he hrev).openDominantChamber
        (b.evenTypeAFoldedBase σ hσ e he hrev) ↔ (x : M) ∈ P.openDominantChamber b := by
  simpa only [mem_openDominantChamber] using mem_chamber_evenTypeAFoldedPairing_iff b σ hσ e he hrev
    (fun hc ↦ mul_pos_iff_of_pos_left hc) x

end OrderedField

end RootPairing
