/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic
import TauCeti.Algebra.Group.Submonoid.Telescoping

/-!
# The Siegel base of the symplectic root datum

Boxer and Pilloni use the Borel subgroup of `Sp_{2m}` that lies in the opposite Siegel parabolic
and is upper triangular on each diagonal block. On the root datum
`TauCeti.Symplectic.diagonalRootDatum` of the diagonal torus, whose weights `eₐ` are indexed from
`a = 0` (their `e_{a+1}`), its positive roots are the compact roots `eᵢ - eⱼ` with `i < j` and the
noncompact roots `-eᵢ - eⱼ` with `i ≤ j`. This file builds that base,
`TauCeti.Symplectic.siegelRootBase`, as the image of the Bourbaki base
`TauCeti.Symplectic.diagonalRootBase` under the signed permutation `eₐ ↦ -e_{m-1-a}`. Its simple
roots are `eᵢ - e_{i+1}` and `-2e₀`; the first ones are the simple roots of the Siegel Levi
subgroup `GL_m` (`TauCeti.Symplectic.siegelLeviSet`), whose roots are the compact roots.

With `2ρ` the sum of the positive roots and `2ρ_nc` that of the noncompact ones:
* there are `m²` positive roots, `m (m - 1) / 2` compact and `m (m + 1) / 2` noncompact;
* `2ρ = -2 (e₀ + 2 e₁ + ⋯ + m e_{m-1})`, that is `ρ = (-1, -2, …, -m)`;
* `2ρ_nc = -(m + 1) (e₀ + ⋯ + e_{m-1})`, that is `ρ_nc = (-(m + 1) / 2, …, -(m + 1) / 2)`;
* a weight `k` is dominant exactly when `0 ≥ k₀ ≥ ⋯ ≥ k_{m-1}`, and dominant for the Levi
  subgroup exactly when `k₀ ≥ ⋯ ≥ k_{m-1}`.

The file treats `Sp_{2m}`; the central coordinate of the similitude group `GSp_{2m}` does not
appear.

## Main definitions

* `TauCeti.Symplectic.siegelFlip`: the signed permutation `eₐ ↦ -e_{m-1-a}`.
* `TauCeti.Symplectic.siegelRootBase`: the base of Boxer and Pilloni.
* `TauCeti.Symplectic.siegelLeviSet`: the simple roots `eᵢ - e_{i+1}` of the Siegel Levi subgroup.

## Main results

* `TauCeti.Symplectic.mem_siegelRootBase_support`: the simple roots.
* `TauCeti.Symplectic.siegelRootBase_isPos_iff`: a root is positive exactly when it pairs
  positively with the cocharacter `(-1, -2, …, -m)`.
* `TauCeti.Symplectic.posRoots_inter_leviRoots_siegelLeviSet` and
  `TauCeti.Symplectic.unipotentRoots_siegelLeviSet`: the compact and the noncompact positive
  roots.
* `TauCeti.Symplectic.ncard_posRoots_siegelRootBase`,
  `TauCeti.Symplectic.ncard_posRoots_inter_leviRoots_siegelLeviSet` and
  `TauCeti.Symplectic.ncard_unipotentRoots_siegelLeviSet`: their numbers.
* `TauCeti.Symplectic.twoWeylVector_siegelRootBase_apply` and
  `TauCeti.Symplectic.twoParabolicWeylVector_siegelLeviSet_apply`: the coordinates of `2ρ` and
  `2ρ_nc`.
* `TauCeti.Symplectic.mem_dominantChamber_siegelRootBase_iff` and
  `TauCeti.Symplectic.forall_mem_siegelLeviSet_coroot'_nonneg_iff`: the two dominance cones.
* The genus one and genus two cases, such as `TauCeti.Symplectic.posRoots_siegelRootBase_two`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §3.1, pp. 33–34.
-/

public section

namespace TauCeti.Symplectic

open GLSymplecticFin RootPairing

universe u

variable {m : ℕ}

noncomputable section

private theorem dotPairing_single_right (x : ULift.{u} (Fin m) →₀ ℤ) (a : ULift.{u} (Fin m)) :
    SplitTorus.dotPairing x (Pi.single a 1) = x a := by
  simp [Pi.single_apply, eq_comm]

/-! ### The base -/

/-- The signed permutation `eₐ ↦ -e_{m-1-a}` of the weights of the diagonal torus. It carries the
Bourbaki base to the Siegel base. -/
def siegelFlip (m : ℕ) : (diagonalRootDatum.{u} m).weylGroup :=
  diagonalWreathProductMulEquivWeylGroup m ⟨fun _ ↦ Equiv.swap false true, Fin.revPerm⟩

/-- The signed permutation `siegelFlip m` sends `n eₐ` to `-n e_{m-1-a}`. -/
@[simp]
theorem siegelFlip_smul_single (a : Fin m) (n : ℤ) :
    siegelFlip.{u} m • Finsupp.single (ULift.up a) n = Finsupp.single (ULift.up a.rev) (-n) := by
  rw [siegelFlip, diagonalWreathProductMulEquivWeylGroup_smul_single]
  simp

/-- **The Siegel base** of Boxer and Pilloni: its positive roots are `eᵢ - eⱼ` for `i < j` and
`-eᵢ - eⱼ` for `i ≤ j`. -/
def siegelRootBase (m : ℕ) : (diagonalRootDatum.{u} m).Base :=
  (diagonalRootBase m).map (siegelFlip.{u} m : (diagonalRootDatum.{u} m).Aut)

private theorem root_indexEquiv_siegelFlip (q : RootSubgroupIndex m) :
    (diagonalRootDatum.{u} m).root
        ((siegelFlip.{u} m : (diagonalRootDatum.{u} m).Aut).indexEquiv q) =
      siegelFlip.{u} m • (diagonalRootDatum.{u} m).root q :=
  RootPairing.Equiv.root_indexEquiv_eq_smul _ q _

private theorem indexEquiv_siegelFlip_difference {i j : Fin m} (hij : i ≠ j) :
    (siegelFlip.{u} m : (diagonalRootDatum.{u} m).Aut).indexEquiv (.difference i j hij) =
      .difference j.rev i.rev (by simpa using hij.symm) := by
  apply (diagonalRootDatum.{u} m).root.injective
  rw [root_indexEquiv_siegelFlip, diagonalRootDatum_root_difference, smul_sub,
    siegelFlip_smul_single, siegelFlip_smul_single, diagonalRootDatum_root_difference,
    Finsupp.single_neg, Finsupp.single_neg]
  abel

private theorem indexEquiv_siegelFlip_positiveLong (i : Fin m) :
    (siegelFlip.{u} m : (diagonalRootDatum.{u} m).Aut).indexEquiv (.positiveLong i) =
      .negativeLong i.rev := by
  apply (diagonalRootDatum.{u} m).root.injective
  rw [root_indexEquiv_siegelFlip, diagonalRootDatum_root_positiveLong,
    siegelFlip_smul_single, diagonalRootDatum_root_negativeLong, Finsupp.single_neg]

/-- **The simple roots of the Siegel base** are `eᵢ - e_{i+1}` and `-2e₀`. -/
theorem mem_siegelRootBase_support {p : RootSubgroupIndex m} :
    p ∈ (siegelRootBase.{u} m).support ↔
      (∃ (i : Fin m) (h : (i : ℕ) + 1 < m), p = .difference i ⟨i + 1, h⟩ (by simp [Fin.ext_iff]))
        ∨ ∃ h : 0 < m, p = .negativeLong ⟨0, h⟩ := by
  classical
  rw [siegelRootBase, Base.support_map_eq, Finset.mem_image]
  simp only [mem_diagonalRootBase_support, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : (i : ℕ) + 1 < m
    · rw [diagonalSimpleRootIndex_of_lt i h, indexEquiv_siegelFlip_difference]
      refine Or.inl ⟨⟨m - 2 - i, by omega⟩, by simp only; omega, ?_⟩
      simp only [RootSubgroupIndex.difference.injEq, Fin.ext_iff, Fin.val_rev]
      omega
    · rw [diagonalSimpleRootIndex_of_not_lt i h, indexEquiv_siegelFlip_positiveLong]
      refine Or.inr ⟨by omega, ?_⟩
      simp only [RootSubgroupIndex.negativeLong.injEq, Fin.ext_iff, Fin.val_rev]
      omega
  · rintro (⟨i, h, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨⟨m - 2 - i, by omega⟩, ?_⟩
      rw [diagonalSimpleRootIndex_of_lt _ (by simp only; omega), indexEquiv_siegelFlip_difference]
      simp only [RootSubgroupIndex.difference.injEq, Fin.ext_iff, Fin.val_rev]
      omega
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [diagonalSimpleRootIndex_of_not_lt _ (by simp only; omega),
        indexEquiv_siegelFlip_positiveLong]
      simp only [RootSubgroupIndex.negativeLong.injEq, Fin.ext_iff, Fin.val_rev]
      omega

/-- The root `eᵢ - e_{i+1}` is simple. -/
theorem difference_mem_siegelRootBase_support (i : Fin m) (h : (i : ℕ) + 1 < m) :
    RootSubgroupIndex.difference i ⟨i + 1, h⟩ (by simp [Fin.ext_iff]) ∈
      (siegelRootBase.{u} m).support :=
  mem_siegelRootBase_support.mpr (Or.inl ⟨i, h, rfl⟩)

/-! ### Positive roots -/

/-- The cocharacter `(-1, -2, …, -m)`, positive on exactly the positive roots of the Siegel
base. -/
def siegelRegularCocharacter (m : ℕ) : ULift.{u} (Fin m) → ℤ := fun a ↦ -((a.down : ℤ) + 1)

/-- The coordinate of `(-1, -2, …, -m)` at `eₐ` is `-(a + 1)`. -/
@[simp]
theorem siegelRegularCocharacter_apply (a : Fin m) :
    siegelRegularCocharacter.{u} m (ULift.up a) = -((a : ℤ) + 1) := by
  simp only [siegelRegularCocharacter]

/-- **A root is positive for the Siegel base** exactly when it pairs positively with the
cocharacter `(-1, -2, …, -m)`. -/
theorem siegelRootBase_isPos_iff (p : RootSubgroupIndex m) :
    (siegelRootBase.{u} m).IsPos p ↔
      0 < SplitTorus.dotPairing ((diagonalRootDatum.{u} m).root p)
        (siegelRegularCocharacter m) := by
  have h : ∀ q ∈ (siegelRootBase.{u} m).support,
      0 < (diagonalRootDatum.{u} m).root' q (siegelRegularCocharacter m) := fun q hq ↦ by
    rw [RootPairing.root', diagonalRootDatum_toLinearMap]
    rcases mem_siegelRootBase_support.mp hq with ⟨i, h, rfl⟩ | ⟨h, rfl⟩ <;> simp
  refine ⟨fun hp ↦ ?_, fun hp ↦ by_contra fun hn ↦ ?_⟩
  · simpa only [RootPairing.root', diagonalRootDatum_toLinearMap] using root'_pos_of_isPos h hp
  · have := root'_neg_of_not_isPos h hn
    simp only [RootPairing.root', diagonalRootDatum_toLinearMap] at this
    omega

/-- The root `eᵢ - eⱼ` is positive exactly when `i < j`. -/
@[simp]
theorem siegelRootBase_isPos_difference_iff {i j : Fin m} (hij : i ≠ j) :
    (siegelRootBase.{u} m).IsPos (.difference i j hij) ↔ i < j := by
  rw [siegelRootBase_isPos_iff, Fin.lt_def]
  simp

/-- The root `-2eᵢ` is positive. -/
@[simp]
theorem siegelRootBase_isPos_negativeLong (i : Fin m) :
    (siegelRootBase.{u} m).IsPos (.negativeLong i) := by
  rw [siegelRootBase_isPos_iff]
  simp
  omega

/-- The root `2eᵢ` is not positive. -/
@[simp]
theorem not_siegelRootBase_isPos_positiveLong (i : Fin m) :
    ¬(siegelRootBase.{u} m).IsPos (.positiveLong i) := by
  rw [siegelRootBase_isPos_iff]
  simp

/-- The root `-eᵢ - eⱼ` is positive. -/
@[simp]
theorem siegelRootBase_isPos_negativeSum {i j : Fin m} (hij : i < j) :
    (siegelRootBase.{u} m).IsPos (.negativeSum i j hij) := by
  rw [siegelRootBase_isPos_iff]
  simp
  omega

/-- The root `eᵢ + eⱼ` is not positive. -/
@[simp]
theorem not_siegelRootBase_isPos_positiveSum {i j : Fin m} (hij : i < j) :
    ¬(siegelRootBase.{u} m).IsPos (.positiveSum i j hij) := by
  rw [siegelRootBase_isPos_iff]
  simp
  omega

/-! ### The Siegel Levi subgroup -/

/-- The simple roots `eᵢ - e_{i+1}` of the Siegel Levi subgroup `GL_m`. -/
def siegelLeviSet (m : ℕ) : Set (siegelRootBase.{u} m).support :=
  {j | ∃ (i : Fin m) (h : (i : ℕ) + 1 < m),
    (j : RootSubgroupIndex m) = .difference i ⟨i + 1, h⟩ (by simp [Fin.ext_iff])}

/-- The simple roots of the Siegel Levi subgroup are the roots `eᵢ - e_{i+1}`. -/
theorem mem_siegelLeviSet {j : (siegelRootBase.{u} m).support} :
    j ∈ siegelLeviSet m ↔ ∃ (i : Fin m) (h : (i : ℕ) + 1 < m),
      (j : RootSubgroupIndex m) = .difference i ⟨i + 1, h⟩ (by simp [Fin.ext_iff]) :=
  Iff.rfl

/-- **The roots of the Siegel Levi subgroup** are the roots `eᵢ - eⱼ`. -/
theorem mem_leviRoots_siegelLeviSet_iff {p : RootSubgroupIndex m} :
    p ∈ leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m) ↔
      ∃ (i j : Fin m) (hij : i ≠ j), p = .difference i j hij := by
  rw [mem_leviRoots]
  constructor
  · intro hp
    have hle : Submodule.span ℤ ((diagonalRootDatum.{u} m).root ''
        (Subtype.val '' siegelLeviSet m)) ≤
          LinearMap.ker (Finsupp.degree : (ULift.{u} (Fin m) →₀ ℤ) →+ ℤ).toIntLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨⟨j, hj⟩, ⟨i, h, hji⟩, rfl⟩, rfl⟩
      simp only at hji
      simp [hji]
    have h0 := hle hp
    rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap] at h0
    cases p with
    | difference i j hij => exact ⟨i, j, hij, rfl⟩
    | positiveLong i => simp at h0
    | negativeLong i => simp at h0
    | positiveSum i j hij => simp at h0
    | negativeSum i j hij => simp at h0
  · rintro ⟨i, j, hij, rfl⟩
    have key : ∀ {a b : Fin m}, a ≤ b →
        Finsupp.single (ULift.up.{u} a) (1 : ℤ) - Finsupp.single (ULift.up b) 1 ∈
          Submodule.span ℤ ((diagonalRootDatum.{u} m).root ''
            (Subtype.val '' siegelLeviSet m)) := fun hab ↦
      sub_mem_of_consecutive_sub_mem_fin (s := (Submodule.span ℤ _).toAddSubmonoid)
        (fun a : Fin m ↦ Finsupp.single (ULift.up.{u} a) (1 : ℤ)) (fun a b hab ↦ by
          have h : (a : ℕ) + 1 < m := hab ▸ b.isLt
          obtain rfl : b = ⟨a + 1, h⟩ := Fin.ext hab.symm
          refine Submodule.subset_span ⟨_, ⟨⟨_, difference_mem_siegelRootBase_support a h⟩,
            ⟨a, h, rfl⟩, rfl⟩, ?_⟩
          rw [diagonalRootDatum_root_difference]) hab
    rw [diagonalRootDatum_root_difference]
    rcases le_total i j with h | h
    · exact key h
    · rw [← neg_sub]
      exact neg_mem (key h)

/-- **The compact positive roots** are the roots `eᵢ - eⱼ` with `i < j`. -/
theorem posRoots_inter_leviRoots_siegelLeviSet :
    posRoots _ (siegelRootBase.{u} m) ∩ leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m) =
      Set.range fun q : {q : Fin m × Fin m // q.1 < q.2} ↦
        RootSubgroupIndex.difference q.val.1 q.val.2 q.property.ne := by
  ext p
  simp only [Set.mem_inter_iff, mem_posRoots, mem_leviRoots_siegelLeviSet_iff, Set.mem_range]
  constructor
  · rintro ⟨hp, i, j, hij, rfl⟩
    exact ⟨⟨(i, j), (siegelRootBase_isPos_difference_iff hij).mp hp⟩, rfl⟩
  · rintro ⟨⟨⟨i, j⟩, h⟩, rfl⟩
    exact ⟨(siegelRootBase_isPos_difference_iff _).mpr h, i, j, _, rfl⟩

/-- **The noncompact positive roots** are the roots `-2eᵢ` and `-eᵢ - eⱼ` with `i < j`. -/
theorem unipotentRoots_siegelLeviSet :
    unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m) =
      Set.range RootSubgroupIndex.negativeLong ∪
        Set.range fun q : {q : Fin m × Fin m // q.1 < q.2} ↦
          RootSubgroupIndex.negativeSum q.val.1 q.val.2 q.property := by
  ext p
  rw [mem_unipotentRoots, mem_leviRoots_siegelLeviSet_iff]
  cases p with
  | positiveLong i => simp
  | negativeLong i => simp
  | difference i j hij => simpa using fun _ ↦ hij
  | positiveSum i j hij => simp
  | negativeSum i j hij => simpa using hij

/-! ### Counting the positive roots -/

/-- There are `2m²` roots. -/
theorem natCard_rootSubgroupIndex : Nat.card (RootSubgroupIndex m) = 2 * m ^ 2 := by
  rw [Nat.card_congr (RootSubgroupIndex.equivTypeCIndex m),
    show Nat.card (DynkinType.TypeCIndex m) = Nat.card (Fin m × Fin m × Bool) from rfl]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- There are `m²` positive roots. -/
theorem ncard_posRoots_siegelRootBase : (posRoots _ (siegelRootBase.{u} m)).ncard = m ^ 2 := by
  have := two_mul_ncard_posRoots (diagonalRootDatum.{u} m) (siegelRootBase m)
  rw [natCard_rootSubgroupIndex] at this
  omega

private theorem ncard_compact_eq :
    (posRoots _ (siegelRootBase.{u} m) ∩
        leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard =
      Nat.card {q : Fin m × Fin m // q.1 < q.2} := by
  rw [posRoots_inter_leviRoots_siegelLeviSet, Set.ncard_range_of_injective]
  rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ hq
  simp only [RootSubgroupIndex.difference.injEq] at hq
  simp [hq]

private theorem ncard_noncompact_eq :
    (unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard =
      m + Nat.card {q : Fin m × Fin m // q.1 < q.2} := by
  rw [unipotentRoots_siegelLeviSet, Set.ncard_union_eq, Set.ncard_range_of_injective,
    Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ hq
    simp only [RootSubgroupIndex.negativeSum.injEq] at hq
    simp [hq]
  · intro i j h
    simpa using h
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨q, hq⟩
    simp at hq

private theorem ncard_compact_add_ncard_noncompact :
    (posRoots _ (siegelRootBase.{u} m) ∩
        leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard +
      (unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard = m ^ 2 := by
  have h : unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m) =
      posRoots _ (siegelRootBase.{u} m) \ leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m) :=
    Set.ext fun _ ↦ by rw [mem_unipotentRoots, Set.mem_sdiff, mem_posRoots]
  rw [← ncard_posRoots_siegelRootBase.{u}, h]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _

private theorem two_mul_ncard_compact :
    2 * (posRoots _ (siegelRootBase.{u} m) ∩
        leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard = m * (m - 1) := by
  have h := ncard_compact_add_ncard_noncompact.{u} (m := m)
  rw [ncard_compact_eq, ncard_noncompact_eq, sq] at h
  rw [ncard_compact_eq, Nat.mul_sub_one]
  omega

private theorem two_mul_ncard_noncompact :
    2 * (unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard = m * (m + 1) := by
  have h := ncard_compact_add_ncard_noncompact.{u} (m := m)
  rw [ncard_compact_eq, ncard_noncompact_eq, sq] at h
  rw [ncard_noncompact_eq, Nat.mul_succ]
  omega

/-- There are `m (m - 1) / 2` compact positive roots. -/
theorem ncard_posRoots_inter_leviRoots_siegelLeviSet :
    (posRoots _ (siegelRootBase.{u} m) ∩
        leviRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard = m * (m - 1) / 2 := by
  rw [← two_mul_ncard_compact, Nat.mul_div_cancel_left _ two_pos]

/-- There are `m (m + 1) / 2` noncompact positive roots, the dimension of the Siegel space. -/
theorem ncard_unipotentRoots_siegelLeviSet :
    (unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard = m * (m + 1) / 2 := by
  rw [← two_mul_ncard_noncompact, Nat.mul_div_cancel_left _ two_pos]

/-! ### The Weyl vectors -/

private theorem coroot'_apply (p : RootSubgroupIndex m) (x : ULift.{u} (Fin m) →₀ ℤ) :
    (diagonalRootDatum.{u} m).coroot' p x =
      SplitTorus.dotPairing x ((diagonalRootDatum.{u} m).coroot p) := by
  rw [RootPairing.coroot', LinearMap.flip_apply, diagonalRootDatum_toLinearMap]

/-- **The Weyl vector**: the coordinate of `2ρ` at `eₐ` is `-2 (a + 1)`, so `ρ = (-1, …, -m)`. -/
theorem twoWeylVector_siegelRootBase_apply (a : Fin m) :
    twoWeylVector (diagonalRootDatum.{u} m) (siegelRootBase.{u} m) (ULift.up a) =
      -2 * ((a : ℤ) + 1) := by
  have hpair {p : RootSubgroupIndex m} (hp : p ∈ (siegelRootBase.{u} m).support) :=
    (coroot'_apply p _).symm.trans (coroot'_twoWeylVector _ (siegelRootBase.{u} m) hp)
  obtain ⟨a, ha⟩ := a
  induction a with
  | zero =>
    have h := hpair (mem_siegelRootBase_support.mpr (Or.inr ⟨ha, rfl⟩))
    rw [diagonalRootDatum_coroot_negativeLong, map_neg, dotPairing_single_right] at h
    push_cast
    linarith
  | succ k ih =>
    have h := hpair (difference_mem_siegelRootBase_support ⟨k, by omega⟩ ha)
    rw [diagonalRootDatum_coroot_difference, map_sub, dotPairing_single_right,
      dotPairing_single_right] at h
    have h' := ih (by omega)
    push_cast at h' ⊢
    linarith

/-- The Levi subgroup fixes `2ρ_nc`, so its coordinates are all equal. -/
private theorem twoParabolicWeylVector_siegelLeviSet_apply_eq (h0 : 0 < m) (b : ℕ) (hb : b < m) :
    twoParabolicWeylVector (diagonalRootDatum.{u} m) (siegelRootBase.{u} m) (siegelLeviSet m)
        (ULift.up ⟨b, hb⟩) =
      twoParabolicWeylVector (diagonalRootDatum.{u} m) (siegelRootBase.{u} m) (siegelLeviSet m)
        (ULift.up ⟨0, h0⟩) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    have hj : (⟨_, difference_mem_siegelRootBase_support ⟨k, by omega⟩ hb⟩ :
        (siegelRootBase.{u} m).support) ∈ siegelLeviSet m := ⟨⟨k, by omega⟩, hb, rfl⟩
    have hw := smul_twoParabolicWeylVector _ _ _
      ((weylCoxeterSystem _ (siegelRootBase.{u} m)).simple_mem_parabolic hj)
    rw [weylCoxeterSystem_simple] at hw
    have h := congr_arg (fun z ↦ z (ULift.up ⟨k, by omega⟩)) hw
    simp only [weylGroup.ofIdx_smul, Equiv.reflection_smul,
      diagonalRootDatum_reflection_difference_apply, Equiv.swap_apply_left] at h
    exact h

/-- **The noncompact Weyl vector**: every coordinate of `2ρ_nc` is `-(m + 1)`. -/
theorem twoParabolicWeylVector_siegelLeviSet_apply (a : Fin m) :
    twoParabolicWeylVector (diagonalRootDatum.{u} m) (siegelRootBase.{u} m) (siegelLeviSet m)
      (ULift.up a) = -((m : ℤ) + 1) := by
  have hcard : (unipotentRootsFinset _ (siegelRootBase.{u} m) (siegelLeviSet m)).card =
      (unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact congr_arg Set.ncard (Set.ext fun _ ↦ mem_unipotentRootsFinset)
  have hsum : Finsupp.degree
      (twoParabolicWeylVector _ (siegelRootBase.{u} m) (siegelLeviSet m)) =
        -2 * ((unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard : ℤ) := by
    rw [twoParabolicWeylVector_def, map_sum,
      Finset.sum_congr rfl (g := fun _ ↦ (-2 : ℤ)) fun p hp ↦ ?_, Finset.sum_const,
      nsmul_eq_mul, mul_comm, hcard]
    rw [mem_unipotentRootsFinset, unipotentRoots_siegelLeviSet] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨q, rfl⟩ <;> simp
  rw [Finsupp.degree_eq_sum, ← Fintype.sum_equiv Equiv.ulift.symm _ _ fun _ ↦ rfl,
    Finset.sum_congr rfl fun b _ ↦
      twoParabolicWeylVector_siegelLeviSet_apply_eq a.pos b.val b.isLt, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [twoParabolicWeylVector_siegelLeviSet_apply_eq a.pos a.val a.isLt]
  have h2 : (2 : ℤ) * ((unipotentRoots _ (siegelRootBase.{u} m) (siegelLeviSet m)).ncard : ℤ) =
      (m : ℤ) * (m + 1) := by exact_mod_cast two_mul_ncard_noncompact
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast a.pos.ne'
  refine mul_left_cancel₀ hm ?_
  linarith

/-! ### Dominant weights -/

private theorem antitone_fin_iff {f : Fin m → ℤ} :
    Antitone f ↔ ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), f ⟨i + 1, h⟩ ≤ f i := by
  obtain _ | n := m
  · exact iff_of_true (Subsingleton.antitone f) fun i ↦ i.elim0
  rw [Fin.antitone_iff_succ_le]
  exact ⟨fun hf i h ↦ hf ⟨i, by omega⟩, fun hf i ↦ hf i.castSucc (by simp)⟩

private theorem coroot'_difference_apply (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (x : ULift.{u} (Fin m) →₀ ℤ) :
    (diagonalRootDatum.{u} m).coroot' (.difference i ⟨i + 1, hi⟩ (by simp [Fin.ext_iff])) x =
      x (ULift.up i) - x (ULift.up ⟨i + 1, hi⟩) := by
  rw [coroot'_apply, diagonalRootDatum_coroot_difference, map_sub, dotPairing_single_right,
    dotPairing_single_right]

/-- **Dominant weights**: a weight `k` is dominant for the Siegel base exactly when
`0 ≥ k₀ ≥ k₁ ≥ ⋯ ≥ k_{m-1}`. -/
theorem mem_dominantChamber_siegelRootBase_iff {x : ULift.{u} (Fin m) →₀ ℤ} :
    x ∈ dominantChamber (diagonalRootDatum.{u} m) (siegelRootBase.{u} m) ↔
      Antitone (fun a : Fin m ↦ x (ULift.up a)) ∧ ∀ a : Fin m, x (ULift.up a) ≤ 0 := by
  have hlong (i : Fin m) : (diagonalRootDatum.{u} m).coroot' (.negativeLong i) x = -x (.up i) := by
    rw [coroot'_apply, diagonalRootDatum_coroot_negativeLong, map_neg, dotPairing_single_right]
  rw [mem_dominantChamber]
  simp only [mem_siegelRootBase_support]
  constructor
  · intro h
    have hanti : Antitone fun a : Fin m ↦ x (ULift.up a) := antitone_fin_iff.mpr fun i hi ↦ by
      have := h _ (Or.inl ⟨i, hi, rfl⟩)
      rw [coroot'_difference_apply] at this
      linarith
    refine ⟨hanti, fun a ↦ ?_⟩
    have h0 := h _ (Or.inr ⟨a.pos, rfl⟩)
    rw [hlong] at h0
    linarith [hanti (Fin.le_def.mpr (Nat.zero_le a) : (⟨0, a.pos⟩ : Fin m) ≤ a)]
  · rintro ⟨hanti, hnonpos⟩ p (⟨i, hi, rfl⟩ | ⟨h, rfl⟩)
    · rw [coroot'_difference_apply]
      linarith [antitone_fin_iff.mp hanti i hi]
    · rw [hlong]
      linarith [hnonpos ⟨0, h⟩]

/-- **Weights dominant for the Levi subgroup** are those with `k₀ ≥ k₁ ≥ ⋯ ≥ k_{m-1}`. -/
theorem forall_mem_siegelLeviSet_coroot'_nonneg_iff {x : ULift.{u} (Fin m) →₀ ℤ} :
    (∀ j ∈ siegelLeviSet m, 0 ≤ (diagonalRootDatum.{u} m).coroot' j x) ↔
      Antitone (fun a : Fin m ↦ x (ULift.up a)) := by
  constructor
  · intro h
    refine antitone_fin_iff.mpr fun i hi ↦ ?_
    have := h ⟨_, difference_mem_siegelRootBase_support i hi⟩ ⟨i, hi, rfl⟩
    rw [coroot'_difference_apply] at this
    linarith
  · rintro h j ⟨i, hi, hj⟩
    rw [hj, coroot'_difference_apply]
    linarith [antitone_fin_iff.mp h i hi]

/-! ### Genus one and two -/

/-- **Genus one**: there is no compact root. -/
theorem posRoots_inter_leviRoots_siegelLeviSet_one :
    posRoots _ (siegelRootBase.{u} 1) ∩ leviRoots _ (siegelRootBase.{u} 1) (siegelLeviSet 1) =
      ∅ := by
  rw [posRoots_inter_leviRoots_siegelLeviSet, Set.range_eq_empty_iff]
  exact ⟨fun q ↦ lt_irrefl q.val.1 (Subsingleton.elim q.val.2 q.val.1 ▸ q.property)⟩

/-- **Genus one**: the only positive root, `-2e₀`, is noncompact. -/
theorem unipotentRoots_siegelLeviSet_one :
    unipotentRoots _ (siegelRootBase.{u} 1) (siegelLeviSet 1) = {.negativeLong 0} := by
  have : IsEmpty {q : Fin 1 × Fin 1 // q.1 < q.2} :=
    ⟨fun q ↦ lt_irrefl q.val.1 (Subsingleton.elim q.val.2 q.val.1 ▸ q.property)⟩
  rw [unipotentRoots_siegelLeviSet, Set.range_unique, Set.range_eq_empty, Set.union_empty]
  rfl

/-- **Genus one**: `2ρ = -2e₀`. -/
theorem twoWeylVector_siegelRootBase_one :
    twoWeylVector _ (siegelRootBase.{u} 1) = Finsupp.single (ULift.up 0) (-2) := by
  refine Finsupp.ext fun ⟨a⟩ ↦ ?_
  rw [twoWeylVector_siegelRootBase_apply, Subsingleton.elim a 0]
  simp

/-- **Genus one**: `2ρ_nc = -2e₀`. -/
theorem twoParabolicWeylVector_siegelLeviSet_one :
    twoParabolicWeylVector _ (siegelRootBase.{u} 1) (siegelLeviSet 1) =
      Finsupp.single (ULift.up 0) (-2) := by
  refine Finsupp.ext fun ⟨a⟩ ↦ ?_
  rw [twoParabolicWeylVector_siegelLeviSet_apply, Subsingleton.elim a 0]
  simp

/-- **Genus one**: `k e₀` is dominant exactly when `k ≤ 0`. -/
theorem mem_dominantChamber_siegelRootBase_one_iff {x : ULift.{u} (Fin 1) →₀ ℤ} :
    x ∈ dominantChamber _ (siegelRootBase.{u} 1) ↔ x (ULift.up 0) ≤ 0 := by
  rw [mem_dominantChamber_siegelRootBase_iff, Fin.forall_fin_one]
  exact and_iff_right (Subsingleton.antitone _)

/-- **Genus one**: every weight is dominant for the Levi subgroup. -/
theorem coroot'_nonneg_of_mem_siegelLeviSet_one (x : ULift.{u} (Fin 1) →₀ ℤ)
    {j : (siegelRootBase.{u} 1).support} (hj : j ∈ siegelLeviSet 1) :
    0 ≤ (diagonalRootDatum.{u} 1).coroot' j x :=
  forall_mem_siegelLeviSet_coroot'_nonneg_iff.mpr (Subsingleton.antitone _) j hj

/-- **Genus two**: the positive roots are `e₀ - e₁`, `-2e₀`, `-e₀ - e₁` and `-2e₁`. -/
theorem posRoots_siegelRootBase_two :
    posRoots _ (siegelRootBase.{u} 2) = {.difference 0 1 (by decide), .negativeLong 0,
      .negativeSum 0 1 (by decide), .negativeLong 1} := by
  ext p
  rw [mem_posRoots]
  cases p with
  | positiveLong i => simp
  | negativeLong i => fin_cases i <;> simp
  | difference i j hij => revert hij; fin_cases i <;> fin_cases j <;> simp
  | positiveSum i j hij => simp
  | negativeSum i j hij => revert hij; fin_cases i <;> fin_cases j <;> simp

/-- **Genus two**: the simple roots are `e₀ - e₁` and `-2e₀`. -/
theorem coe_siegelRootBase_two_support :
    ((siegelRootBase.{u} 2).support : Set (RootSubgroupIndex 2)) =
      {.difference 0 1 (by decide), .negativeLong 0} := by
  ext p
  rw [Finset.mem_coe, mem_siegelRootBase_support]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain rfl : i = 0 := Fin.ext (by omega)
      exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, by decide, rfl⟩
    · exact Or.inr ⟨by decide, rfl⟩

/-- **Genus two**: `2ρ = -2e₀ - 4e₁`. -/
theorem twoWeylVector_siegelRootBase_two :
    twoWeylVector _ (siegelRootBase.{u} 2) =
      Finsupp.single (ULift.up 0) (-2) + Finsupp.single (ULift.up 1) (-4) := by
  ext ⟨a⟩
  fin_cases a <;> simp [twoWeylVector_siegelRootBase_apply]

/-- **Genus two**: `2ρ_nc = -3e₀ - 3e₁`. -/
theorem twoParabolicWeylVector_siegelLeviSet_two :
    twoParabolicWeylVector _ (siegelRootBase.{u} 2) (siegelLeviSet 2) =
      Finsupp.single (ULift.up 0) (-3) + Finsupp.single (ULift.up 1) (-3) := by
  ext ⟨a⟩
  fin_cases a <;> simp [twoParabolicWeylVector_siegelLeviSet_apply]

/-- **Genus two**: `k₀ e₀ + k₁ e₁` is dominant exactly when `0 ≥ k₀ ≥ k₁`. -/
theorem mem_dominantChamber_siegelRootBase_two_iff {x : ULift.{u} (Fin 2) →₀ ℤ} :
    x ∈ dominantChamber _ (siegelRootBase.{u} 2) ↔
      x (ULift.up 1) ≤ x (ULift.up 0) ∧ x (ULift.up 0) ≤ 0 := by
  simp only [mem_dominantChamber_siegelRootBase_iff, Fin.antitone_iff_succ_le, Fin.forall_fin_one,
    Fin.forall_fin_two, Fin.succ_zero_eq_one, Fin.castSucc_zero]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1.trans h.2⟩⟩

end

end TauCeti.Symplectic
