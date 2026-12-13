/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.NumberTheory.HigherColeman.Weight
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Dominance

/-!
# Small-slope regions of higher Coleman theory

In higher Coleman theory the slope of a finite-slope eigenclass is the valuation `λ` of its torus
eigencharacter, a vector in the real weight space, and slopes are compared in the order of the
cone of nonnegative combinations of the simple roots (`RootPairing.rootConeLE`); comparable slopes
have the same central component. For a bundle weight `κ` the classicality theorems of Boxer and
Pilloni require the slope to avoid an explicit region attached to each stratum `w ∈ ^MW` that is
*incompatible* with `κ`, that is, outside the set `C_κ^±` of `TauCeti.plusCompatibleStrata` and
`TauCeti.minusCompatibleStrata`. For the `+` supports, with `2ρ_nc` the sum of the unipotent roots
of the parabolic:

* the **small-slope region** (`TauCeti.plusSmallSlopeRegion`) consists of the `λ` with
  `λ ≥ A_w = w⁻¹ w₀,M (κ + ρ) + ρ` false for every incompatible `w`;
* the **strongly small-slope region** (`TauCeti.plusStronglySmallSlopeRegion`) consists of the `λ`
  for which, for every incompatible `w`, at least one of `λ ≥ a_w` and `λ ≥ a_w + w⁻¹ 2ρ_nc`
  fails, where `a_w = w⁻¹ w₀,M κ`.

For the `-` supports one uses `B_w = w⁻¹ (κ + ρ) - ρ` and `b_w = w⁻¹ κ` and reverses the
inequalities (`TauCeti.minusSmallSlopeRegion`, `TauCeti.minusStronglySmallSlopeRegion`). Each
region is a finite conjunction of negated cone inequalities: the negation of `λ ≥ A_w` is logical
negation, not a strict inequality in coordinates, and the two lower bounds `a_w` and
`a_w + w⁻¹ 2ρ_nc` are kept separate rather than replaced by a maximum.

The main results are:

* **The strongly small-slope region lies in the small-slope region**
  (`TauCeti.plusStronglySmallSlopeRegion_subset_plusSmallSlopeRegion`,
  `TauCeti.minusStronglySmallSlopeRegion_subset_minusSmallSlopeRegion`). This is a root-cone
  comparison: since `w₀,M ρ = 2ρ_nc - ρ`,
  `A_w - a_w = ρ + w⁻¹ w₀,M ρ` and `A_w - (a_w + w⁻¹ 2ρ_nc) = ρ - w⁻¹ ρ`,
  and `ρ ± u ρ` is a sum of positive roots for every `u` in the Weyl group
  (`TauCeti.rootLE_smul_weylVector`, `TauCeti.rootLE_neg_smul_weylVector`). So `λ ≥ A_w` forces
  both `λ ≥ a_w` and `λ ≥ a_w + w⁻¹ 2ρ_nc`.
* **Serre duality exchanges the two kinds of support up to the sign of the slope**: the `+` regions
  of the Serre dual weight `κ^∨` are the negatives of the `-` regions of `κ`, and conversely
  (`TauCeti.plusSmallSlopeRegion_serreDualWeight`,
  `TauCeti.plusStronglySmallSlopeRegion_serreDualWeight` and their `-` counterparts).
* The `+` regions are closed downwards and the `-` regions upwards in cone dominance
  (`TauCeti.mem_plusSmallSlopeRegion_of_rootConeLE` and its companions).

As for `TauCeti.plusCompatibleStrata`, the regions are stated on the weight space `M` of an
abstract root datum, with the parabolic encoded by its set `J` of simple roots and `w₀,M` given as
an element `w₀` of the Weyl group; the theorems that need `w₀` to be the longest element of
`W_M` assume it explicitly.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.9, Definitions 5.11.2 and 5.11.14.
-/

public section

namespace TauCeti

open RootPairing Pointwise

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)
  [Invertible (2 : R)] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic]
  [P.IsReduced] (J : Set b.support)

/-! ### The regions -/

/-- The **small-slope region** for cohomology with the `+` supports: the slopes `λ` such that
`λ ≥ A_w = w⁻¹ w₀,M (κ + ρ) + ρ` fails in cone dominance for every stratum `w ∈ ^MW` incompatible
with `κ`, that is, not in `C_κ⁺`. Here `^MW` is the set of minimal representatives `w` of the
cosets `W_M w` of the Weyl group of the Levi subgroup of `J`. -/
def plusSmallSlopeRegion (w₀ : P.weylGroup) (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ plusCompatibleStrata P b J w₀ κ →
      ¬ P.rootConeLE b ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) s}

/-- The **strongly small-slope region** for cohomology with the `+` supports: the slopes `λ` such
that, for every stratum `w ∈ ^MW` incompatible with `κ`, at least one of the cone inequalities
`λ ≥ a_w` and `λ ≥ a_w + w⁻¹ 2ρ_nc` fails, where `a_w = w⁻¹ w₀,M κ`. -/
def plusStronglySmallSlopeRegion (w₀ : P.weylGroup) (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ plusCompatibleStrata P b J w₀ κ →
      ¬ (P.rootConeLE b ((w⁻¹ * w₀) • κ) s ∧
        P.rootConeLE b ((w⁻¹ * w₀) • κ + w⁻¹ • twoParabolicWeylVector P b J) s)}

/-- The **small-slope region** for cohomology with the `-` supports: the slopes `λ` such that
`λ ≤ B_w = w⁻¹ (κ + ρ) - ρ` fails in cone dominance for every stratum `w ∈ ^MW` incompatible with
`κ`, that is, not in `C_κ⁻`. -/
def minusSmallSlopeRegion (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ minusCompatibleStrata P b J κ →
      ¬ P.rootConeLE b s (w⁻¹ • (κ + weylVector P b) - weylVector P b)}

/-- The **strongly small-slope region** for cohomology with the `-` supports: the slopes `λ` such
that, for every stratum `w ∈ ^MW` incompatible with `κ`, at least one of the cone inequalities
`λ ≤ b_w` and `λ ≤ b_w + w⁻¹ 2ρ_nc` fails, where `b_w = w⁻¹ κ`. -/
def minusStronglySmallSlopeRegion (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ minusCompatibleStrata P b J κ →
      ¬ (P.rootConeLE b s (w⁻¹ • κ) ∧
        P.rootConeLE b s (w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J))}

variable {P b J} {w₀ : P.weylGroup} {κ s t : M}

@[simp]
lemma mem_plusSmallSlopeRegion :
    s ∈ plusSmallSlopeRegion P b J w₀ κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ plusCompatibleStrata P b J w₀ κ →
          ¬ P.rootConeLE b ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) s :=
  Iff.rfl

@[simp]
lemma mem_plusStronglySmallSlopeRegion :
    s ∈ plusStronglySmallSlopeRegion P b J w₀ κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ plusCompatibleStrata P b J w₀ κ →
          ¬ (P.rootConeLE b ((w⁻¹ * w₀) • κ) s ∧
            P.rootConeLE b ((w⁻¹ * w₀) • κ + w⁻¹ • twoParabolicWeylVector P b J) s) :=
  Iff.rfl

@[simp]
lemma mem_minusSmallSlopeRegion :
    s ∈ minusSmallSlopeRegion P b J κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ minusCompatibleStrata P b J κ →
          ¬ P.rootConeLE b s (w⁻¹ • (κ + weylVector P b) - weylVector P b) :=
  Iff.rfl

@[simp]
lemma mem_minusStronglySmallSlopeRegion :
    s ∈ minusStronglySmallSlopeRegion P b J κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ minusCompatibleStrata P b J κ →
          ¬ (P.rootConeLE b s (w⁻¹ • κ) ∧
            P.rootConeLE b s (w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J)) :=
  Iff.rfl

/-! ### Small slopes stay small -/

/-- A slope below a slope of the `+` small-slope region lies in it. -/
theorem mem_plusSmallSlopeRegion_of_rootConeLE (hs : s ∈ plusSmallSlopeRegion P b J w₀ κ)
    (h : P.rootConeLE b t s) : t ∈ plusSmallSlopeRegion P b J w₀ κ :=
  fun w hw hwC hA ↦ hs w hw hwC (P.rootConeLE_trans b hA h)

/-- A slope below a slope of the `+` strongly small-slope region lies in it. -/
theorem mem_plusStronglySmallSlopeRegion_of_rootConeLE
    (hs : s ∈ plusStronglySmallSlopeRegion P b J w₀ κ) (h : P.rootConeLE b t s) :
    t ∈ plusStronglySmallSlopeRegion P b J w₀ κ :=
  fun w hw hwC ha ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b ha.1 h, P.rootConeLE_trans b ha.2 h⟩

/-- A slope above a slope of the `-` small-slope region lies in it. -/
theorem mem_minusSmallSlopeRegion_of_rootConeLE (hs : s ∈ minusSmallSlopeRegion P b J κ)
    (h : P.rootConeLE b s t) : t ∈ minusSmallSlopeRegion P b J κ :=
  fun w hw hwC hB ↦ hs w hw hwC (P.rootConeLE_trans b h hB)

/-- A slope above a slope of the `-` strongly small-slope region lies in it. -/
theorem mem_minusStronglySmallSlopeRegion_of_rootConeLE
    (hs : s ∈ minusStronglySmallSlopeRegion P b J κ) (h : P.rootConeLE b s t) :
    t ∈ minusStronglySmallSlopeRegion P b J κ :=
  fun w hw hwC hb ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b h hb.1, P.rootConeLE_trans b h hb.2⟩

/-! ### The strongly small-slope regions lie in the small-slope regions -/

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

omit [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced] in
/-- `a_w ≤ A_w`, since `A_w - a_w = ρ + w⁻¹ w₀,M ρ`. -/
private lemma rootLE_smul_add_weylVector (w : P.weylGroup) :
    P.rootLE b ((w⁻¹ * w₀) • κ) ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) := by
  rw [rootLE_iff_sub_mem_posRootCone, smul_add,
    show (w⁻¹ * w₀) • κ + (w⁻¹ * w₀) • weylVector P b + weylVector P b - (w⁻¹ * w₀) • κ =
      weylVector P b - -((w⁻¹ * w₀) • weylVector P b) by abel]
  exact (P.rootLE_iff_sub_mem_posRootCone b).mp (rootLE_neg_smul_weylVector P b _)

include hw₀ hmax in
/-- `a_w + w⁻¹ 2ρ_nc ≤ A_w`, since `A_w - (a_w + w⁻¹ 2ρ_nc) = ρ - w⁻¹ ρ`. -/
private lemma rootLE_smul_add_twoParabolicWeylVector (w : P.weylGroup) :
    P.rootLE b ((w⁻¹ * w₀) • κ + w⁻¹ • twoParabolicWeylVector P b J)
      ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) := by
  rw [rootLE_iff_sub_mem_posRootCone, smul_add, mul_smul, mul_smul,
    smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax, smul_sub,
    show w⁻¹ • w₀ • κ + (w⁻¹ • twoParabolicWeylVector P b J - w⁻¹ • weylVector P b) +
        weylVector P b - (w⁻¹ • w₀ • κ + w⁻¹ • twoParabolicWeylVector P b J) =
      weylVector P b - w⁻¹ • weylVector P b by abel]
  exact (P.rootLE_iff_sub_mem_posRootCone b).mp (rootLE_smul_weylVector P b _)

omit [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced] in
/-- `B_w ≤ b_w`, since `b_w - B_w = ρ - w⁻¹ ρ`. -/
private lemma rootLE_smul_sub_weylVector (w : P.weylGroup) :
    P.rootLE b (w⁻¹ • (κ + weylVector P b) - weylVector P b) (w⁻¹ • κ) := by
  rw [rootLE_iff_sub_mem_posRootCone, smul_add,
    show w⁻¹ • κ - (w⁻¹ • κ + w⁻¹ • weylVector P b - weylVector P b) =
      weylVector P b - w⁻¹ • weylVector P b by abel]
  exact (P.rootLE_iff_sub_mem_posRootCone b).mp (rootLE_smul_weylVector P b _)

include hw₀ hmax in
/-- `B_w ≤ b_w + w⁻¹ 2ρ_nc`, since `b_w + w⁻¹ 2ρ_nc - B_w = ρ + w⁻¹ w₀,M ρ`. -/
private lemma rootLE_smul_sub_weylVector_add (w : P.weylGroup) :
    P.rootLE b (w⁻¹ • (κ + weylVector P b) - weylVector P b)
      (w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J) := by
  have h : twoParabolicWeylVector P b J = w₀ • weylVector P b + weylVector P b := by
    rw [smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax, sub_add_cancel]
  rw [rootLE_iff_sub_mem_posRootCone, h, smul_add, smul_add, ← mul_smul,
    show w⁻¹ • κ + ((w⁻¹ * w₀) • weylVector P b + w⁻¹ • weylVector P b) -
        (w⁻¹ • κ + w⁻¹ • weylVector P b - weylVector P b) =
      weylVector P b - -((w⁻¹ * w₀) • weylVector P b) by abel]
  exact (P.rootLE_iff_sub_mem_posRootCone b).mp (rootLE_neg_smul_weylVector P b _)

include hw₀ hmax in
/-- **The `+` strongly small-slope region lies in the `+` small-slope region**: `λ ≥ A_w` forces
both `λ ≥ a_w` and `λ ≥ a_w + w⁻¹ 2ρ_nc`. -/
theorem plusStronglySmallSlopeRegion_subset_plusSmallSlopeRegion :
    plusStronglySmallSlopeRegion P b J w₀ κ ⊆ plusSmallSlopeRegion P b J w₀ κ :=
  fun _ hs w hw hwC hA ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b (P.rootConeLE_of_rootLE b (rootLE_smul_add_weylVector w)) hA,
      P.rootConeLE_trans b
        (P.rootConeLE_of_rootLE b (rootLE_smul_add_twoParabolicWeylVector hw₀ hmax w)) hA⟩

include hw₀ hmax in
/-- **The `-` strongly small-slope region lies in the `-` small-slope region**: `λ ≤ B_w` forces
both `λ ≤ b_w` and `λ ≤ b_w + w⁻¹ 2ρ_nc`. The statement does not involve `w₀`: the hypotheses
only ask that the Levi Weyl group `W_M` have a longest element. -/
theorem minusStronglySmallSlopeRegion_subset_minusSmallSlopeRegion :
    minusStronglySmallSlopeRegion P b J κ ⊆ minusSmallSlopeRegion P b J κ :=
  fun _ hs w hw hwC hB ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b hB (P.rootConeLE_of_rootLE b (rootLE_smul_sub_weylVector w)),
      P.rootConeLE_trans b hB
        (P.rootConeLE_of_rootLE b (rootLE_smul_sub_weylVector_add hw₀ hmax w))⟩

/-! ### Serre duality -/

include hw₀ hmax in
/-- **Serre duality on the small-slope regions**: the `+` small-slope region of `κ^∨` is the
negative of the `-` small-slope region of `κ`, since `A_w(κ^∨) = -B_w(κ)`. -/
theorem plusSmallSlopeRegion_serreDualWeight (κ : M) :
    plusSmallSlopeRegion P b J w₀ (serreDualWeight P b J w₀ κ) =
      -minusSmallSlopeRegion P b J κ := by
  ext s
  simp only [mem_plusSmallSlopeRegion, plusCompatibleStrata_serreDualWeight hw₀ hmax,
    Set.mem_neg, mem_minusSmallSlopeRegion]
  refine forall₃_congr fun w _ _ ↦ not_congr ?_
  rw [serreDualWeight_add_weylVector hw₀ hmax, smul_neg, smul_smul, mul_assoc,
    (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax, mul_one,
    ← P.rootConeLE_neg_iff b _ (-s), neg_neg, neg_sub, neg_add_eq_sub]

include hw₀ hmax in
/-- **Serre duality on the strongly small-slope regions**: the `+` strongly small-slope region of
`κ^∨` is the negative of the `-` strongly small-slope region of `κ`, since
`a_w(κ^∨) = -(b_w(κ) + w⁻¹ 2ρ_nc)` and `a_w(κ^∨) + w⁻¹ 2ρ_nc = -b_w(κ)`. -/
theorem plusStronglySmallSlopeRegion_serreDualWeight (κ : M) :
    plusStronglySmallSlopeRegion P b J w₀ (serreDualWeight P b J w₀ κ) =
      -minusStronglySmallSlopeRegion P b J κ := by
  ext s
  simp only [mem_plusStronglySmallSlopeRegion, plusCompatibleStrata_serreDualWeight hw₀ hmax,
    Set.mem_neg, mem_minusStronglySmallSlopeRegion]
  refine forall₃_congr fun w _ _ ↦ not_congr ?_
  have ha : (w⁻¹ * w₀) • serreDualWeight P b J w₀ κ =
      -(w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J) := by
    rw [serreDualWeight_def, smul_sub, smul_neg, smul_smul, mul_assoc,
      (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax, mul_one, mul_smul,
      smul_twoParabolicWeylVector P b J hw₀]
    abel
  rw [ha, show -(w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J) +
      w⁻¹ • twoParabolicWeylVector P b J = -(w⁻¹ • κ) by abel,
    ← P.rootConeLE_neg_iff b (w⁻¹ • κ) (-s),
    ← P.rootConeLE_neg_iff b _ (-s), neg_neg, and_comm]

include hw₀ hmax in
/-- **Serre duality on the small-slope regions**: the `-` small-slope region of `κ^∨` is the
negative of the `+` small-slope region of `κ`. -/
theorem minusSmallSlopeRegion_serreDualWeight (κ : M) :
    minusSmallSlopeRegion P b J (serreDualWeight P b J w₀ κ) =
      -plusSmallSlopeRegion P b J w₀ κ := by
  have h := plusSmallSlopeRegion_serreDualWeight hw₀ hmax (serreDualWeight P b J w₀ κ)
  rw [serreDualWeight_serreDualWeight hw₀
    ((weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax)] at h
  rw [h, neg_neg]

include hw₀ hmax in
/-- **Serre duality on the strongly small-slope regions**: the `-` strongly small-slope region of
`κ^∨` is the negative of the `+` strongly small-slope region of `κ`. -/
theorem minusStronglySmallSlopeRegion_serreDualWeight (κ : M) :
    minusStronglySmallSlopeRegion P b J (serreDualWeight P b J w₀ κ) =
      -plusStronglySmallSlopeRegion P b J w₀ κ := by
  have h := plusStronglySmallSlopeRegion_serreDualWeight hw₀ hmax (serreDualWeight P b J w₀ κ)
  rw [serreDualWeight_serreDualWeight hw₀
    ((weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax)] at h
  rw [h, neg_neg]

end TauCeti
