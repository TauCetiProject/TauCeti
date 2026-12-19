/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Indices of simultaneous nonzero-vector stabilizers

If simultaneous reduction can carry a specified tuple of nonzero vectors to every such tuple,
the index of its stabilizer is the product of the nonzero-vector counts at the individual places.
For finite residue fields the index is used to compare the Haar volumes of a compact group and
its open subgroup cut out by the point stabilizer conditions at split places.

## Provenance

The index formula and the power bound are adapted from `New.Filling.index_comap_vectorFixer`
and the `h_pow_le` argument in `New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq`,
respectively, in
[FixedLines.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/FixedLines.lean)
of `grh-lean` (at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC). The surjective division-ring forms are new.
-/

public section

open Matrix MulAction

namespace MonoidHom

variable {G ι : Type*} [Group G] [Fintype ι] {n R : ι → Type*}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Semiring (R i)]

/-- Suppose the orbit of a specified tuple of nonzero vectors under `ρ` contains every such tuple.
The subgroup fixing the vectors (not just their lines) has index the product of the `Nat.card`s
of the nonzero-vector types. The index is zero if any of these types is infinite. Over division
rings, surjectivity of `ρ` suffices; see
`index_comap_pi_stabilizer_generalLinearGroup_of_surjective`. -/
theorem index_comap_pi_stabilizer_generalLinearGroup
    (ρ : G →* (∀ i, GL (n i) (R i))) {v : ∀ i, n i → R i} (hv : ∀ i, v i ≠ 0)
    (horbit : ∀ w : (∀ i, n i → R i), (∀ i, w i ≠ 0) → ∃ g : G, ∀ i, ρ g i • v i = w i) :
    ((Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (R i)) (v i)).comap ρ).index =
      ∏ i, (Nat.card (R i) ^ Nat.card (n i) - 1) := by
  let W := ∀ i, Units.nonZeroSubMul (Matrix (n i) (n i) (R i)) (n i → R i)
  let : MulAction G W := MulAction.compHom W ρ
  let x : W := fun i ↦ ⟨v i, Units.mem_nonZeroSubMul.2 (hv i)⟩
  -- The action of `g` through `compHom`, the `Pi` action and the subtype action of
  -- `Units.nonZeroSubMul` is, by definition, the action of `ρ g i` in each coordinate.
  have hsmul (g : G) (y : W) (i : ι) : ((g • y) i : n i → R i) = ρ g i • (y i : n i → R i) :=
    rfl
  have hstab : stabilizer G x =
      (Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (R i)) (v i)).comap ρ := by
    ext g
    simp only [mem_stabilizer_iff, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i ↦ (hsmul g x i).symm.trans (congrArg Subtype.val (congrFun h i)),
      fun h ↦ funext fun i ↦ Subtype.ext ((hsmul g x i).trans (h i))⟩
  have : IsPretransitive G W := (isPretransitive_iff_orbit_eq_univ (G := G) x).2 <|
    Set.eq_univ_of_forall fun w ↦ by
      obtain ⟨g, hg⟩ := horbit (fun i ↦ w i) (fun i ↦ Units.mem_nonZeroSubMul.1 (w i).property)
      exact mem_orbit_iff.mpr ⟨g, funext fun i ↦ Subtype.ext ((hsmul g x i).trans (hg i))⟩
  rw [← hstab, index_stabilizer_of_transitive, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Units.natCard_nonZeroSubMul, Nat.card_fun]

/-- Over finite semirings, for a tuple of nonzero vectors whose orbit under `ρ` contains all such
tuples, the simultaneous point stabilizer index is at least the product of the residue sizes
raised to the prescribed exponents, provided each exponent is strictly below the dimension
`Nat.card (n i)`. -/
theorem prod_pow_le_index_comap_pi_stabilizer_generalLinearGroup [∀ i, Finite (R i)]
    (ρ : G →* (∀ i, GL (n i) (R i))) {v : ∀ i, n i → R i} (hv : ∀ i, v i ≠ 0)
    (horbit : ∀ w : (∀ i, n i → R i), (∀ i, w i ≠ 0) → ∃ g : G, ∀ i, ρ g i • v i = w i)
    {e : ι → ℕ} (he : ∀ i, e i < Nat.card (n i)) :
    (∏ i, Nat.card (R i) ^ e i) ≤
      ((Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (R i)) (v i)).comap ρ).index := by
  rw [ρ.index_comap_pi_stabilizer_generalLinearGroup hv horbit]
  refine Finset.prod_le_prod fun i _ ↦ Nat.le_sub_one_of_lt ?_
  have : Nontrivial (R i) := not_subsingleton_iff_nontrivial.mp fun h ↦
    hv i (funext fun j ↦ h.elim (v i j) 0)
  exact pow_lt_pow_right₀ (Finite.one_lt_card (α := R i)) (he i)

section DivisionRing

variable {D : ι → Type*} [∀ i, DivisionRing (D i)]

omit [Fintype ι] in
/-- Over division rings, a surjective `ρ` carries any tuple of nonzero vectors to any other,
since `GL (n i) (D i)` acts transitively on the nonzero vectors in each coordinate. -/
theorem exists_forall_generalLinearGroup_smul_eq_of_surjective
    (ρ : G →* (∀ i, GL (n i) (D i))) (hρ : Function.Surjective ρ) {v w : ∀ i, n i → D i}
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    ∃ g : G, ∀ i, ρ g i • v i = w i := by
  choose h hh using fun i ↦ TauCeti.exists_smul_eq_of_ne_zero (hv i) (hw i)
  obtain ⟨g, hg⟩ := hρ h
  exact ⟨g, fun i ↦ hg ▸ hh i⟩

/-- Over division rings, the simultaneous point stabilizer of a tuple of nonzero vectors under a
surjective `ρ` has index the product of the nonzero-vector counts. -/
theorem index_comap_pi_stabilizer_generalLinearGroup_of_surjective
    (ρ : G →* (∀ i, GL (n i) (D i))) (hρ : Function.Surjective ρ) {v : ∀ i, n i → D i}
    (hv : ∀ i, v i ≠ 0) :
    ((Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (D i)) (v i)).comap ρ).index =
      ∏ i, (Nat.card (D i) ^ Nat.card (n i) - 1) :=
  ρ.index_comap_pi_stabilizer_generalLinearGroup hv fun _ hw ↦
    ρ.exists_forall_generalLinearGroup_smul_eq_of_surjective hρ hv hw

/-- Over finite division rings, the simultaneous point stabilizer index of a tuple of nonzero
vectors under a surjective `ρ` is at least `∏ i, Nat.card (D i) ^ e i` when each exponent is
strictly below the dimension `Nat.card (n i)`. -/
theorem prod_pow_le_index_comap_pi_stabilizer_generalLinearGroup_of_surjective
    [∀ i, Finite (D i)] (ρ : G →* (∀ i, GL (n i) (D i))) (hρ : Function.Surjective ρ)
    {v : ∀ i, n i → D i} (hv : ∀ i, v i ≠ 0) {e : ι → ℕ} (he : ∀ i, e i < Nat.card (n i)) :
    (∏ i, Nat.card (D i) ^ e i) ≤
      ((Subgroup.pi Set.univ fun i ↦ stabilizer (GL (n i) (D i)) (v i)).comap ρ).index :=
  ρ.prod_pow_le_index_comap_pi_stabilizer_generalLinearGroup hv
    (fun _ hw ↦ ρ.exists_forall_generalLinearGroup_smul_eq_of_surjective hρ hv hw) he

end DivisionRing

end MonoidHom
