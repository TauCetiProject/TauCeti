/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.GroupTheory.Index.Pi

/-!
# The row level at a family of places

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and
`K₀ = G_f ∩ GL_n(Ô)`. For a family `w` of finite places and an index `k₀`, take for `H` the
product over `i` of the subgroups `G^(∅,{k₀})` of `GL_n(k_{wᵢ})` of matrices whose row `k₀` is
that of the identity (`TauCeti.columnRowFixingSubgroup`). The level `K_H` it cuts out
(`TauCeti.residueLevel`) consists of the integral `g` whose row `k₀` agrees with that of `1`
modulo every `wᵢ`. When the places are pairwise distinct, with no `wᵢ` conjugate to any `wⱼ` (so
in particular every `wᵢ` is split), its index in `K₀` is `∏ᵢ (qᵢ ^ n - 1)`, where `qᵢ` is the order
of the residue field at `wᵢ`.

## Main results

* `TauCeti.coe_mem_residueLevel_pi_columnRowFixingSubgroup_iff`: an integral `g` lies in the row
  level exactly when row `k₀` of `g_{wᵢ} - 1` has entries of valuation `< 1` at every `wᵢ`.
* `TauCeti.relIndex_residueLevel_pi_columnRowFixingSubgroup`: the index of the row level in `K₀`.

## Attribution

The row level and its index follow `New.Data.comap_inclHFin_latticeStabilizer_eq_levelOf` and
`New.Data.relIndex_latticeStabilizer` in `grh/src/New/Spanning/Unfolding/FillingAdmissible.lean`
of [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1) (Apache 2.0, Copyright 2026
Anthropic, PBC), where the places are those dividing an element `π` of norm `N`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField IsLocalRing
open scoped WithZero

namespace TauCeti

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)} (k₀ : ι)

/-- An integral `g` lies in the level cut out by the groups fixing row `k₀` at the places `w i`
exactly when row `k₀` of `g - 1` has entries of valuation `< 1` at every `w i`. -/
theorem coe_mem_residueLevel_pi_columnRowFixingSubgroup_iff {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι w
        (Subgroup.pi Set.univ fun _ ↦ columnRowFixingSubgroup _ ∅ {k₀}) ↔
      ∀ i j, Valued.v ((proj E ι (w i) g : Matrix ι ι ((w i).adicCompletion E)) k₀ j -
        (1 : Matrix ι ι ((w i).adicCompletion E)) k₀ j) < 1 := by
  simp only [coe_mem_residueLevel_iff, Subgroup.mem_pi, Set.mem_univ, forall_const,
    residuePi_apply, mem_columnRowFixingSubgroup_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, Set.mem_singleton_iff, forall_eq, true_and]
  exact forall₂_congr fun i j ↦ residueProj_apply_eq_one_apply_iff k₀ j

/-- **The index of the row level.** For a finite family of places, pairwise distinct, with no `w i`
conjugate to any `w j` (so in particular every `w i` is split), the level of integral matrices
whose row `k₀` is that of `1` modulo every `w i` has index `∏ᵢ (qᵢ ^ n - 1)` in `K₀`, where `qᵢ`
is the order of the residue field at `w i` and `n` is the size of `ι`. -/
theorem relIndex_residueLevel_pi_columnRowFixingSubgroup [Fintype σ] (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    (residueLevel E ι w (Subgroup.pi Set.univ fun _ ↦ columnRowFixingSubgroup _ ∅ {k₀})).relIndex
        (integralAdelicUnitaryGroup E ι) =
      ∏ i, (Nat.card (ResidueField ((w i).adicCompletionIntegers E)) ^ Fintype.card ι - 1) := by
  rw [relIndex_residueLevel hw hconj, subgroup_index_pi_univ]
  exact Finset.prod_congr rfl fun i _ ↦ index_columnRowFixingSubgroup_empty_singleton k₀

end TauCeti
