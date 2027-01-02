/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.Regular
public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Finite
public import TauCeti.Algebra.Lie.Weights.Sl2System
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Killing.CartanRestriction
import TauCeti.Algebra.Lie.Killing.Regular
import TauCeti.Algebra.Lie.Presentation.Serre.Killing
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Algebra.Lie.Weights.Eigenspace
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Algebra.Lie.Weights.Killing
import TauCeti.Algebra.Lie.Weights.Rank

/-!
# The principal `sl₂` triple

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, let `H` be a splitting Cartan subalgebra and let `b` be a base of its root
system, with simple roots `αᵢ` and simple coroots `αᵢ^∨`. The element

`2ρ^∨ = ∑_{α > 0} α^∨ = TauCeti.twoWeylVector (rootSystem H).flip b.flip`

of `H` is the sum of the positive coroots, that is twice the Weyl vector of the dual root system.
Every simple root takes the value `2` at it, and more generally every root `α` takes the value
`2 ht(α)` (`TauCeti.root_apply_twoWeylVector_flip_eq_two_mul_height`).

**The principal triple.** Write `2ρ^∨ = ∑ᵢ cᵢ αᵢ^∨` in the basis of simple coroots. If
`eᵢ ∈ L_{αᵢ}` and `fᵢ ∈ L_{-αᵢ}` satisfy `[eᵢ, fᵢ] = cᵢ αᵢ^∨` for every simple root, then
`(2ρ^∨, ∑ᵢ eᵢ, ∑ᵢ fᵢ)` is an `sl₂` triple (`TauCeti.isSl2Triple_twoWeylVector_flip_sum`). The
relations `[2ρ^∨, eᵢ] = 2 eᵢ` and `[2ρ^∨, fᵢ] = -2 fᵢ` hold because simple roots take the value `2`,
and `[∑ eᵢ, ∑ fⱼ] = ∑ cᵢ αᵢ^∨ = 2ρ^∨` because a difference `αᵢ - αⱼ` of distinct simple roots is
neither zero nor a root, so `[eᵢ, fⱼ] = 0` for `i ≠ j`. Since each root space is a line, every
sum of nonzero simple root vectors is the nilpositive element of an `sl₂` triple with neutral
element `2ρ^∨`, whose nilnegative element lies in the negative nilradical
(`TauCeti.exists_mem_negativeNilradical_isSl2Triple_twoWeylVector_flip`), and dually every sum of
nonzero negative simple root vectors is the nilnegative element of such a triple
(`TauCeti.exists_mem_positiveNilradical_isSl2Triple_twoWeylVector_flip`). These are the principal
`sl₂` triples; the second form, with the nilnegative element `∑ᵢ fᵢ` prescribed, is the
normalization used for opers. Half of the neutral element, `ρ^∨`, acts on the root space of `α`
by the height of `α`, which is the principal grading.

**Weighted Dynkin diagram.** The neutral element `2ρ^∨` is a dominant neutral element for `b`,
and its weighted Dynkin diagram is the constant labelling `2`; conversely this labelling is that of
`2ρ^∨` only (`RootPairing.Base.weightedDynkinDiagram_eq_two_iff`).

**Centralizer dimension.** No root vanishes at `2ρ^∨`, so the centralizer of `2ρ^∨` is `H`
(`LieSubalgebra.ker_ad_eq_toSubmodule_of_forall_root_apply_ne_zero`), and the eigenvalues of
`ad (2ρ^∨)` are even integers (`TauCeti.eigenspace_ad_twoWeylVector_flip_eq_bot`). For any triple
`(2ρ^∨, e, f)` the dimension of the kernel of `ad e` is the number of irreducible summands of `L` as
a module over the triple, `dim L(0) + dim L(1)`, which is therefore `dim H`
(`IsSl2Triple.finrank_ker_ad_e_eq_finrank_cartan`): the principal nilpotent element has a
centralizer whose dimension is the rank of `L`, and `[L, e]` has dimension `dim L - dim H`
(`IsSl2Triple.finrank_range_ad_e_add_finrank_cartan`).

**Regularity.** Since `dim H` is the rank of `L`, the least dimension of a centralizer
(`LieAlgebra.isCentralizerRegular_iff_finrank_ker_ad_eq_rank`), the nilpositive element of a
principal triple is regular in the sense of `LieAlgebra.IsCentralizerRegular`
(`IsSl2Triple.isCentralizerRegular_e`). In every `sl₂` triple the centralizers of `e` and `f` have
the same dimension, so `f` is regular exactly when `e` is
(`IsSl2Triple.isCentralizerRegular_f_iff_e`), and the nilnegative element of a principal triple is
regular as well (`IsSl2Triple.isCentralizerRegular_f`). Conversely, let `(h, e, f)` be any `sl₂`
triple with `h` a dominant neutral element. The centralizer of `e` has dimension
`dim L(0) + dim L(1)`, where `L(n)` is the `n`-eigenspace of `ad h`, and `H ≤ L(0)`. If a simple
root took the value `0` or `1` at `h`, its root space would make `L(0) ⊔ L(1)` larger than `H`. So
`e` is regular exactly when every simple root takes the value `2` at `h`, that is, when `h = 2ρ^∨`
(`IsSl2Triple.isCentralizerRegular_e_iff`): the regular nilpotent elements are the principal ones.

**The positive nilradical.** The principal grading puts the root space of a positive root `α` in
degree `2 ht(α) > 0`, so the positive nilradical `n⁺` lies in positive degree
(`TauCeti.iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical`). An element of
positive degree acts nilpotently on every finite-dimensional module, so every element of `n⁺` does
(`TauCeti.isNilpotent_toEnd_of_mem_positiveNilradical`). A sum of nonzero simple root
vectors lies in `n⁺` and is principal, so `n⁺` contains a regular element
(`TauCeti.exists_mem_positiveNilradical_isCentralizerRegular`).

## Main results

* `TauCeti.root_apply_twoWeylVector_flip`: every simple root takes the value `2` at `2ρ^∨`.
* `TauCeti.root_apply_twoWeylVector_flip_eq_two_mul_height`: a root takes the value twice its
  height at `2ρ^∨`.
* `TauCeti.iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical` and
  `TauCeti.iSup_eigenspace_ad_twoWeylVector_flip_nonneg_eq_borelSubalgebra`: `n⁺` is the part of
  positive degree and the Borel subalgebra the part of nonnegative degree.
* `TauCeti.root_apply_twoWeylVector_flip_ne_zero` and
  `TauCeti.eigenspace_ad_twoWeylVector_flip_eq_bot`: no root vanishes at `2ρ^∨`, and the
  eigenvalues of `ad (2ρ^∨)` are even integers. In particular `1` is not an eigenvalue
  (`RootPairing.Base.eigenspace_ad_twoWeylVector_flip_one_eq_bot`).
* `TauCeti.mem_eigenspace_ad_twoWeylVector_flip_of_mem_rootSpace`: a root vector of `γ` is an
  eigenvector of `ad (2ρ^∨)` with eigenvalue `2 ht(γ)`.
* `RootPairing.Base.eigenspace_ad_twoWeylVector_flip_zero` and
  `RootPairing.Base.eigenspace_ad_twoWeylVector_flip_two_mul_eq_rootSpaceSpan`: the eigenspace of
  `ad (2ρ^∨)` at `0` is `H`, and for `k ≠ 0` the one at `2k` is the span of the root spaces of the
  roots of height `k`; its dimension is the number of these roots
  (`RootPairing.Base.finrank_eigenspace_ad_twoWeylVector_flip_two_mul`).
* `RootPairing.Base.eigenspace_ad_twoWeylVector_flip_two_mul_le_negativeNilradical`: the negative
  principal degrees lie in the negative nilradical.
* `TauCeti.isSl2Triple_sum_of_root_apply_eq_two` and
  `TauCeti.exists_mem_negativeNilradical_isSl2Triple_sum`: the principal `sl₂` triple of the
  standard Levi subalgebra of any nonempty set of simple roots, built from its root vectors.
* `TauCeti.isSl2Triple_twoWeylVector_flip_sum`: the principal `sl₂` triple built from simple root
  vectors.
* `TauCeti.exists_mem_negativeNilradical_isSl2Triple_twoWeylVector_flip` and
  `TauCeti.exists_mem_positiveNilradical_isSl2Triple_twoWeylVector_flip`: a sum of nonzero
  positive, respectively negative, simple root vectors is the nilpositive, respectively
  nilnegative, element of a principal `sl₂` triple.
* `RootPairing.Base.exists_mem_positiveNilradical_isSl2TripleOrZero_twoWeylVector_flip`: `2ρ^∨` is
  the neutral element of an `sl₂` triple or of the zero triple, whether or not `L` has a root.
* `IsSl2Triple.exists_mem_rootSpace_lie_eq_coroot`: for the nilnegative element `f` of a principal
  triple, every simple root `αᵢ` has a root vector `x` with `[x, f] = αᵢ^∨`.
* `RootPairing.Base.twoWeylVector_flip_mem_dominantNeutralElements` and
  `RootPairing.Base.weightedDynkinDiagram_eq_two_iff`: the weighted Dynkin diagram of the principal
  triple is the constant labelling `2`, and it determines the neutral element `2ρ^∨`.
* `TauCeti.isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast`: the grading of `L` by
  the integer eigenvalues of `ad ρ^∨`.
* `IsSl2Triple.finrank_ker_ad_e_eq_finrank_cartan` and
  `IsSl2Triple.finrank_range_ad_e_add_finrank_cartan`: the nilpositive element of a triple with
  neutral element `2ρ^∨` has a centralizer of dimension `dim H`, and `[L, e]` has dimension
  `dim L - dim H`.
* `IsSl2Triple.exists_basis_ker_ad_e_of_finrank_cartan_eq_one`: if `dim H = 1`, the nilpositive
  element `e` of a triple with neutral element `2ρ^∨` is a basis of `ker (ad e)`.
* `IsSl2Triple.isCentralizerRegular_e` and `IsSl2Triple.isCentralizerRegular_e_iff`: the
  nilpositive element of a triple with dominant neutral element `h` is regular exactly when
  `h = 2ρ^∨`.
* `IsSl2Triple.isCentralizerRegular_f_iff_e`: in an `sl₂` triple of any finite-dimensional Lie
  algebra, `f` is regular exactly when `e` is.
* `IsSl2Triple.isCentralizerRegular_f`: the nilnegative element of a principal triple is regular.
* `TauCeti.isNilpotent_toEnd_of_mem_positiveNilradical`: every element of `n⁺` acts nilpotently on
  every finite-dimensional module.
* `TauCeti.exists_mem_positiveNilradical_isCentralizerRegular`: `n⁺` contains a regular element.

## References

* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032, §5.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.2 and §4.1.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Chapter VIII, §11, no. 4.
-/

public section

open LieAlgebra LieModule LieAlgebra.IsKilling Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

namespace TauCeti

variable (b : (rootSystem H).Base)

/-! ### The values of the roots at `2ρ^∨` -/

/-- **Every simple root takes the value `2` at `2ρ^∨`**, the sum of the positive coroots. -/
theorem root_apply_twoWeylVector_flip {i : H.root} (hi : i ∈ b.support) :
    (i : Weight K H L) (twoWeylVector (rootSystem H).flip b.flip) = 2 := by
  simpa using coroot'_twoWeylVector (rootSystem H).flip b.flip (i := i) (by simpa using hi)

/-- **A root takes the value twice its height at `2ρ^∨`.** -/
theorem root_apply_twoWeylVector_flip_eq_two_mul_height (i : H.root) :
    (i : Weight K H L) (twoWeylVector (rootSystem H).flip b.flip) = 2 * (b.height i : K) := by
  -- the base `b.flip.flip` of `(rootSystem H).flip.flip` is `b` itself, by structure eta
  have h := coroot'_twoWeylVector_eq_two_mul_height_flip (rootSystem H).flip b.flip i
  simp only [LinearMap.flip_apply, RootPairing.flip_toLinearMap, RootPairing.flip_coroot,
    rootSystem_root_apply, rootSystem_toLinearMap_apply, Weight.toLinear_apply,
    RootPairing.flip_flip] at h
  exact h

/-- **A root vector of `γ` is an eigenvector of `ad (2ρ^∨)`, with eigenvalue twice the height of
`γ`.** -/
theorem mem_eigenspace_ad_twoWeylVector_flip_of_mem_rootSpace {γ : H.root} {z : L}
    (hz : z ∈ rootSpace H ((γ : Weight K H L) : H → K)) :
    z ∈ (ad K L (twoWeylVector (rootSystem H).flip b.flip : H)).eigenspace
      ((2 * b.height γ : ℤ) : K) := by
  rw [Module.End.mem_eigenspace_iff, ad_apply, ← LieSubalgebra.coe_bracket_of_module,
    lie_eq_smul_of_mem_rootSpace hz, root_apply_twoWeylVector_flip_eq_two_mul_height]
  norm_cast

/-- **The positive nilradical is the part of positive principal degree.** The positive nilradical
`n⁺` is the sum of the eigenspaces of `ad (2ρ^∨)` at the positive integers: a root `α` takes the
value `2 ht(α)` at `2ρ^∨`. -/
theorem iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical :
    ⨆ (j : ℤ) (_ : 0 < j),
      (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace (j : K) =
        (positiveNilradical H b).toSubmodule := by
  refine le_antisymm (iSup₂_le fun j hj y hy ↦ ?_) fun x hx ↦ ?_
  · lift j to ℕ using hj.le
    refine mem_positiveNilradical_of_mem_genWeightSpaceOf (n := j)
      (x := twoWeylVector (rootSystem H).flip b.flip)
      (fun i hi ↦ ⟨2, by simpa using root_apply_twoWeylVector_flip b hi⟩) (by omega) ?_
    rwa [Int.cast_natCast, ← genWeightSpaceOf_eq_eigenspace_ad, LieSubmodule.mem_toSubmodule] at hy
  · rw [LieSubalgebra.mem_toSubmodule, mem_positiveNilradical, rootSpaceSpan_eq_iSup] at hx
    refine LieSubmodule.iSup_induction _ (motive := (· ∈ _)) hx (fun α y hy ↦ ?_) (zero_mem _)
      fun _ _ ↦ add_mem
    have hα : 0 < b.height (α : H.root) :=
      b.isPos_iff.mp ((mem_posRoots _ b _).mp α.property)
    exact Submodule.mem_iSup_of_mem (2 * b.height (α : H.root))
      (Submodule.mem_iSup_of_mem (by omega)
        (mem_eigenspace_ad_twoWeylVector_flip_of_mem_rootSpace b hy))

/-- **No root vanishes at `2ρ^∨`.** -/
theorem root_apply_twoWeylVector_flip_ne_zero (i : H.root) :
    (i : Weight K H L) (twoWeylVector (rootSystem H).flip b.flip) ≠ 0 := by
  simpa using coroot'_twoWeylVector_ne_zero (rootSystem H).flip b.flip i

/-! ### The eigenvalues of `ad (2ρ^∨)` -/

/-- **The eigenvalues of `ad (2ρ^∨)` are even integers.** Its eigenvalues are `0` on `H` and
`2 ht(α)` on the root space of a root `α`, so every eigenspace for a value that is not twice an
integer vanishes. -/
theorem eigenspace_ad_twoWeylVector_flip_eq_bot {μ : K} (hμ : ∀ n : ℤ, μ ≠ 2 * n) :
    (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace μ = ⊥ := by
  set h := twoWeylVector (rootSystem H).flip b.flip
  -- no weight takes the value `μ` at `h`
  have hbot : ⨆ (χ : Weight K H L) (_ : χ h = μ), genWeightSpace L χ = ⊥ := by
    refine iSup₂_eq_bot.mpr fun χ hχ ↦ absurd hχ ?_
    by_cases hχ0 : χ.IsZero
    · simpa [hχ0.eq] using (hμ 0).symm
    · have := root_apply_twoWeylVector_flip_eq_two_mul_height b
        ⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩
      exact fun hχμ ↦ hμ _ (hχμ ▸ this)
  refine eq_bot_iff.mpr fun y hy ↦ ?_
  rw [← genWeightSpaceOf_eq_eigenspace_ad, genWeightSpaceOf_eq_iSup_genWeightSpace, hbot] at hy
  simpa using hy

/-- The number `1` is not an eigenvalue of `ad (2ρ^∨)`, because the eigenvalues are even. -/
theorem _root_.RootPairing.Base.eigenspace_ad_twoWeylVector_flip_one_eq_bot :
    (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace 1 = ⊥ := by
  refine eigenspace_ad_twoWeylVector_flip_eq_bot b fun n hn ↦ ?_
  have : (1 : ℤ) = 2 * n := by exact_mod_cast hn
  omega

/-- **The nonzero principal degrees are spanned by root spaces.** For `k ≠ 0`, the eigenspace of
`ad (2ρ^∨)` at `2k` is the span of the root spaces of the roots of height `k`. -/
theorem _root_.RootPairing.Base.eigenspace_ad_twoWeylVector_flip_two_mul_eq_rootSpaceSpan {k : ℤ}
    (hk : k ≠ 0) :
    (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace ((2 * k : ℤ) : K) =
      (rootSpaceSpan H {γ : H.root | b.height γ = k}).toSubmodule := by
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [← genWeightSpaceOf_eq_eigenspace_ad, genWeightSpaceOf_eq_iSup_genWeightSpace,
      LieSubmodule.mem_toSubmodule] at hy
    rw [LieSubmodule.mem_toSubmodule]
    refine (iSup₂_le fun χ hχ ↦ ?_ : _ ≤ rootSpaceSpan H {γ : H.root | b.height γ = k}) hy
    -- a weight with the value `2k ≠ 0` at `2ρ^∨` is a root, of height `k`
    have hχ0 : ¬ χ.IsZero := fun h0 ↦ hk <| by simpa [h0.eq, eq_comm] using hχ
    let α : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩
    have h := root_apply_twoWeylVector_flip_eq_two_mul_height b α
    refine rootSpace_le_rootSpaceSpan (α := α) ?_
    rw [hχ] at h
    simpa using h.symm
  · rw [LieSubmodule.mem_toSubmodule, rootSpaceSpan_eq_iSup] at hy
    refine LieSubmodule.iSup_induction _ (motive := (· ∈ _)) hy (fun γ z hz ↦ ?_) (zero_mem _)
      fun _ _ ↦ add_mem
    have hγ : b.height (γ : H.root) = k := γ.property
    simpa only [hγ] using mem_eigenspace_ad_twoWeylVector_flip_of_mem_rootSpace b hz

/-- **The negative principal degrees lie in the negative nilradical.** For `k < 0`, the negative
nilradical contains the eigenspace of `ad (2ρ^∨)` at `2k`. For `k = -1` this applies to the
nilnegative element of a principal triple. -/
theorem _root_.RootPairing.Base.eigenspace_ad_twoWeylVector_flip_two_mul_le_negativeNilradical
    {k : ℤ} (hk : k < 0) :
    (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace ((2 * k : ℤ) : K) ≤
      (negativeNilradical H b).toSubmodule := by
  intro y hy
  rw [b.eigenspace_ad_twoWeylVector_flip_two_mul_eq_rootSpaceSpan hk.ne,
    LieSubmodule.mem_toSubmodule] at hy
  rw [LieSubalgebra.mem_toSubmodule, mem_negativeNilradical]
  refine rootSpaceSpan_mono (fun α hα ↦ ?_) hy
  rw [Set.mem_ofPred_eq] at hα
  rw [← not_mem_posRoots_iff_mem_negRoots]
  intro hpos
  have h := one_le_height_of_mem_posRoots (rootSystem H) b hpos
  omega

/-- **The dimension of a nonzero principal degree.** For `k ≠ 0`, the eigenspace of `ad (2ρ^∨)` at
`2k` has dimension the number of roots of height `k`. -/
theorem _root_.RootPairing.Base.finrank_eigenspace_ad_twoWeylVector_flip_two_mul {k : ℤ}
    (hk : k ≠ 0) :
    finrank K ((ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace
      ((2 * k : ℤ) : K)) = Nat.card {γ : H.root // b.height γ = k} := by
  rw [b.eigenspace_ad_twoWeylVector_flip_two_mul_eq_rootSpaceSpan hk,
    LieSubmodule.finrank_toSubmodule, finrank_rootSpaceSpan, ← Nat.card_coe_set_eq,
    Set.coe_ofPred]

/-- **The Cartan subalgebra is the part of principal degree zero.** -/
theorem _root_.RootPairing.Base.eigenspace_ad_twoWeylVector_flip_zero :
    (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace 0 =
      H.toSubmodule := by
  rw [Module.End.eigenspace_zero, H.ker_ad_eq_toSubmodule_of_forall_root_apply_ne_zero
    fun α hα ↦ root_apply_twoWeylVector_flip_ne_zero b ⟨α, hα⟩]

/-- **The Borel subalgebra is the part of nonnegative principal degree.** The Borel subalgebra
`𝔟 = H + n⁺` is the sum of the eigenspaces of `ad (2ρ^∨)` at the nonnegative integers. -/
theorem iSup_eigenspace_ad_twoWeylVector_flip_nonneg_eq_borelSubalgebra :
    ⨆ (j : ℤ) (_ : 0 ≤ j),
      (ad K L ((twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace (j : K) =
        (borelSubalgebra H b).toSubmodule := by
  rw [borelSubalgebra_toSubmodule,
    ← iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical,
    ← b.eigenspace_ad_twoWeylVector_flip_zero]
  simp only [le_iff_eq_or_lt, iSup_or, iSup_sup_eq, iSup_iSup_eq_right, Int.cast_zero]

/-! ### Sums of root vectors for distinct simple roots -/

section SimpleRootSum

variable {b} {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ι → b.support} {h : H}

/-- **The triple of a set of simple roots.** Let `ρ` list distinct simple roots, all taking the
value `2` at `h ∈ H`. If `eₖ` and `fₖ` are root vectors for `ρ k` and `-ρ k` with
`∑ₖ ⁅eₖ, fₖ⁆ = h`, then `(h, ∑ₖ eₖ, ∑ₖ fₖ)` is an `sl₂` triple. -/
theorem isSl2Triple_sum_of_root_apply_eq_two (hρ : Function.Injective ρ)
    (hh : ∀ k, ((ρ k : H.root) : Weight K H L) h = 2) {e f : ι → L}
    (he : ∀ k, e k ∈ rootSpace H ((ρ k : H.root) : Weight K H L))
    (hf : ∀ k, f k ∈ rootSpace H (-((ρ k : H.root) : Weight K H L)))
    (hef : ∑ k, ⁅e k, f k⁆ = (h : L)) :
    IsSl2Triple (h : L) (∑ k, e k) (∑ k, f k) where
  h_ne_zero h0 := by
    obtain ⟨k⟩ := ‹Nonempty ι›
    simpa [ZeroMemClass.coe_eq_zero.mp h0] using hh k
  lie_e_f := by
    -- for `k ≠ l` the difference `ρ k - ρ l` is not a root, so `⁅eₖ, fₗ⁆ = 0`
    simp_rw [sum_lie, lie_sum]
    rw [← hef]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_eq_single k (fun l _ hlk ↦
      lie_eq_zero_of_mem_rootSpace_of_base b (hρ.ne hlk.symm) (he k) (hf l)) (by simp)
  lie_h_e_nsmul := by
    rw [lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (he k), hh k,
      two_smul, two_smul]
  lie_h_f_nsmul := by
    rw [lie_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf k), Pi.neg_apply,
      hh k, neg_smul, two_smul, two_smul]

/-- **A sum of nonzero root vectors for distinct simple roots is a nilpositive element.** Let `ρ`
list distinct simple roots, all taking the value `2` at a combination `h` of their coroots. Then
every sum of nonzero vectors in the root spaces of the `ρ k` is the nilpositive element of an
`sl₂` triple with neutral element `h`, whose nilnegative element lies in the negative nilradical.
This is the principal triple of the standard Levi subalgebra with simple roots `ρ k`. -/
theorem exists_mem_negativeNilradical_isSl2Triple_sum (hρ : Function.Injective ρ)
    (hh : ∀ k, ((ρ k : H.root) : Weight K H L) h = 2) {c : ι → K}
    (hc : ∑ k, c k • (rootSystem H).coroot (ρ k) = h) {e : ι → L}
    (he : ∀ k, e k ∈ rootSpace H ((ρ k : H.root) : Weight K H L)) (he0 : ∀ k, e k ≠ 0) :
    ∃ f ∈ negativeNilradical H b, IsSl2Triple (h : L) (∑ k, e k) f := by
  choose f hf hef using fun k ↦
    exists_mem_rootSpace_neg_lie_eq_coroot (H.isNonZero_coe_root _) (he k) (he0 k)
  refine ⟨∑ k, c k • f k, sum_mem fun k _ ↦ Submodule.smul_mem _ _ ?_,
    isSl2Triple_sum_of_root_apply_eq_two hρ hh he (fun k ↦ Submodule.smul_mem _ _ (hf k)) ?_⟩
  · refine mem_negativeNilradical_of_mem_rootSpace H b (α := -(ρ k : H.root))
      (neg_mem_negRoots_of_mem_posRoots b (support_subset_posRoots _ b (ρ k).property)) ?_
    simpa using hf k
  · simp [← hc, hef]

end SimpleRootSum

/-! ### The principal triple -/

/-- **The principal `sl₂` triple.** Let `cᵢ` be the coordinates of `2ρ^∨` in the basis of simple
coroots `αᵢ^∨`. If `eᵢ ∈ L_{αᵢ}` and `fᵢ ∈ L_{-αᵢ}` satisfy `⁅eᵢ, fᵢ⁆ = cᵢ αᵢ^∨` for every simple
root `αᵢ`, then `(2ρ^∨, ∑ᵢ eᵢ, ∑ᵢ fᵢ)` is an `sl₂` triple. -/
theorem isSl2Triple_twoWeylVector_flip_sum [Nonempty H.root] {e f : b.support → L}
    (he : ∀ i : b.support, e i ∈ rootSpace H ((i : H.root) : Weight K H L))
    (hf : ∀ i : b.support, f i ∈ rootSpace H (-((i : H.root) : Weight K H L)))
    (hef : ∀ i : b.support, ⁅e i, f i⁆ =
      b.toCoweightBasis.repr (twoWeylVector (rootSystem H).flip b.flip) i •
        (((rootSystem H).coroot i : H) : L)) :
    IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : L) (∑ i, e i) (∑ i, f i) := by
  have := b.support_nonempty.to_subtype
  refine isSl2Triple_sum_of_root_apply_eq_two Function.injective_id
    (fun i ↦ root_apply_twoWeylVector_flip b i.property) he hf ?_
  -- the brackets reassemble `2ρ^∨` from its coordinates in the simple coroots
  conv_rhs => rw [← b.toCoweightBasis.sum_repr (twoWeylVector (rootSystem H).flip b.flip)]
  simp [hef]

/-- **A sum of nonzero simple root vectors is a principal nilpositive element.** If `eᵢ` is a
nonzero vector of the root space of the simple root `αᵢ` for every `i`, then `∑ᵢ eᵢ` is the
nilpositive element of an `sl₂` triple with neutral element `2ρ^∨`, whose nilnegative element lies
in the negative nilradical. -/
theorem exists_mem_negativeNilradical_isSl2Triple_twoWeylVector_flip [Nonempty H.root]
    {e : b.support → L} (he : ∀ i : b.support, e i ∈ rootSpace H ((i : H.root) : Weight K H L))
    (he0 : ∀ i : b.support, e i ≠ 0) :
    ∃ f ∈ negativeNilradical H b,
      IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : L) (∑ i, e i) f := by
  have := b.support_nonempty.to_subtype
  exact exists_mem_negativeNilradical_isSl2Triple_sum Function.injective_id
    (fun i ↦ root_apply_twoWeylVector_flip b i.property)
    (by simpa using b.toCoweightBasis.sum_repr (twoWeylVector (rootSystem H).flip b.flip)) he he0

/-- **A sum of nonzero negative simple root vectors is a principal nilnegative element.** If `fᵢ`
is a nonzero vector of the root space of `-αᵢ` for every simple root `αᵢ`, then `∑ᵢ fᵢ` is the
nilnegative element of an `sl₂` triple with neutral element `2ρ^∨`, whose nilpositive element lies
in the positive nilradical. This is the normalization of the principal triple used for opers,
where the nilnegative element is prescribed. -/
theorem exists_mem_positiveNilradical_isSl2Triple_twoWeylVector_flip [Nonempty H.root]
    {f : b.support → L} (hf : ∀ i : b.support, f i ∈ rootSpace H (-((i : H.root) : Weight K H L)))
    (hf0 : ∀ i : b.support, f i ≠ 0) :
    ∃ e ∈ positiveNilradical H b,
      IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : L) e (∑ i, f i) := by
  -- a partner `eᵢ ∈ L_{αᵢ}` with `⁅fᵢ, eᵢ⁆ = (-αᵢ)^∨ = -αᵢ^∨`
  choose e he hfe using fun i ↦
    exists_mem_rootSpace_neg_lie_eq_coroot (H.isNonZero_coe_root _).neg (hf i) (hf0 i)
  set c := b.toCoweightBasis.repr (twoWeylVector (rootSystem H).flip b.flip)
  have he' : ∀ i : b.support, e i ∈ rootSpace H ((i : H.root) : Weight K H L) := fun i ↦ by
    simpa using he i
  refine ⟨∑ i, c i • e i, sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_,
    isSl2Triple_twoWeylVector_flip_sum b (fun i ↦ Submodule.smul_mem _ _ (he' i)) hf
      fun i ↦ ?_⟩
  · exact mem_positiveNilradical_of_mem_rootSpace H b (support_subset_posRoots _ b i.property)
      (he' i)
  · rw [smul_lie, ← lie_skew, hfe i, coroot_neg, rootSystem_coroot_apply]
    simp [c]

/-- **Existence of the principal triple.** When `L` has a root, `2ρ^∨` is the neutral element of
an `sl₂` triple. -/
theorem exists_isSl2Triple_twoWeylVector_flip [Nonempty H.root] :
    ∃ e f : L, IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : L) e f := by
  choose e he he0 using fun i : b.support ↦ ((i : H.root) : Weight K H L).exists_ne_zero
  obtain ⟨f, -, t⟩ := exists_mem_negativeNilradical_isSl2Triple_twoWeylVector_flip b he he0
  exact ⟨_, f, t⟩

/-- **The principal grading.** The Lie algebra is the internal direct sum of the eigenspaces of
`ad ρ^∨` at the integers, where `ρ^∨ = (2ρ^∨) / 2`. -/
theorem isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast :
    DirectSum.IsInternal fun j : ℤ ↦ (ad K L ((2 : K)⁻¹ •
      ((twoWeylVector (rootSystem H).flip b.flip : H) : L))).eigenspace (j : K) := by
  obtain _ | _ := isEmpty_or_nonempty H.root
  · -- Without roots `L` is trivial.
    have : Subsingleton L := subsingleton_of_isEmpty_root (K := K) (H := H)
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i ↦ ?_)
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim (End.eigenspace _ _) ⊥]
    exact disjoint_bot_left
  obtain ⟨e, f, t⟩ := exists_isSl2Triple_twoWeylVector_flip b
  rw [ad_eq_toEnd]
  refine t.isInternal_eigenspace_toEnd_inv_two_smul_intCast fun n hn ↦ ?_
  rw [← ad_eq_toEnd]
  refine eigenspace_ad_twoWeylVector_flip_eq_bot b fun m hm ↦ ?_
  exact Int.not_even_iff_odd.2 hn ((by exact_mod_cast hm : n = 2 * m) ▸ even_two_mul m)

section Triple

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the
-- finiteness instance that the root-system API takes.
attribute [local instance] TauCeti.finite_of_isKilling

/-- **The principal triple, without assuming that `L` has a root.** There are `e ∈ n⁺` and `f ∈ L`
for which `(2ρ^∨, e, f)` satisfies the relations of an `sl₂` triple. If `L` has a root it is an
`sl₂` triple, and otherwise `L = 0` and it is the zero triple. -/
theorem _root_.RootPairing.Base.exists_mem_positiveNilradical_isSl2TripleOrZero_twoWeylVector_flip
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (rootSystem H).Base) :
    ∃ e ∈ positiveNilradical H b, ∃ f : L,
      IsSl2TripleOrZero ((twoWeylVector (rootSystem H).flip b.flip : H) : L) e f := by
  obtain _ | _ := isEmpty_or_nonempty H.root
  · exact ⟨0, zero_mem _, 0, by simp⟩
  · choose f hf hf0 using fun i : b.support ↦ (-((i : H.root) : Weight K H L)).exists_ne_zero
    obtain ⟨e, he, t⟩ := exists_mem_positiveNilradical_isSl2Triple_twoWeylVector_flip b
      (fun i ↦ by simpa using hf i) hf0
    exact ⟨e, he, _, t.isSl2TripleOrZero⟩

end Triple

end TauCeti

namespace IsSl2Triple

variable {b : (rootSystem H).Base} {e f : L}

/-- **`[L, e]` has dimension `dim L - dim H`.** For an `sl₂` triple `(2ρ^∨, e, f)`, the range
`[L, e]` of `ad e`, the would-be tangent space of the adjoint orbit of `e`, has dimension
`dim L - dim H`. -/
theorem finrank_range_ad_e_add_finrank_cartan
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    finrank K (LinearMap.range (ad K L e)) + finrank K H = finrank K L := by
  have h := t.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one (K := K)
  rwa [b.eigenspace_ad_twoWeylVector_flip_zero,
    b.eigenspace_ad_twoWeylVector_flip_one_eq_bot, finrank_bot, add_zero,
    LieSubalgebra.finrank_toSubmodule] at h

/-- **The centralizer of a principal nilpotent element has dimension `dim H`.** For an `sl₂`
triple `(2ρ^∨, e, f)`, the kernel of `ad e` has the dimension of the Cartan subalgebra, which is
the rank of `L`. -/
theorem finrank_ker_ad_e_eq_finrank_cartan
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    finrank K (LinearMap.ker (ad K L e)) = finrank K H := by
  have h := (ad K L e).finrank_range_add_finrank_ker
  have h' := t.finrank_range_ad_e_add_finrank_cartan
  omega

section RankOne

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the
-- finiteness instance that the root-system API takes.
attribute [local instance] TauCeti.finite_of_isKilling

/-- **Rank one**: for an `sl₂` triple `(2ρ^∨, e, f)`, if the Cartan subalgebra has dimension one,
`e` is a basis of `ker (ad e)`. -/
theorem exists_basis_ker_ad_e_of_finrank_cartan_eq_one {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] {b : (rootSystem H).Base} {e f : L}
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f)
    (hH : finrank K H = 1) :
    ∃ p : Basis Unit K (LinearMap.ker (ad K L e)), (p () : L) = e :=
  ⟨FiniteDimensional.basisSingleton Unit
    (by rw [t.finrank_ker_ad_e_eq_finrank_cartan, hH]) ⟨e, by simp⟩
    (by simpa [Subtype.ext_iff] using t.e_ne_zero), by simp⟩

end RankOne

/-- **Simple root vectors and the nilnegative element.** For an `sl₂` triple `(2ρ^∨, e, f)`, every
simple root `αᵢ` has a root vector `x` with `⁅x, f⁆ = αᵢ^∨`. -/
theorem exists_mem_rootSpace_lie_eq_coroot
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f)
    (i : b.support) :
    ∃ x ∈ rootSpace H ((i : H.root) : Weight K H L),
      ⁅x, f⁆ = (((rootSystem H).coroot i : H) : L) := by
  obtain ⟨x, hx, hx0⟩ := ((i : H.root) : Weight K H L).exists_ne_zero
  have hx2 : x ∈ (toEnd K L L
      ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace 2 := by
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, ← LieSubalgebra.coe_bracket_of_module,
      lie_eq_smul_of_mem_rootSpace hx, TauCeti.root_apply_twoWeylVector_flip b i.property]
  -- The bracket `⁅x, f⁆` has weight `0`, so it lies in `H` and is a multiple of the coroot.
  have hH : ⁅x, f⁆ ∈ H := by
    rw [← LieSubalgebra.mem_toSubmodule, ← b.eigenspace_ad_twoWeylVector_flip_zero, ← lie_skew,
      neg_mem_iff]
    simpa [ad_eq_toEnd] using t.isSl2TripleOrZero.lie_mem_eigenspace_sub_two hx2
  obtain ⟨c, hc⟩ : ∃ c : K, ⁅x, f⁆ = c • ((coroot ((i : H.root) : Weight K H L) : H) : L) := by
    have hπ := TauCeti.killingCartanProjection_lie (χ := ((i : H.root) : Weight K H L).toLinear)
      (lie_eq_smul_of_mem_rootSpace hx) f
    have hcoe : TauCeti.killingCartanProjection H ⁅x, f⁆ = ⟨_, hH⟩ :=
      TauCeti.killingCartanProjection_coe H ⟨_, hH⟩
    rw [hcoe] at hπ
    have hα := cartanEquivDual_symm_apply_mem_corootSpace ((i : H.root) : Weight K H L)
    rw [← LieSubmodule.mem_toSubmodule, coe_corootSpace_eq_span_singleton,
      Submodule.mem_span_singleton] at hα
    obtain ⟨d, hd⟩ := hα
    exact ⟨killingForm K L x f * d, by
      simpa [← hd, smul_smul] using congrArg (Subtype.val : H → L) hπ⟩
  -- It is nonzero, because bracketing with `f` is injective in weight `2`.
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hx0 (Submodule.disjoint_def.1 (t.disjoint_ker_toEnd_f_eigenspace (M := L) (μ := (2 : K))
      fun n hn ↦ ?_) x ?_ hx2)
    · have : ((2 + n : ℕ) : K) = 0 := by push_cast; rw [hn, neg_add_cancel]
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    · rw [LinearMap.mem_ker, toEnd_apply_apply, ← lie_skew, hc, zero_smul, neg_zero]
  refine ⟨c⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
  rw [smul_lie, hc, inv_smul_smul₀ hc0, rootSystem_coroot_apply]

end IsSl2Triple

namespace RootPairing.Base

variable (b : (rootSystem H).Base)

/-- **`2ρ^∨` is a dominant neutral element**: it is the neutral element of an `sl₂` triple, and
every simple root takes the value `2` at it. -/
theorem twoWeylVector_flip_mem_dominantNeutralElements [Nonempty H.root] :
    TauCeti.twoWeylVector (rootSystem H).flip b.flip ∈ b.dominantNeutralElements :=
  (b.mem_dominantNeutralElements_iff _).mpr ⟨TauCeti.exists_isSl2Triple_twoWeylVector_flip b,
    fun _ hi ↦ ⟨2, by simp [TauCeti.root_apply_twoWeylVector_flip b hi]⟩⟩

/-- **The weighted Dynkin diagram of the principal triple.** A dominant neutral element carries
the constant label `2` on every node of the Dynkin diagram exactly when it is `2ρ^∨`. -/
theorem weightedDynkinDiagram_eq_two_iff (h : b.dominantNeutralElements) :
    b.weightedDynkinDiagram h = (fun _ ↦ 2) ↔
      (h : H) = TauCeti.twoWeylVector (rootSystem H).flip b.flip := by
  have h2 : ∀ h' : b.dominantNeutralElements,
      (h' : H) = TauCeti.twoWeylVector (rootSystem H).flip b.flip →
        b.weightedDynkinDiagram h' = fun _ ↦ 2 := fun h' hh ↦ by
    funext i
    rw [weightedDynkinDiagram_apply_eq_iff, hh, TauCeti.root_apply_twoWeylVector_flip b i.property]
    simp
  refine ⟨fun hd ↦ ?_, h2 h⟩
  -- `h ≠ 0`, so the simple roots, a basis of the dual of `H`, are nonempty
  have : Nontrivial H := ⟨h, 0, fun h0 ↦ b.zero_notMem_dominantNeutralElements (h0 ▸ h.property)⟩
  have : Nonempty H.root := ⟨b.toWeightBasis.index_nonempty.some⟩
  -- weighted Dynkin labels determine a dominant neutral element
  exact congrArg Subtype.val <| b.weightedDynkinDiagram_injective (a₂ :=
    ⟨_, b.twoWeylVector_flip_mem_dominantNeutralElements⟩) (hd.trans (h2 _ rfl).symm)

end RootPairing.Base

namespace IsSl2Triple

variable {b : (rootSystem H).Base} {e f : L}

/-- **A principal nilpotent element is regular.** The nilpositive element of an `sl₂` triple with
neutral element `2ρ^∨` has a centralizer of the least possible dimension, the rank of `L`. -/
theorem isCentralizerRegular_e
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    IsCentralizerRegular K e := by
  rw [isCentralizerRegular_iff_finrank_ker_ad_eq_rank, t.finrank_ker_ad_e_eq_finrank_cartan,
    H.rank_eq_finrank_cartan]

omit [IsKilling K L] in
/-- **`f` is regular exactly when `e` is**, for every `sl₂` triple `(h, e, f)` in a
finite-dimensional Lie algebra over a field of characteristic zero: their centralizers have the same
dimension. -/
theorem isCentralizerRegular_f_iff_e {h : L} (t : IsSl2Triple h e f) :
    IsCentralizerRegular K f ↔ IsCentralizerRegular K e := by
  simp only [isCentralizerRegular_iff_forall_finrank_ker_le,
    t.finrank_ker_ad_e_eq_finrank_ker_ad_f (K := K)]

/-- **The nilnegative element of the principal triple is regular**: its centralizer has minimal
dimension, the rank of `L`. -/
theorem isCentralizerRegular_f
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    IsCentralizerRegular K f :=
  t.isCentralizerRegular_f_iff_e.2 t.isCentralizerRegular_e

/-- **Regular nilpotent elements are principal.** If the neutral element `h` of an `sl₂` triple
`(h, e, f)` lies in `H` and is dominant for `b`, then `e` is regular exactly when `h = 2ρ^∨`, that
is, when every label of the weighted Dynkin diagram is `2`. -/
theorem isCentralizerRegular_e_iff {h : H} (t : IsSl2Triple (h : L) e f)
    (hh : ∀ i ∈ b.support, ∃ n : ℕ, (i : Weight K H L) h = n) :
    IsCentralizerRegular K e ↔ h = TauCeti.twoWeylVector (rootSystem H).flip b.flip := by
  refine ⟨fun he ↦ ?_, by rintro rfl; exact t.isCentralizerRegular_e⟩
  -- the centralizer of `e` has dimension `dim L(0) + dim L(1)`, and regularity makes it `dim H`
  have hker : finrank K (LinearMap.ker (ad K L e)) =
      finrank K ((ad K L h).eigenspace 0) + finrank K ((ad K L h).eigenspace 1) :=
    t.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one (M := L)
  rw [isCentralizerRegular_iff_finrank_ker_ad_eq_rank, H.rank_eq_finrank_cartan] at he
  -- a root with value `0` or `1` at `h` would make `L(0) ⊔ L(1)` strictly larger than `H`
  have key (α : H.root) (hα : (α : Weight K H L) h = 0 ∨ (α : Weight K H L) h = 1) : False := by
    obtain ⟨y, hy, hy0⟩ := (α : Weight K H L).exists_ne_zero
    have hyh (z : H) : ⁅(z : L), y⁆ = (α : Weight K H L) z • y :=
      lie_eq_smul_of_mem_rootSpace hy z
    -- `y ∉ H`, because `H` is abelian and the root `α` is nonzero
    have hyH : y ∉ H.toSubmodule := fun hyH ↦ by
      have hα0 : (α : Weight K H L).IsNonZero := (Finset.mem_filter.mp α.property).2
      refine hα0 (funext fun z ↦ ?_)
      have hz : ⁅(z : L), y⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H z ⟨y, hyH⟩)
      rw [hyh] at hz
      exact (smul_eq_zero.mp hz).resolve_right hy0
    have hle : H.toSubmodule ⊔ K ∙ y ≤ (ad K L h).eigenspace 0 ⊔ (ad K L h).eigenspace 1 := by
      refine sup_le (fun z hz ↦ Submodule.mem_sup_left ?_)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      · rw [Module.End.mem_eigenspace_iff, zero_smul, ad_apply]
        exact congrArg Subtype.val (trivial_lie_zero H H h ⟨z, hz⟩)
      · rcases hα with hα | hα
        · exact Submodule.mem_sup_left (by rw [Module.End.mem_eigenspace_iff, ad_apply, hyh, hα])
        · exact Submodule.mem_sup_right (by rw [Module.End.mem_eigenspace_iff, ad_apply, hyh, hα])
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (left_lt_sup.mpr (by rwa [Submodule.span_singleton_le_iff_mem]) :
        H.toSubmodule < H.toSubmodule ⊔ K ∙ y)
    have hmono := Submodule.finrank_mono hle
    have hsup := Submodule.finrank_add_le_finrank_add_finrank ((ad K L h).eigenspace 0)
      ((ad K L h).eigenspace 1)
    have hH := H.finrank_toSubmodule
    omega
  -- so every simple root takes the value `2` at `h`
  refine (b.weightedDynkinDiagram_eq_two_iff
    ⟨h, (b.mem_dominantNeutralElements_iff h).mpr ⟨⟨e, f, t⟩, hh⟩⟩).mp (funext fun i ↦ ?_)
  rw [b.weightedDynkinDiagram_apply_eq_iff]
  rcases t.root_apply_eq_zero_or_eq_one_or_eq_two hh i.property with hi | hi | hi
  · exact (key i (.inl hi)).elim
  · exact (key i (.inr hi)).elim
  · simpa using hi

end IsSl2Triple

namespace TauCeti

/-! ### The positive nilradical -/

variable {b : (rootSystem H).Base}

/-- **The positive nilradical acts nilpotently.** Every element of the positive nilradical `n⁺` of
a splitting Cartan subalgebra acts nilpotently on every finite-dimensional module; in particular
its elements are `ad`-nilpotent. -/
theorem isNilpotent_toEnd_of_mem_positiveNilradical {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {x : L}
    (hx : x ∈ positiveNilradical H b) : IsNilpotent (toEnd K L M x) := by
  have := HasUniqueDiv.of_isTorsionFree K M
  exact isNilpotent_toEnd_of_mem_iSup_eigenspace_ad
    ((iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical b).ge hx)

variable (b) in
/-- **The positive nilradical contains a regular element.** A sum of nonzero simple root vectors is
a principal nilpotent element, whose centralizer has the least possible dimension. When there are
no roots, `L` is trivial and `0` is regular. -/
theorem exists_mem_positiveNilradical_isCentralizerRegular :
    ∃ e ∈ positiveNilradical H b, IsCentralizerRegular K e := by
  rcases isEmpty_or_nonempty H.root with hroot | hroot
  · have := subsingleton_of_isEmpty_root (H := H)
    exact ⟨0, zero_mem _, isCentralizerRegular_of_isLieAbelian 0⟩
  · choose e he he0 using fun i : b.support ↦ ((i : H.root) : Weight K H L).exists_ne_zero
    obtain ⟨f, -, t⟩ := exists_mem_negativeNilradical_isSl2Triple_twoWeylVector_flip b he he0
    exact ⟨_, sum_mem fun i _ ↦ mem_positiveNilradical_of_mem_rootSpace H b
      (support_subset_posRoots _ b i.property) (he i), t.isCentralizerRegular_e⟩

end TauCeti
