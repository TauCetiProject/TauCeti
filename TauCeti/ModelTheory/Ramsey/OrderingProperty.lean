/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import TauCeti.ModelTheory.RelationalConfiguration.BinRel
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype

/-!
# The ordering property and minimal orbit closures

Let `H` be a group of permutations of `M` and `r` a binary relation on `M`, for example the
automorphism group of a structure on `M` and a linear order of `M`. The translates `g • r`, `g ∈ H`,
restrict to finitely many relations on each finite set. The *ordering property* says that every
finite `A ⊆ M` has a finite `B ⊆ M` such that `A`, with the restriction of any translate of `r`, is
carried by an element of `H` into `B`, with the restriction of any other translate.

By compactness this holds exactly when the orbit closure of `r` is a minimal `H`-space. For the
automorphism group of an ultrahomogeneous structure and a linear order this is a theorem of Kechris,
Pestov and Todorčević. Read inside `M`, with elements of `H` in place of embeddings of finite
substructures, the ordering property needs neither ultrahomogeneity nor a linear order.

## Main definitions

* `TauCeti.BinRel.HasOrderingProperty H r`: the ordering property.

## Main results

* `TauCeti.BinRel.isMinimal_orbitClosure_iff_hasOrderingProperty`: the orbit closure of `r` is
  minimal if and only if the ordering property holds.
* `TauCeti.BinRel.hasOrderingProperty_top`: a linear order has the ordering property for the group
  of all permutations.

## References

* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Definition 7.3 and Theorem 7.4.
* L. Nguyen Van Thé, *More on the Kechris–Pestov–Todorčević correspondence: precompact
  expansions*, Fund. Math. 222 (2013), Theorem 4.
-/

public section

open MulAction Pointwise

universe w

namespace TauCeti.BinRel

variable {M : Type w} {H : Subgroup (Equiv.Perm M)} {r : BinRel M}

/-- The **ordering property** of a relation `r` on `M`, usually a linear order, for a group `H` of
permutations: every finite `A` has a finite `B` such that for all translates `g • r` and `h • r`
some `k ∈ H` maps `A` into `B` and carries the restriction of `g • r` to `A` to that of `h • r`. -/
def HasOrderingProperty (H : Subgroup (Equiv.Perm M)) (r : BinRel M) : Prop :=
  ∀ A : Finset M, ∃ B : Finset M, ∀ g h : H, ∃ k : H, (∀ a ∈ A, k • a ∈ B) ∧
    ∀ a ∈ A, ∀ b ∈ A, (h • r) (k • a) (k • b) = (g • r) a b

/-- Unfolding lemma for `TauCeti.BinRel.HasOrderingProperty`. -/
theorem hasOrderingProperty_iff :
    HasOrderingProperty H r ↔ ∀ A : Finset M, ∃ B : Finset M, ∀ g h : H, ∃ k : H,
      (∀ a ∈ A, k • a ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ A, (h • r) (k • a) (k • b) = (g • r) a b :=
  Iff.rfl

/-- If the orbit closure of `r` is minimal, then for each translate `g • r` and finite `A` there is
a finite `B` as in the ordering property. -/
private theorem exists_finset_of_isMinimal (hmin : IsMinimal H (orbitClosure H r)) (A : Finset M)
    (g : H) : ∃ B : Finset M, ∀ h : H, ∃ k : H, (∀ a ∈ A, k • a ∈ B) ∧
      ∀ a ∈ A, ∀ b ∈ A, (h • r) (k • a) (k • b) = (g • r) a b := by
  classical
  let x₀ : orbitClosure H r := ⟨r, self_mem_orbitClosure H r⟩
  -- the relations that agree with `g • r` on `A` form an open set, and finitely many translates of
  -- it cover the orbit closure
  let U : Set (orbitClosure H r) := {s | ∀ a ∈ A, ∀ b ∈ A, (s : BinRel M) a b = (g • r) a b}
  have hU : IsOpen U :=
    (isOpen_setOf_forall_apply_eq A (fun a => a) (g • r)).preimage continuous_subtypeVal
  obtain ⟨T, hT⟩ := isCompact_univ.exists_finite_cover_smul H hU
    ⟨g • x₀, fun a _ b _ => by simp [x₀]⟩
  refine ⟨T • A, fun h => ?_⟩
  obtain ⟨k, hkT, hk⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (h • x₀)))
  refine ⟨k, fun a ha => Finset.smul_mem_smul hkT ha, fun a ha b hb => ?_⟩
  simpa [x₀, Subgroup.smul_def] using Set.mem_smul_set_iff_inv_smul_mem.1 hk a ha b hb

/-- **Minimality and the ordering property** (Kechris, Pestov and Todorčević, Theorem 7.4): the
orbit closure of `r` under `H` is minimal if and only if `r` has the ordering property for `H`. -/
theorem isMinimal_orbitClosure_iff_hasOrderingProperty :
    IsMinimal H (orbitClosure H r) ↔ HasOrderingProperty H r := by
  classical
  refine ⟨fun hmin A => ?_, fun hO => isMinimal_orbitClosure_iff.2 fun s hs =>
    mem_orbitClosure_iff.2 fun A => ?_⟩
  · choose B hB using exists_finset_of_isMinimal hmin A
    -- finitely many translates represent all restrictions to `A`
    let φ : H → A → A → Bool := fun g a b => (g • r) a b
    refine ⟨Finset.univ.biUnion fun p => B (Function.invFun φ p), fun g h => ?_⟩
    obtain ⟨k, hkB, hk⟩ := hB (Function.invFun φ (φ g)) h
    have hφ : φ (Function.invFun φ (φ g)) = φ g := Function.invFun_eq ⟨g, rfl⟩
    exact ⟨k, fun a ha => Finset.mem_biUnion.2 ⟨φ g, Finset.mem_univ _, hkB a ha⟩,
      fun a ha b hb => (hk a ha b hb).trans (congrFun₂ hφ ⟨a, ha⟩ ⟨b, hb⟩)⟩
  · -- `s` agrees with some `h • r` on the set `B` given by the ordering property for `A`
    obtain ⟨B, hB⟩ := hO A
    obtain ⟨h, hh⟩ := mem_orbitClosure_iff.1 hs B
    obtain ⟨k, hkB, hk⟩ := hB 1 h
    refine ⟨k⁻¹, fun a ha b hb => ?_⟩
    have := (hh _ (hkB a ha) _ (hkB b hb)).symm.trans (hk a ha b hb)
    simpa [Subgroup.smul_def] using this

/-- **A linear order of `M` has the ordering property for the group of all permutations of `M`.** -/
theorem hasOrderingProperty_top (hr : r ∈ linearOrders M) :
    HasOrderingProperty (⊤ : Subgroup (Equiv.Perm M)) r := fun A => ⟨A, fun g h => by
  -- `B = A` works: a permutation of `A` matches the restrictions of `g • r` and `h • r` to `A`
  obtain ⟨k, hkA, hk⟩ := exists_perm_mapsTo_apply_eq
    ((linearOrders M).smul_mem (h : Equiv.Perm M) hr)
    ((linearOrders M).smul_mem (g : Equiv.Perm M) hr) A
  exact ⟨⟨k, Subgroup.mem_top k⟩, fun a ha => hkA ha, fun a ha b hb => by
    simpa only [Subgroup.smul_def, Equiv.Perm.smul_def] using hk a ha b hb⟩⟩

end TauCeti.BinRel
