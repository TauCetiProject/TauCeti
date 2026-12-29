/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import TauCeti.ModelTheory.RelationalConfiguration.BinRel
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

open MulAction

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
  have : CompactSpace (orbitClosure H r) :=
    isCompact_iff_compactSpace.1 (isClosed_orbitClosure H r).isCompact
  let x₀ : orbitClosure H r := ⟨r, self_mem_orbitClosure H r⟩
  -- the relations that agree with `g • r` on `A` form an open set, and finitely many translates of
  -- it cover the orbit closure
  let U : Set (orbitClosure H r) := {s | ∀ a ∈ A, ∀ b ∈ A, (s : BinRel M) a b = (g • r) a b}
  have hU : IsOpen U :=
    (isOpen_setOf_forall_apply_eq A id (g • r)).preimage continuous_subtypeVal
  obtain ⟨T, hT⟩ := isCompact_univ.exists_finite_cover_smul H hU
    ⟨g • x₀, fun a _ b _ => by simp [x₀]⟩
  refine ⟨T.biUnion fun k => A.image (k • ·), fun h => ?_⟩
  obtain ⟨k, hkT, hk⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (h • x₀)))
  refine ⟨k, fun a ha => Finset.mem_biUnion.2 ⟨k, hkT, Finset.mem_image_of_mem _ ha⟩,
    fun a ha b hb => ?_⟩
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
  classical
  have := mem_linearOrders.1 hr
  let _ : LinearOrder M := linearOrderOfSTO fun x y => r x y = true
  -- the strict order of `linearOrderOfSTO` is by definition the given relation
  have hlt (x y : M) : x < y ↔ r x y = true := Iff.rfl
  have hcard (g : (⊤ : Subgroup (Equiv.Perm M))) : (A.image (g⁻¹ • ·)).card = A.card :=
    Finset.card_image_of_injective _ (MulAction.injective _)
  -- the increasing bijection from `g⁻¹ • A` onto `h⁻¹ • A`
  let e := ((A.image (g⁻¹ • ·)).orderIsoOfFin (hcard g)).symm.trans
    ((A.image (h⁻¹ • ·)).orderIsoOfFin (hcard h))
  let ι (a : A) : A.image (g⁻¹ • ·) := ⟨g⁻¹ • (a : M), Finset.mem_image_of_mem _ a.property⟩
  have hι : Function.Injective ι := fun a b hab =>
    Subtype.ext (MulAction.injective g⁻¹ (congrArg Subtype.val hab))
  obtain ⟨k, hk⟩ := Equiv.Perm.exists_extending_pair Subtype.val (fun a => h • (e (ι a) : M))
    Subtype.val_injective
    ((MulAction.injective h).comp (Subtype.val_injective.comp (e.injective.comp hι)))
  have hk' (a : A) : (⟨k, Subgroup.mem_top k⟩ : (⊤ : Subgroup (Equiv.Perm M))) • (a : M) =
      h • (e (ι a) : M) := by
    simpa [Subgroup.smul_def] using hk a
  refine ⟨⟨k, Subgroup.mem_top k⟩, fun a ha => ?_, fun a ha b hb => Bool.eq_iff_iff.2 ?_⟩
  · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 (e (ι ⟨a, ha⟩)).property
    rwa [hk' ⟨a, ha⟩, ← hbe, smul_inv_smul]
  · rw [hk' ⟨a, ha⟩, hk' ⟨b, hb⟩]
    have : r (e (ι ⟨a, ha⟩)) (e (ι ⟨b, hb⟩)) = true ↔ r (g⁻¹ • a) (g⁻¹ • b) = true := by
      rw [← hlt, ← hlt, Subtype.coe_lt_coe, e.lt_iff_lt, ← Subtype.coe_lt_coe]
    simpa [Subgroup.smul_def] using this⟩

end TauCeti.BinRel
