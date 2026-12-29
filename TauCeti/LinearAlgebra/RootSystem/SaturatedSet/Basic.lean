/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# The weights whose Weyl conjugates all lie below a given weight

For a base `b` of a root pairing `P` and a weight `μ`, `RootPairing.saturatedSet P b μ` is the set
of weights `x` such that `w x ≤ μ` in integral root dominance for every `w` in the Weyl group. When
`μ` is dominant integral it is the saturated set of weights with highest weight `μ`, that is the
set of weights of the irreducible representation with that highest weight in characteristic zero.
For a dominant coweight `μ`, taken with `P.flip` and `b.flip`, it consists of the coweights `ν`
whose translation elements `t^ν` lie in the Schubert variety attached to `μ`.

The definition needs no order on the coefficient ring. For an integral weight it has the usual
form: the dominant weight in the Weyl orbit of `x` lies below `μ`.

## Main definitions

* `RootPairing.saturatedSet P b μ`: the weights all of whose Weyl conjugates lie below `μ`.

## Main results

* `RootPairing.weylGroup_smul_mem_saturatedSet_iff`: the set is stable under the Weyl group.
* `RootPairing.Equiv.image_saturatedSet`: an equivalence of root pairings carries saturated sets to
  saturated sets.
* `RootPairing.mem_saturatedSet_iff_rootLE`: a dominant integral weight is a member exactly when it
  lies below `μ`.
* `RootPairing.mem_saturatedSet_iff_dominantRepresentative_rootLE`: an integral weight is a member
  exactly when its dominant representative lies below `μ`.
* `RootPairing.sub_nsmul_root_mem_saturatedSet_of_le`: the set is convex along root strings.
* `RootPairing.exists_intCast_eq_coroot'_of_mem_saturatedSet`: its members are integral weights.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §13.4 and
  §21.3.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-- The weights all of whose Weyl conjugates lie below `μ` in integral root dominance. For a
dominant integral `μ` this is the saturated set of weights with highest weight `μ`. -/
def saturatedSet (μ : M) : Set M := {x | ∀ w : P.weylGroup, P.rootLE b (w • x) μ}

variable {P b} {μ ν x : M} {i : ι}

/-- Membership in the saturated set: every Weyl conjugate lies below `μ`. -/
theorem mem_saturatedSet_iff :
    x ∈ P.saturatedSet b μ ↔ ∀ w : P.weylGroup, P.rootLE b (w • x) μ :=
  Iff.rfl

/-- A member of the saturated set of `μ` lies below `μ`. -/
theorem rootLE_of_mem_saturatedSet (hx : x ∈ P.saturatedSet b μ) : P.rootLE b x μ := by
  simpa using hx 1

/-- **The saturated set is stable under the Weyl group.** -/
@[simp]
theorem weylGroup_smul_mem_saturatedSet_iff (w : P.weylGroup) :
    w • x ∈ P.saturatedSet b μ ↔ x ∈ P.saturatedSet b μ := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [← mul_smul, inv_mul_cancel_right] using h (v * w⁻¹)
  · simpa only [← mul_smul] using h (v * w)

/-- The saturated set is stable under the reflections. -/
@[simp]
theorem reflection_mem_saturatedSet_iff :
    P.reflection i x ∈ P.saturatedSet b μ ↔ x ∈ P.saturatedSet b μ := by
  simpa only [weylGroup.ofIdx_smul, Equiv.reflection_smul] using
    weylGroup_smul_mem_saturatedSet_iff (x := x) (b := b) (μ := μ) (weylGroup.ofIdx P i)

/-- The saturated set grows with `μ`. -/
theorem saturatedSet_mono (h : P.rootLE b μ ν) : P.saturatedSet b μ ⊆ P.saturatedSet b ν :=
  fun _ hx w ↦ P.rootLE_trans b (hx w) h

/-- **An equivalence of root pairings carries saturated sets to saturated sets** for the transported
base. -/
theorem Equiv.image_saturatedSet {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q) (μ : M) :
    e.weightEquiv '' P.saturatedSet b μ = Q.saturatedSet (b.map e) (e.weightEquiv μ) := by
  classical
  have hle (x y : M) : Q.rootLE (b.map e) (e.weightEquiv x) (e.weightEquiv y) ↔ P.rootLE b x y :=
    e.rootLE_weightMap_iff _ (by simp [Base.support_map_eq]) x y
  ext y
  obtain ⟨x, rfl⟩ := e.weightEquiv.surjective y
  rw [e.weightEquiv.injective.mem_set_image, mem_saturatedSet_iff, mem_saturatedSet_iff,
    e.weylGroupEquiv.surjective.forall]
  exact forall_congr' fun w ↦ by rw [e.weylGroupEquiv_smul, hle]

/-- **The saturated set is convex along root strings**: if `x` and `x - n α` are members, so is
`x - m α` for every natural number `m ≤ n`. -/
theorem sub_nsmul_root_mem_saturatedSet_of_le {m n : ℕ} (hmn : m ≤ n)
    (hx : x ∈ P.saturatedSet b μ) (hn : x - n • P.root i ∈ P.saturatedSet b μ) :
    x - m • P.root i ∈ P.saturatedSet b μ := by
  intro w
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  -- `w (x - m α)` lies below `w x` if `w α` is positive, and below `w (x - n α)` if it is negative
  obtain hpos | hneg := b.root_mem_or_neg_mem (P.weylGroupToPerm w i)
  · refine P.rootLE_trans b ?_ (hx w)
    rw [rootLE_iff_sub_mem_posRootCone, ← smul_sub, sub_sub_cancel, smul_comm,
      P.weylGroup_apply_root]
    exact nsmul_mem ((posRootCone_def P b).symm ▸ hpos) m
  · refine P.rootLE_trans b ?_ (hn w)
    rw [rootLE_iff_sub_mem_posRootCone, ← smul_sub, add_smul, ← sub_sub, sub_sub_cancel_left,
      ← smul_neg, smul_comm, smul_neg, P.weylGroup_apply_root]
    exact nsmul_mem ((posRootCone_def P b).symm ▸ hneg) k

/-- **The members of a saturated set are integral**: every coroot takes an integer value on a
member. -/
theorem exists_intCast_eq_coroot'_of_mem_saturatedSet
    (hx : x ∈ P.saturatedSet b μ) (i : ι) : ∃ z : ℤ, P.coroot' i x = z := by
  classical
  -- `⟨x, α^∨⟩ α = x - s_α x` is a difference of two members of the positive root cone
  refine P.exists_intCast_eq_coroot'_of_forall_mem_support b (fun i hi ↦ ?_) i
  obtain ⟨f, hf⟩ := (P.rootLE_iff_exists_nat b).mp (rootLE_of_mem_saturatedSet hx)
  obtain ⟨g, hg⟩ := (P.rootLE_iff_exists_nat b).mp
    (rootLE_of_mem_saturatedSet (reflection_mem_saturatedSet_iff (i := i).mpr hx))
  have hsum : ∑ j ∈ b.support, ((g j : R) - f j) • P.root j =
      ∑ j ∈ b.support, (if j = i then P.coroot' i x else 0) • P.root j := by
    simp only [sub_smul, Nat.cast_smul_eq_nsmul, Finset.sum_sub_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', hi, ite_true, ← hf, ← hg, P.reflection_apply]
    abel
  have h := linearIndepOn_finset_iffₛ.mp b.linearIndepOn_root _ _ hsum i hi
  exact ⟨g i - f i, by simpa using h.symm⟩

section Dominant

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **A dominant integral weight belongs to the saturated set of `μ` exactly when it lies below
`μ`.** -/
theorem mem_saturatedSet_iff_rootLE [CharZero R]
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) :
    x ∈ P.saturatedSet b μ ↔ P.rootLE b x μ :=
  ⟨rootLE_of_mem_saturatedSet, fun h w ↦
    P.rootLE_trans b ((P.rootLE_iff_sub_mem_posRootCone b).mpr
      (sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hx w)) h⟩

/-- A dominant integral weight belongs to its own saturated set. -/
theorem self_mem_saturatedSet [CharZero R] (hμ : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i μ = n) :
    μ ∈ P.saturatedSet b μ :=
  (mem_saturatedSet_iff_rootLE hμ).mpr (P.rootLE_refl b μ)

/-- **An integral weight belongs to the saturated set of `μ` exactly when its dominant
representative lies below `μ`.** -/
theorem mem_saturatedSet_iff_dominantRepresentative_rootLE [LinearOrder R] [IsOrderedRing R]
    (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) :
    x ∈ P.saturatedSet b μ ↔ P.rootLE b (P.dominantRepresentative b x) μ := by
  obtain ⟨w, hw : w • x = _⟩ := P.dominantRepresentative_mem_orbit b x
  rw [← hw, ← mem_saturatedSet_iff_rootLE, weylGroup_smul_mem_saturatedSet_iff]
  intro i hi
  obtain ⟨n, hn⟩ :=
    P.exists_intCast_eq_coroot'_of_forall_mem_support b hx ((P.weylGroupToPerm w).symm i)
  have hdom := (mem_dominantChamber P b _).mp
    (P.dominantRepresentative_mem_dominantChamber b x) i hi
  have hval : P.coroot' i (w • x) = n := by
    rw [← hn, ← coroot'_weylGroupToPerm_smul P w ((P.weylGroupToPerm w).symm i) x,
      _root_.Equiv.apply_symm_apply]
  rw [← hw, hval] at hdom
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.mp hdom)
  exact ⟨m, by simpa using hval⟩

end Dominant

end RootPairing
