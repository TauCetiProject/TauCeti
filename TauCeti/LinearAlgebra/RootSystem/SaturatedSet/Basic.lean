/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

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
  saturated sets. `RootPairing.Equiv.coweightMap_mem_saturatedSet_flip_iff` is the version for
  coweights.
* `RootPairing.mem_saturatedSet_iff_rootLE`: a dominant integral weight is a member exactly when it
  lies below `μ`. For coefficients in `ℤ` there is
  `RootPairing.mem_saturatedSet_iff_rootLE_of_mem_dominantChamber`.
* `RootPairing.mem_saturatedSet_iff_dominantRepresentative_rootLE`: an integral weight is a member
  exactly when its dominant representative lies below `μ`.
* `RootPairing.sub_nsmul_root_mem_saturatedSet_of_le`: the set is convex along root strings.
* `RootPairing.exists_intCast_eq_coroot'_of_mem_saturatedSet`: its members are integral weights.
* `RootPairing.exists_weylGroup_smul_mem_dominantChamber_of_mem_saturatedSet`: its members have
  dominant Weyl conjugates, also for infinite root systems.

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
@[simp]
theorem Equiv.image_saturatedSet {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q) (μ : M) :
    e.weightEquiv '' P.saturatedSet b μ = Q.saturatedSet (b.map e) (e.weightEquiv μ) := by
  ext y
  obtain ⟨x, rfl⟩ := e.weightEquiv.surjective y
  rw [e.weightEquiv.injective.mem_set_image, mem_saturatedSet_iff, mem_saturatedSet_iff,
    e.weylGroupEquiv.surjective.forall]
  exact forall_congr' fun w ↦ by rw [e.weylGroupEquiv_smul, e.rootLE_weightEquiv_map_iff]

/-- An equivalence `e` of root pairings acts contravariantly on coweights. A coweight of the target
lies in a saturated set of coweights exactly when its image does. -/
@[simp]
theorem Equiv.coweightMap_mem_saturatedSet_flip_iff {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q)
    {μ y : N₂} :
    e.coweightMap y ∈ P.flip.saturatedSet b.flip (e.coweightMap μ) ↔
      y ∈ Q.flip.saturatedSet (b.map e).flip μ := by
  have h := congr(e.flip.weightEquiv y ∈ $(e.flip.image_saturatedSet (b := (b.map e).flip) μ))
  rw [e.flip.weightEquiv.injective.mem_set_image, Base.map_flip_map_flip] at h
  simpa using h.symm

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
  -- `x` and `sᵢ x` both lie below `μ`, so they differ by an element of the root lattice
  exact P.exists_intCast_eq_coroot'_of_forall_mem_support b (fun i hi ↦
    b.exists_intCast_eq_coroot'_of_sub_reflection_mem_rootSpan hi <|
      (P.exists_rootLE_and_rootLE_iff b).mp ⟨μ, rootLE_of_mem_saturatedSet hx,
        rootLE_of_mem_saturatedSet (reflection_mem_saturatedSet_iff.mpr hx)⟩) i

/-- **Every member of a saturated set has a dominant Weyl conjugate.** The root system need not be
finite: all conjugates of the member lie below `μ`, and one of minimal distance to `μ` is
dominant. -/
theorem exists_weylGroup_smul_mem_dominantChamber_of_mem_saturatedSet [PartialOrder R]
    [IsOrderedRing R] (hx : x ∈ P.saturatedSet b μ) :
    ∃ w : P.weylGroup, w • x ∈ dominantChamber P b := by
  classical
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨1, (mem_dominantChamber P b _).mpr fun _ _ ↦ (Subsingleton.elim _ _).le⟩
  have : CharZero R := AddMonoidWithOne.toCharZero
  -- Choose a conjugate `w x` for which `μ - w x` is a sum of the least number of simple roots.
  have hex : ∃ n : ℕ, ∃ (w : P.weylGroup) (f : ι → ℕ),
      μ - w • x = ∑ j ∈ b.support, f j • P.root j ∧ ∑ j ∈ b.support, f j = n :=
    let ⟨f, hf⟩ := (P.rootLE_iff_exists_nat b).mp (hx 1)
    ⟨_, 1, f, hf, rfl⟩
  obtain ⟨w, f, hf, hn⟩ := Nat.find_spec hex
  refine ⟨w, (mem_dominantChamber P b _).mpr fun i hi ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_intCast_eq_coroot'_of_mem_saturatedSet
    ((weylGroup_smul_mem_saturatedSet_iff w).mpr hx) i
  rw [hz]
  refine Int.cast_nonneg (not_lt.mp fun hz0 ↦ ?_)
  -- If `⟨w x, α_i^∨⟩ = z < 0`, then `μ - s_i w x = μ - w x + z α_i` needs fewer simple roots.
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hz0.le)
  obtain ⟨g, hg⟩ := (P.rootLE_iff_exists_nat b).mp (hx (weylGroup.ofIdx P i * w))
  have hsum : ∑ j ∈ b.support, ((g j : R) + if j = i then (m : R) else 0) • P.root j =
      ∑ j ∈ b.support, (f j : R) • P.root j := by
    have hzm : (z : R) = -m := by rw [← neg_eq_iff_eq_neg]; exact_mod_cast hm
    simp only [add_smul, Nat.cast_smul_eq_nsmul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', hi, ite_true, ← hf, ← hg, mul_smul, weylGroup.ofIdx_smul,
      Equiv.reflection_smul, P.reflection_apply, hz, hzm]
    generalize w • x = v
    module
  have h := linearIndepOn_finset_iffₛ.mp b.linearIndepOn_root _ _ hsum
  have hfg : ∑ j ∈ b.support, f j = ∑ j ∈ b.support, g j + m := by
    rw [← Finset.sum_congr rfl fun j hj ↦ show g j + (if j = i then m else 0) = f j from
      mod_cast h j hj, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi]
  exact Nat.find_min hex (m := ∑ j ∈ b.support, g j) (by omega) ⟨_, g, hg, rfl⟩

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

/-- Over `ℤ`, where all weights are integral, a dominant weight belongs to the saturated set of `μ`
exactly when it lies below `μ`. -/
theorem mem_saturatedSet_iff_rootLE_of_mem_dominantChamber {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base} {μ x : M}
    (hx : x ∈ dominantChamber P b) : x ∈ P.saturatedSet b μ ↔ P.rootLE b x μ :=
  have := b.isReduced
  mem_saturatedSet_iff_rootLE fun i hi ↦
    Int.eq_ofNat_of_zero_le ((mem_dominantChamber P b x).mp hx i hi)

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
