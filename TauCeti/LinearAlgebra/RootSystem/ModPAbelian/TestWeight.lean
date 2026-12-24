/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.Coweight
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull

/-!
# The root bound of the minuscule test weights

Let `μ` be a coweight of mod `p` abelian type and let `lam ≤ μ` be a dominant coweight. The tangent
space of the affine Schubert variety of `μ` at the point `t^lam` is bounded above by means of the
minuscule representations `V(ωᵢ)` at the test nodes `i`. The bounds are expressed through the
**gaps** `⟨ωᵢ, μ⟩ - ⟨χ, lam⟩` of the weights `χ` of `V(ωᵢ)`. These weights form the Weyl orbit of
`ωᵢ`, because `ωᵢ` is minuscule. In the direction of a root `α`, the bound is the least gap `j_α` of
a weight `χ` for which `χ + α` is again a weight, which means that `⟨χ, α^∨⟩ = -1`.

On the other side, explicit curves show that the tangent space contains the directions of `α` up to
the largest `k_α` for which the dominant representative of `lam - k_α α^∨` is still `≤ μ`. This file
proves the finite statement `j_α = k_α`, by which the two bounds meet. The affine Schubert varieties
themselves do not appear.

The argument is that the dominance test at the test nodes applies to any coweight `y` in the coset
of `μ`: the largest value of `y` on the Weyl orbit of `ωᵢ` is the value of its dominant
representative on `ωᵢ`. For `y = lam - n α^∨` only the weights with `⟨χ, α^∨⟩ = -1` give a condition
on `n`, and that condition is that `n` is at most the gap.

## Main definitions

* `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily`: a family of characters that are
  minuscule fundamental weights at the test nodes.
* `RootPairing.Base.ModPAbelianLabelling.testGaps`: the gaps of the weights in a given set.
* `RootPairing.Base.ModPAbelianLabelling.rootTangentBound`: the least gap `j_α`.

## Main results

* `RootPairing.Base.ModPAbelianLabelling.rootLE_dominantRepresentative_iff`: the dominance test for
  the dominant representative of an arbitrary coweight.
* `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily.isLeast_rootTangentBound`: some
  weight attains `j_α`.
* `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily.isGreatest_rootTangentBound`:
  `j_α = k_α`.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Proposition 4.2.13, §4.2.15 and Corollary 4.2.19.
-/

public section

open MulAction TauCeti

namespace RootPairing.Base.ModPAbelianLabelling

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  {b : P.Base} (L : b.ModPAbelianLabelling κ)

/-! ### Minuscule test weights and their gaps -/

/-- The characters `ωᵢ` are **minuscule test weights** for a labelling if at every test node `i` the
character `ωᵢ` is minuscule and is the `i`-th fundamental weight on the coroots: it pairs to `1`
with the simple coroot `αᵢ^∨` and to `0` with the other simple coroots. Nothing is required of `ωᵢ`
at the other nodes. -/
structure IsMinusculeTestFamily (ω : b.support → X) : Prop where
  /-- The test weight at `i` is minuscule. -/
  isMinuscule {i : b.support} (hi : i ∈ L.testNodes) : P.IsMinuscule (ω i)
  /-- The test weight at `i` pairs to `1` with the simple coroot at `i`. -/
  coroot'_self {i : b.support} (hi : i ∈ L.testNodes) : P.coroot' i (ω i) = 1
  /-- The test weight at `i` pairs to `0` with the other simple coroots. -/
  coroot'_of_ne {i j : b.support} (hi : i ∈ L.testNodes) (hij : i ≠ j) : P.coroot' j (ω i) = 0

/-- The **gaps** `⟨ωᵢ, μ⟩ - ⟨χ, lam⟩` of the weights `χ` in the set `S`, where `i` runs through the
test nodes and `χ` through the Weyl orbit of `ωᵢ`. -/
def testGaps (ω : b.support → X) (μ lam : Y) (S : Set X) : Set ℤ :=
  {z | ∃ i ∈ L.testNodes, ∃ χ ∈ orbit P.weylGroup (ω i), χ ∈ S ∧
    P.toLinearMap (ω i) μ - P.toLinearMap χ lam = z}

/-- **The root bound** `j_α` of the test weights: the least gap `⟨ωᵢ, μ⟩ - ⟨χ, lam⟩` of a weight `χ`
with `⟨χ, α^∨⟩ = -1`. For minuscule test weights the condition on `χ` says that `χ + α` is again in
the Weyl orbit of `ωᵢ` (`RootPairing.IsMinuscule.add_root_mem_orbit_weylGroup_iff`). -/
noncomputable def rootTangentBound (ω : b.support → X) (μ lam : Y) (α : ι) : ℤ :=
  sInf (L.testGaps ω μ lam {χ | P.coroot' α χ = -1})

variable {L} {ω : b.support → X} {μ lam : Y} {S : Set X}

/-- An integer is a gap if and only if it is the gap of some weight. -/
theorem mem_testGaps {z : ℤ} : z ∈ L.testGaps ω μ lam S ↔
    ∃ i ∈ L.testNodes, ∃ χ ∈ orbit P.weylGroup (ω i), χ ∈ S ∧
      P.toLinearMap (ω i) μ - P.toLinearMap χ lam = z := Iff.rfl

/-- A property holds for all gaps if and only if it holds for the gap of each weight. -/
theorem forall_mem_testGaps {p : ℤ → Prop} : (∀ z ∈ L.testGaps ω μ lam S, p z) ↔
    ∀ i ∈ L.testNodes, ∀ χ ∈ orbit P.weylGroup (ω i), χ ∈ S →
      p (P.toLinearMap (ω i) μ - P.toLinearMap χ lam) := by
  simp only [mem_testGaps]
  grind

/-- There is a gap of a weight in `S` if and only if some weight in the orbits lies in `S`. -/
theorem testGaps_nonempty_iff : (L.testGaps ω μ lam S).Nonempty ↔
    ∃ i ∈ L.testNodes, ∃ χ ∈ orbit P.weylGroup (ω i), χ ∈ S :=
  ⟨fun ⟨_, i, hi, χ, hχ, hS, _⟩ ↦ ⟨i, hi, χ, hχ, hS⟩,
    fun ⟨i, hi, χ, hχ, hS⟩ ↦ ⟨_, i, hi, χ, hχ, hS, rfl⟩⟩

variable (L ω μ lam S) in
/-- There are finitely many gaps, because the Weyl group is finite. -/
theorem finite_testGaps [Finite ι] : (L.testGaps ω μ lam S).Finite := by
  have := b.isReduced
  have := P.finite_weylGroup_of_base b
  refine (Set.finite_range fun p : b.support × P.weylGroup ↦
    P.toLinearMap (ω p.1) μ - P.toLinearMap (p.2 • ω p.1) lam).subset ?_
  rintro _ ⟨i, -, _, ⟨w, rfl⟩, -, rfl⟩
  exact ⟨(i, w), rfl⟩

/-- If some weight in the orbits lies in `S`, then the infimum of the gaps of `S` is attained. -/
theorem isLeast_sInf_testGaps [Finite ι] (h : (L.testGaps ω μ lam S).Nonempty) :
    IsLeast (L.testGaps ω μ lam S) (sInf (L.testGaps ω μ lam S)) :=
  have hbdd := (L.finite_testGaps ω μ lam S).bddBelow
  ⟨Int.csInf_mem h hbdd, fun _ hz ↦ csInf_le hbdd hz⟩

/-- If the test weights are dominant and `lam ≤ μ` is dominant, then the gaps are nonnegative. -/
theorem nonneg_of_mem_testGaps [Finite ι] (hω : ∀ i ∈ L.testNodes, ω i ∈ dominantChamber P b)
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ) {z : ℤ}
    (hz : z ∈ L.testGaps ω μ lam S) : 0 ≤ z := by
  obtain ⟨i, hi, χ, hχ, -, rfl⟩ := hz
  exact sub_nonneg.mpr <| P.toLinearMap_le_of_mem_orbit_weylGroup b (hω i hi) hlam
    (P.flip.rootConeLE_of_rootLE b.flip hle) hχ

/-- **The dominance test for an arbitrary coweight.** Let `μ` be of mod `p` abelian type and let `y`
be any coweight in the same coset of the coroot lattice. For each test node `i` let `ωᵢ` be a
character that is a positive multiple `cᵢ` of the `i`-th fundamental weight on the simple coroots.
Then the dominant representative of `y` is `≤ μ` in the coroot order exactly when
`⟨χ, y⟩ ≤ ⟨ωᵢ, μ⟩` for every test node `i` and every `χ` in the Weyl orbit of `ωᵢ`. -/
theorem rootLE_dominantRepresentative_iff [Finite ι] [P.flip.IsReduced]
    [DecidableEq ι] {y : Y} (hμ : μ ∈ L.modPAbelianCoweights) (hy : μ - y ∈ P.corootSpan ℤ)
    {c : b.support → ℤ} (hc : ∀ i ∈ L.testNodes, 0 < c i)
    (hω : ∀ i ∈ L.testNodes, ∀ j : b.support, P.coroot' j (ω i) = if i = j then c i else 0) :
    P.flip.rootLE b.flip (P.flip.dominantRepresentative b.flip y) μ ↔
      ∀ i ∈ L.testNodes, ∀ χ ∈ orbit P.weylGroup (ω i),
        P.toLinearMap χ y ≤ P.toLinearMap (ω i) μ := by
  have hmk : μ - P.flip.dominantRepresentative b.flip y ∈ P.corootSpan ℤ := by
    have h := P.flip.mk_rootSpan_dominantRepresentative (b := b.flip) y
    rw [Submodule.Quotient.eq] at h
    simpa using sub_mem hy h
  rw [L.rootLE_flip_iff_of_mem_modPAbelianCoweights hμ
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip y) hmk hc hω]
  refine forall₂_congr fun i hi ↦ ?_
  have hdom : ω i ∈ dominantChamber P b := by
    refine (mem_dominantChamber _ _ _).mpr fun j hj ↦ ?_
    rw [hω i hi ⟨j, hj⟩]
    split_ifs
    exacts [(hc i hi).le, le_rfl]
  rw [isLUB_le_iff (P.isGreatest_toLinearMap_image_orbit b hdom y).isLUB, mem_upperBounds,
    Set.forall_mem_image]

namespace IsMinusculeTestFamily

/-- The pairings of a test weight with the simple coroots, as a case distinction. -/
theorem coroot'_eq_ite [DecidableEq ι] (hω : L.IsMinusculeTestFamily ω) {i : b.support}
    (hi : i ∈ L.testNodes) (j : b.support) : P.coroot' j (ω i) = if i = j then 1 else 0 := by
  split_ifs with hij
  · exact hij ▸ hω.coroot'_self hi
  · exact hω.coroot'_of_ne hi hij

/-- The test weights are dominant. -/
theorem mem_dominantChamber (hω : L.IsMinusculeTestFamily ω) {i : b.support}
    (hi : i ∈ L.testNodes) : ω i ∈ dominantChamber P b := by
  classical
  refine (RootPairing.mem_dominantChamber _ _ _).mpr fun j hj ↦ ?_
  rw [hω.coroot'_eq_ite hi ⟨j, hj⟩]
  split_ifs <;> simp

/-- The weights in the Weyl orbits of the test weights are minuscule. -/
theorem isMinuscule_of_mem_orbit (hω : L.IsMinusculeTestFamily ω) {i : b.support}
    (hi : i ∈ L.testNodes) {χ : X} (hχ : χ ∈ orbit P.weylGroup (ω i)) : P.IsMinuscule χ := by
  obtain ⟨w, rfl⟩ := hχ
  exact (hω.isMinuscule hi).smul w

variable [Finite ι]

/-! ### The root bound -/

/-- **The translates of `lam` along a coroot, tested by minuscule weights**: for `n ≥ 0` the
dominant representative of `lam - n α^∨` is `≤ μ` exactly when `n` is at most the gap of every
weight `χ` with `⟨χ, α^∨⟩ = -1`. The other weights give no condition, because `lam ≤ μ`. -/
theorem rootLE_dominantRepresentative_sub_iff [P.flip.IsReduced]
    (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ) (α : ι) {n : ℤ} (hn : 0 ≤ n) :
    P.flip.rootLE b.flip (P.flip.dominantRepresentative b.flip (lam - n • P.coroot α)) μ ↔
      ∀ z ∈ L.testGaps ω μ lam {χ | P.coroot' α χ = -1}, n ≤ z := by
  classical
  have hmem : μ - (lam - n • P.coroot α) ∈ P.corootSpan ℤ := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem (P.flip.sub_mem_rootSpan_of_rootLE b.flip hle)
      (zsmul_mem (Submodule.subset_span (Set.mem_range_self α)) n)
  rw [rootLE_dominantRepresentative_iff hμ hmem (fun _ _ ↦ zero_lt_one)
    fun _ ↦ hω.coroot'_eq_ite, forall_mem_testGaps]
  refine forall₂_congr fun i hi ↦ forall₂_congr fun χ hχ ↦ ?_
  have h0 := P.toLinearMap_le_of_mem_orbit_weylGroup b (hω.mem_dominantChamber hi) hlam
    (P.flip.rootConeLE_of_rootLE b.flip hle) hχ
  have h1 := (abs_le.mp (isMinuscule_iff.mp (hω.isMinuscule_of_mem_orbit hi hχ) α)).1
  rw [map_sub, map_zsmul, ← LinearMap.flip_apply P.toLinearMap χ (P.coroot α), smul_eq_mul,
    Set.mem_ofPred_eq]
  refine ⟨fun h h2 ↦ ?_, fun h ↦ ?_⟩
  · rw [h2] at h
    linarith
  · obtain h2 | h2 := h1.eq_or_lt
    · rw [← h2]
      linarith [h h2.symm]
    · nlinarith

/-- For every root `α` some weight in the Weyl orbit of a test weight pairs to `-1` with `α^∨`, so
the set of gaps defining the root bound is not empty. -/
theorem testGaps_coroot'_eq_neg_one_nonempty (hω : L.IsMinusculeTestFamily ω) (μ lam : Y) (α : ι) :
    (L.testGaps ω μ lam {χ | P.coroot' α χ = -1}).Nonempty := by
  classical
  have := b.flip.isReduced
  -- Otherwise `-α^∨` is nonpositive on all these weights, so its dominant representative `d` lies
  -- below `0`.
  by_contra h
  rw [testGaps_nonempty_iff] at h
  push Not at h
  have hle := (rootLE_dominantRepresentative_iff (zero_mem _) (y := -P.coroot α)
    (by simpa using (Submodule.subset_span (Set.mem_range_self α) : P.coroot α ∈ P.corootSpan ℤ))
    (fun _ _ ↦ zero_lt_one) fun _ ↦ hω.coroot'_eq_ite).mpr fun i hi χ hχ ↦ by
      have h1 := (abs_le.mp (isMinuscule_iff.mp (hω.isMinuscule_of_mem_orbit hi hχ) α)).1
      have h2 : -1 < P.coroot' α χ := lt_of_le_of_ne h1 (Ne.symm (h i hi χ hχ))
      rw [LinearMap.flip_apply] at h2
      rw [map_neg, map_zero]
      omega
  -- The Weyl translates of `-α^∨` lie below `d`, and `α^∨` is one of them.
  have key (w : P.flip.weylGroup) : P.flip.rootConeLE b.flip (w • -P.coroot α) 0 := by
    have hd := P.flip.dominantRepresentative_mem_dominantChamber b.flip (-P.coroot α)
    obtain ⟨u, hu⟩ := P.flip.dominantRepresentative_mem_orbit b.flip (-P.coroot α)
    have h := P.flip.rootConeLE_weylGroup_smul_of_mem_dominantChamber b.flip hd (w * u⁻¹)
    rw [← hu, mul_smul, inv_smul_smul] at h
    exact P.flip.rootConeLE_trans b.flip h (hu ▸ P.flip.rootConeLE_of_rootLE b.flip hle)
  have h1 := key 1
  have h2 := key (weylGroup.ofIdx P.flip α)
  rw [one_smul] at h1
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, map_neg, ← P.flip_root, reflection_apply_self,
    neg_neg, ← neg_zero, ← neg_neg (P.flip.root α), rootConeLE_neg_iff] at h2
  exact P.flip.ne_zero α (neg_eq_zero.mp (P.flip.rootConeLE_antisymm b.flip h1 h2))

/-- **The root bound is attained**: `j_α` is the least gap of a weight `χ` with
`⟨χ, α^∨⟩ = -1`. -/
theorem isLeast_rootTangentBound (hω : L.IsMinusculeTestFamily ω) (μ lam : Y) (α : ι) :
    IsLeast (L.testGaps ω μ lam {χ | P.coroot' α χ = -1}) (L.rootTangentBound ω μ lam α) :=
  isLeast_sInf_testGaps (hω.testGaps_coroot'_eq_neg_one_nonempty μ lam α)

/-- The root bound is nonnegative. -/
theorem rootTangentBound_nonneg (hω : L.IsMinusculeTestFamily ω)
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ) (α : ι) :
    0 ≤ L.rootTangentBound ω μ lam α :=
  nonneg_of_mem_testGaps (fun _ ↦ hω.mem_dominantChamber) hlam hle
    (hω.isLeast_rootTangentBound μ lam α).1

/-- An integer `n ≥ 0` is at most the root bound `j_α` exactly when the dominant representative of
`lam - n α^∨` is `≤ μ`. In particular the latter condition is inherited by smaller `n`. -/
theorem le_rootTangentBound_iff [P.flip.IsReduced] (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights)
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ) (α : ι) {n : ℤ}
    (hn : 0 ≤ n) : n ≤ L.rootTangentBound ω μ lam α ↔
      P.flip.rootLE b.flip (P.flip.dominantRepresentative b.flip (lam - n • P.coroot α)) μ := by
  rw [hω.rootLE_dominantRepresentative_sub_iff hμ hlam hle α hn,
    le_isGLB_iff (hω.isLeast_rootTangentBound μ lam α).isGLB, mem_lowerBounds]

/-- **The root bound is sharp**, `j_α = k_α`: the least gap `j_α` of a weight `χ` with
`⟨χ, α^∨⟩ = -1` is the largest `n ≥ 0` for which the dominant representative of `lam - n α^∨` is
`≤ μ`. -/
theorem isGreatest_rootTangentBound [P.flip.IsReduced] (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ) (α : ι) :
    IsGreatest {n : ℤ | 0 ≤ n ∧
      P.flip.rootLE b.flip (P.flip.dominantRepresentative b.flip (lam - n • P.coroot α)) μ}
      (L.rootTangentBound ω μ lam α) := by
  have h0 := hω.rootTangentBound_nonneg hlam hle α
  exact ⟨⟨h0, (hω.le_rootTangentBound_iff hμ hlam hle α h0).mp le_rfl⟩,
    fun n hn ↦ (hω.le_rootTangentBound_iff hμ hlam hle α hn.1).mpr hn.2⟩

end IsMinusculeTestFamily

end RootPairing.Base.ModPAbelianLabelling
