/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.Coweight
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.StringLength
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The root bound of the minuscule test weights

Let `μ` be a coweight of mod `p` abelian type and let `lam ≤ μ` be a dominant coweight. The tangent
space of the affine Schubert variety of `μ` at the point `t^lam` is bounded above by means of the
minuscule representations `V(ωᵢ)` at the test nodes `i`. The bounds are expressed through the
**gaps** `⟨ωᵢ, μ⟩ - ⟨χ, lam⟩` of the weights `χ` of `V(ωᵢ)`. These weights form the Weyl orbit of
`ωᵢ`, because `ωᵢ` is minuscule. In the direction of a root `α`, the bound is the least gap `j_α` of
a weight `χ` for which `χ + α` is again a weight, which means that `⟨χ, α^∨⟩ = -1`.

On the other side, explicit curves show that the tangent space contains the directions of `α` up to
the largest `k_α` for which the dominant representative of `lam - k_α α^∨` is still `≤ μ`; this is
`RootPairing.saturatedStringLength`, applied to coweights. This file proves the finite statement
`j_α = k_α`, by which the two bounds meet. The affine Schubert varieties themselves do not appear.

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
* `rootTangentBound_eq_saturatedStringLength`, in the namespace
  `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily`: `j_α = k_α`.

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
with `⟨χ, α^∨⟩ = -1`. If there are finitely many roots, the condition on `χ` says that `χ + α` is
again in the Weyl orbit of `ωᵢ` (`RootPairing.InvariantForm.add_root_mem_orbit_weylGroup_iff`). -/
noncomputable def rootTangentBound (ω : b.support → X) (μ lam : Y) (α : ι) : ℤ :=
  sInf (L.testGaps ω μ lam {χ | P.coroot' α χ = -1})

variable {L} {ω : b.support → X} {μ lam : Y} {S : Set X}

/-- An integer is a gap if and only if it is the gap of some weight. -/
@[simp]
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
  have := P.finite_weylGroup_of_isCrystallographic
  refine (Set.finite_range fun p : b.support × P.weylGroup ↦
    P.toLinearMap (ω p.1) μ - P.toLinearMap (p.2 • ω p.1) lam).subset ?_
  rintro _ ⟨i, -, _, ⟨w, rfl⟩, -, rfl⟩
  exact ⟨(i, w), rfl⟩

/-- If some weight in the orbits lies in `S`, then the infimum of the gaps of `S` is attained. -/
theorem isLeast_sInf_testGaps [Finite ι] (h : (L.testGaps ω μ lam S).Nonempty) :
    IsLeast (L.testGaps ω μ lam S) (sInf (L.testGaps ω μ lam S)) :=
  h.isLeast_csInf (L.finite_testGaps ω μ lam S)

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
    rw [Submodule.Quotient.eq, rootSpan_flip] at h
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
    exact add_mem (P.rootSpan_flip ℤ ▸ P.flip.sub_mem_rootSpan_of_rootLE b.flip hle)
      (zsmul_mem (Submodule.subset_span (Set.mem_range_self α)) n)
  rw [rootLE_dominantRepresentative_iff hμ hmem (fun _ _ ↦ zero_lt_one)
    fun _ ↦ hω.coroot'_eq_ite, forall_mem_testGaps]
  refine forall₂_congr fun i hi ↦ forall₂_congr fun χ hχ ↦ ?_
  have h0 := P.toLinearMap_le_of_mem_orbit_weylGroup b (hω.mem_dominantChamber hi) hlam
    (P.flip.rootConeLE_of_rootLE b.flip hle) hχ
  have h1 := (abs_le.mp (isMinuscule_iff.mp ((hω.isMinuscule hi).of_mem_orbit hχ) α)).1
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
      have h1 := (abs_le.mp (isMinuscule_iff.mp ((hω.isMinuscule hi).of_mem_orbit hχ) α)).1
      have h2 : -1 < P.coroot' α χ := lt_of_le_of_ne h1 (Ne.symm (h i hi χ hχ))
      rw [LinearMap.flip_apply] at h2
      rw [map_neg, map_zero]
      omega
  -- But `0` is the only dominant coweight below `0`, and it is not in the orbit of `-α^∨`.
  have : P.flip.flip.IsReduced := b.isReduced
  have h0 := eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone P.flip b.flip
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip (-P.coroot α))
    (by simpa [rootLE_iff_sub_mem_posRootCone] using hle)
  obtain ⟨u, hu⟩ := P.flip.dominantRepresentative_mem_orbit b.flip (-P.coroot α)
  exact P.ne_zero' α (neg_eq_zero.mp ((smul_eq_zero_iff_eq u).mp (hu.trans h0)))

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
`⟨χ, α^∨⟩ = -1` is the largest `n` for which `lam - n α^∨` lies in the saturated set of `μ`, that
is, for which the dominant representative of `lam - n α^∨` is `≤ μ`. -/
theorem rootTangentBound_eq_saturatedStringLength (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ) (α : ι) :
    L.rootTangentBound ω μ lam α = P.flip.saturatedStringLength b.flip μ lam α := by
  have := b.flip.isReduced
  have hmem : lam ∈ P.flip.saturatedSet b.flip μ :=
    (mem_saturatedSet_iff_rootLE fun i hi ↦ Int.eq_ofNat_of_zero_le
      ((RootPairing.mem_dominantChamber _ _ _).mp hlam i hi)).mpr hle
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hω.rootTangentBound_nonneg hlam hle α)
  rw [hn, Nat.cast_inj]
  refine eq_of_forall_le_iff fun m ↦ ?_
  rw [← dominantRepresentative_sub_nsmul_root_rootLE_iff hmem, flip_root, ← Nat.cast_le (α := ℤ),
    ← hn, hω.le_rootTangentBound_iff hμ hlam hle α m.cast_nonneg, natCast_zsmul]

end IsMinusculeTestFamily

end RootPairing.Base.ModPAbelianLabelling
