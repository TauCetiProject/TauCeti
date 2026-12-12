/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.NonSimplyLaced
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Orbits of roots under a diagram automorphism of the pinned datum

A symmetry `σ` of the Dynkin diagram of a valid `TauCeti.DynkinType` permutes the pinned root
enumeration by `ρ = TauCeti.DynkinType.diagramRootPerm`. The twisted root groups of the
graph-twisted groups of Lie type are indexed by the orbits of `ρ`, and their construction needs
two facts about the roots of one orbit: they have the same height, and no sum of two of them is a
root. This file proves both for the pinned datum.

The height statement holds for every diagram symmetry, since `ρ` permutes the simple roots. It
gives that the difference of two roots of one orbit is never a root, that two roots of one orbit
are never opposite, and that the sum of two distinct roots `α` and `β` of one orbit is a root
exactly when `⟨α, β^∨⟩ ≠ 0`.

The orthogonality statement needs a hypothesis on `σ`: the nodes of each cycle of `σ` are pairwise
non-adjacent, that is, `t.cartanMatrix i j = 0` for distinct `i` and `j` on one cycle. By
`TauCeti.DynkinType.cartanMatrix_eq_zero_of_sameCycle_or_eq_A_even` this holds for every diagram
symmetry of a simply laced type except the chain reversal of type `A₂ₙ`, and it holds trivially in
the other types, where the only diagram symmetry is the identity. Under it every orbit of `ρ` is
pairwise orthogonal, by Stembridge's Claim 4 applied to the rational root system, and so no sum of
two roots of one orbit is a root. In the excluded case `²A₂ₙ` the orbits `{α, ρ α}` with
`α + ρ α` a root are exactly those with `⟨α, (ρ α)^∨⟩ ≠ 0`.

The last section treats an orbit containing two roots `α` and `β` whose sum is a root. Then the
type is `A₂ₙ` and `σ` is its chain reversal, an involution; neither `2α + β` nor `α + 2β` is a
root; and the sum of two roots exchanged by `ρ` is fixed by `ρ`. These are the classes
`{α, ρ α, α + ρ α}` of type `A₂` of the twisted root system of type `²A₂ₙ`.

## Main results

* `TauCeti.DynkinType.diagramRootPerm_mem_support`: the root permutation preserves the simple
  roots.
* `TauCeti.DynkinType.height_diagramRootPerm`,
  `TauCeti.DynkinType.weightDegree_root_eq_of_sameCycle`: the root permutation preserves heights,
  so the weight degree is constant on its orbits.
* `TauCeti.DynkinType.exists_degree_pos_of_sameCycle`: some additive degree is positive on all
  roots of an orbit.
* `TauCeti.DynkinType.root_sub_root_notMem_range_root_of_sameCycle`,
  `TauCeti.DynkinType.root_add_root_ne_zero_of_sameCycle`: the difference of two roots of one
  orbit is not a root and their sum is not zero.
* `TauCeti.DynkinType.root_add_root_mem_range_root_iff_of_sameCycle`: the sum of two distinct
  roots of one orbit is a root exactly when their pairing is nonzero.
* `TauCeti.DynkinType.rationalDiagramAut_indexEquiv_mem_support`,
  `TauCeti.DynkinType.pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices`: the hypotheses under
  which the rational root system folds along `σ`: it permutes the simple roots, and, when the node
  cycles of `σ` are pairwise non-adjacent, the simple roots of one orbit are pairwise orthogonal.
* `TauCeti.DynkinType.pairing_eq_zero_of_sameCycle`,
  `TauCeti.DynkinType.root_add_root_notMem_range_root_of_sameCycle`: when the node cycles of `σ`
  are pairwise non-adjacent, the roots of one orbit are pairwise orthogonal and no sum of two of
  them is a root.
* `TauCeti.DynkinType.isSimplyLaced_of_sameCycle_of_ne`: a diagram symmetry with a nontrivial
  orbit of roots belongs to a simply laced type.
* `TauCeti.DynkinType.two_nsmul_root_add_root_notMem_range_root_of_sameCycle`: for distinct roots
  `α` and `β` of one orbit, `2α + β` is not a root.
* `TauCeti.DynkinType.exists_eq_A_even_of_sameCycle_of_pairing_ne_zero`,
  `TauCeti.DynkinType.sq_eq_one_of_sameCycle_of_root_add_root_mem_range_root`: a diagram
  symmetry with two non-orthogonal roots in one orbit is the chain reversal of type `A₂ₙ`, an
  involution.
* `TauCeti.DynkinType.diagramRootPerm_pow_eq_one`: if `σ ^ n = 1` then `ρ ^ n = 1`.
* `TauCeti.DynkinType.diagramRootPerm_eq_self_of_root_eq_add`: the sum of two roots exchanged by
  `ρ` is fixed by `ρ`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 13.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claim 4.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} {σ : Equiv.Perm (Fin t.rank)} (ht : t.Valid)

/-! ## Heights along an orbit -/

/-- **The root permutation of a diagram symmetry preserves the simple roots.** -/
theorem diagramRootPerm_mem_support (hσ : σ ∈ t.diagramSymmetry) {k : Fin t.numRoots}
    (hk : k ∈ (t.simplyConnectedBase ht).support) :
    diagramRootPerm ht hσ k ∈ (t.simplyConnectedBase ht).support := by
  rw [mem_support_simplyConnectedBase] at hk ⊢
  have hsimple : t.simpleIndex ht ⟨k, hk⟩ = k := Fin.ext (val_simpleIndex t ht ⟨k, hk⟩)
  rw [← hsimple, diagramRootPerm_simpleIndex, val_simpleIndex]
  exact (σ _).isLt

/-- The support hypothesis of the general theory of based automorphisms, for the diagram
automorphism of the pinned integral datum. -/
private theorem diagramAut_indexEquiv_mem_support (hσ : σ ∈ t.diagramSymmetry) :
    ∀ k ∈ (t.simplyConnectedBase ht).support,
      (diagramAut ht hσ).indexEquiv k ∈ (t.simplyConnectedBase ht).support := by
  simpa only [diagramAut_indexEquiv] using fun k => diagramRootPerm_mem_support ht hσ (k := k)

/-- **The root permutation of a diagram symmetry preserves heights.** -/
@[simp] theorem height_diagramRootPerm (hσ : σ ∈ t.diagramSymmetry) (γ : Fin t.numRoots) :
    (t.simplyConnectedBase ht).height (diagramRootPerm ht hσ γ) =
      (t.simplyConnectedBase ht).height γ := by
  rw [← diagramAut_indexEquiv]
  exact (t.simplyConnectedBase ht).height_indexEquiv (diagramAut_indexEquiv_mem_support ht hσ) γ

/-- The root permutation of a diagram symmetry preserves the weight degree of every root. -/
theorem weightDegree_root_diagramRootPerm (hσ : σ ∈ t.diagramSymmetry)
    (γ : Fin t.numRoots) :
    t.weightDegree ht ((t.simplyConnectedRootDatum ht).root (diagramRootPerm ht hσ γ)) =
      t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) := by
  rw [weightDegree_root, weightDegree_root, height_rationalBase, height_rationalBase,
    height_diagramRootPerm]

/-- **The weight degree is constant on the orbits of the root permutation of a diagram
symmetry.** In particular an orbit consists of positive roots as soon as it contains one. -/
theorem weightDegree_root_eq_of_sameCycle (hσ : σ ∈ t.diagramSymmetry) {α β : Fin t.numRoots}
    (h : (diagramRootPerm ht hσ).SameCycle α β) :
    t.weightDegree ht ((t.simplyConnectedRootDatum ht).root α) =
      t.weightDegree ht ((t.simplyConnectedRootDatum ht).root β) :=
  h.apply_eq_of_apply_eq (f := fun γ => t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ))
    (weightDegree_root_diagramRootPerm ht hσ)

/-- **Some additive degree is positive on every root of an orbit of a diagram symmetry.** The
roots of the orbit are all positive or all negative, so the weight degree or its negative is such
a degree. -/
theorem exists_degree_pos_of_sameCycle (hσ : σ ∈ t.diagramSymmetry) (α : Fin t.numRoots) :
    ∃ degree : (Fin t.rank → ℤ) →+ ℚ, ∀ γ, (diagramRootPerm ht hσ).SameCycle α γ →
      0 < degree ((t.simplyConnectedRootDatum ht).root γ) := by
  rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) α
    with hα | hα
  · refine ⟨t.weightDegree ht, fun γ hγ => ?_⟩
    rw [← weightDegree_root_eq_of_sameCycle ht hσ hγ]
    exact t.weightDegree_root_pos ht hα
  · refine ⟨-t.weightDegree ht, fun γ hγ => ?_⟩
    rw [AddMonoidHom.neg_apply, neg_pos, ← weightDegree_root_eq_of_sameCycle ht hσ hγ]
    exact t.weightDegree_root_neg ht hα

/-! ## Sums and differences of two roots of one orbit -/

/-- **The difference of two roots of one orbit of a diagram symmetry is not a root.** -/
theorem root_sub_root_notMem_range_root_of_sameCycle (hσ : σ ∈ t.diagramSymmetry)
    {α β : Fin t.numRoots} (h : (diagramRootPerm ht hσ).SameCycle α β) :
    (t.simplyConnectedRootDatum ht).root α - (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root :=
  RootPairing.root_sub_root_notMem_range_root_of_sameCycle
    (diagramAut_indexEquiv_mem_support ht hσ) (by rwa [diagramAut_indexEquiv])

/-- **Two roots of one orbit of a diagram symmetry are not opposite.** -/
theorem root_add_root_ne_zero_of_sameCycle (hσ : σ ∈ t.diagramSymmetry)
    {α β : Fin t.numRoots} (h : (diagramRootPerm ht hσ).SameCycle α β) :
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0 :=
  RootPairing.root_add_root_ne_zero_of_sameCycle
    (diagramAut_indexEquiv_mem_support ht hσ) (by rwa [diagramAut_indexEquiv])

/-- **The sum of two distinct roots of one orbit of a diagram symmetry is a root exactly when the
two roots are not orthogonal.** The orbits `{α, ρ α}` with `α + ρ α` a root are the ones that the
twisted root system of type `²A₂ₙ` enlarges to the class `{α, ρ α, α + ρ α}`. -/
theorem root_add_root_mem_range_root_iff_of_sameCycle (hσ : σ ∈ t.diagramSymmetry)
    {α β : Fin t.numRoots} (h : (diagramRootPerm ht hσ).SameCycle α β) (hne : α ≠ β) :
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
        Set.range (t.simplyConnectedRootDatum ht).root ↔
      (t.simplyConnectedRootDatum ht).pairing α β ≠ 0 :=
  haveI := isReduced_simplyConnectedRootDatum t ht
  RootPairing.root_add_root_mem_range_root_iff_of_sameCycle
    (diagramAut_indexEquiv_mem_support ht hσ) (by rwa [diagramAut_indexEquiv]) hne

/-! ## Orbits of pairwise orthogonal roots -/

/-- The automorphism of the rational root system induced by a diagram symmetry preserves the
simple roots of the rational base. -/
theorem rationalDiagramAut_indexEquiv_mem_support (hσ : σ ∈ t.diagramSymmetry)
    {k : Fin t.numRoots} (hk : k ∈ (t.rationalBase ht).support) :
    (rationalDiagramAut ht hσ).indexEquiv k ∈ (t.rationalBase ht).support := by
  rw [support_rationalBase] at hk ⊢
  rw [rationalDiagramAut_indexEquiv]
  exact diagramRootPerm_mem_support ht hσ hk

/-- **Distinct simple roots of one orbit of a diagram symmetry are orthogonal** when the nodes of
each cycle of the symmetry are pairwise non-adjacent. This is the hypothesis under which the
rational root system folds along the symmetry. -/
theorem pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices (hσ : σ ∈ t.diagramSymmetry)
    (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) {i j : Fin t.numRoots}
    (hi : i ∈ (t.rationalBase ht).support)
    (hj : j ∈ (t.rationalRootSystem ht).orbitIndices (rationalDiagramAut ht hσ) i) (hij : i ≠ j) :
    (t.rationalRootSystem ht).pairing i j = 0 := by
  obtain ⟨a, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
  rw [RootPairing.mem_orbitIndices, rationalDiagramAut_indexEquiv] at hj
  obtain ⟨k, rfl⟩ := hj
  have hk : (diagramRootPerm ht hσ ^ k) (t.simpleIndex ht a) = t.simpleIndex ht ((σ ^ k) a) :=
    (Function.Semiconj.perm_zpow_right (g := t.simpleIndex ht)
      (fun z => (diagramRootPerm_simpleIndex ht hσ z).symm) k a).symm
  rw [hk] at hij ⊢
  rw [pairing_rationalRootSystem, pairing_simpleIndex,
    horth a ((σ ^ k) a) ⟨k, rfl⟩ fun hak => hij (congrArg (t.simpleIndex ht) hak), Int.cast_zero]

/-- **A diagram symmetry with a nontrivial orbit of roots belongs to a simply laced type**: in the
other types the only diagram symmetry is the identity. -/
theorem isSimplyLaced_of_sameCycle_of_ne (hσ : σ ∈ t.diagramSymmetry) {α β : Fin t.numRoots}
    (h : (diagramRootPerm ht hσ).SameCycle α β) (hne : α ≠ β) : t.IsSimplyLaced := by
  by_contra hsl
  obtain rfl : σ = 1 := by
    simpa only [diagramSymmetry_eq_bot_of_not_isSimplyLaced hsl, Subgroup.mem_bot] using hσ
  rw [diagramRootPerm_one, Equiv.Perm.sameCycle_one] at h
  exact hne h

/-- **Distinct roots of one orbit of a diagram symmetry are orthogonal** when the nodes of each
cycle of the symmetry are pairwise non-adjacent. This is Stembridge's Claim 4 for the rational
root system of the pinned datum; outside the simply laced types the symmetry is the identity and
there is nothing to prove. -/
theorem pairing_eq_zero_of_sameCycle (hσ : σ ∈ t.diagramSymmetry)
    (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) {α β : Fin t.numRoots}
    (h : (diagramRootPerm ht hσ).SameCycle α β) (hne : α ≠ β) :
    (t.simplyConnectedRootDatum ht).pairing α β = 0 := by
  have hsl := isSimplyLaced_of_sameCycle_of_ne ht hσ h hne
  have hpair := (t.rationalRootSystem ht).pairing_eq_zero_of_mem_orbitIndices (t.rationalBase ht)
    (rationalDiagramAut ht hσ)
    (((hasCartanType_rationalRootSystem t ht).isSimplyLaced_iff_of_valid ht).mpr hsl)
    (fun _ => rationalDiagramAut_indexEquiv_mem_support ht hσ)
    (fun _ hi _ => pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices ht hσ horth hi)
    ((t.rationalRootSystem ht).self_mem_orbitIndices _ α)
    (RootPairing.mem_orbitIndices.mpr (by rwa [rationalDiagramAut_indexEquiv])) hne
  rwa [pairing_rationalRootSystem, Int.cast_eq_zero] at hpair

/-- **No sum of two roots of one orbit of a diagram symmetry is a root** when the nodes of each
cycle of the symmetry are pairwise non-adjacent. This covers every diagram symmetry of a valid
Dynkin type except the chain reversal of type `A₂ₙ`, and is the commutation input for the twisted
root groups of types `²A₂ₙ₋₁`, `²Dₙ`, `³D₄` and `²E₆`. -/
theorem root_add_root_notMem_range_root_of_sameCycle (hσ : σ ∈ t.diagramSymmetry)
    (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) {α β : Fin t.numRoots}
    (h : (diagramRootPerm ht hσ).SameCycle α β) :
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root :=
  haveI := isReduced_simplyConnectedRootDatum t ht
  RootPairing.root_add_root_notMem_range_root_of_sameCycle
    (diagramAut_indexEquiv_mem_support ht hσ) (by rwa [diagramAut_indexEquiv])
    (pairing_eq_zero_of_sameCycle ht hσ horth h)

/-! ## Orbits containing two roots whose sum is a root -/

/-- **Twice a root plus a different root of its orbit under a diagram symmetry is not a root.**
A nontrivial orbit forces the type to be simply laced, where no root string has more than two
roots. -/
theorem two_nsmul_root_add_root_notMem_range_root_of_sameCycle (hσ : σ ∈ t.diagramSymmetry)
    {α β : Fin t.numRoots} (h : (diagramRootPerm ht hσ).SameCycle α β) (hne : α ≠ β) :
    2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root := by
  have := isReduced_simplyConnectedRootDatum t ht
  have hli := RootPairing.linearIndependent_root_of_sameCycle
    (diagramAut_indexEquiv_mem_support ht hσ) (by rwa [diagramAut_indexEquiv]) hne
  have hcomm := t.pairing_simplyConnectedRootDatum_comm ht
    (isSimplyLaced_of_sameCycle_of_ne ht hσ h hne)
  intro h2
  rw [add_comm, RootPairing.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli] at h2
  obtain ⟨γ, hγ⟩ :=
    (RootPairing.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli (n := 1)).mpr (by lia)
  rw [one_smul, add_comm] at hγ
  refine RootPairing.root_add_notMem_of_root_eq_add hcomm hγ ?_
  rw [hγ, ← add_assoc, ← two_nsmul, add_comm,
    RootPairing.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli]
  exact h2

/-- **A diagram symmetry with two non-orthogonal roots in one orbit is the chain reversal of type
`A₂ₙ`.** -/
theorem exists_eq_A_even_of_sameCycle_of_pairing_ne_zero (hσ : σ ∈ t.diagramSymmetry)
    {α β : Fin t.numRoots} (h : (diagramRootPerm ht hσ).SameCycle α β) (hne : α ≠ β)
    (hpair : (t.simplyConnectedRootDatum ht).pairing α β ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ t = A (2 * n) ∧ ∀ i : Fin t.rank, σ i = i.rev :=
  (cartanMatrix_eq_zero_of_sameCycle_or_eq_A_even ht
    (isSimplyLaced_of_sameCycle_of_ne ht hσ h hne) hσ).resolve_left fun horth =>
      hpair (pairing_eq_zero_of_sameCycle ht hσ horth h hne)

/-- **A diagram symmetry with two roots in one orbit whose sum is a root is an involution.** -/
theorem sq_eq_one_of_sameCycle_of_root_add_root_mem_range_root (hσ : σ ∈ t.diagramSymmetry)
    {α β : Fin t.numRoots} (h : (diagramRootPerm ht hσ).SameCycle α β)
    (hmem : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
      Set.range (t.simplyConnectedRootDatum ht).root) : σ ^ 2 = 1 := by
  have := isReduced_simplyConnectedRootDatum t ht
  have hne : α ≠ β := ((RootPairing.IsReduced.linearIndependent_iff _).mp
    ((t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' hmem)).1
  obtain ⟨n, -, rfl, hrev⟩ := exists_eq_A_even_of_sameCycle_of_pairing_ne_zero ht hσ h hne
    ((root_add_root_mem_range_root_iff_of_sameCycle ht hσ h hne).mp hmem)
  refine Equiv.Perm.ext fun i => ?_
  rw [pow_two, Equiv.Perm.mul_apply, hrev, hrev, Fin.rev_rev, Equiv.Perm.one_apply]

/-- The root permutation of a diagram symmetry `σ` with `σ ^ n = 1` has `n`-th power one. -/
theorem diagramRootPerm_pow_eq_one (hσ : σ ∈ t.diagramSymmetry) {n : ℕ} (hn : σ ^ n = 1) :
    diagramRootPerm ht hσ ^ n = 1 := by
  have aux {τ : Equiv.Perm (Fin t.rank)} (hτ : τ ∈ t.diagramSymmetry) (h : τ = 1) :
      diagramRootPerm ht hτ = 1 := by
    subst h
    exact diagramRootPerm_one ht
  rw [← diagramRootPerm_pow]
  exact aux _ hn

/-- **The sum of two roots exchanged by a diagram symmetry is fixed by it.** -/
theorem diagramRootPerm_eq_self_of_root_eq_add (hσ : σ ∈ t.diagramSymmetry)
    {α β γ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : diagramRootPerm ht hσ α = β) (hβ : diagramRootPerm ht hσ β = α) :
    diagramRootPerm ht hσ γ = γ := by
  apply (t.simplyConnectedRootDatum ht).root.injective
  have hadd : (t.simplyConnectedRootDatum ht).root (diagramRootPerm ht hσ γ) =
      (t.simplyConnectedRootDatum ht).root (diagramRootPerm ht hσ α) +
        (t.simplyConnectedRootDatum ht).root (diagramRootPerm ht hσ β) := by
    ext j
    simpa only [root_diagramRootPerm, Pi.add_apply] using congrFun hγ (σ.symm j)
  rw [hadd, hα, hβ, hγ, add_comm]

end TauCeti.DynkinType
