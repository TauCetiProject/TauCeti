/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.TwoDivisible
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Acyclic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ReducedHomology
public import TauCeti.AlgebraicTopology.Homotopy.ZModVanishing
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup

/-!
# Mod-two vanishing for the contractible loops of a space

Serre's mod-two vanishing theorem says that the higher homotopy groups at a base point with
trivial fundamental group and mod-two acyclic path component are uniquely two-divisible
(`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent`).
This file applies it to the component `Ω₀X` of the constant loop in the loop space of a pointed
space `(X, x)`, the space of contractible loops at `x`.

Since a path component has the homotopy groups of the ambient space in positive degrees
(`HomotopyGroup.subtypeValMulEquivOfPathComponentSubset`), applying the mod-two vanishing theorem
to the component of the constant loop and composing with the loop-space shift `πₖ₊₁(ΩX) ≅ πₖ₊₂(X)`
turns its conclusion into a statement about `X`. Suppose `π₂(X, x) = 0`, so that `Ω₀X` has
trivial fundamental group. If `H_q(Ω₀X; 𝔽₂) = 0` for `2 ≤ q ≤ n + 3`, then `πₙ₊₃(X, x)` is
uniquely two-divisible, hence `πₙ₊₃(X, x) ⊗ ℤ/2 = 0`. Contrapositively, a space with `π₂(X) = 0`
and `π_ℓ(X) ⊗ ℤ/2 ≠ 0` for some `ℓ ≥ 3` has contractible loops with nonzero reduced mod-two
homology. This is the topological step in Barraud–Damian–Humilière–Oancea's proof of their Theorem
5.15, where it replaces an appeal to Hurewicz modulo the class of groups `G` with `G ⊗ ℤ/2 = 0`,
which is not a Serre class.

Both loop models are treated: the fixed-interval loops `Ω X x = Path x x`
(`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace`), and
the Moore loops `MooreLoopSpace X x`
(`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace`),
whose constant loop is the loop `1` of length zero.

The same conclusion holds with the hypothesis on the double loop space `Ω²X`, the loop space of
`Ω₀X` at the constant loop, as in the source's proof. If `π₂(X, x) = 0`, then `Ω²X` is path
connected, and if it moreover has vanishing mod-two homology in `1 ≤ q ≤ n + 3`, then `Ω₀X` has
the mod-two homology of a point through degree `n + 3`
(`TauCeti.isIso_singularHomologyMap_pathComponent_of_isIso_loopSpace`). So `πₙ₊₃(X, x)` is
uniquely two-divisible
(`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace`).
Contrapositively, if `π₂(X, x) ≠ 0` or `πₙ₊₃(X, x) ⊗ ℤ/2 ≠ 0` for some `n`, the reduced mod-two
homology `H~_*(Ω²X; 𝔽₂)` does not vanish
(`TauCeti.exists_nontrivial_reducedSingularHomology_doubleLoopSpace`): when `π₂(X, x) ≠ 0` it is
nonzero in degree zero, since `Ω²X` is not path connected. In the source's proof, the map
`i_{Q*} : H_*(Q; i_Q^*𝓕 ⊗ 𝔽₂) → H_*(𝓛₀Q; 𝓕 ⊗ 𝔽₂)` for `𝓕 = C_*(Ω𝓛₀Q)` is identified with the
map `H_*(Ω²Q; 𝔽₂) → H_*(pt; 𝔽₂)`, whose kernel is `H~_*(Ω²Q; 𝔽₂)`; that identification is
`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`, and the resulting nonzero
mod-two kernel of `i_{Q*}` is
`TauCeti.BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two`.

## Main results

* `TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace`,
  `TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace`:
  if `π₂(X, x) = 0` and the contractible loops at `x` have vanishing mod-two homology in
  `2 ≤ q ≤ n + 3`, then `πₙ₊₃(X, x)` is uniquely two-divisible.
* `TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace`
  and its Moore form, with suffix `doubleMooreLoopSpace`: the same with vanishing mod-two homology
  in `1 ≤ q ≤ n + 3` on the double loop space.
* `TauCeti.exists_nontrivial_reducedSingularHomology_doubleLoopSpace`,
  `TauCeti.exists_nontrivial_reducedSingularHomology_doubleMooreLoopSpace`: if `π₂(X, x) ≠ 0` or
  some `πₙ₊₃(X, x) ⊗ ℤ/2 ≠ 0`, the double loop space has nonzero reduced mod-two homology.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, proof of Theorem 5.15.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

open scoped Topology Topology.Homotopy TensorProduct

namespace TauCeti

variable {X : Type} [TopologicalSpace X] (x : X)

/-- **Mod-two vanishing for the contractible loops.** If `π₂(X, x)` is trivial and the path
component of the constant loop in the loop space `Ω X x` has vanishing mod-two homology in degrees
`2 ≤ q ≤ n + 3`, then `πₙ₊₃(X, x)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace
    [Subsingleton (π_ 2 X x)] (n : ℕ)
    (hX : ∀ q, 2 ≤ q → q ≤ n + 3 → Subsingleton
      (((singularChains (ZMod 2)).obj (TopCat.of (pathComponent (Path.refl x)))).homology q)) :
    IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) :=
  -- The fundamental group of `Ω X x` is `π₂(X, x)`.
  have : Subsingleton (π_ 1 (Ω X x) (Path.refl x)) :=
    (HomotopyGroup.pathLoopSpaceMulEquiv 0).toEquiv.subsingleton_congr.2 ‹_›
  (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    (RingEquiv.refl (ZMod 2)) (Path.refl x) n hX).of_addEquiv
    (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).toAdditive

/-- **Mod-two vanishing for the contractible Moore loops.** If `π₂(X, x)` is trivial and the path
component of the constant loop `1` in the Moore loop space has vanishing mod-two homology in degrees
`2 ≤ q ≤ n + 3`, then `πₙ₊₃(X, x)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace
    [Subsingleton (π_ 2 X x)] (n : ℕ)
    (hX : ∀ q, 2 ≤ q → q ≤ n + 3 → Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (pathComponent (1 : MooreLoopSpace X x)))).homology q)) :
    IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) :=
  -- The fundamental group of the Moore loop space is `π₂(X, x)`.
  have : Subsingleton (π_ 1 (MooreLoopSpace X x) 1) :=
    (MooreLoopSpace.homotopyGroupMulEquiv x 0).toEquiv.subsingleton_congr.2 ‹_›
  (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    (RingEquiv.refl (ZMod 2)) (1 : MooreLoopSpace X x) n hX).of_addEquiv
    (MooreLoopSpace.homotopyGroupMulEquiv x (n + 1)).toAdditive

/-! ### The double loop space -/

/-- **Mod-two vanishing for the double loop space.** If `π₂(X, x)` is trivial and the double loop
space `Ω²X` has no mod-two homology in degrees `1 ≤ q ≤ n + 3`, then `πₙ₊₃(X, x)` is uniquely
two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace
    [Subsingleton (π_ 2 X x)] (n : ℕ)
    (hX : ∀ q, 1 ≤ q → q ≤ n + 3 → Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology q)) :
    IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) := by
  have := (pathConnectedSpace_doubleLoopSpace_iff x).2 ‹_›
  -- `Ω²X` is the loop space of `Ω₀X`, which therefore has the mod-two homology of a point.
  refine isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace x n
    fun q hq2 hqn ↦ ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hω := isIso_singularHomologyMap_pathComponent_of_isIso_loopSpace (ZMod 2) (Path.refl x)
    (i + 1) fun r hr ↦
      isIso_singularHomologyMap_isTerminalPUnit_from_of_isZero (ModuleCat.of (ZMod 2) (ZMod 2)) _ r
        fun hr0 ↦ ModuleCat.isZero_iff_subsingleton.2 <| by
          rw [singularHomologyFunctor_obj_obj]
          exact hX r (Nat.one_le_iff_ne_zero.2 hr0) (hr.trans hqn)
  exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff _ _ i).1 hω

/-- **Nonvanishing of the reduced mod-two homology of the double loop space.** If `π₂(X, x)` is
nontrivial, or `πₙ₊₃(X, x) ⊗ ℤ/2` is nontrivial for some `n`, then the reduced mod-two homology
`H~ₖ(Ω²X; 𝔽₂)` is nonzero in some degree `k`. This is the topological input to Theorem 5.15 of
Barraud–Damian–Humilière–Oancea, where `H~_*(Ω²Q; 𝔽₂)` is the kernel of `i_{Q*}`. -/
theorem exists_nontrivial_reducedSingularHomology_doubleLoopSpace
    (h : Nontrivial (π_ 2 X x) ∨ ∃ n, Nontrivial (Additive (π_ (n + 3) X x) ⊗[ℤ] ZMod 2)) :
    ∃ k, Nontrivial ((reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) k).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) := by
  by_contra! hX
  -- A nontrivial `π₂(X, x)` gives nonzero reduced homology in degree zero.
  have : Subsingleton (π_ 2 X x) := not_nontrivial_iff_subsingleton.1 fun _ ↦
    have ⟨_, hf⟩ := exists_injective_doubleLoopSpaceReducedHomology₀ (R := ZMod 2) x
    not_nontrivial_iff_subsingleton.2 (hX 0) hf.nontrivial
  obtain h | ⟨n, hn⟩ := h
  · exact not_nontrivial_iff_subsingleton.2 this h
  -- Otherwise every `πₙ₊₃(X, x)` is uniquely two-divisible, so `πₙ₊₃(X, x) ⊗ ℤ/2` vanishes.
  have hX' (i : ℕ) := hX (i + 1)
  simp only [reducedSingularHomologyFunctor_succ, singularHomologyFunctor_obj_obj] at hX'
  exact not_nontrivial_iff_subsingleton.2
    (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace x n
      fun q hq1 _ ↦ by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        exact hX' i).subsingleton_tensorProduct_zmod_two hn

/-- **Mod-two vanishing for the double Moore loop space.** If `π₂(X, x)` is trivial and the
double Moore loop space has no mod-two homology in degrees `1 ≤ q ≤ n + 3`, then `πₙ₊₃(X, x)` is
uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleMooreLoopSpace
    [Subsingleton (π_ 2 X x)] (n : ℕ)
    (hX : ∀ q, 1 ≤ q → q ≤ n + 3 → Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology q)) :
    IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) := by
  have := MooreLoopSpace.pathConnectedSpace_double x
  -- It is the Moore loop space of the contractible Moore loops, which therefore have the mod-two
  -- homology of a point.
  refine isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace x n
    fun q hq2 hqn ↦ ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hω := isIso_singularHomologyMap_pathComponent_of_isIso_mooreLoopSpace (ZMod 2)
    (1 : MooreLoopSpace X x) (i + 1) fun r hr ↦
      isIso_singularHomologyMap_isTerminalPUnit_from_of_isZero (ModuleCat.of (ZMod 2) (ZMod 2)) _ r
        fun hr0 ↦ ModuleCat.isZero_iff_subsingleton.2 <| by
          rw [singularHomologyFunctor_obj_obj]
          exact hX r (Nat.one_le_iff_ne_zero.2 hr0) (hr.trans hqn)
  exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff _ _ i).1 hω

/-- **Nonvanishing of the reduced mod-two homology of the double Moore loop space.** If
`π₂(X, x)` is nontrivial, or `πₙ₊₃(X, x) ⊗ ℤ/2` is nontrivial for some `n`, then the reduced mod-two
homology of the double Moore loop space is nonzero in some degree. -/
theorem exists_nontrivial_reducedSingularHomology_doubleMooreLoopSpace
    (h : Nontrivial (π_ 2 X x) ∨ ∃ n, Nontrivial (Additive (π_ (n + 3) X x) ⊗[ℤ] ZMod 2)) :
    ∃ k, Nontrivial ((reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) k).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))) := by
  by_contra! hX
  -- A nontrivial `π₂(X, x)` gives nonzero reduced homology in degree zero.
  have : Subsingleton (π_ 2 X x) := not_nontrivial_iff_subsingleton.1 fun _ ↦
    have ⟨_, hf⟩ := MooreLoopSpace.exists_injective_doubleReducedHomology₀ (R := ZMod 2) x
    not_nontrivial_iff_subsingleton.2 (hX 0) hf.nontrivial
  obtain h | ⟨n, hn⟩ := h
  · exact not_nontrivial_iff_subsingleton.2 this h
  -- Otherwise every `πₙ₊₃(X, x)` is uniquely two-divisible, so `πₙ₊₃(X, x) ⊗ ℤ/2` vanishes.
  have hX' (i : ℕ) := hX (i + 1)
  simp only [reducedSingularHomologyFunctor_succ, singularHomologyFunctor_obj_obj] at hX'
  exact not_nontrivial_iff_subsingleton.2
    (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleMooreLoopSpace x n
      fun q hq1 _ ↦ by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        exact hX' i).subsingleton_tensorProduct_zmod_two hn

end TauCeti
