/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Topology.FiberBundle.Principal.OrbitExtension
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.LocallyFinite
import TauCeti.Topology.VectorBundle.Associated.Circle.Character.OrbitSpace

/-!
# The stabilizers of a locally free action have a common exponent

Let a Lie group `G` act smoothly and properly on a manifold `M` with compact orbit space, and let
the action be locally free: every isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}` is trivial. Then every
stabilizer is finite, and there are only finitely many of them up to conjugacy. So a single
`k ≠ 0` satisfies `sᵏ = 1` for every element `s` of every stabilizer
(`ProperSMul.exists_ne_zero_forall_stabilizer_pow_eq_one`).

If moreover `G` is compact, then the `k`-th power of every character of `G` is trivial on all the
stabilizers, and so defines an honest principal `U(1)`-bundle over the orbit space
(`TauCeti.exists_ne_zero_forall_hasLocalEquivariantMaps_pow`). This is what gives the characters of
`G` first Chern classes in the rational cohomology of the orbifold `M / G`
(`TauCeti.orbitRationalFirstChernClass`).

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 1.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  §1 (finiteness of the number of orbit types).
-/

public section

open MulAction
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

/-- **The stabilizers of a locally free proper action with compact orbit space have a common
exponent.** If every isotropy algebra of the action is trivial, there is `k ≠ 0` with `sᵏ = 1` for
every element `s` of the stabilizer of every point. -/
theorem _root_.ProperSMul.exists_ne_zero_forall_stabilizer_pow_eq_one [ProperSMul G M]
    [CompactSpace (orbitRel.Quotient G M)]
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ x : M, ∀ s ∈ stabilizer G x, s ^ k = 1 := by
  -- The product of the orders of representatives of the finitely many conjugacy classes.
  obtain ⟨t, ht, htM⟩ :=
    ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem I I' (G := G) (M := M)
  have ht' : {L ∈ t | Finite L}.Finite := ht.subset (Set.sep_subset _ _)
  refine ⟨∏ L ∈ ht'.toFinset, Nat.card L, Finset.prod_ne_zero_iff.2 fun L hL ↦ ?_,
    fun x s hs ↦ ?_⟩
  · have := (ht'.mem_toFinset.1 hL).2
    exact Nat.card_pos.ne'
  · obtain ⟨g, hg⟩ := htM x
    have hfin : Finite (stabilizer G (g • x)) :=
      (ProperSMul.finite_stabilizer_of_isotropy_eq_bot I (hfree (g • x))).to_subtype
    have hs' : g * s * g⁻¹ ∈ stabilizer G (g • x) := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.1 hs]
    have hcard : (g * s * g⁻¹) ^ Nat.card (stabilizer G (g • x)) = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hs'⟩ : stabilizer G (g • x))))
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun L : Subgroup G ↦ Nat.card L)
      (ht'.mem_toFinset.2 ⟨hg, hfin⟩)
    rw [← conj_eq_one_iff (a := g), ← conj_pow, hm, pow_mul, hcard, one_pow]

/-- **Powers of characters descend past the stabilizers of a locally free action.** Let a compact
Lie group act smoothly on a compact Hausdorff manifold. If the action is locally
free, there is one `k ≠ 0` such that the `k`-th power of every continuous character of `G` has local
equivariant maps to `U(1)`. -/
theorem exists_ne_zero_forall_hasLocalEquivariantMaps_pow [CompactSpace G] [T2Space M]
    [CompactSpace M]
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ k : ℕ, k ≠ 0 ∧
      ∀ χ : G →ₜ* Circle, HasLocalEquivariantMaps M ((χ : G →* Circle) ^ k) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have := properSMul_of_compactSpace G M
  obtain ⟨k, hk, hkM⟩ := ProperSMul.exists_ne_zero_forall_stabilizer_pow_eq_one hfree
  exact ⟨k, hk, fun χ ↦ .pow_of_forall_stabilizer_pow_eq_one (map_continuous χ) hkM⟩

end TauCeti
