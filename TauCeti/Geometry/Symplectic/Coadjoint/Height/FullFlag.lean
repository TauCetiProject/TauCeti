/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Poincare
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.SelfCentralizing

/-!
# The Euler characteristic and simple connectivity of the full flag manifold

Let `T` be a maximal torus of a compact connected Lie group `G`, with Weyl group `W = N(T) / T`.
This file computes the Euler characteristic of the full flag manifold `G ⧸ T`,

`χ(G ⧸ T) = |W|`

(`TauCeti.Lie.IsMaximalTorus.eulerChar_quotient_eq_card_normalizerQuotient`), and shows that
`G ⧸ T` is simply connected (`TauCeti.Lie.IsMaximalTorus.simplyConnectedSpace_quotient`).

Both come from Bott's Morse theory of heights on coadjoint orbits. Choose an `Ad`-invariant inner
product `B` on `𝔤` and an element `μ` of the Lie algebra `𝔱` of `T` generating `T`, in the sense
that the closure of `{exp (s μ) | s ∈ ℝ}` is `T`. The coadjoint stabilizer of `B μ` is then `T`
(`IsMaximalTorus.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq`, in the
namespace `TauCeti.Lie`), so `G ⧸ T` is the coadjoint orbit of `B μ`. Coadjoint orbits of
compact connected groups are simply connected
(`Module.Dual.simplyConnectedSpace_quotient_stabilizer_coadjointRepresentation`), and
the Euler characteristic of the orbit of `B μ` is the index `[W : W_μ]` of the stabilizer of `μ` in
the Weyl group (`TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_index`). The
Weyl group acts freely on the generators of `T`: an element `n` of `N(T)` with `Ad_n μ = μ`
commutes with every `exp (s μ)`, hence with `T`, and so fixes `B μ`, which puts it in `T`
(`TauCeti.Lie.IsMaximalTorus.stabilizer_weylAdjointRepresentation_eq_bot`). Hence `W_μ` is
trivial and `χ(G ⧸ T) = |W|`.

## Main results

In the namespace `TauCeti.Lie`:

* `IsMaximalTorus.stabilizer_weylAdjointRepresentation_eq_bot`: a generator of a maximal torus is
  fixed by no nontrivial element of the Weyl group.
* `IsMaximalTorus.simplyConnectedSpace_quotient`: the full flag manifold `G ⧸ T` is simply
  connected.
* `IsMaximalTorus.eulerChar_quotient_eq_card_normalizerQuotient`: `χ(G ⧸ T) = |W|`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 1 and § 2.
-/

public section

open scoped Manifold ContDiff

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G] {T : Subgroup G}

/-- **The Weyl group acts freely on the generators of a maximal torus.** Let `T` be a maximal torus
of a compact connected Lie group, and let `μ` in the Lie algebra of `T` generate `T`: the closure
of `{exp (s μ) | s ∈ ℝ}` is `T`. Then no nontrivial element of the Weyl group `N(T) / T` fixes
`μ`. -/
theorem IsMaximalTorus.stabilizer_weylAdjointRepresentation_eq_bot [T2Space G]
    [IsTopologicalGroup G] [IsMulCommutative T] (hT : IsMaximalTorus T)
    {μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hμ : closedOneParameterSubgroup (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
      (G := G) BoundarylessManifold.isInteriorPoint (μ : LeftInvariantDerivation I G)) = T) :
    (T.weylAdjointRepresentation (I := I)).stabilizer μ = ⊥ := by
  obtain ⟨B, hB, -, -, hsep⟩ := exists_bilinForm_isInvariantForm_adjointRepresentation (I := I)
    (G := G)
  have hstab := hT.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq hB hsep hμ
  rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep] at hstab
  refine (Subgroup.eq_bot_iff_forall _).2 fun w hw ↦ ?_
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  -- A representative `n` with `Ad_n μ = μ` lies in the adjoint stabilizer of `μ`, which is `T`.
  have hn : (n : G) ∈
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (μ : LeftInvariantDerivation I G) := by
    rw [mem_stabilizer_continuousAdjointRepresentation_iff,
      ← Subgroup.coe_weylAdjointRepresentation_mk_apply]
    exact congrArg Subtype.val hw
  rw [stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation, hstab] at hn
  exact (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 hn)

variable (I) in
include I in
/-- **The full flag manifold is simply connected.** For a maximal torus `T` of a compact connected
Lie group `G`, the flag manifold `G ⧸ T` is a coadjoint orbit, and so it is simply connected. -/
theorem IsMaximalTorus.simplyConnectedSpace_quotient (hT : IsMaximalTorus T) :
    SimplyConnectedSpace (G ⧸ T) := by
  obtain ⟨ν, rfl⟩ := hT.exists_stabilizer_coadjointRepresentation_eq (I := I)
  exact ν.simplyConnectedSpace_quotient_stabilizer_coadjointRepresentation

variable (I) in
include I in
/-- **The Euler characteristic of the full flag manifold is the order of the Weyl group**
(Bott). For a maximal torus `T` of a compact connected Lie group `G`, with Weyl group
`W = N(T) / T`, `χ(G ⧸ T) = |W|`. -/
theorem IsMaximalTorus.eulerChar_quotient_eq_card_normalizerQuotient (hT : IsMaximalTorus T)
    [FiniteCWType (G ⧸ T)] : eulerChar (G ⧸ T) = Nat.card T.normalizerQuotient := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := hT.isTorus.isMulCommutative
  obtain ⟨B, hB, hBs, hpos, hsep⟩ := exists_bilinForm_isInvariantForm_adjointRepresentation
    (I := I) (G := G)
  -- A generator `μ` of `T` in its Lie algebra: `G ⧸ T` is the coadjoint orbit of `B μ`, and the
  -- Weyl group fixes no point of it.
  obtain ⟨μ, hμ⟩ := (hT.isTorus.dense_setOf_closedOneParameterSubgroup_eq I).nonempty
  rw [Set.mem_ofPred_eq, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at hμ
  have hstab := hT.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq hB hsep hμ
  -- The orbit in Bott's theorem is a quotient by a subgroup equal, not syntactically identical, to
  -- `T`, and the `FiniteCWType` instance depends on the subgroup, so we state Bott's theorem for
  -- every subgroup equal to that stabilizer and then substitute `T`.
  have hχ : ∀ (K : Subgroup G) [FiniteCWType (G ⧸ K)],
      K = (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)) →
      eulerChar (G ⧸ K) = Nat.card T.normalizerQuotient := by
    rintro K _ rfl
    exact eulerChar_quotient_stabilizer_coadjointRepresentation_eq_card_normalizerQuotient hT hB
      hBs hpos μ (hT.stabilizer_weylAdjointRepresentation_eq_bot hμ)
  exact hχ T hstab.symm

end TauCeti.Lie
