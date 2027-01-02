/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Collar.Retain
import TauCeti.Geometry.Manifold.Gluing.Boundary.Components
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Logic.Equiv.Sum
import TauCeti.Topology.Sets.Clopens

/-!
# Composition of bordisms, and the bordism relation

Let `B` be a bordism from `r` to `s` and `B'` a bordism from `s` to `t`, over a space `X`. Smooth
collars of the boundaries of `B.W` and `B'.W` give a bordism `TauCeti.Bordism.trans` from `r` to
`t`: the manifold is glued from `B.W` and `B'.W` along `s`, by the gluing along boundary components
of `TauCeti.Geometry.Manifold.Gluing.Boundary.Components`. Collars exist by
`TauCeti.nonempty_smoothCollar`, so being bordant is an equivalence relation on the cycles over `X`.

The composite depends on the collars; that another choice gives a diffeomorphic manifold is not
proved here.

## Main definitions

* `TauCeti.Bordism.trans`: the composite of two bordisms, for given collars.
* `TauCeti.Bordism.transInl`, `TauCeti.Bordism.transInr`: the inclusions of the two bordisms.
* `TauCeti.Bordism.transDesc`: the continuous map out of the composite given by continuous maps on
  the two bordisms that agree along `s`.
* `TauCeti.Bordism.transCollar`: the cylinder `s × (-1, 1)` around `s` in the composite, given by
  the two collars.
* `TauCeti.Bordant.setoid`: the equivalence relation on the cycles.

## Main results

* `TauCeti.Bordism.isClosedEmbedding_transInl`, `TauCeti.Bordism.contMDiff_transInl`,
  `TauCeti.Bordism.isInvertible_mfderiv_transInl` and their analogues for `transInr`: the two
  bordisms are closed subspaces of the composite, included by smooth maps with invertible
  differentials.
* `TauCeti.Bordism.transInl_eq_transInr_iff`: they meet exactly along `s`.
* `TauCeti.Bordism.transCollar_of_nonneg`, `TauCeti.Bordism.transCollar_of_nonpos`,
  `TauCeti.Bordism.isOpenEmbedding_transCollar`, `TauCeti.Bordism.isLocalDiffeomorph_transCollar`:
  on the two halves of the cylinder the map `transCollar` is the given collar, and it is an open
  embedding and a local diffeomorphism. This describes the smooth structure near `s`.
* `TauCeti.Bordism.isLocalDiffeomorphAt_transInl`, `TauCeti.Bordism.isLocalDiffeomorphAt_transInr`:
  away from `s` the two inclusions are local diffeomorphisms.
* `TauCeti.Bordism.contMDiff_trans_iff`: a map out of the composite is smooth exactly when it is
  smooth on the two bordisms away from `s` and on the cylinder around `s`.
* `TauCeti.Bordant.equivalence`: being bordant is an equivalence relation. By
  `TauCeti.Bordant.sum` and `TauCeti.Bordant.map` it is compatible with disjoint unions and with
  continuous maps `X → Y`.

## References

* J. Milnor, J. Stasheff, *Characteristic Classes*, §17, pp. 200–203, for the relation between
  closed manifolds without a map to a space.
* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I, (2.1), for
  gluing along a part of the boundary.
* M. Rothgang, *(unoriented) bordism groups*, a proposal for Mathlib,
  https://github.com/leanprover-community/mathlib4/pull/31350, states the composition of bordisms
  (`UnorientedBordism.trans`) and the relation (`unorientedBordismRelation`), with the collar
  neighbourhood theorem and the gluing left open.
-/

public section

noncomputable section

open Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

universe u v

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {r s t : BordismCycle.{u} n X}

namespace Bordism

/-! ### The two parts of the boundary -/

section Ends

variable (B : Bordism s t)

/-- The part of the boundary of a bordism from `s` to `t` identified with `s`. -/
private def incoming : Clopens ((𝓡∂ (n + 1)).boundary B.W) :=
  ⟨range (B.boundaryDiffeomorph ∘ Sum.inl),
    ⟨(B.boundaryDiffeomorph.toHomeomorph.isClosedEmbedding.comp .inl).isClosed_range,
      (B.boundaryDiffeomorph.toHomeomorph.isOpenEmbedding.comp .inl).isOpen_range⟩⟩

/-- The part of the boundary of a bordism from `s` to `t` identified with `t`. -/
private def outgoing : Clopens ((𝓡∂ (n + 1)).boundary B.W) :=
  ⟨range (B.boundaryDiffeomorph ∘ Sum.inr),
    ⟨(B.boundaryDiffeomorph.toHomeomorph.isClosedEmbedding.comp .inr).isClosed_range,
      (B.boundaryDiffeomorph.toHomeomorph.isOpenEmbedding.comp .inr).isOpen_range⟩⟩

private theorem compl_incoming : B.incomingᶜ = B.outgoing :=
  Clopens.ext (Equiv.range_comp_inr B.boundaryDiffeomorph.toEquiv).symm

private theorem compl_outgoing : B.outgoingᶜ = B.incoming := by
  rw [← compl_incoming, compl_compl]

variable {B}

/-- The first cycle of a bordism is diffeomorphic to the incoming part `U` of the boundary. -/
private def incomingDiffeomorph {U : Clopens ((𝓡∂ (n + 1)).boundary B.W)} (hU : B.incoming = U) :
    s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ U.toOpens :=
  IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq
    ((B.boundaryDiffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff le_rfl).2
      isLocalDiffeomorph_sumInl)
    (B.boundaryDiffeomorph.injective.comp Sum.inl_injective) (congrArg SetLike.coe hU)

/-- The second cycle of a bordism is diffeomorphic to the outgoing part `U` of the boundary. -/
private def outgoingDiffeomorph {U : Clopens ((𝓡∂ (n + 1)).boundary B.W)} (hU : B.outgoing = U) :
    t.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ U.toOpens :=
  IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq
    ((B.boundaryDiffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff le_rfl).2
      isLocalDiffeomorph_sumInr)
    (B.boundaryDiffeomorph.injective.comp Sum.inr_injective) (congrArg SetLike.coe hU)

private theorem coe_incomingDiffeomorph {U : Clopens ((𝓡∂ (n + 1)).boundary B.W)}
    (hU : B.incoming = U) (x : s.M) :
    (incomingDiffeomorph hU x : (𝓡∂ (n + 1)).boundary B.W) = B.boundaryDiffeomorph (.inl x) :=
  IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq_apply_coe ..

private theorem coe_outgoingDiffeomorph {U : Clopens ((𝓡∂ (n + 1)).boundary B.W)}
    (hU : B.outgoing = U) (y : t.M) :
    (outgoingDiffeomorph hU y : (𝓡∂ (n + 1)).boundary B.W) = B.boundaryDiffeomorph (.inr y) :=
  IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq_apply_coe ..

variable (B) in
/-- The points of a bordism retained with the complement of the outgoing boundary are those which
are not points of the second cycle. -/
private theorem mem_retainBoundary_compl_outgoing_iff {x : B.W} :
    x ∈ retainBoundary B.outgoingᶜ.toOpens ↔
      ∀ z : t.M, (B.boundaryDiffeomorph (.inr z) : B.W) ≠ x := by
  simp only [mem_retainBoundary_iff, Clopens.mem_compl_toOpens_iff]
  refine ⟨?_, fun h hx ⟨z, hz⟩ ↦ h z (congrArg Subtype.val hz)⟩
  rintro h z rfl
  exact h (Subtype.property _) ⟨z, rfl⟩

variable (B) in
/-- The points of a bordism retained with the complement of the incoming boundary are those which
are not points of the first cycle. -/
private theorem mem_retainBoundary_compl_incoming_iff {x : B.W} :
    x ∈ retainBoundary B.incomingᶜ.toOpens ↔
      ∀ z : s.M, (B.boundaryDiffeomorph (.inl z) : B.W) ≠ x := by
  simp only [mem_retainBoundary_iff, Clopens.mem_compl_toOpens_iff]
  refine ⟨?_, fun h hx ⟨z, hz⟩ ↦ h z (congrArg Subtype.val hz)⟩
  rintro h z rfl
  exact h (Subtype.property _) ⟨z, rfl⟩

end Ends

/-! ### Gluing -/

variable (B : Bordism r s) (B' : Bordism s t)

/-- The identification of the outgoing boundary of `B` with the incoming boundary of `B'`. -/
private def seam : B.outgoing.toOpens ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ B'.incoming.toOpens :=
  (outgoingDiffeomorph rfl).symm.trans (incomingDiffeomorph rfl)

/-- The outgoing boundary of `B` consists of the points of `s`, and `seam` takes such a point to the
same point of the incoming boundary of `B'`. -/
private theorem forall_seam_iff {p : B.W → B'.W → Prop} :
    (∀ a : B.outgoing.toOpens, p (a : (𝓡∂ (n + 1)).boundary B.W)
      ((seam B B').toHomeomorph a : (𝓡∂ (n + 1)).boundary B'.W)) ↔
      ∀ z : s.M, p (B.boundaryDiffeomorph (.inr z)) (B'.boundaryDiffeomorph (.inl z)) := by
  refine ((outgoingDiffeomorph (B := B) rfl).toEquiv.forall_congr fun z ↦ ?_).symm
  simp [seam, coe_outgoingDiffeomorph, coe_incomingDiffeomorph]

variable (c : SmoothCollar n ∞ B.W) (d : SmoothCollar n ∞ B'.W)

/-- The boundary of the glued manifold is the disjoint union of `r` and `t`. -/
private def transBoundaryDiffeomorph :
    letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
    (r.M ⊕ t.M) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      (𝓡∂ (n + 1)).boundary (ComponentPushout (seam B B').toHomeomorph) :=
  letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
  ((incomingDiffeomorph B.compl_outgoing.symm).sumCongr
    (outgoingDiffeomorph B'.compl_incoming.symm)).trans
      (ComponentPushout.boundaryDiffeomorph (c.retain _) (d.retain _) (seam B B'))

private theorem coe_transBoundaryDiffeomorph_inl (x : r.M) :
    letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
    (transBoundaryDiffeomorph B B' c d (.inl x) : ComponentPushout (seam B B').toHomeomorph) =
      ComponentPushout.inl _ (B.boundaryDiffeomorph (.inl x) : B.W) := by
  let := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
  simp [transBoundaryDiffeomorph, coe_incomingDiffeomorph]

private theorem coe_transBoundaryDiffeomorph_inr (y : t.M) :
    letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
    (transBoundaryDiffeomorph B B' c d (.inr y) : ComponentPushout (seam B B').toHomeomorph) =
      ComponentPushout.inr _ (B'.boundaryDiffeomorph (.inr y) : B'.W) := by
  let := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
  simp [transBoundaryDiffeomorph, coe_outgoingDiffeomorph]

/-- **Composition of bordisms.** Bordisms `B` from `r` to `s` and `B'` from `s` to `t` are glued
along `s` to a bordism from `r` to `t`. The smooth structure near `s` is given by collars `c` and
`d` of the boundaries, of which only the parts along `s` are used. -/
def trans : Bordism r t :=
  letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
  haveI := ComponentPushout.isManifold (c.retain _) (d.retain _) (seam B B')
  { W := ComponentPushout (seam B B').toHomeomorph
    F := ComponentPushout.desc _ B.F B'.F <|
      (forall_seam_iff B B' (p := fun x y ↦ B.F x = B'.F y)).2 fun z ↦
        (B.F_inr z).trans (B'.F_inl z).symm
    boundaryDiffeomorph := transBoundaryDiffeomorph B B' c d
    F_inl := fun x ↦ by
      rw [coe_transBoundaryDiffeomorph_inl, ComponentPushout.desc_inl, F_inl]
    F_inr := fun y ↦ by
      rw [coe_transBoundaryDiffeomorph_inr, ComponentPushout.desc_inr, F_inr] }

/-- The inclusion of the first bordism in the composite. -/
def transInl : C(B.W, (B.trans B' c d).W) :=
  ⟨ComponentPushout.inl (seam B B').toHomeomorph, ComponentPushout.continuous_inl _⟩

/-- The inclusion of the second bordism in the composite. -/
def transInr : C(B'.W, (B.trans B' c d).W) :=
  ⟨ComponentPushout.inr (seam B B').toHomeomorph, ComponentPushout.continuous_inr _⟩

/-- The first bordism is a closed subspace of the composite. -/
theorem isClosedEmbedding_transInl : IsClosedEmbedding (B.transInl B' c d) :=
  ComponentPushout.isClosedEmbedding_inl _

/-- The second bordism is a closed subspace of the composite. -/
theorem isClosedEmbedding_transInr : IsClosedEmbedding (B.transInr B' c d) :=
  ComponentPushout.isClosedEmbedding_inr _

/-- The two bordisms cover the composite. -/
theorem range_transInl_union_range_transInr :
    range (B.transInl B' c d) ∪ range (B.transInr B' c d) = univ :=
  ComponentPushout.range_inl_union_range_inr _

/-- In the composite, the two bordisms meet exactly along the cycle `s`. -/
theorem transInl_eq_transInr_iff {x : B.W} {y : B'.W} :
    B.transInl B' c d x = B.transInr B' c d y ↔
      ∃ z : s.M, B.boundaryDiffeomorph (.inr z) = x ∧ B'.boundaryDiffeomorph (.inl z) = y :=
  (ComponentPushout.inl_eq_inr_iff (seam B B').toHomeomorph).trans <| not_iff_not.1 <| by
    simpa only [not_exists] using forall_seam_iff B B' (p := fun x' y' ↦ ¬(x' = x ∧ y' = y))

/-- In the composite, the two copies of the cycle `s` agree. -/
theorem transInl_boundaryDiffeomorph_inr (z : s.M) :
    B.transInl B' c d (B.boundaryDiffeomorph (.inr z)) =
      B.transInr B' c d (B'.boundaryDiffeomorph (.inl z)) :=
  (B.transInl_eq_transInr_iff B' c d).2 ⟨z, rfl, rfl⟩

/-- The first bordism is smoothly included in the composite. -/
theorem contMDiff_transInl :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (B.transInl B' c d) :=
  ComponentPushout.contMDiff_inl (c.retain _) (d.retain _) (seam B B')

/-- The second bordism is smoothly included in the composite. -/
theorem contMDiff_transInr :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (B.transInr B' c d) :=
  ComponentPushout.contMDiff_inr (c.retain _) (d.retain _) (seam B B')

/-- The inclusion of the first bordism in the composite has invertible differentials. -/
theorem isInvertible_mfderiv_transInl (x : B.W) :
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (B.transInl B' c d) x).IsInvertible :=
  ComponentPushout.isInvertible_mfderiv_inl (c.retain _) (d.retain _) (seam B B') (by simp) x

/-- The inclusion of the second bordism in the composite has invertible differentials. -/
theorem isInvertible_mfderiv_transInr (y : B'.W) :
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (B.transInr B' c d) y).IsInvertible :=
  ComponentPushout.isInvertible_mfderiv_inr (c.retain _) (d.retain _) (seam B B') (by simp) y

/-- Away from the cycle `s`, the inclusion of the first bordism in the composite is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_transInl {x : B.W}
    (hx : ∀ z : s.M, (B.boundaryDiffeomorph (.inr z) : B.W) ≠ x) :
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (B.transInl B' c d) x :=
  letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
  (ComponentPushout.isLocalDiffeomorph_inl_retainBoundary_compl (c.retain _) (d.retain _)
    (seam B B') ⟨x, B.mem_retainBoundary_compl_outgoing_iff.2 hx⟩).of_comp_right
      (isLocalDiffeomorph_subtype_val _)

/-- Away from the cycle `s`, the inclusion of the second bordism in the composite is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_transInr {y : B'.W}
    (hy : ∀ z : s.M, (B'.boundaryDiffeomorph (.inl z) : B'.W) ≠ y) :
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (B.transInr B' c d) y :=
  letI := ComponentPushout.chartedSpace (c.retain _) (d.retain _) (seam B B')
  (ComponentPushout.isLocalDiffeomorph_inr_retainBoundary_compl (c.retain _) (d.retain _)
    (seam B B') ⟨y, B'.mem_retainBoundary_compl_incoming_iff.2 hy⟩).of_comp_right
      (isLocalDiffeomorph_subtype_val _)

/-- The cylinder `s × (-1, 1)` around the cycle `s` in the composite: the seam collar
`TauCeti.ComponentPushout.seamCollar` of the gluing, with its base identified with `s`. -/
def transCollar (p : s.M × BoundaryPushout.signedDepth) : (B.trans B' c d).W :=
  ComponentPushout.seamCollar (c.retain _) (d.retain _) (seam B B')
    (outgoingDiffeomorph rfl p.1, p.2)

/-- At nonnegative depth, the cylinder around `s` in the composite is the collar of the first
bordism. -/
theorem transCollar_of_nonneg {p : s.M × BoundaryPushout.signedDepth} (hp : 0 ≤ (p.2 : ℝ)) :
    B.transCollar B' c d p = B.transInl B' c d
      (c (B.boundaryDiffeomorph (.inr p.1), BoundaryPushout.depthPos p.2)) := by
  refine (ComponentPushout.seamCollar_eq_inl_depthPos _ _ _ hp).trans (congrArg _ ?_)
  rw [SmoothCollar.coe_retain_apply, Diffeomorph.apply_symm_apply, coe_outgoingDiffeomorph]

/-- At nonpositive depth, the cylinder around `s` in the composite is the collar of the second
bordism. -/
theorem transCollar_of_nonpos {p : s.M × BoundaryPushout.signedDepth} (hp : (p.2 : ℝ) ≤ 0) :
    B.transCollar B' c d p = B.transInr B' c d
      (d (B'.boundaryDiffeomorph (.inl p.1), BoundaryPushout.depthNeg p.2)) := by
  refine (ComponentPushout.seamCollar_eq_inr_depthNeg _ _ _ hp).trans (congrArg _ ?_)
  rw [SmoothCollar.coe_retain_apply, Diffeomorph.apply_symm_apply, seam, Diffeomorph.coe_trans,
    comp_apply, Diffeomorph.symm_apply_apply, coe_incomingDiffeomorph]

/-- The cylinder around `s` is an open subspace of the composite. -/
theorem isOpenEmbedding_transCollar : IsOpenEmbedding (B.transCollar B' c d) :=
  (ComponentPushout.isOpenEmbedding_seamCollar (c.retain _) (d.retain _) (seam B B')).comp <|
    (outgoingDiffeomorph rfl).toHomeomorph.isOpenEmbedding.prodMap .id

/-- The cylinder around `s` is mapped to the composite by a local diffeomorphism. -/
theorem isLocalDiffeomorph_transCollar :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) ∞ (B.transCollar B' c d) := fun p ↦
  (((outgoingDiffeomorph (B := B) rfl).isLocalDiffeomorph p.1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ) BoundaryPushout.signedDepth ∞).isLocalDiffeomorph p.2)).comp
      (hg := ComponentPushout.isLocalDiffeomorph_seamCollar (c.retain _) (d.retain _) (seam B B') _)

/-- **Smooth maps out of the composite.** A map out of the composite is smooth exactly when its
restrictions to the two bordisms are smooth at the points which are not on the cycle `s`, and its
composite with the cylinder `TauCeti.Bordism.transCollar` around `s` is smooth. -/
theorem contMDiff_trans_iff {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace T] [ChartedSpace H T]
    {F : (B.trans B' c d).W → T} :
    ContMDiff (𝓡∂ (n + 1)) I ∞ F ↔
      (∀ x : B.W, (∀ z : s.M, (B.boundaryDiffeomorph (.inr z) : B.W) ≠ x) →
          ContMDiffAt (𝓡∂ (n + 1)) I ∞ (F ∘ B.transInl B' c d) x) ∧
        (∀ y : B'.W, (∀ z : s.M, (B'.boundaryDiffeomorph (.inl z) : B'.W) ≠ y) →
          ContMDiffAt (𝓡∂ (n + 1)) I ∞ (F ∘ B.transInr B' c d) y) ∧
        ContMDiff ((𝓡 n).prod 𝓘(ℝ)) I ∞ (F ∘ B.transCollar B' c d) := by
  refine (ComponentPushout.contMDiff_iff (c.retain _) (d.retain _) (seam B B')).trans
    (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨fun h x hx ↦ contMDiffAt_subtype_iff (f := F ∘ B.transInl B' c d) (x := ⟨x, _⟩) |>.1
        (h ⟨x, B.mem_retainBoundary_compl_outgoing_iff.2 hx⟩),
      fun h x ↦ contMDiffAt_subtype_iff.2
        (h x (B.mem_retainBoundary_compl_outgoing_iff.1 x.property))⟩
  · exact ⟨fun h y hy ↦ contMDiffAt_subtype_iff (f := F ∘ B.transInr B' c d) (x := ⟨y, _⟩) |>.1
        (h ⟨y, B'.mem_retainBoundary_compl_incoming_iff.2 hy⟩),
      fun h y ↦ contMDiffAt_subtype_iff.2
        (h y (B'.mem_retainBoundary_compl_incoming_iff.1 y.property))⟩
  · exact (((outgoingDiffeomorph (B := B) rfl).prodCongr
      (Diffeomorph.refl 𝓘(ℝ) BoundaryPushout.signedDepth ∞)).contMDiff_comp_diffeomorph_iff
        le_rfl).symm

/-- The map to `X` of the composite restricts to the map of the first bordism. -/
@[simp] theorem trans_F_transInl (x : B.W) :
    (B.trans B' c d).F (B.transInl B' c d x) = B.F x :=
  ComponentPushout.desc_inl ..

/-- The map to `X` of the composite restricts to the map of the second bordism. -/
@[simp] theorem trans_F_transInr (y : B'.W) :
    (B.trans B' c d).F (B.transInr B' c d y) = B'.F y :=
  ComponentPushout.desc_inr ..

/-- The first cycle of the composite is the first cycle of the first bordism. -/
@[simp] theorem trans_boundaryDiffeomorph_inl (x : r.M) :
    ((B.trans B' c d).boundaryDiffeomorph (.inl x) : (B.trans B' c d).W) =
      B.transInl B' c d (B.boundaryDiffeomorph (.inl x)) :=
  coe_transBoundaryDiffeomorph_inl B B' c d x

/-- The second cycle of the composite is the second cycle of the second bordism. -/
@[simp] theorem trans_boundaryDiffeomorph_inr (y : t.M) :
    ((B.trans B' c d).boundaryDiffeomorph (.inr y) : (B.trans B' c d).W) =
      B.transInr B' c d (B'.boundaryDiffeomorph (.inr y)) :=
  coe_transBoundaryDiffeomorph_inr B B' c d y

section Desc

variable {T : Type*} [TopologicalSpace T]

variable {B B' c d} in
/-- Continuous maps out of the composite that agree on the two bordisms are equal. -/
theorem trans_hom_ext {f g : C((B.trans B' c d).W, T)}
    (hl : f.comp (B.transInl B' c d) = g.comp (B.transInl B' c d))
    (hr : f.comp (B.transInr B' c d) = g.comp (B.transInr B' c d)) : f = g :=
  ComponentPushout.hom_ext (DFunLike.congr_fun hl) (DFunLike.congr_fun hr)

variable (f : C(B.W, T)) (g : C(B'.W, T))
  (h : ∀ z : s.M, f (B.boundaryDiffeomorph (.inr z)) = g (B'.boundaryDiffeomorph (.inl z)))

/-- **Maps out of the composite.** Continuous maps on the two bordisms that agree along the cycle
`s` give a continuous map on the composite. -/
def transDesc : C((B.trans B' c d).W, T) :=
  ComponentPushout.desc _ f g ((forall_seam_iff B B' (p := fun x y ↦ f x = g y)).2 h)

/-- The map out of the composite restricts to the given map on the first bordism. -/
@[simp] theorem transDesc_transInl (x : B.W) :
    B.transDesc B' c d f g h (B.transInl B' c d x) = f x :=
  ComponentPushout.desc_inl ..

/-- The map out of the composite restricts to the given map on the second bordism. -/
@[simp] theorem transDesc_transInr (y : B'.W) :
    B.transDesc B' c d f g h (B.transInr B' c d y) = g y :=
  ComponentPushout.desc_inr ..

end Desc

end Bordism

/-! ### The bordism relation -/

namespace Bordant

/-- Being bordant is a transitive relation. -/
@[trans] protected theorem trans (h : Bordant r s) (h' : Bordant s t) : Bordant r t := by
  obtain ⟨B⟩ := bordant_iff.1 h
  obtain ⟨B'⟩ := bordant_iff.1 h'
  obtain ⟨c⟩ := nonempty_smoothCollar (n := n) (M := B.W)
  obtain ⟨d⟩ := nonempty_smoothCollar (n := n) (M := B'.W)
  exact (B.trans B' c d).bordant

variable (n X) in
/-- **Being bordant is an equivalence relation** on the cycles over `X`. -/
theorem equivalence : Equivalence (Bordant (n := n) (X := X)) :=
  ⟨.refl, .symm, .trans⟩

variable (n X) in
/-- The equivalence relation of being bordant, on the cycles over `X`. -/
@[instance_reducible]
def setoid : Setoid (BordismCycle.{u} n X) := ⟨Bordant, equivalence n X⟩

/-- The relation of `Bordant.setoid` is that of being bordant. -/
@[simp] theorem setoid_r_iff : (setoid n X).r s t ↔ Bordant s t := (Iff.rfl)

end Bordant

end TauCeti
