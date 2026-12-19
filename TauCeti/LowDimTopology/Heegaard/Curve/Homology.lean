/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.LowDimTopology.Heegaard.Domain
import Mathlib.Tactic.Abel

/-!
# The class `ε(x, y)` of a pair of generators

Let `(Σ, α, β, z)` be a pointed Heegaard diagram of a closed `3`-manifold `Y`, with generators
`x`, `y`. Ozsváth and Szabó attach to them a class `ε(x, y) ∈ H₁(Y; ℤ)`: join the points of `x`
to those of `y` by paths in the `α`-curves, join the points of `y` back to those of `x` by paths
in the `β`-curves, and take the class of the resulting loop in
`H₁(Σ) / ⟨[α₁], …, [β₁], …⟩ ≅ H₁(Y)`. Changing the paths changes the loop by whole curves, so
the class is well defined. It vanishes exactly when some domain connects `x` to `y`, and
`s_z(x) - s_z(y)` is the Poincaré dual of `ε(x, y)` (Ozsváth–Szabó, Lemma 2.19). So `ε` sorts
the generators into the spin^c summands of the Heegaard Floer chain complex, and the differential
only counts disks between generators in the same summand.

This file develops `ε` for the incidence data `TauCeti.HeegaardRegionSystem`. A `1`-chain on
`α ∪ β` is a pair of integer functions on intersection points: a coefficient on the `α`-arc and
one on the `β`-arc starting at each point. The class `ε(x, y)` lives in
`TauCeti.HeegaardRegionSystem.CurveHomology`, the group of `1`-cycles of `α ∪ β` modulo
boundaries of domains and the cycles supported on whole curves. For the incidence data of an
actual diagram in which every attaching curve meets the other family, so that the arcs cover
`α ∪ β`, the boundaries of domains are exactly the cycles of `α ∪ β` that bound in `Σ`,
so this group is the image of `H₁(α ∪ β)` in `H₁(Σ) / ⟨[αᵢ], [βⱼ]⟩ ≅ H₁(Y)` and embeds in
`H₁(Y)`; that identification is geometric and is not formalized here. The embedding need not be
onto: for the genus-one diagram of `S¹ × S²` in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere`, the core of the annulus is not homologous
to a cycle in `α ∪ β`, and the group is trivial although `H₁(S¹ × S²) = ℤ`. Since `ε(x, y)` is
the class of a cycle in `α ∪ β`, nothing is lost for it.

Dually, a closed curve on the surface in general position is recorded by its signed numbers of
crossings with the `α`- and `β`-arcs. Its intersection numbers with the `α`- and `β`-parts of
the boundary of a domain are `TauCeti.HeegaardRegionSystem.alphaBoundaryPairing` and
`TauCeti.HeegaardRegionSystem.betaBoundaryPairing`, and the crossing data of closed curves are
the `1`-cycles of the dual graph, `TauCeti.HeegaardRegionSystem.dualCycles`. They act on the hat
complex in `TauCeti.LowDimTopology.Heegaard.Curve.Action`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.arcBoundary`: the boundary of a `1`-chain on `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.domainBoundary`: the boundary of a domain, as a `1`-chain.
* `TauCeti.HeegaardRegionSystem.arcCycles`: the `1`-cycles of `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.curveCycles`: the `1`-chains that are combinations of whole
  `α`- and `β`-curves.
* `TauCeti.HeegaardRegionSystem.arcRelations`: boundaries of domains plus whole curves.
* `TauCeti.HeegaardRegionSystem.alphaBoundaryPairing`,
  `TauCeti.HeegaardRegionSystem.betaBoundaryPairing`: the intersection numbers of a curve with
  the `α`- and `β`-parts of the boundary of a domain.
* `TauCeti.HeegaardRegionSystem.dualCycles`: the crossing data of closed curves, the cycles of the
  dual graph.
* `TauCeti.HeegaardRegionSystem.inlChain`: old `1`-chains, extended by zero on the new arcs of
  a diagram whose intersection points are the old ones plus new ones.
* `TauCeti.HeegaardRegionSystem.CurveHomology`: the `1`-cycles modulo `arcRelations`, with
  its class map `CurveHomology.mk` and universal property `CurveHomology.lift`.
* `TauCeti.HeegaardRegionSystem.CurveHomology.map`: the homomorphism of curve homology groups
  induced by a map of `1`-chains preserving cycles and relations.
* `TauCeti.HeegaardRegionSystem.CurveHomology.mapEquiv`: the identification of curve homology
  groups induced by an identification of `1`-chains matching cycles and relations.
* `TauCeti.HeegaardRegionSystem.CurveHomology.inlEquiv`: the identification of curve homology
  groups by extension by zero, for a diagram with new intersection points whose new cycles are
  old ones up to relations.
* `TauCeti.HeegaardRegionSystem.IsConnectingChain`: a `1`-chain made of paths from `x` to `y`
  along `α` and from `y` to `x` along `β`.
* `TauCeti.HeegaardRegionSystem.epsilon`: the class `ε(x, y)`.

## Main results

* `TauCeti.HeegaardRegionSystem.exists_isConnectingChain`: any two generators are joined by a
  connecting chain.
* `TauCeti.HeegaardRegionSystem.IsConnectingChain.epsilon_eq`: `ε(x, y)` is the class of every
  connecting chain.
* `TauCeti.HeegaardRegionSystem.epsilon_add_epsilon`: `ε(x, y) + ε(y, w) = ε(x, w)`.
* `TauCeti.HeegaardRegionSystem.epsilon_eq_zero_iff`: `ε(x, y) = 0` exactly when some domain
  connects `x` to `y`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4: Definition 2.11 of `ε(x, y)`,
  Proposition 2.15 (`π₂(x, y)` is nonempty exactly when `ε(x, y) = 0`) and Lemma 2.19.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Chains

/-- The boundary of a `1`-chain on `α ∪ β`, given as its `α`-part and its `β`-part. -/
def arcBoundary : (Point → ℤ) × (Point → ℤ) →+ (Point → ℤ) :=
  H.alphaArcBoundary.coprod H.betaArcBoundary

@[simp]
theorem arcBoundary_apply (c : (Point → ℤ) × (Point → ℤ)) :
    H.arcBoundary c = H.alphaArcBoundary c.1 + H.betaArcBoundary c.2 :=
  (rfl)

/-- The boundary of a domain as a `1`-chain on `α ∪ β`: its `α`-part `∂D ∩ α` and its `β`-part
`∂D ∩ β`. -/
def domainBoundary : (Region → ℤ) →+ (Point → ℤ) × (Point → ℤ) :=
  H.alphaBoundary.prod H.betaBoundary

@[simp]
theorem domainBoundary_apply (D : Region → ℤ) :
    H.domainBoundary D = (H.alphaBoundary D, H.betaBoundary D) :=
  (rfl)

/-- The boundary of a domain is a cycle. -/
theorem arcBoundary_domainBoundary (D : Region → ℤ) : H.arcBoundary (H.domainBoundary D) = 0 :=
  by simpa using H.boundary_boundary_eq_zero D

/-- The `1`-cycles of `α ∪ β`. -/
def arcCycles : AddSubgroup ((Point → ℤ) × (Point → ℤ)) :=
  H.arcBoundary.ker

variable {H} in
@[simp]
theorem mem_arcCycles_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.arcCycles ↔ H.alphaArcBoundary c.1 + H.betaArcBoundary c.2 = 0 := by
  simp [arcCycles]

/-- The `1`-chains that are combinations `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of whole curves, that is, whose
`α`- and `β`-parts are both cycles. -/
def curveCycles : AddSubgroup ((Point → ℤ) × (Point → ℤ)) :=
  H.alphaArcBoundary.ker.prod H.betaArcBoundary.ker

variable {H} in
/-- A `1`-chain is a combination of whole curves exactly when its `α`- and `β`-parts are
cycles. -/
@[simp]
theorem mem_curveCycles_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.curveCycles ↔ H.alphaArcBoundary c.1 = 0 ∧ H.betaArcBoundary c.2 = 0 :=
  Iff.rfl

variable {H} in
/-- A `1`-chain is a combination of whole curves exactly when its `α`-part is constant along
each `α`-curve and its `β`-part is constant along each `β`-curve. -/
theorem mem_curveCycles_iff_exists {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.curveCycles ↔ (∃ a : Fin n → ℤ, ∀ p, c.1 p = a (H.alpha p)) ∧
      ∃ b : Fin n → ℤ, ∀ p, c.2 p = b (H.beta p) := by
  rw [mem_curveCycles_iff, alphaArcBoundary_eq_zero_iff, betaArcBoundary_eq_zero_iff]

/-- The relations defining `CurveHomology`: boundaries of domains plus combinations of whole
curves. -/
def arcRelations : AddSubgroup ((Point → ℤ) × (Point → ℤ)) :=
  H.domainBoundary.range ⊔ H.curveCycles

variable {H} in
/-- A `1`-chain is a relation exactly when it differs from the boundary of some domain by a
combination of whole curves. -/
theorem mem_arcRelations_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.arcRelations ↔ ∃ D, c - H.domainBoundary D ∈ H.curveCycles := by
  simp only [arcRelations, AddSubgroup.mem_sup, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨D, rfl⟩, e, he, rfl⟩
    exact ⟨D, by simpa using he⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, ⟨D, rfl⟩, _, hD, add_sub_cancel _ _⟩

/-- The boundary of a domain is a relation. -/
theorem domainBoundary_mem_arcRelations (D : Region → ℤ) :
    H.domainBoundary D ∈ H.arcRelations :=
  AddSubgroup.mem_sup_left ⟨D, rfl⟩

/-- Combinations of whole curves are relations. -/
theorem curveCycles_le_arcRelations : H.curveCycles ≤ H.arcRelations :=
  le_sup_right

/-- Every relation is a cycle. -/
theorem arcRelations_le_arcCycles : H.arcRelations ≤ H.arcCycles := by
  refine sup_le ?_ fun c hc => ?_
  · rintro _ ⟨D, rfl⟩
    exact H.arcBoundary_domainBoundary D
  · rw [mem_curveCycles_iff] at hc
    simp [hc.1, hc.2]

/-- The boundary of a domain is a cycle. -/
theorem domainBoundary_mem_arcCycles (D : Region → ℤ) : H.domainBoundary D ∈ H.arcCycles :=
  H.arcBoundary_domainBoundary D

/-- The `1`-chain running once around every `α`-curve is a cycle. -/
theorem one_zero_mem_arcCycles : ((1, 0) : (Point → ℤ) × (Point → ℤ)) ∈ H.arcCycles :=
  H.arcRelations_le_arcCycles <| H.curveCycles_le_arcRelations <|
    mem_curveCycles_iff_exists.mpr ⟨⟨1, fun _ ↦ rfl⟩, ⟨0, fun _ ↦ rfl⟩⟩

/-- The `1`-chain running once around every `β`-curve is a cycle. -/
theorem zero_one_mem_arcCycles : ((0, 1) : (Point → ℤ) × (Point → ℤ)) ∈ H.arcCycles :=
  H.arcRelations_le_arcCycles <| H.curveCycles_le_arcRelations <|
    mem_curveCycles_iff_exists.mpr ⟨⟨0, fun _ ↦ rfl⟩, ⟨1, fun _ ↦ rfl⟩⟩

/-- **Old `1`-chains in a diagram with new arcs.** When a move keeps the old intersection points
as `Sum.inl` and adds new ones indexed by `ι`, a `1`-chain on `α ∪ β`, given by its coefficients
on the `α`-arcs and on the `β`-arcs indexed by their starting points, becomes the chain with the
same coefficients on the old arcs and zero on the new arcs. Stabilization and adding a basepoint
both use it. -/
def inlChain {ι : Type*} :
    (Point → ℤ) × (Point → ℤ) →+ (Point ⊕ ι → ℤ) × (Point ⊕ ι → ℤ) where
  toFun c := (Sum.elim c.1 0, Sum.elim c.2 0)
  map_zero' := by
    ext (q | i) <;> rfl
  map_add' c d := by
    ext (q | i) <;> simp

@[simp]
theorem inlChain_fst {ι : Type*} (c : (Point → ℤ) × (Point → ℤ)) :
    (inlChain (ι := ι) c).1 = Sum.elim c.1 0 :=
  (rfl)

@[simp]
theorem inlChain_snd {ι : Type*} (c : (Point → ℤ) × (Point → ℤ)) :
    (inlChain (ι := ι) c).2 = Sum.elim c.2 0 :=
  (rfl)

end Chains

section DualCycles

variable [Fintype Point]

/-- The intersection number `⟨c, ∂D ∩ α⟩` of a curve crossing the `α`-arc starting at `p`
exactly `c p` times, counted with sign, with the `α`-part of the boundary of a domain `D`:
`∑_p c p (D(left of p) - D(right of p))`. -/
def alphaBoundaryPairing (c : Point → ℤ) (D : Region → ℤ) : ℤ :=
  ∑ p, c p * H.alphaBoundary D p

/-- The intersection number `⟨c, ∂D ∩ β⟩` of a curve crossing the `β`-arc starting at `p`
exactly `c p` times, counted with sign, with the `β`-part of the boundary of a domain `D`:
`∑_p c p (D(left of p) - D(right of p))`. -/
def betaBoundaryPairing (c : Point → ℤ) (D : Region → ℤ) : ℤ :=
  ∑ p, c p * H.betaBoundary D p

theorem alphaBoundaryPairing_def (c : Point → ℤ) (D : Region → ℤ) :
    H.alphaBoundaryPairing c D = ∑ p, c p * (D (H.alphaLeft p) - D (H.alphaRight p)) := by
  simp only [alphaBoundaryPairing, alphaBoundary_apply]

theorem betaBoundaryPairing_def (c : Point → ℤ) (D : Region → ℤ) :
    H.betaBoundaryPairing c D = ∑ p, c p * (D (H.betaLeft p) - D (H.betaRight p)) := by
  simp only [betaBoundaryPairing, betaBoundary_apply]

@[simp]
theorem alphaBoundaryPairing_zero_left (D : Region → ℤ) : H.alphaBoundaryPairing 0 D = 0 := by
  simp [alphaBoundaryPairing]

@[simp]
theorem alphaBoundaryPairing_zero_right (c : Point → ℤ) : H.alphaBoundaryPairing c 0 = 0 := by
  simp [alphaBoundaryPairing]

theorem alphaBoundaryPairing_add_left (c c' : Point → ℤ) (D : Region → ℤ) :
    H.alphaBoundaryPairing (c + c') D = H.alphaBoundaryPairing c D + H.alphaBoundaryPairing c' D :=
  by simp [alphaBoundaryPairing, add_mul, Finset.sum_add_distrib]

theorem alphaBoundaryPairing_neg_left (c : Point → ℤ) (D : Region → ℤ) :
    H.alphaBoundaryPairing (-c) D = -H.alphaBoundaryPairing c D := by
  simp [alphaBoundaryPairing]

@[simp]
theorem betaBoundaryPairing_zero_left (D : Region → ℤ) : H.betaBoundaryPairing 0 D = 0 := by
  simp [betaBoundaryPairing]

@[simp]
theorem betaBoundaryPairing_zero_right (c : Point → ℤ) : H.betaBoundaryPairing c 0 = 0 := by
  simp [betaBoundaryPairing]

theorem betaBoundaryPairing_add_left (c c' : Point → ℤ) (D : Region → ℤ) :
    H.betaBoundaryPairing (c + c') D = H.betaBoundaryPairing c D + H.betaBoundaryPairing c' D := by
  simp [betaBoundaryPairing, add_mul, Finset.sum_add_distrib]

theorem betaBoundaryPairing_neg_left (c : Point → ℤ) (D : Region → ℤ) :
    H.betaBoundaryPairing (-c) D = -H.betaBoundaryPairing c D := by
  simp [betaBoundaryPairing]

/-- The **crossing data of closed curves**: the pairs `c` of signed numbers of crossings with the
`α`-arcs and with the `β`-arcs, each arc indexed by its starting point, that pair to zero with the
boundary of every domain, `⟨c.1, ∂D ∩ α⟩ + ⟨c.2, ∂D ∩ β⟩ = 0`. Taking for `D` a single region, this
says that the curve enters every region as often as it leaves it. These are the `1`-cycles of the
dual graph of the diagram, whose vertices are the regions and whose edges cross the arcs, and each
of them is the crossing data of a closed oriented multicurve in general position. -/
def dualCycles : AddSubgroup ((Point → ℤ) × (Point → ℤ)) where
  carrier := {c | ∀ D, H.alphaBoundaryPairing c.1 D + H.betaBoundaryPairing c.2 D = 0}
  add_mem' {c c'} hc hc' D := by
    rw [Prod.fst_add, Prod.snd_add, alphaBoundaryPairing_add_left, betaBoundaryPairing_add_left,
      add_add_add_comm, hc D, hc' D, add_zero]
  zero_mem' D := by simp
  neg_mem' {c} hc D := by
    rw [Prod.fst_neg, Prod.snd_neg, alphaBoundaryPairing_neg_left, betaBoundaryPairing_neg_left,
      ← neg_add, hc D, neg_zero]

variable {H} in
@[simp]
theorem mem_dualCycles_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.dualCycles ↔ ∀ D, H.alphaBoundaryPairing c.1 D + H.betaBoundaryPairing c.2 D = 0 :=
  Iff.rfl

end DualCycles

section CurveHomology

/-- The `1`-cycles of `α ∪ β` modulo boundaries of domains and combinations of whole curves.
For the incidence data of a pointed Heegaard diagram of `Y` whose arcs cover `α ∪ β`, this is
the image of `H₁(α ∪ β)` in `H₁(Σ) / ⟨[αᵢ], [βⱼ]⟩ ≅ H₁(Y; ℤ)`, the group in which the classes
`ε(x, y)` live. -/
def CurveHomology : Type u :=
  H.arcCycles ⧸ H.arcRelations.addSubgroupOf H.arcCycles

instance : AddCommGroup H.CurveHomology :=
  inferInstanceAs (AddCommGroup (H.arcCycles ⧸ H.arcRelations.addSubgroupOf H.arcCycles))

/-- The class of a `1`-cycle of `α ∪ β` in `CurveHomology`. -/
def CurveHomology.mk : H.arcCycles →+ H.CurveHomology :=
  QuotientAddGroup.mk' _

/-- Every element of `CurveHomology` is the class of a cycle. -/
theorem CurveHomology.mk_surjective : Function.Surjective (CurveHomology.mk H) :=
  QuotientAddGroup.mk'_surjective _

/-- A cycle has class zero exactly when it is a relation. -/
@[simp]
theorem CurveHomology.mk_eq_zero_iff {c : H.arcCycles} :
    CurveHomology.mk H c = 0 ↔ (c : (Point → ℤ) × (Point → ℤ)) ∈ H.arcRelations :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- Two cycles have the same class exactly when they differ by a relation. -/
@[simp]
theorem CurveHomology.mk_eq_mk_iff {c d : H.arcCycles} :
    CurveHomology.mk H c = CurveHomology.mk H d ↔
      (c - d : (Point → ℤ) × (Point → ℤ)) ∈ H.arcRelations := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Two additive homomorphisms out of `CurveHomology` agree once they agree on classes of
cycles. -/
@[ext]
theorem CurveHomology.hom_ext {A : Type*} [AddMonoid A] {f g : H.CurveHomology →+ A}
    (h : f.comp (CurveHomology.mk H) = g.comp (CurveHomology.mk H)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- An additive homomorphism on `1`-cycles that vanishes on the relations descends to
`CurveHomology`. -/
def CurveHomology.lift {A : Type*} [AddMonoid A] (f : H.arcCycles →+ A)
    (hf : ∀ c : H.arcCycles, (c : (Point → ℤ) × (Point → ℤ)) ∈ H.arcRelations → f c = 0) :
    H.CurveHomology →+ A :=
  QuotientAddGroup.lift _ f fun c hc => hf c (AddSubgroup.mem_addSubgroupOf.mp hc)

@[simp]
theorem CurveHomology.lift_mk {A : Type*} [AddMonoid A] (f : H.arcCycles →+ A)
    (hf : ∀ c : H.arcCycles, (c : (Point → ℤ) × (Point → ℤ)) ∈ H.arcRelations → f c = 0)
    (c : H.arcCycles) : CurveHomology.lift H f hf (CurveHomology.mk H c) = f c :=
  (rfl)

section Map

variable {n' : ℕ} {Point' : Type*} {Region' : Type*} {Basepoint' : Type*}
  (H' : HeegaardRegionSystem n' Point' Region' Basepoint')
  (f : (Point → ℤ) × (Point → ℤ) →+ (Point' → ℤ) × (Point' → ℤ))
  (hcyc : ∀ c ∈ H.arcCycles, f c ∈ H'.arcCycles)
  (hrel : ∀ c ∈ H.arcRelations, f c ∈ H'.arcRelations)

/-- A homomorphism of `1`-chains carrying cycles to cycles and relations to relations, such as
the map of chains induced by a move of diagrams, induces a homomorphism of curve homology
groups. -/
def CurveHomology.map : H.CurveHomology →+ H'.CurveHomology :=
  CurveHomology.lift H ((CurveHomology.mk H').comp
    ((f.comp H.arcCycles.subtype).codRestrict _ fun c => hcyc c c.property)) fun c hc =>
    (CurveHomology.mk_eq_zero_iff H').mpr (hrel c hc)

/-- The induced homomorphism sends the class of a cycle to the class of its image. -/
@[simp]
theorem CurveHomology.map_mk (c : H.arcCycles) :
    CurveHomology.map H H' f hcyc hrel (CurveHomology.mk H c) =
      CurveHomology.mk H' ⟨f c, hcyc c c.property⟩ :=
  (rfl)

/-- The induced homomorphism is injective when the map of chains reflects relations: a cycle
whose image is a relation is a relation. -/
theorem CurveHomology.map_injective
    (hrefl : ∀ c ∈ H.arcCycles, f c ∈ H'.arcRelations → c ∈ H.arcRelations) :
    Function.Injective (CurveHomology.map H H' f hcyc hrel) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H a
  rw [CurveHomology.map_mk, CurveHomology.mk_eq_zero_iff] at ha
  exact (CurveHomology.mk_eq_zero_iff H).mpr (hrefl c c.property ha)

end Map

section MapEquiv

variable {n' : ℕ} {Point' : Type*} {Region' : Type*} {Basepoint' : Type*}
  (H' : HeegaardRegionSystem n' Point' Region' Basepoint')
  (f : (Point → ℤ) × (Point → ℤ) ≃+ (Point' → ℤ) × (Point' → ℤ))
  (hcyc : ∀ c, f c ∈ H'.arcCycles ↔ c ∈ H.arcCycles)
  (hrel : ∀ c, f c ∈ H'.arcRelations ↔ c ∈ H.arcRelations)

/-- An identification of `1`-chains matching the cycles and the relations of two diagrams, such as
the reading of chains after reversing the orientations of some curves, induces an identification
of their curve homology groups. -/
def CurveHomology.mapEquiv : H.CurveHomology ≃+ H'.CurveHomology where
  toFun := CurveHomology.map H H' f (fun c hc => (hcyc c).mpr hc) fun c hc => (hrel c).mpr hc
  invFun := CurveHomology.map H' H f.symm.toAddMonoidHom
    (fun _ hc => (hcyc _).mp (by simpa using hc)) fun _ hc => (hrel _).mp (by simpa using hc)
  left_inv a := by
    obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H a
    exact congrArg (CurveHomology.mk H) (Subtype.ext (f.symm_apply_apply c))
  right_inv a := by
    obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H' a
    exact congrArg (CurveHomology.mk H') (Subtype.ext (f.apply_symm_apply c))
  map_add' := map_add _

/-- The identification sends the class of a cycle to the class of its image. -/
@[simp]
theorem CurveHomology.mapEquiv_mk (c : H.arcCycles) :
    CurveHomology.mapEquiv H H' f hcyc hrel (CurveHomology.mk H c) =
      CurveHomology.mk H' ⟨f c, (hcyc c).mpr c.property⟩ :=
  (rfl)

/-- The inverse identification sends the class of a cycle to the class of its preimage. -/
@[simp]
theorem CurveHomology.mapEquiv_symm_mk (c : H'.arcCycles) :
    (CurveHomology.mapEquiv H H' f hcyc hrel).symm (CurveHomology.mk H' c) =
      CurveHomology.mk H ⟨f.symm c, (hcyc _).mp (by simp)⟩ :=
  (rfl)

end MapEquiv

section InlEquiv

variable {ι : Type*} {n' : ℕ} {Region' : Type*} {Basepoint' : Type*}
  (H' : HeegaardRegionSystem n' (Point ⊕ ι) Region' Basepoint')
  (hcyc : ∀ c ∈ H.arcCycles, inlChain c ∈ H'.arcCycles)
  (hrel : ∀ c, inlChain c ∈ H'.arcRelations ↔ c ∈ H.arcRelations)
  (hres : ∀ e ∈ H'.arcCycles, (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈ H.arcCycles)
  (hsub : ∀ e ∈ H'.arcCycles, e - inlChain (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈ H'.arcRelations)

/-- **Extension by zero identifies curve homology groups.** Let `H'` be a diagram whose
intersection points are those of `H` (as `Sum.inl`) plus new ones indexed by `ι`. If extending
old chains by zero (`TauCeti.HeegaardRegionSystem.inlChain`) carries cycles to cycles and carries
and reflects relations, every cycle of `H'` restricts on the old arcs to a cycle of `H`, and
every cycle of `H'` differs from the extension of its restriction by a relation, then extension
by zero identifies the two curve homology groups. Adding a basepoint and stabilization are of
this form. -/
noncomputable def CurveHomology.inlEquiv : H.CurveHomology ≃+ H'.CurveHomology :=
  AddEquiv.ofBijective
    (CurveHomology.map H H' inlChain hcyc fun c hc => (hrel c).mpr hc)
    ⟨CurveHomology.map_injective _ _ _ _ _ fun c _ h => (hrel c).mp h,
    fun a => by
      obtain ⟨e, rfl⟩ := CurveHomology.mk_surjective _ a
      refine ⟨CurveHomology.mk H ⟨_, hres e e.property⟩, ?_⟩
      rw [CurveHomology.map_mk, CurveHomology.mk_eq_mk_iff]
      simpa using neg_mem (hsub e e.property)⟩

/-- The identification sends the class of a cycle to the class of its extension by zero. -/
@[simp]
theorem CurveHomology.inlEquiv_mk (c : H.arcCycles) :
    CurveHomology.inlEquiv H H' hcyc hrel hres hsub (CurveHomology.mk H c) =
      CurveHomology.mk H' ⟨inlChain c, hcyc c c.property⟩ :=
  CurveHomology.map_mk _ _ _ _ (fun c hc => (hrel c).mpr hc) c

/-- The inverse identification sends the class of a cycle to the class of its restriction to the
old arcs. -/
@[simp]
theorem CurveHomology.inlEquiv_symm_mk (e : H'.arcCycles) :
    (CurveHomology.inlEquiv H H' hcyc hrel hres hsub).symm (CurveHomology.mk H' e) =
      CurveHomology.mk H ⟨(e.val.1 ∘ Sum.inl, e.val.2 ∘ Sum.inl), hres e e.property⟩ := by
  rw [AddEquiv.symm_apply_eq, inlEquiv_mk, CurveHomology.mk_eq_mk_iff]
  exact hsub e e.property

end InlEquiv

end CurveHomology

section ConnectingChain

variable {H}

/-- `c` connects the generator `x` to the generator `y`: its `α`-part is a `1`-chain on the
`α`-arcs with boundary `y - x` and its `β`-part a `1`-chain on the `β`-arcs with boundary
`x - y`. Concretely, `c` runs from the points of `x` to those of `y` along the `α`-curves and
back along the `β`-curves. -/
def IsConnectingChain (x y : H.Generator) (c : (Point → ℤ) × (Point → ℤ)) : Prop :=
  H.alphaArcBoundary c.1 = H.generatorChain y - H.generatorChain x ∧
    H.betaArcBoundary c.2 = H.generatorChain x - H.generatorChain y

/-- Unfolding `IsConnectingChain` into its two boundary conditions. -/
@[simp]
theorem isConnectingChain_iff {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)} :
    H.IsConnectingChain x y c ↔
      H.alphaArcBoundary c.1 = H.generatorChain y - H.generatorChain x ∧
        H.betaArcBoundary c.2 = H.generatorChain x - H.generatorChain y :=
  Iff.rfl

/-- The boundary of a domain connects `x` to `y` exactly when the domain does. -/
theorem isConnectingChain_domainBoundary_iff {x y : H.Generator} {D : Region → ℤ} :
    H.IsConnectingChain x y (H.domainBoundary D) ↔ H.IsDomainBetween x y D := by
  rw [isConnectingChain_iff, isDomainBetween_iff, domainBoundary_apply]

alias ⟨_, IsDomainBetween.isConnectingChain⟩ := isConnectingChain_domainBoundary_iff

/-- The chains connecting a generator to itself are the combinations of whole curves. -/
theorem isConnectingChain_self_iff {x : H.Generator} {c : (Point → ℤ) × (Point → ℤ)} :
    H.IsConnectingChain x x c ↔ c ∈ H.curveCycles := by
  simp [mem_curveCycles_iff]

namespace IsConnectingChain

variable {x y w : H.Generator} {c d : (Point → ℤ) × (Point → ℤ)}

/-- A connecting chain is a cycle. -/
theorem mem_arcCycles (hc : H.IsConnectingChain x y c) : c ∈ H.arcCycles := by
  simp [hc.1, hc.2]

/-- Concatenating a chain from `x` to `y` with one from `y` to `w` gives a chain from `x` to
`w`. -/
theorem add (hc : H.IsConnectingChain x y c) (hd : H.IsConnectingChain y w d) :
    H.IsConnectingChain x w (c + d) := by
  refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, map_add, hc.1, hc.2, hd.1, hd.2] <;>
    abel

/-- Reversing a chain from `x` to `y` gives a chain from `y` to `x`. -/
theorem neg (hc : H.IsConnectingChain x y c) : H.IsConnectingChain y x (-c) := by
  refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_neg, Prod.snd_neg, map_neg, hc.1, hc.2, neg_sub]

/-- Two chains connecting `x` to `y` differ by a combination of whole curves. -/
theorem sub_mem_curveCycles (hc : H.IsConnectingChain x y c) (hd : H.IsConnectingChain x y d) :
    c - d ∈ H.curveCycles := by
  rw [mem_curveCycles_iff]
  simp [hc.1, hc.2, hd.1, hd.2]

/-- A domain whose boundary differs from a chain connecting `x` to `y` by a combination of whole
curves connects `x` to `y`. -/
theorem isDomainBetween_of_sub_mem_curveCycles (hc : H.IsConnectingChain x y c)
    {D : Region → ℤ} (h : c - H.domainBoundary D ∈ H.curveCycles) : H.IsDomainBetween x y D := by
  rw [mem_curveCycles_iff] at h
  have h_alpha : H.alphaArcBoundary c.1 = H.alphaArcBoundary (H.domainBoundary D).1 :=
    sub_eq_zero.mp (by simpa only [Prod.fst_sub, map_sub] using h.1)
  have h_beta : H.betaArcBoundary c.2 = H.betaArcBoundary (H.domainBoundary D).2 :=
    sub_eq_zero.mp (by simpa only [Prod.snd_sub, map_sub] using h.2)
  apply isConnectingChain_domainBoundary_iff.mp
  exact ⟨h_alpha.symm.trans hc.1, h_beta.symm.trans hc.2⟩

end IsConnectingChain

/-- Any two generators are connected by a chain. -/
theorem exists_isConnectingChain (x y : H.Generator) : ∃ c, H.IsConnectingChain x y c := by
  classical
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum (u := H.point x) (v := H.point y)
    (fun i => (H.alphaNext_isCycleOn i).2 (by simp) (by simp)) fun _ => (1 : ℤ)
  obtain ⟨b, hb⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (u := fun j => H.point y (y.1.symm j)) (v := fun j => H.point x (x.1.symm j))
    (fun j => (H.betaNext_isCycleOn j).2 (by simp) (by simp)) fun _ => (1 : ℤ)
  refine ⟨(a, b), ?_, ?_⟩
  · rw [H.generatorChain_eq_sum_single, H.generatorChain_eq_sum_single, ← ha]
    exact funext fun q => H.alphaArcBoundary_apply a q
  · rw [H.generatorChain_eq_sum_single, H.generatorChain_eq_sum_single,
      ← Equiv.sum_comp x.1.symm, ← Equiv.sum_comp y.1.symm (fun i => Pi.single (H.point y i) 1),
      ← hb]
    exact funext fun q => H.betaArcBoundary_apply b q

end ConnectingChain

section Epsilon

/-- The class `ε(x, y)` of Ozsváth and Szabó: the class in `CurveHomology` of any chain
connecting `x` to `y` (see `IsConnectingChain.epsilon_eq`). -/
noncomputable def epsilon (x y : H.Generator) : H.CurveHomology :=
  CurveHomology.mk H ⟨_, (H.exists_isConnectingChain x y).choose_spec.mem_arcCycles⟩

variable {H} {x y w : H.Generator}

/-- `ε(x, y)` is the class of every chain connecting `x` to `y`. -/
theorem IsConnectingChain.epsilon_eq {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) : H.epsilon x y = CurveHomology.mk H ⟨c, hc.mem_arcCycles⟩ :=
  (CurveHomology.mk_eq_mk_iff H).mpr <| H.curveCycles_le_arcRelations <|
    (H.exists_isConnectingChain x y).choose_spec.sub_mem_curveCycles hc

/-- `ε(x, x) = 0`. -/
@[simp]
theorem epsilon_self (x : H.Generator) : H.epsilon x x = 0 := by
  rw [(isConnectingChain_self_iff.mpr (zero_mem H.curveCycles)).epsilon_eq,
    CurveHomology.mk_eq_zero_iff]
  exact zero_mem _

/-- The classes `ε` are additive along a chain of generators: `ε(x, y) + ε(y, w) = ε(x, w)`. -/
@[simp]
theorem epsilon_add_epsilon (x y w : H.Generator) :
    H.epsilon x y + H.epsilon y w = H.epsilon x w := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  obtain ⟨d, hd⟩ := H.exists_isConnectingChain y w
  rw [hc.epsilon_eq, hd.epsilon_eq, (hc.add hd).epsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Exchanging the generators negates `ε`: `-ε(x, y) = ε(y, x)`. -/
@[simp]
theorem neg_epsilon (x y : H.Generator) : -H.epsilon x y = H.epsilon y x :=
  neg_eq_of_add_eq_zero_right (by rw [epsilon_add_epsilon, epsilon_self])

/-- `ε(x, y)` vanishes exactly when some domain connects `x` to `y`. -/
@[simp]
theorem epsilon_eq_zero_iff : H.epsilon x y = 0 ↔ ∃ D, H.IsDomainBetween x y D := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.epsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  exact exists_congr fun D =>
    ⟨hc.isDomainBetween_of_sub_mem_curveCycles, fun h => hc.sub_mem_curveCycles h.isConnectingChain⟩

/-- If a domain connects `x` to `y`, then `ε(x, y) = 0`. -/
theorem IsDomainBetween.epsilon_eq_zero {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    H.epsilon x y = 0 :=
  epsilon_eq_zero_iff.mpr ⟨D, hD⟩

end Epsilon

end HeegaardRegionSystem

end TauCeti
