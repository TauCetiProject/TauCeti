/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.ProperAction.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Unoriented wedge representatives of points in a homogeneous space

Let `p` be a top wedge for a subgroup. A point `gΓ` does not determine a single
translated wedge. Its representatives are the classes of `(g * γ) • p` for `γ ∈ Γ`.
The action of `ℤˣ` identifies the two choices of orientation and preserves the norm.

Suppose that `Γp` is closed. If representatives of `gΓ` meet every open neighborhood
of a set in the image of an incidence space, then some `(g * γ) • p` belongs to that
space. The complement of the representative set gives the required separation.
This argument needs neither a countability hypothesis nor a choice of a sequence.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Notations 2.15, 2.17
  and 2.25, Theorem 2.23 and Proposition 2.24.
-/

public section

open MulAction Set

namespace TauCeti

variable {G E : Type*} [Group G] [AddGroup E] [MulAction G E]

/-- The unoriented translates of `p` above the subset `A` of `G ⧸ Γ`. In the
exterior power representation, `p` is a unit wedge for the Lie algebra of a subgroup. -/
@[expose]
def homogeneousWedgeRepresentatives (Γ : Subgroup G) (p : E) (A : Set (G ⧸ Γ)) :
    Set (orbitRel.Quotient ℤˣ E) :=
  {z | ∃ g : G, (g : G ⧸ Γ) ∈ A ∧ Quotient.mk (orbitRel ℤˣ E) (g • p) = z}

variable {Γ : Subgroup G} {p : E} {A B : Set (G ⧸ Γ)}

namespace homogeneousWedgeRepresentatives

/-- Enlarging the subset of the homogeneous space preserves all its representatives. -/
theorem mono (h : A ⊆ B) :
    homogeneousWedgeRepresentatives Γ p A ⊆ homogeneousWedgeRepresentatives Γ p B := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

/-- No wedge represents a point of the empty set. -/
@[simp]
theorem empty (Γ : Subgroup G) (p : E) : homogeneousWedgeRepresentatives Γ p ∅ = ∅ := by
  ext
  simp [homogeneousWedgeRepresentatives]

/-- A constant wedge class has a single representative over any nonempty set. -/
theorem eq_singleton (hA : A.Nonempty)
    (hp : ∀ g : G, Quotient.mk (orbitRel ℤˣ E) (g • p) = Quotient.mk (orbitRel ℤˣ E) p) :
    homogeneousWedgeRepresentatives Γ p A = {Quotient.mk (orbitRel ℤˣ E) p} := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨g, hx, hp g⟩)
  rintro _ ⟨k, _, rfl⟩
  exact hp k

/-- Right multiplication by a lattice element permutes the lifts of each point. -/
theorem smul (γ : Γ) (p : E) (A : Set (G ⧸ Γ)) :
    homogeneousWedgeRepresentatives Γ (γ • p) A = homogeneousWedgeRepresentatives Γ p A := by
  ext z
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * γ, by rwa [QuotientGroup.mk_mul_of_mem g γ.property], by rw [mul_smul]; rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * (γ⁻¹ : Γ).val, by rwa [QuotientGroup.mk_mul_of_mem g (γ⁻¹ : Γ).property], ?_⟩
    change Quotient.mk _ ((g * γ.val⁻¹) • γ.val • p) = _
    rw [mul_smul, inv_smul_smul]

/-- Changing the orientation of the initial wedge has no effect. -/
theorem units_smul [SMulCommClass G ℤˣ E] (ε : ℤˣ) (p : E) (A : Set (G ⧸ Γ)) :
    homogeneousWedgeRepresentatives Γ (ε • p) A = homogeneousWedgeRepresentatives Γ p A := by
  have he (g : G) : Quotient.mk (orbitRel ℤˣ E) (g • ε • p) =
      Quotient.mk (orbitRel ℤˣ E) (g • p) := by
    rw [smul_comm]
    exact Quotient.sound ⟨ε, rfl⟩
  simp only [homogeneousWedgeRepresentatives, he]

/-- The representatives over a single point are the image of the lattice orbit.
The formula holds for each lift `g` of the point. -/
theorem singleton (Γ : Subgroup G) (p : E) (g : G) :
    homogeneousWedgeRepresentatives Γ p {(g : G ⧸ Γ)} =
      (fun v ↦ Quotient.mk (orbitRel ℤˣ E) (g • v)) '' orbit Γ p := by
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h : g⁻¹ * k ∈ Γ := QuotientGroup.eq.mp (mem_singleton_iff.mp hk).symm
    refine ⟨(g⁻¹ * k) • p, mem_orbit p (⟨_, h⟩ : Γ), ?_⟩
    simp only [← mul_smul, mul_inv_cancel_left]
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨g * γ, QuotientGroup.mk_mul_of_mem g γ.property, by rw [mul_smul]; rfl⟩

/-- The norm of a representative is independent of the sign. In particular the
quotient cannot identify a nonzero wedge with twice that wedge in a real normed space. -/
theorem norm_eq {F : Type*} [SeminormedAddGroup F] {v w : F}
    (h : Quotient.mk (orbitRel ℤˣ F) v = Quotient.mk (orbitRel ℤˣ F) w) : ‖v‖ = ‖w‖ := by
  obtain ⟨ε, rfl⟩ := Quotient.exact h
  exact norm_units_zsmul ε w

/-- The representative set of a point is closed if the lattice orbit is closed.
Only continuity of each translation on the representation space is needed. -/
theorem isClosed_singleton [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul G E] (h : IsClosed (orbit Γ p)) (g : G) :
    IsClosed (homogeneousWedgeRepresentatives Γ p {(g : G ⧸ Γ)}) := by
  rw [singleton, ← Function.comp_def, image_comp]
  exact isClosedMap_quotientMk_of_compactSpace _ ((Homeomorph.smul g).isClosedMap _ h)

/-- If every open neighborhood of `D` contains a representative, some lift of the
point has its translated wedge in any space `V` stable under negation whose image covers `D`.
For the incidence space, this is the last step of singular orbit detection. -/
theorem exists_mul_smul_mem [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul G E] {S : Type*} [SetLike S E] [NegMemClass S E] {V : S}
    (h : IsClosed (orbit Γ p)) (g : G) {D : Set (orbitRel.Quotient ℤˣ E)}
    (hD : D ⊆ Quotient.mk (orbitRel ℤˣ E) '' (V : Set E))
    (hmeet : ∀ Ω : Set (orbitRel.Quotient ℤˣ E), IsOpen Ω → D ⊆ Ω →
      (homogeneousWedgeRepresentatives Γ p {(g : G ⧸ Γ)} ∩ Ω).Nonempty) :
    ∃ γ : Γ, (g * γ.val) • p ∈ V := by
  have hhit : (homogeneousWedgeRepresentatives Γ p {(g : G ⧸ Γ)} ∩ D).Nonempty := by
    by_contra hn
    have hd := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)
    obtain ⟨z, hz, hz'⟩ := hmeet _ (isClosed_singleton h g).isOpen_compl
      (Set.disjoint_left.mp hd.symm)
    exact hz' hz
  rw [singleton] at hhit
  obtain ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, hz⟩ := hhit
  obtain ⟨v, hv, he⟩ := hD hz
  refine ⟨γ, ?_⟩
  rw [mul_smul]
  obtain ⟨ε, hε⟩ := Quotient.exact he.symm
  change g • γ • p ∈ V
  rw [← hε]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · change (1 : ℤˣ) • v ∈ V
    rwa [one_smul]
  · change (-1 : ℤ) • v ∈ V
    rw [neg_one_zsmul]
    exact neg_mem hv

end homogeneousWedgeRepresentatives

end TauCeti
