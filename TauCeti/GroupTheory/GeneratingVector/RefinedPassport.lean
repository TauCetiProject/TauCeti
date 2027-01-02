/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Braid
public import TauCeti.GroupTheory.GeneratingVector.Triangle
public import TauCeti.Combinatorics.PermutationTriple.Passport.Basic
public import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Refined passports of generating vectors

The *refined passport* of a generating vector `v` of signature `σ = (h; m₁, …, m_r)` is the
ordered tuple `(C₁, …, C_r)` of the conjugacy classes `C_j` of its branch entries `c_j`. For an
action of `G` on a compact Riemann surface of genus `g`, the triple `(g, G, (C₁, …, C_r))` is what
the LMFDB's tables of higher genus curves with automorphisms call a refined passport: the class
`C_j` records the local monodromy of the quotient map around the `j`-th branch point, up to the
choice of base point.

The refined passport is an invariant of the generating vector up to simultaneous conjugation, and
automorphisms of `G` act on it through their action on conjugacy classes. It is not an invariant of
the braid class: a braid moves the class of each branch entry along its strand, so braid equivalent
vectors have refined passports that differ by a permutation of the branch points preserving the
periods. In particular the unordered multiset of classes is a braid invariant, and when the periods
are pairwise distinct, so is the refined passport itself.

For a finite group there are only finitely many refined passports, as
`TauCeti.RefinedPassport G σ` is then a finite type.

In the triangle case `σ = (0; a, b, c)`, a permutation representation `ρ : G →* S_n` turns a
generating vector into a permutation triple (`TauCeti.GenVector.toPermutationTriple`). The
`S_n`-classes of the images of the branch entries, and hence the cycle partitions of the triple,
depend only on the refined passport, so the refined passport determines the Belyi passport of the
triple.

## Main definitions

* `TauCeti.RefinedPassport G σ`: the tuples of conjugacy classes of `G` indexed by the branch
  points of `σ`.
* `TauCeti.GenVector.refinedPassport v`: the refined passport of a generating vector.

## Main results

* `TauCeti.GenVector.refinedPassport_eq_refinedPassport_iff`: two vectors have the same refined
  passport exactly when their branch entries are pairwise conjugate.
* `TauCeti.GenVector.refinedPassport_smul`, `TauCeti.GenVector.refinedPassport_eq_of_innClass_eq`:
  invariance under simultaneous conjugation.
* `TauCeti.GenVector.refinedPassport_mulAut_smul`, `TauCeti.GenVector.refinedPassport_map`:
  equivariance for automorphisms of `G` and transport along isomorphisms.
* `TauCeti.GenVector.refinedPassport_hurwitz`: a braid moves the classes along its strands, so a
  braid whose strand permutation fixes the class vector, in particular a pure braid, leaves the
  refined passport unchanged (`TauCeti.GenVector.refinedPassport_hurwitz_eq_self`,
  `TauCeti.GenVector.refinedPassport_hurwitz_of_mem_pureSubgroup`).
* `TauCeti.GenVector.BraidEquiv.exists_refinedPassport_eq_comp`: braid equivalent vectors have
  refined passports differing by a permutation of the branch points preserving the periods, and
  `TauCeti.GenVector.BraidEquiv.refinedPassport_eq_of_injective` for pairwise distinct periods.
* `TauCeti.GenVector.cycleData_toPermutationTriple_eq_of_refinedPassport_eq`,
  `TauCeti.GenVector.hasPassport_toPermutationTriple_iff_of_refinedPassport_eq`: in the triangle
  case the refined passport determines the Belyi passport of the permutation triple.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §2.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3 and §14.
* The LMFDB Collaboration, *The L-functions and modular forms database*, higher genus curves
  with automorphisms.
-/

public section

namespace TauCeti

open BraidGroup BranchTuple

/-- The **refined passports** of signature `σ` in `G`: a conjugacy class of `G` for each branch
point of `σ`. A generating vector `v` has the refined passport
`TauCeti.GenVector.refinedPassport v`. Automorphisms of `G` act on refined passports entrywise. -/
abbrev RefinedPassport (G : Type*) [Group G] (σ : Signature) : Type _ :=
  Fin σ.r → ConjClasses G

namespace GenVector

variable {G H : Type*} [Group G] [Group H] {σ : Signature}

/-- The **refined passport** of a generating vector: the conjugacy class of each branch entry. -/
def refinedPassport (v : GenVector G σ) : RefinedPassport G σ :=
  fun j ↦ ConjClasses.mk (v.c j)

@[simp]
theorem refinedPassport_apply (v : GenVector G σ) (j : Fin σ.r) :
    v.refinedPassport j = ConjClasses.mk (v.c j) := (rfl)

/-- The `j`-th branch entry lies in the `j`-th class of the refined passport. -/
theorem c_mem_carrier_refinedPassport (v : GenVector G σ) (j : Fin σ.r) :
    v.c j ∈ (v.refinedPassport j).carrier :=
  ConjClasses.mem_carrier_mk

/-- Every member of the `j`-th class of the refined passport has the period `σ.m j` as its
order. -/
theorem orderOf_eq_of_mem_carrier_refinedPassport (v : GenVector G σ) {j : Fin σ.r} {x : G}
    (hx : x ∈ (v.refinedPassport j).carrier) : orderOf x = σ.m j := by
  rw [refinedPassport_apply, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj] at hx
  rw [hx.orderOf_eq, v.orderOf_c]

/-- Two generating vectors have the same refined passport exactly when their branch entries are
pairwise conjugate. -/
theorem refinedPassport_eq_refinedPassport_iff {v w : GenVector G σ} :
    v.refinedPassport = w.refinedPassport ↔ ∀ j, IsConj (v.c j) (w.c j) := by
  simp only [funext_iff, refinedPassport_apply, ConjClasses.mk_eq_mk_iff_isConj]

/-- In an abelian group conjugacy classes are single elements, so the refined passport of a
generating vector is the tuple of its branch entries. -/
theorem refinedPassport_eq_refinedPassport_iff_of_commGroup {A : Type*} [CommGroup A]
    {v w : GenVector A σ} : v.refinedPassport = w.refinedPassport ↔ v.c = w.c := by
  rw [refinedPassport_eq_refinedPassport_iff, funext_iff]
  simp only [isConj_iff_eq]

/-! ### Simultaneous conjugation and automorphisms -/

/-- The refined passport is invariant under simultaneous conjugation. -/
@[simp]
theorem refinedPassport_smul (g : G) (v : GenVector G σ) :
    (g • v).refinedPassport = v.refinedPassport :=
  funext (conjClassesMk_smul_c g v)

/-- The refined passport is an invariant of the class up to simultaneous conjugation. -/
theorem refinedPassport_eq_of_innClass_eq {v w : GenVector G σ} (h : v.innClass = w.innClass) :
    v.refinedPassport = w.refinedPassport := by
  obtain ⟨g, rfl⟩ := innClass_eq_innClass_iff.1 h
  exact (refinedPassport_smul g v).symm

/-- Transport along a group isomorphism `e` maps the refined passport by the induced equivalence
of conjugacy classes. -/
@[simp]
theorem refinedPassport_map (e : G ≃* H) (v : GenVector G σ) :
    (v.map e).refinedPassport = e.conjClassesEquiv ∘ v.refinedPassport :=
  funext fun j ↦ by simp

/-- The refined passport is equivariant for automorphisms of `G`, acting on conjugacy classes by
mapping representatives. -/
@[simp]
theorem refinedPassport_mulAut_smul (α : MulAut G) (v : GenVector G σ) :
    (α • v).refinedPassport = α • v.refinedPassport :=
  funext fun j ↦ by simp

/-! ### Braids -/

/-- **A braid moves the classes along its strands**: the `j`-th class of the refined passport of
the vector moved by `β` is the class of `v` at position `(permHom σ.r β)⁻¹ j`. -/
theorem refinedPassport_hurwitz (β : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j) :
    (v.hurwitz β hβ).refinedPassport = v.refinedPassport ∘ ⇑(permHom σ.r β)⁻¹ :=
  funext fun j ↦ by
    simpa [ConjClasses.mk_eq_mk_iff_isConj] using (isConj_hurwitzAction_apply β v.c j).symm

/-- A braid whose strand permutation fixes the class vector does not change the refined
passport. -/
theorem refinedPassport_hurwitz_eq_self (β : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j)
    (hC : ∀ j, v.refinedPassport ((permHom σ.r β)⁻¹ j) = v.refinedPassport j) :
    (v.hurwitz β hβ).refinedPassport = v.refinedPassport := by
  rw [refinedPassport_hurwitz]
  exact funext hC

/-- A pure braid does not change the refined passport. -/
theorem refinedPassport_hurwitz_of_mem_pureSubgroup {β : BraidGroup σ.r}
    (hβ : β ∈ pureSubgroup σ.r) (v : GenVector G σ) :
    (v.hurwitz β (m_permHom_inv_apply_eq_of_mem_pureSubgroup hβ)).refinedPassport =
      v.refinedPassport :=
  refinedPassport_hurwitz_eq_self β v _ fun j ↦ by
    rw [mem_pureSubgroup.1 hβ, inv_one, Equiv.Perm.one_apply]

/-- **Braid equivalent vectors have permuted refined passports.** If `v` and `w` are braid
equivalent, then the refined passport of `w` is that of `v` read through a permutation of the
branch points along which the periods are constant. -/
theorem BraidEquiv.exists_refinedPassport_eq_comp {v w : GenVector G σ} (h : BraidEquiv v w) :
    ∃ p : Equiv.Perm (Fin σ.r), (∀ j, σ.m (p j) = σ.m j) ∧
      w.refinedPassport = v.refinedPassport ∘ p := by
  obtain ⟨β, hβ, g, h⟩ := braidEquiv_iff_exists_hurwitz.1 h
  refine ⟨(permHom σ.r β)⁻¹, hβ, ?_⟩
  rw [← refinedPassport_hurwitz β v hβ, h, refinedPassport_smul]

/-- Braid equivalent vectors have the same multiset of classes of branch entries. -/
theorem BraidEquiv.classMultiset_c_eq {v w : GenVector G σ} (h : BraidEquiv v w) :
    classMultiset v.c = classMultiset w.c := by
  obtain ⟨β, g, hc, -, -⟩ := braidEquiv_iff.1 h
  rw [← classMultiset_hurwitzAction β v.c, hc, classMultiset_conj_smul]

/-- **For pairwise distinct periods the refined passport is a braid invariant.** -/
theorem BraidEquiv.refinedPassport_eq_of_injective (hm : Function.Injective σ.m)
    {v w : GenVector G σ} (h : BraidEquiv v w) : v.refinedPassport = w.refinedPassport := by
  obtain ⟨p, hp, hw⟩ := h.exists_refinedPassport_eq_comp
  have : p = 1 := Equiv.ext fun j ↦ hm (hp j)
  rw [hw, this, Equiv.Perm.coe_one, Function.comp_id]

/-- For pairwise distinct periods the refined passport is an invariant of the braid class. -/
theorem refinedPassport_eq_of_braidClass_eq (hm : Function.Injective σ.m) {v w : GenVector G σ}
    (h : v.braidClass = w.braidClass) : v.refinedPassport = w.refinedPassport :=
  (braidClass_eq_braidClass_iff.1 h).refinedPassport_eq_of_injective hm

/-! ### Finiteness -/

/-- A finite group realizes only finitely many refined passports. -/
example [Finite G] : (Set.range (refinedPassport : GenVector G σ → RefinedPassport G σ)).Finite :=
  Set.toFinite _

/-! ### The triangle case and Belyi passports -/

section Triangle

open Equiv

variable {a b c n : ℕ} (hh : σ.h = 0) (hp : σ.periods = [a, b, c]) (ρ : G →* Perm (Fin n))

/-- **The refined passport determines the cycle partitions.** For generating vectors of a triangle
signature `(0; a, b, c)` with the same refined passport, the permutation triples under a
permutation representation `ρ` have the same ordered full cycle partitions. -/
theorem cycleData_toPermutationTriple_eq_of_refinedPassport_eq {v w : GenVector G σ}
    (h : v.refinedPassport = w.refinedPassport) :
    (v.toPermutationTriple hh hp ρ).cycleData = (w.toPermutationTriple hh hp ρ).cycleData := by
  rw [refinedPassport_eq_refinedPassport_iff] at h
  have hρ (j : Fin σ.r) : (ρ (v.c j)).partition = (ρ (w.c j)).partition :=
    Perm.partition_eq_of_isConj.1 (ρ.map_isConj (h j))
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [PermutationTriple.cycleData_σ0, PermutationTriple.cycleData_σ1,
      PermutationTriple.cycleData_σinf, toPermutationTriple_σ0, toPermutationTriple_σ1,
      toPermutationTriple_σinf, hρ]

/-- **The refined passport determines the Belyi passport.** Two generating vectors of a triangle
signature `(0; a, b, c)` with the same refined passport, whose permutation triples under `ρ` are
connected, have permutation triples in exactly the same passports: the monodromy groups are both
the image of `ρ`, and the cycle partitions agree. -/
theorem hasPassport_toPermutationTriple_iff_of_refinedPassport_eq {v w : GenVector G σ}
    (h : v.refinedPassport = w.refinedPassport) (hv : (v.toPermutationTriple hh hp ρ).IsConnected)
    (hw : (w.toPermutationTriple hh hp ρ).IsConnected) (P : PassportSpec n) :
    PassportSpec.HasPassport ⟨v.toPermutationTriple hh hp ρ, hv⟩ P ↔
      PassportSpec.HasPassport ⟨w.toPermutationTriple hh hp ρ, hw⟩ P := by
  simp only [PassportSpec.hasPassport_iff, monodromyGroup_toPermutationTriple,
    cycleData_toPermutationTriple_eq_of_refinedPassport_eq hh hp ρ h]

end Triangle

end GenVector

end TauCeti
