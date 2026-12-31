/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CommonDeterminant
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Topology.Connected.Pi

/-!
# Real Hilbert domains and the common-determinant orbit

Index the split real factors of the Hilbert group by `ι`. The full group acts on the
product of double half-planes by raw Möbius transformations, with base point the constant
tuple at `i`. The star group consists of the tuples of matrices with a common determinant.
Its orbit `TauCeti.HilbertModular.starDomain` is the union of precisely the all-upper and
all-lower components. Equality of signs suffices because the upper half-plane has a
determinant-one section, and the same matrix `diag(1, -1)` exchanges the two half-planes
at every place.

We use the convention of Birkbeck, Heuer and Williams, *Overconvergent Hilbert modular forms
via perfectoid modular varieties*, Notation 5.1, and the raw action of
`TauCeti.UpperLowerHalfPlane`. In particular a negative determinant changes half-planes.
-/

public section

noncomputable section

open Matrix MulAction Set Topology
open Matrix.GeneralLinearGroup (commonDeterminantSubgroup mem_commonDeterminantSubgroup_iff)
open scoped UpperHalfPlane

namespace TauCeti.HilbertModular

open UpperLowerHalfPlane

variable {ι : Type*}

local notation "C" => GeneralLinearGroup.diagonal ![(1 : ℝˣ), -1]

/-! ## The components of the full domain -/

/-- The full orbit map is a quotient map onto the product of double half-planes.
In particular every sign pattern occurs. -/
theorem isQuotientMap_smul_const_I :
    IsQuotientMap (fun g : ι → GL (Fin 2) ℝ ↦ g • (fun _ : ι ↦ I)) := by
  refine IsQuotientMap.of_inverse (Continuous.piMap fun _ : ι ↦ continuous_sectionGL)
    (Continuous.piMap fun _ : ι ↦ continuous_smul_left I) ?_
  intro z
  funext i
  simp only [Pi.smul_apply', Pi.map_apply, sectionGL_smul_I]

/-- The full Hilbert domain has one component for each sign pattern. -/
theorem natCard_connectedComponents_fullDomain [Finite ι] :
    Nat.card (ConnectedComponents (ι → UpperLowerHalfPlane)) = 2 ^ Nat.card ι := by
  rw [Nat.card_congr ConnectedComponents.piEquiv, Nat.card_fun,
    UpperLowerHalfPlane.natCard_connectedComponents]

/-- In the full domain, membership in the component of a tuple is given by agreement of
the signs of the imaginary parts at each place. -/
theorem mem_connectedComponent_iff {x y : ι → UpperLowerHalfPlane} :
    x ∈ connectedComponent y ↔ ∀ i, (0 < (x i : ℂ).im ↔ 0 < (y i : ℂ).im) := by
  simp only [← ConnectedComponents.coe_eq_coe', ConnectedComponents.pi_coe_eq_coe_iff,
    connectedComponents_mk_eq_mk_iff]

/-- The positive component is the product of upper half-planes. -/
@[simp]
theorem mem_connectedComponent_const_I_iff {z : ι → UpperLowerHalfPlane} :
    z ∈ connectedComponent (fun _ ↦ I) ↔ ∀ i, 0 < (z i : ℂ).im := by
  simp [mem_connectedComponent_iff]

/-- Simultaneously changing coordinates by `diag(1, -1)` selects the all-lower component. -/
@[simp]
theorem mem_connectedComponent_const_diagGL_smul_I_iff {z : ι → UpperLowerHalfPlane} :
    z ∈ connectedComponent (fun _ ↦ C • I) ↔ ∀ i, (z i : ℂ).im < 0 := by
  rw [mem_connectedComponent_iff]
  refine forall_congr' fun i ↦ ?_
  have h : ¬0 < ((C • I : UpperLowerHalfPlane) : ℂ).im := by simp [not_lt_of_ge zero_le_one]
  rw [iff_false_intro h, iff_false, not_lt]
  exact ⟨fun h ↦ h.lt_of_ne (z i).im_ne_zero, le_of_lt⟩

/-- Inclusion of the product of upper half-planes parametrizes the positive component. -/
theorem range_piMap_ofUpperHalfPlane :
    range (Pi.map fun _ : ι ↦ ofUpperHalfPlane) = connectedComponent (fun _ ↦ I) := by
  ext z
  rw [mem_connectedComponent_const_I_iff]
  constructor
  · rintro ⟨τ, rfl⟩ i
    simpa using (τ i).im_pos
  · intro hz
    exact ⟨fun i ↦ ⟨z i, hz i⟩, funext fun i ↦ UpperLowerHalfPlane.ext (by simp)⟩

/-- Negating all coordinates parametrizes the opposite component. -/
theorem range_piMap_diagGL_smul_ofUpperHalfPlane :
    range (Pi.map fun _ : ι ↦ fun τ : ℍ ↦ C • ofUpperHalfPlane τ) =
      connectedComponent (fun _ ↦ C • I) := by
  let e := Homeomorph.piCongrRight fun _ : ι ↦ Homeomorph.smul
    (α := UpperLowerHalfPlane) C
  exact (range_comp e (Pi.map fun _ : ι ↦ ofUpperHalfPlane)).trans (by
    rw [range_piMap_ofUpperHalfPlane, e.image_connectedComponent]
    rfl)

/-! ## The star orbit -/

/-- The real domain for the Hilbert group with scalar determinant, inside the full domain. -/
abbrev starDomain (ι : Type*) : Set (ι → UpperLowerHalfPlane) :=
  orbit (commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2)) (fun _ ↦ I)

private def upperSection (τ : ι → ℍ) : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) :=
  ⟨fun i ↦ SpecialLinearGroup.mapGL ℝ (τ i).toSL2R, by simp⟩

private theorem upperSection_smul (τ : ι → ℍ) :
    upperSection τ • (fun _ : ι ↦ I) = Pi.map (fun _ ↦ ofUpperHalfPlane) τ := by
  funext i
  simp only [Subgroup.smul_def, upperSection, Pi.smul_apply', Pi.map_apply, mapGL_toSL2R_smul_I]

/-- The determinant-one section lifts every point of the positive component to the star group. -/
@[simp]
theorem piMap_ofUpperHalfPlane_mem_starDomain (τ : ι → ℍ) :
    Pi.map (fun _ ↦ ofUpperHalfPlane) τ ∈ starDomain ι :=
  ⟨upperSection τ, upperSection_smul τ⟩

/-- A tuple is in the star orbit exactly when its imaginary parts are all positive or
all negative. In particular the determinant constraint imposes no further condition. -/
theorem mem_starDomain_iff {z : ι → UpperLowerHalfPlane} :
    z ∈ starDomain ι ↔ (∀ i, 0 < (z i : ℂ).im) ∨ (∀ i, (z i : ℂ).im < 0) := by
  constructor
  · rintro ⟨g, rfl⟩
    rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · exact Or.inl isEmptyElim
    have heq := mem_commonDeterminantSubgroup_iff.mp g.property
    rcases (g.val i).det.ne_zero.lt_or_gt with h | h
    · right
      intro j
      simpa only [Subgroup.smul_def, Pi.smul_apply', im_smul_neg_iff, heq j i, coe_I,
        Complex.I_im, mul_one] using h
    · left
      intro j
      simpa only [Subgroup.smul_def, Pi.smul_apply', im_smul_pos_iff, heq j i, coe_I,
        Complex.I_im, mul_one] using h
  · rw [← mem_connectedComponent_const_I_iff, ← mem_connectedComponent_const_diagGL_smul_I_iff,
      ← range_piMap_ofUpperHalfPlane, ← range_piMap_diagGL_smul_ofUpperHalfPlane]
    rintro (⟨τ, rfl⟩ | ⟨τ, rfl⟩)
    · exact piMap_ofUpperHalfPlane_mem_starDomain τ
    · let c : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) :=
        ⟨fun _ ↦ C, by simp⟩
      exact mem_orbit_of_mem_orbit c (piMap_ofUpperHalfPlane_mem_starDomain τ)

/-- The inclusion of the star domain selects two entire components of the full domain. -/
theorem starDomain_eq_union :
    starDomain ι = connectedComponent (fun _ ↦ I) ∪ connectedComponent (fun _ ↦ C • I) := by
  ext z
  rw [mem_starDomain_iff, mem_union, mem_connectedComponent_const_I_iff,
    mem_connectedComponent_const_diagGL_smul_I_iff]

/-- Equivalently, all the coordinates represent the same component of the double half-plane. -/
theorem mem_starDomain_iff_forall {z : ι → UpperLowerHalfPlane} :
    z ∈ starDomain ι ↔ ∀ i j, ConnectedComponents.mk (z i) = ConnectedComponents.mk (z j) := by
  simp only [mem_starDomain_iff, connectedComponents_mk_eq_mk_iff]
  constructor
  · rintro (h | h) i j
    · exact iff_of_true (h i) (h j)
    · exact iff_of_false (h i).not_gt (h j).not_gt
  · intro h
    by_cases hp : ∃ i, 0 < (z i : ℂ).im
    · obtain ⟨i, hi⟩ := hp
      exact Or.inl fun j ↦ (h i j).mp hi
    · exact Or.inr fun i ↦ (not_lt.mp (not_exists.mp hp i)).lt_of_ne (z i).im_ne_zero

/-- The two real domains coincide exactly when there is at most one real factor. -/
@[simp]
theorem starDomain_eq_univ_iff : starDomain ι = univ ↔ Subsingleton ι := by
  classical
  constructor
  · intro h
    refine ⟨fun i j ↦ by_contra fun hij ↦ ?_⟩
    let z : ι → UpperLowerHalfPlane := fun k ↦ if i = k then I else C • I
    have hz : z ∈ starDomain ι := h.symm ▸ mem_univ z
    rcases mem_starDomain_iff.mp hz with hp | hn
    · simpa [z, hij, not_lt_of_ge zero_le_one] using hp j
    · simpa [z, not_lt_of_ge zero_le_one] using hn i
  · intro h
    exact eq_univ_of_forall fun _ ↦ mem_starDomain_iff_forall.mpr fun i j ↦ by
      rw [Subsingleton.elim i j]

/-- The common-sign locus is closed, even for infinitely many factors. -/
theorem isClosed_starDomain : IsClosed (starDomain ι) := by
  rw [starDomain_eq_union]
  exact isClosed_connectedComponent.union isClosed_connectedComponent

/-- With finitely many factors the star domain is also open in the full domain. -/
theorem isOpen_starDomain [Finite ι] : IsOpen (starDomain ι) := by
  rw [starDomain_eq_union, ← range_piMap_ofUpperHalfPlane,
    ← range_piMap_diagGL_smul_ofUpperHalfPlane]
  exact (IsOpenEmbedding.piMap fun _ ↦ isOpenEmbedding_ofUpperHalfPlane).isOpen_range.union
    (IsOpenEmbedding.piMap fun _ ↦ (Homeomorph.smul C).isOpenEmbedding.comp
      isOpenEmbedding_ofUpperHalfPlane).isOpen_range

/-- Every component of the star domain maps onto an entire component of the full domain.
In particular the connected positive domains agree. -/
theorem connectedComponentIn_starDomain {z : ι → UpperLowerHalfPlane} (hz : z ∈ starDomain ι) :
    connectedComponentIn (starDomain ι) z = connectedComponent z := by
  have hs : connectedComponent z ⊆ starDomain ι := by
    rw [starDomain_eq_union] at hz ⊢
    rcases hz with h | h
    · rw [← connectedComponent_eq h]
      exact subset_union_left
    · rw [← connectedComponent_eq h]
      exact subset_union_right
  exact (isPreconnected_connectedComponentIn.subset_connectedComponent
    (mem_connectedComponentIn hz)).antisymm
      (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent hs)

/-- A single coordinate detects the component of a point in the star domain. -/
theorem connectedComponents_starDomain_mk_eq_mk_iff (i : ι) {x y : starDomain ι} :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ConnectedComponents.mk (x.val i) = ConnectedComponents.mk (y.val i) := by
  rw [ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn,
    connectedComponentIn_starDomain y.property, ← ConnectedComponents.coe_eq_coe',
    ConnectedComponents.pi_coe_eq_coe_iff]
  refine ⟨fun h ↦ h i, fun h j ↦ ?_⟩
  rw [mem_starDomain_iff_forall.mp x.property j i, mem_starDomain_iff_forall.mp y.property j i, h]

/-- Projection onto any real factor gives a bijection on components of the star domain. -/
theorem bijective_connectedComponentsMap_starDomain_eval (i : ι) :
    Function.Bijective ((continuous_apply i).comp
      (continuous_subtypeVal (p := fun z ↦ z ∈ starDomain ι))).connectedComponentsMap := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (connectedComponents_starDomain_mk_eq_mk_iff i).mpr hab
  · intro a
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
    exact ⟨ConnectedComponents.mk (⟨fun _ ↦ z, mem_starDomain_iff_forall.mpr
      fun _ _ ↦ rfl⟩ : starDomain ι), rfl⟩

/-- The star domain has exactly two components for every nonempty set of real factors. -/
theorem natCard_connectedComponents_starDomain [Nonempty ι] :
    Nat.card (ConnectedComponents (starDomain ι)) = 2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (Nat.card_congr (Equiv.ofBijective _
    (bijective_connectedComponentsMap_starDomain_eval i))).trans
      UpperLowerHalfPlane.natCard_connectedComponents

/-! ## The two copies of the positive domain -/

private theorem disjoint_components [Nonempty ι] :
    Disjoint (connectedComponent (fun _ : ι ↦ I)) (connectedComponent (fun _ ↦ C • I)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply connectedComponent_disjoint
  rw [Ne, connectedComponent_eq_iff_mem, mem_connectedComponent_const_diagGL_smul_I_iff]
  exact fun h ↦ (not_lt_of_ge zero_le_one) (by simpa using h i)

/-- The two copies of the product of upper half-planes give the star domain with its
subspace topology. The second copy uses simultaneous negation. -/
def starDomainHomeomorph [Nonempty ι] : ((ι → ℍ) ⊕ (ι → ℍ)) ≃ₜ starDomain ι :=
  let f := Pi.map fun _ : ι ↦ ofUpperHalfPlane
  let g := Pi.map fun _ : ι ↦ fun τ : ℍ ↦ C • ofUpperHalfPlane τ
  have hf : IsEmbedding f := .piMap fun _ ↦ isOpenEmbedding_ofUpperHalfPlane.isEmbedding
  have hg : IsEmbedding g := .piMap fun _ ↦
    (Homeomorph.smul C).isEmbedding.comp isOpenEmbedding_ofUpperHalfPlane.isEmbedding
  have hfg : IsEmbedding (Sum.elim f g) := by
    apply hf.sumElim hg <;>
      simp only [f, g, range_piMap_ofUpperHalfPlane, range_piMap_diagGL_smul_ofUpperHalfPlane,
        isClosed_connectedComponent.closure_eq] <;>
      exact disjoint_components
  hfg.toHomeomorph.trans (Homeomorph.setCongr (by
    rw [Set.Sum.elim_range, starDomain_eq_union]
    exact congrArg₂ (· ∪ ·) range_piMap_ofUpperHalfPlane range_piMap_diagGL_smul_ofUpperHalfPlane))

/-- The first summand maps into the full domain by the ordinary inclusion. -/
@[simp]
theorem starDomainHomeomorph_inl [Nonempty ι] (τ : ι → ℍ) :
    (starDomainHomeomorph (.inl τ)).val = fun i ↦ ofUpperHalfPlane (τ i) :=
  (rfl)

/-- The second summand maps into the full domain by the coordinate change `diag(1, -1)`. -/
@[simp]
theorem starDomainHomeomorph_inr [Nonempty ι] (τ : ι → ℍ) :
    (starDomainHomeomorph (.inr τ)).val = fun i ↦ C • ofUpperHalfPlane (τ i) :=
  (rfl)

/-- On the two copies of the positive domain, simultaneous change of coordinates by
`diag(1, -1)` interchanges the summands without changing their parameters. -/
theorem diagGL_smul_starDomainHomeomorph [Nonempty ι] (x : (ι → ℍ) ⊕ (ι → ℍ)) :
    (fun _ : ι ↦ C) • (starDomainHomeomorph x).val = (starDomainHomeomorph x.swap).val := by
  funext i
  apply UpperLowerHalfPlane.ext
  cases x <;> simp [Pi.smul_apply']

/-- The orbit topology on the star domain agrees with the topology induced from the full
domain. On the two summands the orbit map admits sections with determinant `1` and `-1`. -/
theorem isQuotientMap_smul_const_I_starDomain :
    IsQuotientMap (fun g : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) ↦
      (⟨g • (fun _ : ι ↦ I), mem_orbit _ g⟩ : starDomain ι)) := by
  have hc : Continuous (fun g : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) ↦
      (⟨g • (fun _ : ι ↦ I), mem_orbit _ g⟩ : starDomain ι)) :=
    (isQuotientMap_smul_const_I.continuous.comp continuous_subtypeVal).subtype_mk _
  rcases isEmpty_or_nonempty ι with h | h
  · exact IsQuotientMap.of_inverse (continuous_const (y := 1)) hc fun _ ↦ Subsingleton.elim _ _
  let c : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) := ⟨fun _ ↦ C, by simp⟩
  have hu : Continuous (upperSection (ι := ι)) := by
    refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
    exact SpecialLinearGroup.continuous_mapGL.comp
      (UpperHalfPlane.continuous_toSL2R.comp (continuous_apply i))
  have hl : Continuous (fun τ : ι → ℍ ↦ c * upperSection τ) := continuous_const.mul hu
  refine IsQuotientMap.of_comp (hu.sumElim hl) hc ?_
  have he : (fun g : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) ↦
      (⟨g • (fun _ : ι ↦ I), mem_orbit _ g⟩ : starDomain ι)) ∘
      Sum.elim upperSection (fun τ ↦ c * upperSection τ) = starDomainHomeomorph := by
    funext τ
    apply Subtype.ext
    funext i
    cases τ <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mul_smul,
      upperSection_smul, starDomainHomeomorph_inl, starDomainHomeomorph_inr, Pi.map_apply]
    simp [c, Subgroup.smul_def, Pi.smul_apply']
  rw [he]
  exact starDomainHomeomorph.isQuotientMap

end TauCeti.HilbertModular
