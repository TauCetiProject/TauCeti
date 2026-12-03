/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.JoinCylinder

/-!
# Pointwise right Kan extensions in quasicategories

Let `i : A ⟶ B` be a map of simplicial sets and `F : A ⟶ C` a diagram in a quasicategory. A map
`G : B ⟶ C` with a homotopy `α` from `i ≫ G` to `F` is a *right Kan extension* of `F` along `i` if,
for every vertex `b` of `B`, the value `G b` is a limit of `F` over the comma simplicial set
`A ×_B B_{b/}`, through the cone induced by `G` and `α`.

The cone with apex `G b` over the diagram `i ≫ G` is `SSet.comma.pointwiseCone`. To compose it with
the homotopy `α`, extend it to a cone over the whole cylinder of the comma diagram, and restrict the
extended cone to the final end of the cylinder. The initial end of a cylinder is left anodyne, so
the extension exists and is unique up to equivalence; the definition does not depend on its choice
(`SSet.isRightKanExtension_iff_forall`).

## Main definitions

* `SSet.IsRightKanExtension i α`: the homotopy `α : i ≫ G ≃ F` exhibits `G` as a right Kan extension
  of `F` along `i`.

## Main results

* `SSet.isRightKanExtension_iff_forall`: the pointwise condition may be tested on any extension of
  the pointwise cone to the cylinder of the comma diagram.
* `SSet.isRightKanExtension_strict_iff`: a strict extension `G` of `F` is a right Kan extension
  exactly when every `SSet.comma.pointwiseCone` is a limit cone.
* `SSet.IsRightKanExtension.exists_edge_isEquivalence`: two right Kan extensions of `F` along `i`
  have equivalent values.
* `SSet.exists_isRightKanExtension`: **existence of right Kan extensions**: if `B` is a
  quasicategory and `F` has a limit over the comma simplicial set of every vertex of `B`, then `F`
  has a right Kan extension along `i`.
* `SSet.exists_isRightKanExtension_of_hasLimitsOfSize`: if `B` is a quasicategory and `C` has
  limits, every `F : A ⟶ C` has a right Kan extension along `i`.

## References

* J. Lurie, *Higher Topos Theory*, §§4.3.2–4.3.3: Definition 4.3.2.2, Lemma 4.3.2.13 and
  Definition 4.3.3.2, with right Kan extensions obtained by duality (Remark 4.3.2.18).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {A B C : SSet.{u}} (i : A ⟶ B) {F : A ⟶ C} {G : B ⟶ C}

section

variable (α : Homotopy (i ≫ G) F) (b : B _⦋0⦌)

/-- The diagram on the cylinder of `A ×_B B_{b/}` induced by a homotopy `α` from `i ≫ G` to `F`. It
restricts to the comma projection followed by `i ≫ G` and by `F` on the two ends. -/
noncomputable def comma.cylinderDiagram : comma i b ⊗ Δ[1] ⟶ C :=
  comma.π i b ▷ Δ[1] ≫ α.h

/-- The defining formula for the diagram on the cylinder. -/
lemma comma.cylinderDiagram_def :
    comma.cylinderDiagram i α b = comma.π i b ▷ Δ[1] ≫ α.h := (rfl)

@[reassoc (attr := simp)]
lemma comma.ι₀_cylinderDiagram : ι₀ ≫ comma.cylinderDiagram i α b = comma.π i b ≫ i ≫ G := by
  simp [comma.cylinderDiagram]

@[reassoc (attr := simp)]
lemma comma.ι₁_cylinderDiagram : ι₁ ≫ comma.cylinderDiagram i α b = comma.π i b ≫ F := by
  simp [comma.cylinderDiagram]

/-- The restriction of cones over the cylinder of the comma diagram to its initial end, where the
diagram is the comma projection followed by `i ≫ G`. -/
noncomputable abbrev comma.restrictStart :
    slice (comma.cylinderDiagram i α b) ⟶ slice (comma.π i b ≫ i ≫ G) :=
  slice.map ι₀ (𝟙 C) (by simp)

/-- The restriction of cones over the cylinder of the comma diagram to its final end, where the
diagram is the comma projection followed by `F`. -/
noncomputable abbrev comma.restrictEnd :
    slice (comma.cylinderDiagram i α b) ⟶ slice (comma.π i b ≫ F) :=
  slice.map ι₁ (𝟙 C) (by simp)

end

/-- A homotopy `α` from `i ≫ G` to `F` exhibits `G : B ⟶ C` as a (pointwise) *right Kan extension*
of `F : A ⟶ C` along `i : A ⟶ B` if, for every vertex `b` of `B`, the cone with apex `G b` over the
comma diagram `A ×_B B_{b/} ⟶ A ⟶ C` obtained from the pointwise cone of `G` and the homotopy `α` is
a limit cone. Such a composite is given by a cone over the cylinder of the comma diagram restricting
to the pointwise cone on the initial end. -/
def IsRightKanExtension (α : Homotopy (i ≫ G) F) : Prop :=
  ∀ b : B _⦋0⦌, ∃ c : (slice (comma.cylinderDiagram i α b)) _⦋0⦌,
    (comma.restrictStart i α b).app _ c = comma.pointwiseCone i b G rfl ∧
      slice.IsLimit (comma.π i b ≫ F) ((comma.restrictEnd i α b).app _ c)

variable {i}

/-- The definition of right Kan extensions, unfolded. -/
lemma isRightKanExtension_iff {α : Homotopy (i ≫ G) F} :
    IsRightKanExtension i α ↔
      ∀ b : B _⦋0⦌, ∃ c : (slice (comma.cylinderDiagram i α b)) _⦋0⦌,
        (comma.restrictStart i α b).app _ c = comma.pointwiseCone i b G rfl ∧
          slice.IsLimit (comma.π i b ≫ F) ((comma.restrictEnd i α b).app _ c) :=
  Iff.rfl

/-- For a quasicategory `C`, the restriction of cones over the cylinder to its initial end is a
trivial fibration. -/
lemma comma.rlp_restrictStart [Quasicategory C] (α : Homotopy (i ≫ G) F) (b : B _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (comma.restrictStart i α b) := by
  -- The initial end is left anodyne, and the restriction of cones is a relative slice map for
  -- `C ⟶ ⊤_`, followed by an isomorphism.
  have (q : comma i b ⟶ C) (hq : ι₀ ≫ comma.cylinderDiagram i α b ≫ 𝟙 C = q) :
      (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.map ι₀ (𝟙 C) hq) := by
    obtain rfl : ι₀ ≫ comma.cylinderDiagram i α b = q := by rwa [Category.comp_id] at hq
    have : IsIso (slice.map ι₀ (𝟙 _) (by simp) :
        slice (comma.cylinderDiagram i α b ≫ terminal.from C) ⟶
          slice (ι₀ ≫ comma.cylinderDiagram i α b ≫ terminal.from C)) :=
      isIso_of_isTerminal (slice.isTerminal _ terminalIsTerminal)
        (slice.isTerminal _ terminalIsTerminal) _
    rw [← slice.restrictionMap_fst ι₀ (terminal.from C)]
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2
      (slice.rlp_restrictionMap ι₀ (leftAnodyneExtensions_ι₀ _) _ _)
  exact this _ _

/-- For a quasicategory `C`, every cone over the initial end of the cylinder of the comma diagram
extends to the cylinder. -/
lemma comma.exists_restrictStart_eq [Quasicategory C] (α : Homotopy (i ≫ G) F) (b : B _⦋0⦌)
    (c : (slice (comma.π i b ≫ i ≫ G)) _⦋0⦌) :
    ∃ c', (comma.restrictStart i α b).app _ c' = c := by
  have := isSplitEpi_of_rlp_monomorphisms (comma.rlp_restrictStart α b)
  exact surjective_of_epi ((comma.restrictStart i α b).app _) c

/-- Two vertices with the same image under a trivial fibration are connected by an equivalence, an
edge of their fibre, which is a contractible Kan complex. -/
private lemma exists_edge_isEquivalence_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {x x' : X _⦋0⦌}
    (h : p.app _ x = p.app _ x') : ∃ e : Edge x x', e.IsEquivalence := by
  have hK := (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback
    (fiber.isPullback p (p.app _ x')) hp
  have := ((rlp_monomorphisms_iff_kanComplex_and_isWeaklyContractible_of_isTerminal
    stdSimplex.isTerminalObj₀ _).1 hK).1
  let z : (fiber p (p.app _ x') : SSet.{u}) _⦋0⦌ := ⟨x, by simp [h, SimplexCategory.const_eq_id]⟩
  let z' : (fiber p (p.app _ x') : SSet.{u}) _⦋0⦌ := ⟨x', by simp [SimplexCategory.const_eq_id]⟩
  have hz' : IsTerminalVertex z' := (isTerminalVertex_iff_of_rlp_monomorphisms hK z').1
    (isTerminalVertex_of_isTerminal stdSimplex.isTerminalObj₀ _)
  obtain ⟨e⟩ := hz'.nonempty_edge z
  exact ⟨e.map (fiber p (p.app _ x')).ι, (Edge.isEquivalence_of_kanComplex e).map _⟩

/-- For a quasicategory `C`, the pointwise condition defining right Kan extensions may be tested on
any cone over the cylinder of the comma diagram which extends the pointwise cone. -/
theorem isRightKanExtension_iff_forall [Quasicategory C] (α : Homotopy (i ≫ G) F) :
    IsRightKanExtension i α ↔ ∀ (b : B _⦋0⦌) (c : (slice (comma.cylinderDiagram i α b)) _⦋0⦌),
      (comma.restrictStart i α b).app _ c = comma.pointwiseCone i b G rfl →
        slice.IsLimit (comma.π i b ≫ F) ((comma.restrictEnd i α b).app _ c) := by
  refine forall_congr' fun b ↦ ⟨fun ⟨c', hc', hlim⟩ c hc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, he⟩ := exists_edge_isEquivalence_of_rlp_monomorphisms
      (comma.rlp_restrictStart α b) (hc'.trans hc.symm)
    rw [slice.isLimit_iff] at hlim ⊢
    exact (he.map (comma.restrictEnd i α b)).isTerminalVertex_iff.1 hlim
  · obtain ⟨c, hc⟩ := comma.exists_restrictStart_eq α b (comma.pointwiseCone i b G rfl)
    exact ⟨c, hc, h c hc⟩

/-- A strict extension `G` of `F` along `i`, with the constant homotopy, is a right Kan extension
exactly when all its pointwise cones are limit cones. -/
theorem isRightKanExtension_strict_iff [Quasicategory C] (h : i ≫ G = F) :
    IsRightKanExtension i (.mk' (fst _ _ ≫ F) (by simp [h]) (by simp) : Homotopy (i ≫ G) F) ↔
      ∀ b : B _⦋0⦌, slice.IsLimit (comma.π i b ≫ F) (comma.pointwiseCone i b G h) := by
  let α : Homotopy (i ≫ G) F := .mk' (fst _ _ ≫ F) (by simp [h]) (by simp)
  -- The pointwise cone, constant along the cylinder.
  let c (b : B _⦋0⦌) : (slice (comma.cylinderDiagram i α b)) _⦋0⦌ :=
    (slice.map (fst _ _) (𝟙 C) (by simp [comma.cylinderDiagram, α])).app _
      (comma.pointwiseCone i b G h)
  have h₀ (b : B _⦋0⦌) :
      (comma.restrictStart i α b).app _ (c b) = comma.pointwiseCone i b G rfl := by
    subst h
    simp [c, comma.restrictStart, ← NatTrans.comp_app_apply, slice.map_comp]
  have h₁ (b : B _⦋0⦌) :
      (comma.restrictEnd i α b).app _ (c b) = comma.pointwiseCone i b G h := by
    simp [c, comma.restrictEnd, ← NatTrans.comp_app_apply, slice.map_comp]
  refine ⟨fun hα b ↦ ?_, fun hG b ↦ ⟨c b, h₀ b, (h₁ b).symm ▸ hG b⟩⟩
  rw [← h₁ b]
  exact (isRightKanExtension_iff_forall α).1 hα b (c b) (h₀ b)

/-- The values of two right Kan extensions of `F` along `i` at a vertex of `B` are equivalent. -/
theorem IsRightKanExtension.exists_edge_isEquivalence {G' : B ⟶ C}
    {α : Homotopy (i ≫ G) F} {α' : Homotopy (i ≫ G') F} (hα : IsRightKanExtension i α)
    (hα' : IsRightKanExtension i α') (b : B _⦋0⦌) :
    ∃ e : Edge (G.app _ b) (G'.app _ b), e.IsEquivalence := by
  have hπ {G : B ⟶ C} (α : Homotopy (i ≫ G) F) (c : (slice (comma.cylinderDiagram i α b)) _⦋0⦌)
      (hc : (comma.restrictStart i α b).app _ c = comma.pointwiseCone i b G rfl) :
      (slice.π _).app _ ((comma.restrictEnd i α b).app _ c) = G.app _ b := by
    rw [← comma.π_pointwiseCone i b G rfl, ← hc, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, comma.restrictEnd, comma.restrictStart, slice.map_π, slice.map_π]
  obtain ⟨c, hc, hlim⟩ := hα b
  obtain ⟨c', hc', hlim'⟩ := hα' b
  obtain ⟨e⟩ := hlim'.nonempty_edge ((comma.restrictEnd i α b).app _ c)
  exact ⟨(e.map (slice.π _)).ofEq (hπ α c hc) (hπ α' c' hc'),
    (Edge.isEquivalence_ofEq_iff _ _).2 ((hlim.isEquivalence hlim' e).map _)⟩

/-- **Existence of right Kan extensions** (HTT Lemma 4.3.2.13 for full subcategories). Let
`i : A ⟶ B` and `F : A ⟶ C` be maps to quasicategories. If the diagram `A ×_B B_{b/} ⟶ A ⟶ C` has a
limit for every vertex `b` of `B`, then `F` has a right Kan extension along `i`. -/
theorem exists_isRightKanExtension [Quasicategory B] [Quasicategory C] (i : A ⟶ B) (F : A ⟶ C)
    (h : ∀ b : B _⦋0⦌, ∃ c, slice.IsLimit (comma.π i b ≫ F) c) :
    ∃ (G : B ⟶ C) (α : Homotopy (i ≫ G) F), IsRightKanExtension i α := by
  choose c hc using h
  obtain ⟨H, hF, hH⟩ := joinCylinder.exists_extension hc
  refine ⟨joinCylinder.inl i ≫ H, .mk' (joinCylinder.cyl i ≫ H) (by simp) (by simp [hF]),
    fun b ↦ ⟨slice.objEquiv.symm ⟨joinCylinder.commaCylinder i b ≫ H, by
      simp [comma.cylinderDiagram]⟩, slice.objEquiv.injective (Subtype.ext ?_), ?_⟩⟩
  · rw [comma.restrictStart, slice.objEquiv_map_app_coe, Equiv.apply_symm_apply,
      comma.objEquiv_pointwiseCone_coe]
    simp
  · convert hc b
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [comma.restrictEnd, slice.objEquiv_map_app_coe, Equiv.apply_symm_apply]
    simp [hH]

/-- If `C` is a quasicategory with limits, every diagram `F : A ⟶ C` has a right Kan extension along
every map `i : A ⟶ B` to a quasicategory. -/
theorem exists_isRightKanExtension_of_hasLimitsOfSize [Quasicategory B] [Quasicategory C]
    [HasLimitsOfSize.{u, u} C] (i : A ⟶ B) (F : A ⟶ C) :
    ∃ (G : B ⟶ C) (α : Homotopy (i ≫ G) F), IsRightKanExtension i α :=
  exists_isRightKanExtension i F fun b ↦
    hasLimitsOfSize_iff_forall_exists_isLimit.1 inferInstance (comma.π i b ≫ F)

end SSet
