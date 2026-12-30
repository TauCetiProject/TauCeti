/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Prism.Comma
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Strict
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# The universal property of right Kan extensions in functor quasicategories

Let `B₀` be a full subcategory of a quasicategory `B`, and `D` a quasicategory. The maps `B ⟶ D`
that are right Kan extensions of their restrictions to `B₀` form a full subcategory of `Fun(B, D)`,
and the maps `B₀ ⟶ D` whose comma diagrams all have limits form a full subcategory of `Fun(B₀, D)`.
We show that restriction from the first to the second is a trivial fibration. In particular the
right Kan extensions of a map, with a fixed restriction to `B₀`, form a contractible Kan complex.

For the lifting against `∂Δ[0] ⟶ Δ[0]` one extends a single map strictly
(`SSet.exists_forall_isLimit_pointwiseCone`). For the lifting against `∂Δ[n + 1] ⟶ Δ[n + 1]` one
extends a map from a union to the prism `B ⊗ Δ[n + 1]`
(`SSet.comma.exists_extension_unionProd_boundary`); this step works for every subcomplex of `B`
(`SSet.exists_lift_pre_boundary`).

## Main definitions

* `SSet.rightKanExtensions D i`: the full subcategory of `Fun(B, D)` on the maps that are right Kan
  extensions along `i : A ⟶ B` of their restrictions.
* `SSet.rightKanExtendable D i`: the full subcategory of `Fun(A, D)` on the maps whose comma
  diagrams along `i` have limits. Both are quasicategories if `D` is one.
* `SSet.rightKanExtensions.restriction D i`: the restriction map between them.

## Main results

* `SSet.exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι`: the existence of strict
  right Kan extensions along the inclusion of a full subcategory.
* `SSet.exists_lift_pre_boundary`: a map `∂Δ[n + 1] ⟶ Fun(B, D)` extends to `Δ[n + 1]`, with a given
  restriction to a subcomplex of `B`, if its last vertex is a right Kan extension.
* `SSet.rightKanExtensions.rlp_restriction`: for a full subcategory, the restriction is a trivial
  fibration.
* `SSet.rightKanExtensions.kanComplex_and_isWeaklyContractible_fiber`: its fibres are contractible
  Kan complexes.
* `SSet.rightKanExtensions.isIso_restriction`: along an isomorphism the restriction is an
  isomorphism.
* `SSet.rightKanExtensions_eq_of_not_nonempty`: along a map from an empty simplicial set, the
  right Kan extensions are the maps with terminal values.

## References

* J. Lurie, *Higher Topos Theory*, Lemmas 4.3.2.12 and 4.3.2.13, Proposition 4.3.2.15 and
  Remark 4.3.2.18.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial SSet.Subcomplex SSet.modelCategoryQuillen

namespace SSet

variable {A B D : SSet.{u}}

section defs

variable (D) (i : A ⟶ B)

/-- The full subcategory of `Fun(B, D)` on the maps `G : B ⟶ D` all of whose pointwise cones along
`i : A ⟶ B` are limit cones, that is on the right Kan extensions of their restrictions to `A`. -/
def rightKanExtensions : ((ihom B).obj D).Subcomplex :=
  ((ihom B).obj D).fullEnhancedSubcategory fun G ↦
    ∀ b : B _⦋0⦌, slice.IsLimit _ (comma.pointwiseCone i b (ihomObj₀Equiv B D G) rfl)

/-- The full subcategory of `Fun(A, D)` on the maps `F : A ⟶ D` such that, for every vertex `b` of
`B`, the diagram `A ×_B B_{b/} ⟶ A ⟶ D` has a limit cone. -/
def rightKanExtendable : ((ihom A).obj D).Subcomplex :=
  ((ihom A).obj D).fullEnhancedSubcategory fun F ↦
    ∀ b : B _⦋0⦌, ∃ c, slice.IsLimit (comma.π i b ≫ ihomObj₀Equiv A D F) c

/-- The full-subcategory presentation of `SSet.rightKanExtensions`. -/
lemma rightKanExtensions_def : rightKanExtensions D i =
    ((ihom B).obj D).fullEnhancedSubcategory fun G ↦
      ∀ b : B _⦋0⦌, slice.IsLimit _ (comma.pointwiseCone i b (ihomObj₀Equiv B D G) rfl) :=
  (rfl)

/-- The full-subcategory presentation of `SSet.rightKanExtendable`. -/
lemma rightKanExtendable_def : rightKanExtendable D i =
    ((ihom A).obj D).fullEnhancedSubcategory fun F ↦
      ∀ b : B _⦋0⦌, ∃ c, slice.IsLimit (comma.π i b ≫ ihomObj₀Equiv A D F) c :=
  (rfl)

/-- The right Kan extensions along `i` with values in a quasicategory form a quasicategory. -/
instance quasicategory_rightKanExtensions [Quasicategory D] :
    Quasicategory (rightKanExtensions D i : SSet) := by
  rw [rightKanExtensions_def]
  infer_instance

/-- The maps to a quasicategory that have right Kan extensions along `i` form a quasicategory. -/
instance quasicategory_rightKanExtendable [Quasicategory D] :
    Quasicategory (rightKanExtendable D i : SSet) := by
  rw [rightKanExtendable_def]
  infer_instance

variable {D i}

/-- A simplex of `Fun(B, D)` lies in `rightKanExtensions D i` exactly when the pointwise cones of
each of its vertices are limit cones. -/
lemma mem_rightKanExtensions_obj_iff {n : SimplexCategoryᵒᵖ} (x : ((ihom B).obj D).obj n) :
    x ∈ (rightKanExtensions D i).obj n ↔ ∀ (v : ⦋0⦌ ⟶ n.unop) (b : B _⦋0⦌),
      slice.IsLimit _
        (comma.pointwiseCone i b (ihomObj₀Equiv B D (((ihom B).obj D).map v.op x)) rfl) :=
  mem_fullEnhancedSubcategory_obj_iff _ x

/-- A vertex of `Fun(B, D)` lies in `rightKanExtensions D i` exactly when the pointwise cones of the
corresponding map are limit cones. -/
@[simp]
lemma mem_rightKanExtensions_obj_zero_iff (G : ((ihom B).obj D) _⦋0⦌) :
    G ∈ (rightKanExtensions D i).obj (op ⦋0⦌) ↔
      ∀ b : B _⦋0⦌, slice.IsLimit _ (comma.pointwiseCone i b (ihomObj₀Equiv B D G) rfl) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ G

/-- A simplex of `Fun(A, D)` lies in `rightKanExtendable D i` exactly when the comma diagrams of
each of its vertices have limit cones. -/
lemma mem_rightKanExtendable_obj_iff {n : SimplexCategoryᵒᵖ} (x : ((ihom A).obj D).obj n) :
    x ∈ (rightKanExtendable D i).obj n ↔ ∀ (v : ⦋0⦌ ⟶ n.unop) (b : B _⦋0⦌),
      ∃ c, slice.IsLimit (comma.π i b ≫ ihomObj₀Equiv A D (((ihom A).obj D).map v.op x)) c :=
  mem_fullEnhancedSubcategory_obj_iff _ x

/-- A vertex of `Fun(A, D)` lies in `rightKanExtendable D i` exactly when the comma diagrams of the
corresponding map have limit cones. -/
@[simp]
lemma mem_rightKanExtendable_obj_zero_iff (F : ((ihom A).obj D) _⦋0⦌) :
    F ∈ (rightKanExtendable D i).obj (op ⦋0⦌) ↔
      ∀ b : B _⦋0⦌, ∃ c, slice.IsLimit (comma.π i b ≫ ihomObj₀Equiv A D F) c :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ F

/-- A map `G` lies in `rightKanExtensions D i` exactly when its pointwise cones are limit cones. -/
lemma mem_rightKanExtensions_iff {G : B ⟶ D} :
    (ihomObj₀Equiv B D).symm G ∈ (rightKanExtensions D i).obj _ ↔
      ∀ b : B _⦋0⦌, slice.IsLimit (comma.π i b ≫ i ≫ G) (comma.pointwiseCone i b G rfl) := by
  obtain ⟨G, rfl⟩ := (ihomObj₀Equiv B D).surjective G
  rw [Equiv.symm_apply_apply, mem_rightKanExtensions_obj_zero_iff]

/-- A map `F` lies in `rightKanExtendable D i` exactly when the comma diagrams have limit cones. -/
lemma mem_rightKanExtendable_iff {F : A ⟶ D} :
    (ihomObj₀Equiv A D).symm F ∈ (rightKanExtendable D i).obj _ ↔
      ∀ b : B _⦋0⦌, ∃ c, slice.IsLimit (comma.π i b ≫ F) c := by
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv A D).surjective F
  rw [Equiv.symm_apply_apply, mem_rightKanExtendable_obj_zero_iff]

/-- A map `G` to a quasicategory lies in `rightKanExtensions D i` exactly when it is, with the
constant homotopy, a right Kan extension of its restriction. -/
lemma mem_rightKanExtensions_iff_isRightKanExtension [Quasicategory D] {G : B ⟶ D} :
    (ihomObj₀Equiv B D).symm G ∈ (rightKanExtensions D i).obj _ ↔
      IsRightKanExtension i
        (.mk' (fst _ _ ≫ i ≫ G) (by simp) (by simp) : Homotopy (i ≫ G) (i ≫ G)) :=
  mem_rightKanExtensions_iff.trans (isRightKanExtension_strict_iff rfl).symm

/-- For quasicategories `B` and `D`, a map lies in `rightKanExtendable D i` exactly when it has a
right Kan extension along `i`. -/
lemma mem_rightKanExtendable_iff_exists_isRightKanExtension [Quasicategory B] [Quasicategory D]
    {F : A ⟶ D} :
    (ihomObj₀Equiv A D).symm F ∈ (rightKanExtendable D i).obj _ ↔
      ∃ (G : B ⟶ D) (α : Homotopy (i ≫ G) F), IsRightKanExtension i α := by
  rw [mem_rightKanExtendable_iff]
  refine ⟨exists_isRightKanExtension i F, fun ⟨G, α, h⟩ b ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := isRightKanExtension_iff.1 h b
  exact ⟨_, hc⟩

variable (D i)

/-- The restriction along `i : A ⟶ B` of right Kan extensions, as a map between full subcategories
of `Fun(B, D)` and `Fun(A, D)`. -/
noncomputable def rightKanExtensions.restriction :
    (rightKanExtensions D i : SSet) ⟶ (rightKanExtendable D i : SSet) :=
  fullEnhancedSubcategory.map ((pre i).app D) fun G hG b ↦ by
    obtain ⟨G, rfl⟩ := (ihomObj₀Equiv B D).symm.surjective G
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    exact ⟨_, mem_rightKanExtensions_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hG) b⟩

/-- The restriction of right Kan extensions is induced by precomposition with `i`. -/
@[reassoc (attr := simp)]
lemma rightKanExtensions.restriction_ι :
    rightKanExtensions.restriction D i ≫ (rightKanExtendable D i).ι =
      (rightKanExtensions D i).ι ≫ (pre i).app D :=
  fullEnhancedSubcategory.map_ι _ _

/-- The restriction of right Kan extensions is precomposition with `i` on all simplices. -/
@[simp]
lemma rightKanExtensions.restriction_app_coe {n : SimplexCategoryᵒᵖ}
    (x : (rightKanExtensions D i : SSet).obj n) :
    dsimp% ((rightKanExtensions.restriction D i).app _ x).val = ((pre i).app D).app _ x.val :=
  fullEnhancedSubcategory.map_app_coe _ _ x

end defs

/-- A lifting problem of `∂Δ[n + 1] ⟶ Δ[n + 1]` against the restriction `Fun(B, D) ⟶ Fun(S, D)` to a
subcomplex `S` has a solution if the last vertex of the boundary is sent to a map all of whose
pointwise cones along `S` are limit cones. -/
theorem exists_lift_pre_boundary [Quasicategory B] [Quasicategory D] {G' : B ⟶ D}
    {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl)) {n : ℕ}
    (t : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom B).obj D)
    (ht : t.app _ (boundary.vertex n (Fin.last (n + 1))) = (ihomObj₀Equiv B D).symm G')
    (b : Δ[n + 1] ⟶ (ihom (S : SSet)).obj D) (w : t ≫ (pre S.ι).app D = ∂Δ[n + 1].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ (ihom B).obj D, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ (pre S.ι).app D = b := by
  refine exists_lift_pre_of_exists_extension_unionProd S ∂Δ[n + 1] t b w
    fun f hf _ ↦ comma.exists_extension_unionProd_boundary S f fun x ↦ ?_
  have hG : G' = lift (𝟙 B) (const (boundary.vertex n (Fin.last (n + 1)))) ≫
      unionProd.ι₁ S _ ≫ f := by
    rw [hf, ← ihomObj₀Equiv_app, ht, Equiv.apply_symm_apply]
  rw [← hG]
  exact hG' x

namespace rightKanExtensions

/-- For an arbitrary subcomplex `S` of a quasicategory, the restriction to `S` of right Kan
extensions with values in a quasicategory lifts against the boundary inclusions of positive
dimension. -/
theorem hasLiftingProperty_boundary_restriction [Quasicategory B] [Quasicategory D]
    (S : B.Subcomplex) (n : ℕ) :
    HasLiftingProperty ∂Δ[n + 1].ι (restriction D S.ι) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  have w : (t ≫ (rightKanExtensions D S.ι).ι) ≫ (pre S.ι).app D =
      ∂Δ[n + 1].ι ≫ b ≫ (rightKanExtendable D S.ι).ι := by
    rw [Category.assoc, ← restriction_ι, reassoc_of% sq.w]
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_boundary
    (G' := ihomObj₀Equiv B D (t.app _ (boundary.vertex n (Fin.last (n + 1)))).val)
    ((mem_rightKanExtensions_obj_zero_iff _).1 (t.app _ _).property) _
    (by rw [NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply,
      Equiv.symm_apply_apply]) _ w
  -- The vertices of `Δ[n + 1]` lie in the boundary, so the lift stays in the full subcategory.
  have := hasLiftingProperty_fullEnhancedSubcategory_ι (X := (ihom B).obj D)
    (fun G ↦ ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b (ihomObj₀Equiv B D G) rfl))
    ∂Δ[n + 1].ι fun x ↦ ⟨⟨x, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩
  have sq' : CommSq t ∂Δ[n + 1].ι (rightKanExtensions D S.ι).ι l := ⟨h₁.symm⟩
  have : sq'.HasLift := this.sq_hasLift sq'
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, ?_⟩⟩⟩
  rw [← cancel_mono (rightKanExtendable D S.ι).ι, Category.assoc, restriction_ι,
    sq'.fac_right_assoc, h₂]

end rightKanExtensions

variable [Quasicategory B] [Quasicategory D] {P : B _⦋0⦌ → Prop}

/-- At a vertex of a full subcategory of a quasicategory, the pointwise cone of every map to a
quasicategory is a limit cone. -/
theorem isLimit_pointwiseCone_fullEnhancedSubcategory_ι (G : B ⟶ D) {b : B _⦋0⦌} (hb : P b) :
    slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G rfl) :=
  comma.isLimit_pointwiseCone_app (B.fullEnhancedSubcategory P).ι
    ⟨b, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hb⟩
      (comma.hasLiftingProperty_boundary_toCoslice_fullEnhancedSubcategory_ι P b) G

/-- For a full subcategory of a quasicategory and maps to a quasicategory, the pointwise condition
only concerns the vertices outside the full subcategory. -/
lemma mem_rightKanExtensions_fullEnhancedSubcategory_iff {G : B ⟶ D} :
    (ihomObj₀Equiv B D).symm G ∈
        (rightKanExtensions D (B.fullEnhancedSubcategory P).ι).obj _ ↔
      ∀ b, ¬ P b →
        slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G rfl) := by
  rw [mem_rightKanExtensions_iff]
  refine forall_congr' fun b ↦ ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hb : P b
  exacts [isLimit_pointwiseCone_fullEnhancedSubcategory_ι G hb, h hb]

/-- **Strict right Kan extensions along full subcategories.** Let `F` be a map from the full
subcategory of a quasicategory `B` on `P` to a quasicategory. If the comma diagram of `F` at every
vertex of `B` outside `P` has a limit cone, then `F` has an extension to `B`, equal to `F` on the
full subcategory, all of whose pointwise cones are limit cones. This is the dual of HTT Lemma
4.3.2.13 for a base that is a point. -/
theorem exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
    {F : (B.fullEnhancedSubcategory P : SSet) ⟶ D}
    (hF : ∀ b, ¬ P b → ∃ c, slice.IsLimit (comma.π (B.fullEnhancedSubcategory P).ι b ≫ F) c) :
    ∃ (G : B ⟶ D) (h : (B.fullEnhancedSubcategory P).ι ≫ G = F),
      ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G h) :=
  exists_forall_isLimit_pointwiseCone _ F
    (fun a ↦ comma.rlp_restrictIdVertex _ a
      (comma.hasLiftingProperty_boundary_toCoslice_fullEnhancedSubcategory_ι P _) F)
    fun b hb ↦ hF b fun h ↦ hb ⟨⟨b, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 h⟩, rfl⟩

namespace rightKanExtensions

variable (D P)

/-- **The universal property of right Kan extensions along full subcategories.** Let `B` and `D` be
quasicategories and `P` a predicate on the vertices of `B`. The restriction to the full subcategory
on `P`, from the maps `B ⟶ D` that are right Kan extensions of their restrictions to the maps that
have right Kan extensions, is a trivial fibration. This is the dual of HTT Proposition 4.3.2.15 for
a base that is a point. -/
theorem rlp_restriction :
    (monomorphisms SSet.{u}).rlp (restriction D (B.fullEnhancedSubcategory P).ι) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨⟨F, hF⟩, rfl⟩ := yonedaEquiv.symm.surjective b
    obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ D).symm.surjective F
    obtain ⟨G, rfl, hG⟩ := exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
      fun b _ ↦ mem_rightKanExtendable_iff.1 hF b
    refine ⟨⟨⟨yonedaEquiv.symm ⟨_, mem_rightKanExtensions_iff.2 hG⟩, ?_, ?_⟩⟩⟩
    · ext
    · rw [yonedaEquiv_symm_comp]
      exact congrArg yonedaEquiv.symm (Subtype.ext
        ((restriction_app_coe _ _ _).trans (pre_app_app_ihomObj₀Equiv_symm _ G)))
  · exact hasLiftingProperty_boundary_restriction _ n

/-- For quasicategories `B` and `D`, the right Kan extensions `B ⟶ D` whose restriction to the full
subcategory is equal to a given map form a contractible Kan complex: a right Kan extension is unique
up to a contractible choice. -/
theorem kanComplex_and_isWeaklyContractible_fiber
    (F : (rightKanExtendable D (B.fullEnhancedSubcategory P).ι : SSet) _⦋0⦌) :
    KanComplex (fiber (restriction D (B.fullEnhancedSubcategory P).ι) F : SSet) ∧
      IsWeaklyContractible (fiber (restriction D (B.fullEnhancedSubcategory P).ι) F : SSet) := by
  obtain ⟨h, h'⟩ := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1
    (rlp_restriction D P)
  exact ⟨inferInstance, h' F⟩

end rightKanExtensions

section isIso

variable (D) (i : A ⟶ B) [IsIso i]

/-- Along an isomorphism of quasicategories, every pointwise cone in a quasicategory is a limit
cone. -/
private lemma isLimit_pointwiseCone_of_isIso (G : B ⟶ D) (b : B _⦋0⦌) :
    slice.IsLimit _ (comma.pointwiseCone i b G rfl) := by
  obtain ⟨a, rfl⟩ : ∃ a, i.app _ a = b := ⟨(inv i).app _ b, by simp⟩
  have : IsIso (comma.toCoslice i (i.app _ a)) := (comma.isPullback i _).isIso_snd_of_isIso
  exact comma.isLimit_pointwiseCone_app i a (fun _ ↦ inferInstance) G

/-- Every map between quasicategories is a right Kan extension along an isomorphism. -/
@[simp]
lemma rightKanExtensions_eq_top_of_isIso : rightKanExtensions D i = ⊤ :=
  top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ b ↦
    isLimit_pointwiseCone_of_isIso D i _ b)

/-- Every map between quasicategories has a right Kan extension along an isomorphism. -/
@[simp]
lemma rightKanExtendable_eq_top_of_isIso : rightKanExtendable D i = ⊤ := by
  refine top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun F _ b ↦ ?_)
  obtain ⟨G, hG⟩ : ∃ G, i ≫ G = ihomObj₀Equiv _ D F := ⟨inv i ≫ ihomObj₀Equiv _ D F, by simp⟩
  rw [← hG]
  exact ⟨_, isLimit_pointwiseCone_of_isIso D i G b⟩

/-- For maps between quasicategories, restriction along an isomorphism `i`, for instance the
inclusion of the full subcategory on all vertices, is an isomorphism. -/
instance rightKanExtensions.isIso_restriction : IsIso (restriction D i) := by
  have : IsIso (rightKanExtensions D i).ι := by
    rw [rightKanExtensions_eq_top_of_isIso]; infer_instance
  have : IsIso (rightKanExtendable D i).ι := by
    rw [rightKanExtendable_eq_top_of_isIso]; infer_instance
  have : IsIso (restriction D i ≫ (rightKanExtendable D i).ι) := by
    rw [restriction_ι]; infer_instance
  exact IsIso.of_isIso_comp_right _ (rightKanExtendable D i).ι

end isIso

section empty

omit [Quasicategory B] [Quasicategory D]

variable (D) (hA : ¬ A.Nonempty) (i : A ⟶ B)

include hA

/-- If `A` is empty, the right Kan extensions along `A ⟶ B` are the maps with terminal values. -/
lemma rightKanExtensions_eq_of_not_nonempty :
    rightKanExtensions D i = ((ihom B).obj D).fullEnhancedSubcategory fun G ↦
      ∀ b, D.IsTerminalVertex ((ihomObj₀Equiv B D G).app _ b) := by
  refine congrArg (fullEnhancedSubcategory _) (funext fun G ↦ propext (forall_congr' fun b ↦ ?_))
  exact comma.isLimit_pointwiseCone_iff_of_not_nonempty i b
    (fun h ↦ hA (h.map ((comma.π i b).app _))) _ _

end empty

/-- For an empty full subcategory of `B`, the theorem concerns the maps `B ⟶ D` with terminal
values: if `D` has a terminal vertex, they form a contractible Kan complex. -/
example {d : D _⦋0⦌} (hd : D.IsTerminalVertex d) :
    KanComplex (((ihom B).obj D).fullEnhancedSubcategory fun G ↦
        ∀ b, D.IsTerminalVertex ((ihomObj₀Equiv B D G).app _ b) : SSet) ∧
      IsWeaklyContractible (((ihom B).obj D).fullEnhancedSubcategory fun G ↦
        ∀ b, D.IsTerminalVertex ((ihomObj₀Equiv B D G).app _ b) : SSet) := by
  let i := (B.fullEnhancedSubcategory fun _ ↦ False).ι
  have hA : ¬ (B.fullEnhancedSubcategory fun _ ↦ False : SSet).Nonempty := fun ⟨a⟩ ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 a.property
  have hK (b : B _⦋0⦌) : ¬ (comma i b).Nonempty := fun h ↦ hA (h.map ((comma.π i b).app _))
  have hT : IsTerminal (rightKanExtendable D i : SSet) := by
    have h : rightKanExtendable D i = ⊤ :=
      top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun F _ b ↦
        (slice.exists_isLimit_iff_exists_isTerminalVertex _ (hK b)).2 ⟨d, hd⟩)
    have : IsIso (rightKanExtendable D i).ι := by rw [h]; infer_instance
    exact (isTerminalTensorUnit.ofIso (powZero (isInitialOfNotNonempty hA)).symm).ofIso
      (asIso (rightKanExtendable D i).ι).symm
  rw [← rightKanExtensions_eq_of_not_nonempty D hA i]
  exact (rlp_monomorphisms_iff_kanComplex_and_isWeaklyContractible_of_isTerminal hT _).1
    (rightKanExtensions.rlp_restriction D _)

/-- If `D` has no terminal vertex and `B` is nonempty, there is no map `B ⟶ D` with terminal values,
that is no right Kan extension along the inclusion of the empty full subcategory. -/
example (hD : ∀ d, ¬ D.IsTerminalVertex d) {b : B _⦋0⦌} :
    ¬ (rightKanExtensions D (B.fullEnhancedSubcategory fun _ ↦ False).ι : SSet).Nonempty := by
  rw [rightKanExtensions_eq_of_not_nonempty D (fun ⟨a⟩ ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 a.property)]
  exact fun ⟨G⟩ ↦ hD _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 G.property b)

end SSet
