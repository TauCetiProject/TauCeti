/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying

/-!
# The quotient stack of a quotient group

Let `1 ⟶ K ⟶ G ⟶ Q ⟶ 1` be an exact sequence of sheaves of groups, and let `G` act on `Q` by
translations. The orbit map of the unit of `Q` is a local equivalence from the action groupoid of
`K` on the point to that of `G` on `Q`, so that `BK ≃ [Q/G]` if `BK` is a stack. For trivial `K`
this says that the quotient of `G` by its own translation action is a point.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Pseudofunctor Sheaf.MulActionSheaf
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.Stack

namespace TauCeti.Examples

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {K G Q : Sheaf J GrpCat.{w}}
  (ι : K ⟶ G) (π : G ⟶ Q)

/-- The unit section of a sheaf of groups `Q`, as a morphism from the point to the sheaf of sets on
which `G` acts by translations through `π : G ⟶ Q`. -/
def unitSection : (point K).sheaf ⟶ (mulRight π).sheaf where
  hom :=
    { app U := ↾fun _ ↦ (1 : Q.obj.obj U)
      naturality _ _ f := by
        ext
        exact (map_one (Q.obj.map f).hom).symm }

/-- The unit section is `1`. -/
@[simp]
lemma unitSection_hom_app_apply {U : Cᵒᵖ} (x : (point K).sheaf.obj.obj U) :
    (unitSection (K := K) π).hom.app U x = (1 : Q.obj.obj U) :=
  (rfl)

/-- If `K` acts trivially on `Q` through `ι` and `π`, the orbit map of the unit section is a
morphism of action groupoids. -/
def orbitHom (hιπ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), π.hom.app U (ι.hom.app U k) = 1) :
    GroupoidObject.Hom (point K).actionGroupoid (mulRight π).actionGroupoid :=
  actionGroupoid.hom ι (unitSection π) fun U k _ ↦ by
    rw [mulRight_smul, unitSection_hom_app_apply, unitSection_hom_app_apply, hιπ, inv_one, mul_one]

variable (hιπ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), π.hom.app U (ι.hom.app U k) = 1)

/-- For an exact sequence `1 ⟶ K ⟶ G ⟶ Q ⟶ 1`, the orbit map of the unit section is a local
equivalence. -/
theorem isLocalEquivalence_orbitHom (hι : ∀ U, Function.Injective (ι.hom.app U))
    (hker : ∀ (U : Cᵒᵖ) (g : G.obj.obj U), π.hom.app U g = 1 → ∃ k, ι.hom.app U k = g)
    [Sheaf.IsLocallySurjective π] : (orbitHom ι π hιπ).IsLocalEquivalence J := by
  refine (actionGroupoid.isLocalEquivalence_hom_iff ι (unitSection π) _ J).2
    ⟨fun U x x' g hg ↦ ?_, fun U (q : Q.obj.obj (op U)) ↦
      ⟨_, Presheaf.imageSieve_mem J π.hom q⁻¹, fun V f ⟨g, hg⟩ ↦ ⟨g, PUnit.unit, ?_⟩⟩⟩
  · rw [mulRight_smul, unitSection_hom_app_apply, unitSection_hom_app_apply, one_mul] at hg
    obtain ⟨k, hk⟩ := hker U g (inv_eq_one.1 hg)
    exact ⟨k, ⟨hk, rfl⟩, fun k' ⟨hk', _⟩ ↦ hι U (hk'.trans hk.symm)⟩
  · rw [mulRight_smul, hg, map_inv, inv_inv]
    exact (congrArg (fun a : Q.obj.obj (op V) ↦ a * Q.obj.map f.op q)
      (unitSection_hom_app_apply π _)).trans (one_mul _)

/-- For an exact sequence `1 ⟶ K ⟶ G ⟶ Q ⟶ 1`, the stacks `BK` and `[Q/G]` are equivalent. -/
noncomputable example [HasPullbacks C] [(classifying J K).IsStack J]
    (hι : ∀ U, Function.Injective (ι.hom.app U))
    (hker : ∀ (U : Cᵒᵖ) (g : G.obj.obj U), π.hom.app U g = 1 → ∃ k, ι.hom.app U k = g)
    [Sheaf.IsLocallySurjective π] :
    Bicategory.Equivalence (classifying J K) (quotient J (mulRight π).actionGroupoid) :=
  quotient.mapEquivalence J (orbitHom ι π hιπ) (isLocalEquivalence_orbitHom ι π hιπ hι hker)

end TauCeti.Examples
