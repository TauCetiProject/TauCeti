/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Concatenation of finite intervals through cut duality

The category of finite intervals and endpoint-preserving monotone maps is monoidal.
Its tensor joins the last vertex of the first interval to the first vertex of the
second: `⦋n⦌ ⊗ ⦋m⦌ = ⦋n + m⦌`, with the one-vertex interval as unit. Construct the
structure by transporting ordinal sum on the opposite augmented simplex category
along the cut duality. Thus the associator, unitors, triangle and pentagon come
from ordinal sum, and both cut and uncut are monoidal functors.

This is the interval model of composition of endomorphisms at the negative object
of the walking adjunction. It is an operation on finite intervals; identifying it
with composition of walking-adjunction cells requires the hom-category comparison.

The construction reuses Robin Carlier's ordinal-sum monoidal structure and Kim
Morrison's transport of monoidal structures in Mathlib.

## References

* S. Schanuel, R. Street, *The free adjunction*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques 27 (1986), 81–83.
* E. Riehl, D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Advances in Mathematics 286 (2016), §3.3.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace TauCeti.SimplexCategory.EndpointPreserving

open TauCeti.AugmentedSimplexCategory

/-- Concatenation of finite intervals, transported from ordinal sum through cut duality.
The instance is reducible so its dependent tensor boundaries compute. -/
@[instance_reducible]
instance monoidalCategory : MonoidalCategory EndpointPreserving :=
  Monoidal.transport cutIsoCat.toEquivalence

/-- The tensor of intervals is the cut interval of the ordinal sum of their uncut ordinals. -/
theorem tensorObj_def (X Y : EndpointPreserving) :
    X ⊗ Y = cut.obj (uncut.obj X ⊗ uncut.obj Y) := (rfl)

/-- The tensor map is the cut of the ordinal sum of the two uncut maps. -/
theorem tensorHom_def {X₁ Y₁ X₂ Y₂ : EndpointPreserving}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = cut.map (uncut.map f ⊗ₘ uncut.map g) := (rfl)

/-- The one-vertex interval is the tensor unit. -/
@[simp]
theorem tensorUnit_eq : 𝟙_ EndpointPreserving = mk 0 := (rfl)

/-- Interval concatenation adds the numbers of edges, identifying one common vertex. -/
@[simp]
theorem tensorObj_mk (n m : ℕ) : mk n ⊗ mk m = mk (n + m) := by
  rw [tensorObj_def]
  cases n <;> cases m <;>
    dsimp [uncut, cut, MonoidalCategoryStruct.tensorObj,
      _root_.AugmentedSimplexCategory.tensorObj, _root_.AugmentedSimplexCategory.tensorObjOf,
      _root_.AugmentedSimplexCategory.card]
  all_goals exact congrArg mk (by omega)

/-- The dimension of a tensor interval is the sum of the two dimensions. -/
@[simp]
theorem tensorObj_len (X Y : EndpointPreserving) :
    (X ⊗ Y).obj.len = X.obj.len + Y.obj.len := by
  obtain ⟨⟨n⟩⟩ := X
  obtain ⟨⟨m⟩⟩ := Y
  rw [tensorObj_mk]

/-- Cut takes ordinal sum to interval concatenation without swapping its two factors. -/
theorem tensorObj_cut {X Y : AugmentedSimplexCategoryᵒᵖ} :
    cut.obj X ⊗ cut.obj Y = cut.obj (X ⊗ Y) := by
  simp only [tensorObj_def, ← Functor.comp_obj, cut_comp_uncut, Functor.id_obj]

/-- Uncut takes interval concatenation to opposite ordinal sum without swapping its factors. -/
theorem tensorObj_uncut (X Y : EndpointPreserving) :
    uncut.obj X ⊗ uncut.obj Y = uncut.obj (X ⊗ Y) :=
  (Functor.congr_obj cut_comp_uncut (uncut.obj X ⊗ uncut.obj Y)).symm

/-- Cut intertwines opposite ordinal sum with interval concatenation, as an equality of
two-variable functors. -/
theorem tensor_comp_cut :
    tensor AugmentedSimplexCategoryᵒᵖ ⋙ cut =
      cut.prod cut ⋙ tensor EndpointPreserving := by
  refine CategoryTheory.Functor.ext (fun X ↦ tensorObj_cut.symm) ?_
  rintro ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f, g⟩
  apply eq_of_heq
  simp only [Functor.comp_map, Functor.prod_map, tensor_map,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [tensorHom_def]
  exact (cut.map_heq
    (congrArg₂ (· ⊗ ·) (Functor.congr_obj cut_comp_uncut X₁)
      (Functor.congr_obj cut_comp_uncut X₂))
    (congrArg₂ (· ⊗ ·) (Functor.congr_obj cut_comp_uncut Y₁)
      (Functor.congr_obj cut_comp_uncut Y₂))
    (TauCeti.tensorHom_heq (Functor.congr_obj cut_comp_uncut X₁)
      (Functor.congr_obj cut_comp_uncut Y₁) (Functor.congr_obj cut_comp_uncut X₂)
      (Functor.congr_obj cut_comp_uncut Y₂)
      (Functor.hcongr_hom cut_comp_uncut f)
      (Functor.hcongr_hom cut_comp_uncut g))).symm

/-- Cut sends an opposite ordinal-sum morphism to the interval concatenation of the cut maps,
with explicit boundary transports. -/
@[simp]
theorem cut_map_tensorHom {X₁ Y₁ X₂ Y₂ : AugmentedSimplexCategoryᵒᵖ}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    cut.map (f ⊗ₘ g) =
      eqToHom (tensorObj_cut (X := X₁) (Y := X₂)).symm ≫
        (cut.map f ⊗ₘ cut.map g) ≫
          eqToHom (tensorObj_cut (X := Y₁) (Y := Y₂)) :=
  Functor.congr_hom tensor_comp_cut (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (f, g)

/-- Uncut intertwines interval concatenation with opposite ordinal sum, as an equality of
two-variable functors. -/
theorem tensor_comp_uncut :
    tensor EndpointPreserving ⋙ uncut =
      uncut.prod uncut ⋙ tensor AugmentedSimplexCategoryᵒᵖ := by
  apply cutIsoCat.comp_functor_injective
  rw [cutIsoCat_functor, Functor.assoc, uncut_comp_cut, Functor.comp_id,
    Functor.assoc, tensor_comp_cut]
  -- `(uncut ⋙ cut).prod (uncut ⋙ cut)` is defeq to `uncut.prod uncut ⋙ cut.prod cut`
  -- and `(𝟭 _).prod (𝟭 _)` is defeq to `𝟭 _`.
  exact (congrArg
    (fun H : EndpointPreserving ⥤ EndpointPreserving ↦
      H.prod H ⋙ tensor EndpointPreserving)
    uncut_comp_cut).symm

/-- Uncut sends a concatenated interval map to the opposite ordinal sum of its uncut maps,
with explicit boundary transports. -/
@[simp]
theorem uncut_map_tensorHom {X₁ Y₁ X₂ Y₂ : EndpointPreserving} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    uncut.map (f ⊗ₘ g) =
      eqToHom (tensorObj_uncut X₁ X₂).symm ≫
        (uncut.map f ⊗ₘ uncut.map g) ≫
          eqToHom (tensorObj_uncut Y₁ Y₂) :=
  Functor.congr_hom tensor_comp_uncut (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (f, g)

/-- Uncut is monoidal for interval concatenation and opposite ordinal sum. -/
instance : uncut.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported cutIsoCat.toEquivalence).inverse.Monoidal

/-- Cut is monoidal for opposite ordinal sum and interval concatenation. -/
noncomputable instance : cut.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported cutIsoCat.toEquivalence).functor.Monoidal

/-- Collapse the second interval to the common vertex, retaining the first interval. -/
def fst (X Y : EndpointPreserving) : X ⊗ Y ⟶ X :=
  cut.map (_root_.AugmentedSimplexCategory.inl
    (uncut.obj X).unop (uncut.obj Y).unop).op ≫
      eqToHom (Functor.congr_obj uncut_comp_cut X)

/-- Collapse the first interval to the common vertex, retaining the second interval. -/
def snd (X Y : EndpointPreserving) : X ⊗ Y ⟶ Y :=
  cut.map (_root_.AugmentedSimplexCategory.inr
    (uncut.obj X).unop (uncut.obj Y).unop).op ≫
      eqToHom (Functor.congr_obj uncut_comp_cut Y)

/-- The first collapse is dual to the first inclusion into ordinal sum. -/
theorem fst_def (X Y : EndpointPreserving) :
    fst X Y = cut.map (_root_.AugmentedSimplexCategory.inl
      (uncut.obj X).unop (uncut.obj Y).unop).op ≫
        eqToHom (Functor.congr_obj uncut_comp_cut X) := (rfl)

/-- The second collapse is dual to the second inclusion into ordinal sum. -/
theorem snd_def (X Y : EndpointPreserving) :
    snd X Y = cut.map (_root_.AugmentedSimplexCategory.inr
      (uncut.obj X).unop (uncut.obj Y).unop).op ≫
        eqToHom (Functor.congr_obj uncut_comp_cut Y) := (rfl)

/-- Tensoring two interval maps commutes with collapse onto the first factor. -/
@[reassoc (attr := simp)]
theorem tensorHom_fst {X₁ Y₁ X₂ Y₂ : EndpointPreserving}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ fst Y₁ Y₂ = fst X₁ X₂ ≫ f := by
  -- Normalize the transported tensor boundaries so functoriality rewrites have matching types.
  change cut.map (uncut.map f ⊗ₘ uncut.map g) ≫
      (cut.map (_root_.AugmentedSimplexCategory.inl (uncut.obj Y₁).unop
        (uncut.obj Y₂).unop).op ≫ eqToHom (Functor.congr_obj uncut_comp_cut Y₁)) =
    (cut.map (_root_.AugmentedSimplexCategory.inl (uncut.obj X₁).unop
        (uncut.obj X₂).unop).op ≫ eqToHom (Functor.congr_obj uncut_comp_cut X₁)) ≫ f
  have h := congrArg (fun k ↦ cut.map k.op)
    (_root_.AugmentedSimplexCategory.inl_comp_tensorHom
      (uncut.map f).unop (uncut.map g).unop)
  simp only [op_comp, op_tensorHom, Quiver.Hom.op_unop, Functor.map_comp] at h
  rw [← Category.assoc, h, Category.assoc]
  simpa only [Functor.comp_map, Functor.id_map, eqToHom_app, op_tensorObj,
    Opposite.op_unop, Category.assoc] using
    congrArg (fun k ↦ cut.map
      (_root_.AugmentedSimplexCategory.inl (uncut.obj X₁).unop (uncut.obj X₂).unop).op ≫ k)
      ((eqToHom uncut_comp_cut).naturality f)

/-- Tensoring two interval maps commutes with collapse onto the second factor. -/
@[reassoc (attr := simp)]
theorem tensorHom_snd {X₁ Y₁ X₂ Y₂ : EndpointPreserving}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ snd Y₁ Y₂ = snd X₁ X₂ ≫ g := by
  -- Normalize the transported tensor boundaries so functoriality rewrites have matching types.
  change cut.map (uncut.map f ⊗ₘ uncut.map g) ≫
      (cut.map (_root_.AugmentedSimplexCategory.inr (uncut.obj Y₁).unop
        (uncut.obj Y₂).unop).op ≫ eqToHom (Functor.congr_obj uncut_comp_cut Y₂)) =
    (cut.map (_root_.AugmentedSimplexCategory.inr (uncut.obj X₁).unop
        (uncut.obj X₂).unop).op ≫ eqToHom (Functor.congr_obj uncut_comp_cut X₂)) ≫ g
  have h := congrArg (fun k ↦ cut.map k.op)
    (_root_.AugmentedSimplexCategory.inr_comp_tensorHom
      (uncut.map f).unop (uncut.map g).unop)
  simp only [op_comp, op_tensorHom, Quiver.Hom.op_unop, Functor.map_comp] at h
  rw [← Category.assoc, h, Category.assoc]
  simpa only [Functor.comp_map, Functor.id_map, eqToHom_app, op_tensorObj,
    Opposite.op_unop, Category.assoc] using
    congrArg (fun k ↦ cut.map
      (_root_.AugmentedSimplexCategory.inr (uncut.obj X₁).unop (uncut.obj X₂).unop).op ≫ k)
      ((eqToHom uncut_comp_cut).naturality g)

/-- The two collapses jointly determine a map into a concatenated interval. This does not
assert that every pair of interval maps admits a common lift. -/
theorem tensorObj_hom_ext {X Y Z : EndpointPreserving} (f g : Z ⟶ X ⊗ Y)
    (h₁ : f ≫ fst X Y = g ≫ fst X Y) (h₂ : f ≫ snd X Y = g ≫ snd X Y) : f = g := by
  let : cut.Full := cutIsoCat.toEquivalence.full_functor
  let : cut.Faithful := cutIsoCat.toEquivalence.faithful_functor
  let e : cut.obj (uncut.obj Z) ≅ Z := eqToIso (Functor.congr_obj uncut_comp_cut Z)
  obtain ⟨f', hf⟩ := cut.map_surjective (X := uncut.obj Z)
    (Y := uncut.obj X ⊗ uncut.obj Y) (e.hom ≫ f)
  obtain ⟨g', hg⟩ := cut.map_surjective (X := uncut.obj Z)
    (Y := uncut.obj X ⊗ uncut.obj Y) (e.hom ≫ g)
  have h : f' = g' := by
    apply Quiver.Hom.unop_inj
    apply _root_.AugmentedSimplexCategory.tensorObj_hom_ext
    · apply Quiver.Hom.op_inj
      apply cut.map_injective
      simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, hf, hg]
      apply (cancel_mono (eqToHom (Functor.congr_obj uncut_comp_cut X))).mp
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ e.hom ≫ k) h₁).trans (Category.assoc _ _ _).symm)
    · apply Quiver.Hom.op_inj
      apply cut.map_injective
      simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, hf, hg]
      apply (cancel_mono (eqToHom (Functor.congr_obj uncut_comp_cut Y))).mp
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ e.hom ≫ k) h₂).trans (Category.assoc _ _ _).symm)
  apply (cancel_epi e.hom).mp
  exact hf.symm.trans ((congrArg cut.map h).trans hg)

/-- A map is the tensor of two specified interval maps exactly when its two collapses
are the corresponding component maps. -/
theorem eq_tensorHom_iff {X₁ Y₁ X₂ Y₂ : EndpointPreserving}
    (h : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    h = f ⊗ₘ g ↔ h ≫ fst Y₁ Y₂ = fst X₁ X₂ ≫ f ∧
      h ≫ snd Y₁ Y₂ = snd X₁ X₂ ≫ g := by
  constructor
  · rintro rfl
    exact ⟨tensorHom_fst f g, tensorHom_snd f g⟩
  · rintro ⟨h₁, h₂⟩
    apply tensorObj_hom_ext <;> simp_all

end TauCeti.SimplexCategory.EndpointPreserving
