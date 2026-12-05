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
public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum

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
The file also proves that cut duality commutes with left and right whiskering in
`AugmentedSimplexCategory` (`inclusion_cut_obj_tensorObj_left`,
`inclusion_cut_obj_tensorObj_right`, `inclusion_map_cut_map_whiskerLeft`,
`inclusion_map_cut_map_whiskerRight`, `inclusion_map_cut_map_σ_zero`), as used for
horizontal-composition formulas.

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

namespace TauCeti.AugmentedSimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- A cut map equals an ordinal sum of two simplex maps (up to boundary transports) when its
Galois condition matches the left and right blocks. -/
lemma mkHom_cutOrderHom_eq_tensorHomOf {n m : ℕ} (φ : Fin n →o Fin m)
    {A₁ B₁ A₂ B₂ : SimplexCategory} (g₁ : A₁ ⟶ B₁) (g₂ : A₂ ⟶ B₂)
    (hm : ⦋m⦌ = tensorObjOf A₁ A₂) (hn : tensorObjOf B₁ B₂ = ⦋n⦌)
    (hleft : ∀ (a : Fin (A₁.len + 1)) (i : Fin n),
      (i : ℕ) < (g₁.toOrderHom a).val ↔ (φ i).val < (a : ℕ))
    (hright : ∀ (b : Fin (A₂.len + 1)) (i : Fin n),
      (i : ℕ) < B₁.len + 1 + (g₂.toOrderHom b).val ↔ (φ i).val < A₁.len + 1 + (b : ℕ)) :
    _root_.SimplexCategory.mkHom (cutOrderHom φ) =
      eqToHom hm ≫ tensorHomOf g₁ g₂ ≫ eqToHom hn := by
  apply _root_.SimplexCategory.Hom.ext; ext j : 2
  rw [mkHom, Hom.toOrderHom_mk, eq_comm, eq_cutOrderHom_apply_iff]
  intro i
  have hm' : m + 1 = (A₁.len + 1) + (A₂.len + 1) := by
    have := congrArg (fun X : _root_.SimplexCategory ↦ X.len + 1) hm
    dsimp only [len_mk, tensorObjOf] at this
    omega
  let j' : Fin ((A₁.len + 1) + (A₂.len + 1)) := j.cast hm'
  have hj : j = j'.cast hm'.symm := rfl
  rw [hj, Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    _root_.SimplexCategory.eqToHom_toOrderHom, OrderEmbedding.toOrderHom_coe,
    OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.val_cast, Fin.cast_cast]
  cases j' using Fin.addCases with
  | left a =>
    rw [tensorHomOf_apply_castAdd_val, Fin.val_castAdd]
    exact hleft a i
  | right b =>
    rw [tensorHomOf_apply_natAdd_val, Fin.val_natAdd]
    exact hright b i

private lemma cutOrderHom_inl' (Z W : SimplexCategory) :
    _root_.SimplexCategory.mkHom (cutOrderHom (inl' Z W).toOrderHom) =
      eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) ≫
        tensorHomOf (𝟙 Z) (_root_.SimplexCategory.mkHom
          (OrderHom.const (Fin (W.len + 2)) (0 : Fin 1)) : ⦋W.len + 1⦌ ⟶ ⦋0⦌) ≫
        eqToHom (by ext; dsimp only [tensorObjOf, len_mk]) := by
  refine mkHom_cutOrderHom_eq_tensorHomOf (inl' Z W).toOrderHom _ _ _ _ (fun a i ↦ ?_)
    (fun b i ↦ ?_)
  · simp only [id_toOrderHom, OrderHom.id_coe, id_eq, inl'_eval, Fin.val_cast, Fin.val_castAdd]
  · have hi := i.isLt
    simp only [inl'_eval, Fin.val_cast, Fin.val_castAdd, mkHom, Hom.toOrderHom_mk,
      OrderHom.const_coe_coe, Function.const_apply, Fin.val_zero]
    omega

private lemma cutOrderHom_tensorHomOf_id_left (Z : SimplexCategory)
    {U W : SimplexCategory} (f : U ⟶ W) :
    _root_.SimplexCategory.mkHom (cutOrderHom (tensorHomOf (𝟙 Z) f).toOrderHom) =
      eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) ≫
        tensorHomOf (𝟙 Z) (_root_.SimplexCategory.mkHom (cutOrderHom f.toOrderHom) :
          ⦋W.len + 1⦌ ⟶ ⦋U.len + 1⦌) ≫
        eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) := by
  refine mkHom_cutOrderHom_eq_tensorHomOf (tensorHomOf (𝟙 Z) f).toOrderHom _ _ _ _
    (fun a i ↦ ?_) (fun b i ↦ ?_)
  · let i' : Fin ((Z.len + 1) + (U.len + 1)) := i.cast (Nat.succ_add Z.len (U.len + 1)).symm
    have hi : i = i'.cast (Nat.succ_add Z.len (U.len + 1)) := rfl
    rw [hi, id_toOrderHom, OrderHom.id_coe, id_eq]
    cases i' using Fin.addCases with
    | left k =>
      rw [tensorHomOf_apply_castAdd_val]
      simp only [Fin.val_cast, Fin.val_castAdd, id_toOrderHom, OrderHom.id_coe, id_eq]
    | right k =>
      rw [tensorHomOf_apply_natAdd_val]
      have hk := a.isLt
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
  · let i' : Fin ((Z.len + 1) + (U.len + 1)) := i.cast (Nat.succ_add Z.len (U.len + 1)).symm
    have hi : i = i'.cast (Nat.succ_add Z.len (U.len + 1)) := rfl
    rw [hi]
    cases i' using Fin.addCases with
    | left k =>
      rw [tensorHomOf_apply_castAdd_val]
      have hk := k.isLt
      have hc := (cutOrderHom f.toOrderHom b).isLt
      simp only [Fin.val_cast, Fin.val_castAdd, id_toOrderHom, OrderHom.id_coe, id_eq,
        len_mk] at hk hc ⊢
      omega
    | right k =>
      rw [tensorHomOf_apply_natAdd_val]
      have hgal := castSucc_lt_cutOrderHom_iff f.toOrderHom k b
      rw [Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc] at hgal
      simp only [Fin.val_cast, Fin.val_natAdd, mkHom, Hom.toOrderHom_mk]
      omega

private lemma cutOrderHom_inr' (W Z : SimplexCategory) :
    _root_.SimplexCategory.mkHom (cutOrderHom (inr' W Z).toOrderHom) =
      eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) ≫
        tensorHomOf (_root_.SimplexCategory.mkHom
          (OrderHom.const (Fin (W.len + 2)) (0 : Fin 1)) : ⦋W.len + 1⦌ ⟶ ⦋0⦌) (𝟙 Z) ≫
        eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) := by
  refine mkHom_cutOrderHom_eq_tensorHomOf (inr' W Z).toOrderHom _ _ _ _ (fun b i ↦ ?_)
    (fun a i ↦ ?_)
  · have hb := b.isLt
    simp only [inr'_eval, Fin.val_cast, Fin.val_natAdd, mkHom, Hom.toOrderHom_mk,
      OrderHom.const_coe_coe, Function.const_apply, Fin.val_zero, len_mk] at hb ⊢
    omega
  · simp only [inr'_eval, Fin.val_cast, Fin.val_natAdd, len_mk, id_toOrderHom,
      OrderHom.id_coe, id_eq]
    omega

private lemma cutOrderHom_tensorHomOf_id_right {U W : SimplexCategory} (f : U ⟶ W)
    (Z : SimplexCategory) :
    _root_.SimplexCategory.mkHom (cutOrderHom (tensorHomOf f (𝟙 Z)).toOrderHom) =
      eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) ≫
        tensorHomOf (_root_.SimplexCategory.mkHom (cutOrderHom f.toOrderHom) :
          ⦋W.len + 1⦌ ⟶ ⦋U.len + 1⦌) (𝟙 Z) ≫
        eqToHom (by ext; dsimp only [tensorObjOf, len_mk]; omega) := by
  refine mkHom_cutOrderHom_eq_tensorHomOf (tensorHomOf f (𝟙 Z)).toOrderHom _ _ _ _
    (fun b i ↦ ?_) (fun a i ↦ ?_)
  · let i' : Fin ((U.len + 1) + (Z.len + 1)) := i.cast (Nat.succ_add U.len (Z.len + 1)).symm
    have hi : i = i'.cast (Nat.succ_add U.len (Z.len + 1)) := rfl
    rw [hi]
    cases i' using Fin.addCases with
    | left k =>
      rw [tensorHomOf_apply_castAdd_val]
      have hgal := castSucc_lt_cutOrderHom_iff f.toOrderHom k b
      rw [Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc] at hgal
      simp only [Fin.val_cast, Fin.val_castAdd, mkHom, Hom.toOrderHom_mk]
      omega
    | right k =>
      rw [tensorHomOf_apply_natAdd_val]
      have hc := (cutOrderHom f.toOrderHom b).isLt
      simp only [Fin.val_cast, Fin.val_natAdd, id_toOrderHom, OrderHom.id_coe, id_eq,
        mkHom, Hom.toOrderHom_mk, len_mk] at hc ⊢
      omega
  · let i' : Fin ((U.len + 1) + (Z.len + 1)) := i.cast (Nat.succ_add U.len (Z.len + 1)).symm
    have hi : i = i'.cast (Nat.succ_add U.len (Z.len + 1)) := rfl
    rw [hi, id_toOrderHom, OrderHom.id_coe, id_eq]
    cases i' using Fin.addCases with
    | left k =>
      rw [tensorHomOf_apply_castAdd_val]
      have hk := (f.toOrderHom k).isLt
      simp only [Fin.val_cast, Fin.val_castAdd, len_mk] at hk ⊢
      omega
    | right k =>
      rw [tensorHomOf_apply_natAdd_val]
      simp only [Fin.val_cast, Fin.val_natAdd, len_mk, id_toOrderHom, OrderHom.id_coe, id_eq]
      omega

/-- The cut interval of `A ⊗ X`, viewed in `AugmentedSimplexCategory`, equals
`A ⊗ inclusion.obj (cut.obj (op X)).obj`. -/
lemma inclusion_cut_obj_tensorObj_left (A X : AugmentedSimplexCategory) :
    _root_.AugmentedSimplexCategory.inclusion.obj (cut.obj (op (A ⊗ X))).obj =
      A ⊗ _root_.AugmentedSimplexCategory.inclusion.obj (cut.obj (op X)).obj :=
  eq_of_card_eq (by simp only [card_inclusion_cut_obj, card_tensorObj]; omega)

/-- The cut interval of `X ⊗ B`, viewed in `AugmentedSimplexCategory`, equals
`inclusion.obj (cut.obj (op X)).obj ⊗ B`. -/
lemma inclusion_cut_obj_tensorObj_right (X B : AugmentedSimplexCategory) :
    _root_.AugmentedSimplexCategory.inclusion.obj (cut.obj (op (X ⊗ B))).obj =
      _root_.AugmentedSimplexCategory.inclusion.obj (cut.obj (op X)).obj ⊗ B :=
  eq_of_card_eq (by simp only [card_inclusion_cut_obj, card_tensorObj]; omega)

/-- Cut duality commutes with left monoidal whiskering in `AugmentedSimplexCategory`. -/
theorem inclusion_map_cut_map_whiskerLeft (A : AugmentedSimplexCategory)
    {X Y : AugmentedSimplexCategory} (φ : X ⟶ Y) :
    _root_.AugmentedSimplexCategory.inclusion.map (cut.map (A ◁ φ).op).hom =
      eqToHom (inclusion_cut_obj_tensorObj_left A Y) ≫
      (A ◁ _root_.AugmentedSimplexCategory.inclusion.map (cut.map φ.op).hom) ≫
      eqToHom (inclusion_cut_obj_tensorObj_left A X).symm := by
  cases A with
  | star =>
    apply eq_of_heq
    simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    cases X <;> cases Y
    all_goals first | exact (φ : PEmpty).elim | rfl
  | of Z =>
    cases X with
    | star =>
      cases Y with
      | star =>
        have hφ : φ = 𝟙 WithInitial.star := Subsingleton.elim _ _
        subst hφ
        apply eq_of_heq
        simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, whiskerLeft_id, op_id, cut.map_id,
          WideSubcategory.id_def, inclusion.map_id]
        exact HEq.rfl
      | of W =>
        have hφ : WithInitial.of Z ◁ φ = inl (WithInitial.of Z) (WithInitial.of W) := by
          rw [inl, WithInitial.starInitial.hom_ext φ _]; exact (Category.id_comp _).symm
        have h := congrArg inclusion.map (cutOrderHom_inl' Z W)
        apply eq_of_heq
        refine (heq_of_eq ?_).trans ((heq_of_eq h).trans ?_)
        · rw [cut_map_hom, Quiver.Hom.unop_op]
          exact congrArg (fun k ↦ inclusion.map (_root_.SimplexCategory.mkHom (cutOrderHom k)))
            ((congrArg toOrderHom hφ).trans (toOrderHom_of (inl (.of Z) (.of W))))
        · simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
            heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
          rw [inclusion_map_tensorHomOf,
            Subsingleton.elim (α := ⦋W.len + 1⦌ ⟶ ⦋0⦌) (cut.map φ.op).hom
              (_root_.SimplexCategory.mkHom (OrderHom.const (Fin (W.len + 2)) (0 : Fin 1)))]
          exact heq_of_eq ((congrArg (· ⊗ₘ _) (inclusion.map_id Z)).trans
            (MonoidalCategory.id_tensorHom (WithInitial.of Z) _))
    | of U =>
      cases Y with
      | star => exact (φ : PEmpty).elim
      | of W =>
        have h := congrArg inclusion.map (cutOrderHom_tensorHomOf_id_left Z (WithInitial.down φ))
        apply eq_of_heq
        refine (heq_of_eq ?_).trans ((heq_of_eq h).trans ?_)
        · rw [cut_map_hom, Quiver.Hom.unop_op]
          exact congrArg (fun k ↦ inclusion.map (_root_.SimplexCategory.mkHom (cutOrderHom k)))
            (toOrderHom_of (tensorHomOf (𝟙 Z) (WithInitial.down φ)))
        · simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
            heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
          rw [inclusion_map_tensorHomOf, cut_map_hom_of φ]
          exact heq_of_eq ((congrArg (· ⊗ₘ _) (inclusion.map_id Z)).trans
            (MonoidalCategory.id_tensorHom (WithInitial.of Z) _))

/-- Cut duality commutes with right monoidal whiskering in `AugmentedSimplexCategory`. -/
theorem inclusion_map_cut_map_whiskerRight {X Y : AugmentedSimplexCategory} (φ : X ⟶ Y)
    (B : AugmentedSimplexCategory) :
    _root_.AugmentedSimplexCategory.inclusion.map (cut.map (φ ▷ B).op).hom =
      eqToHom (inclusion_cut_obj_tensorObj_right Y B) ≫
      (_root_.AugmentedSimplexCategory.inclusion.map (cut.map φ.op).hom ▷ B) ≫
      eqToHom (inclusion_cut_obj_tensorObj_right X B).symm := by
  cases B with
  | star =>
    apply eq_of_heq
    simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    cases X <;> cases Y
    all_goals first | exact (φ : PEmpty).elim | rfl
  | of Z =>
    cases X with
    | star =>
      cases Y with
      | star =>
        have hφ : φ = 𝟙 WithInitial.star := Subsingleton.elim _ _
        subst hφ
        apply eq_of_heq
        simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, id_whiskerRight, op_id, cut.map_id,
          WideSubcategory.id_def, inclusion.map_id]
        exact congr_arg_heq (fun A : AugmentedSimplexCategory ↦ 𝟙 A)
          (by simp [MonoidalCategoryStruct.tensorObj, _root_.AugmentedSimplexCategory.tensorObj])
      | of W =>
        have hφ : φ ▷ WithInitial.of Z = inr (WithInitial.of W) (WithInitial.of Z) := by
          rw [inr, WithInitial.starInitial.hom_ext φ _]; exact (Category.id_comp _).symm
        have h := congrArg inclusion.map (cutOrderHom_inr' W Z)
        apply eq_of_heq
        refine (heq_of_eq ?_).trans ((heq_of_eq h).trans ?_)
        · rw [cut_map_hom, Quiver.Hom.unop_op]
          exact congrArg (fun k ↦ inclusion.map (_root_.SimplexCategory.mkHom (cutOrderHom k)))
            ((congrArg toOrderHom hφ).trans (toOrderHom_of (inr (.of W) (.of Z))))
        · simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
            heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
          rw [inclusion_map_tensorHomOf,
            Subsingleton.elim (α := ⦋W.len + 1⦌ ⟶ ⦋0⦌) (cut.map φ.op).hom
              (_root_.SimplexCategory.mkHom (OrderHom.const (Fin (W.len + 2)) (0 : Fin 1)))]
          exact heq_of_eq ((congrArg (_ ⊗ₘ ·) (inclusion.map_id Z)).trans
            (MonoidalCategory.tensorHom_id _ (WithInitial.of Z)))
    | of U =>
      cases Y with
      | star => exact (φ : PEmpty).elim
      | of W =>
        have h := congrArg inclusion.map (cutOrderHom_tensorHomOf_id_right (WithInitial.down φ) Z)
        apply eq_of_heq
        refine (heq_of_eq ?_).trans ((heq_of_eq h).trans ?_)
        · rw [cut_map_hom, Quiver.Hom.unop_op]
          exact congrArg (fun k ↦ inclusion.map (_root_.SimplexCategory.mkHom (cutOrderHom k)))
            (toOrderHom_of (tensorHomOf (WithInitial.down φ) (𝟙 Z)))
        · simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
            heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
          rw [inclusion_map_tensorHomOf, cut_map_hom_of φ]
          exact heq_of_eq ((congrArg (_ ⊗ₘ ·) (inclusion.map_id Z)).trans
            (MonoidalCategory.tensorHom_id _ (WithInitial.of Z)))

/-- Under cut duality, the unique degeneracy `σ 0 : ⦋1⦌ ⟶ ⦋0⦌` becomes the whiskered initial
morphism `ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1)`. -/
theorem inclusion_map_cut_map_σ_zero :
    _root_.AugmentedSimplexCategory.inclusion.map
        (cut.map (_root_.AugmentedSimplexCategory.inclusion.map
          (_root_.SimplexCategory.σ (0 : Fin 1))).op).hom =
      ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) := by
  have h := Functor.congr_hom inclusion_op_comp_cut (_root_.SimplexCategory.σ (0 : Fin 1)).op
  dsimp only [Functor.comp_map] at h
  rw [II.toEndpointPreserving_map_σ_op] at h
  have hcut : (cut.map (_root_.AugmentedSimplexCategory.inclusion.map
      (_root_.SimplexCategory.σ (0 : Fin 1))).op).hom =
      _root_.SimplexCategory.δ (1 : Fin 3) := by
    apply eq_of_heq
    have h' := congrArg (wideSubcategoryInclusion _).map h
    erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h'
    exact ((conj_eqToHom_iff_heq' _ _ _ _).mp h').trans (heq_of_eq (EndpointPreserving.δ_hom 0))
  have hR : ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) =
      inclusion.map (_root_.SimplexCategory.δ (1 : Fin 3)) := by
    have h1 : ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) =
        inclusion.map (tensorHomOf (𝟙 ⦋0⦌) (inr' ⦋0⦌ ⦋0⦌)) := by
      have hinr : WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1 =
          inr (ofCard 1) (ofCard 1) := by
        rw [inr]; exact (Category.id_comp _).symm
      apply eq_of_heq
      refine (congr_arg_heq (fun k ↦ ofCard 1 ◁ k) hinr).trans ?_
      have h2 : inr (ofCard 1) (ofCard 1) = inclusion.map (inr' ⦋0⦌ ⦋0⦌) := rfl
      have h3 : inclusion.map (tensorHomOf (𝟙 ⦋0⦌) (inr' ⦋0⦌ ⦋0⦌)) =
          ofCard 1 ◁ inr (ofCard 1) (ofCard 1) := by
        rw [inclusion_map_tensorHomOf, ← h2]
        exact (congrArg (· ⊗ₘ _) (inclusion.map_id ⦋0⦌)).trans
          (MonoidalCategory.id_tensorHom (ofCard 1) _)
      exact heq_of_eq h3.symm
    rw [h1]
    apply _root_.AugmentedSimplexCategory.hom_ext; ext i : 2
    rw [toOrderHom_inclusion_map, toOrderHom_inclusion_map]
    cases i using Fin.cases with
    | zero => decide
    | succ j =>
      have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      subst hj; decide
  exact (congrArg inclusion.map hcut).trans hR.symm

end TauCeti.AugmentedSimplexCategory
