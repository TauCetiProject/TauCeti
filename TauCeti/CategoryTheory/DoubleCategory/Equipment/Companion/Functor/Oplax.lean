/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.CommSq
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax

/-!
# Preservation of companions and conjoints by normal oplax double functors

Normal oplax double functors preserve companions and conjoints of tight arrows: given a companion
`C` of `f : a ⟶ b` and a normal oplax double functor `F`, the loose arrow `F.mapLoose C.loose`
carries a companion `F.mapCompanion C` of `F.map f` whose unit and counit are obtained by composing
`F.mapCell C.unit` and `F.mapCell C.counit` with `(F.mapUnitIso a).inv` and `F.mapUnit b`, and
dually for conjoints.

Preservation commutes with canonical comparisons `uniqueUpToIso`, `cellOfCommSq`, compositors,
tight frame casts, identities, and composition of normal oplax double functors.

## Main declarations

* `TauCeti.OplaxDoubleFunctor.mapCompanion` and `TauCeti.OplaxDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints by normal oplax double functors, compatible with
  `uniqueUpToIso` (`mapGlobular_companionUniqueUpToIso_hom`,
  `mapGlobular_conjointUniqueUpToIso_hom`), `cellOfCommSq` (`mapCell_companionCellOfCommSq`,
  `mapCell_conjointCellOfCommSq`), compositor comparisons
  (`mapComp_companion_eq_uniqueUpToIso_hom`, `mapComp_conjoint_eq_uniqueUpToIso_hom`), tight frame
  casts, identity (`id_mapCompanion`, `id_mapConjoint`), and composition (`comp_mapCompanion`,
  `comp_mapConjoint`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (discussion following Example 6.4).
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace OplaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapUnit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b x y : D} {m : Loose x y} {f : a ⟶ b}
    {f₁ : a ⟶ x} {g₁ : a ⟶ y} {f₂ : x ⟶ b} {g₂ : y ⟶ b}
    (u : Cell (looseId a) m f₁ g₁) (c : Cell m (looseId b) f₂ g₂)
    {hf : f₁ ≫ f₂ = f} {hg : g₁ ≫ g₂ = f} (huc : vcomp u c hf hg = unitCell f)
    {f₁' : F.obj a ⟶ F.obj x} {g₁' : F.obj a ⟶ F.obj y}
    {f₂' : F.obj x ⟶ F.obj b} {g₂' : F.obj y ⟶ F.obj b}
    (hf₁ : 𝟙 (F.obj a) ≫ F.map f₁ = f₁') (hg₁ : 𝟙 (F.obj a) ≫ F.map g₁ = g₁')
    (hf₂ : F.map f₂ ≫ 𝟙 (F.obj b) = f₂') (hg₂ : F.map g₂ ≫ 𝟙 (F.obj b) = g₂')
    (hf' : f₁' ≫ f₂' = F.map f) (hg' : g₁' ≫ g₂' = F.map f) :
    vcomp (vcomp (F.mapUnitIso a).inv (F.mapCell u) hf₁ hg₁)
      (vcomp (F.mapCell c) (F.mapUnit b) hf₂ hg₂) hf' hg' = unitCell (F.map f) := by
  have hf₁' : F.map f₁ = f₁' := by simpa only [Category.id_comp] using hf₁
  have hg₁' : F.map g₁ = g₁' := by simpa only [Category.id_comp] using hg₁
  have hf₂' : F.map f₂ = f₂' := by simpa only [Category.comp_id] using hf₂
  have hg₂' : F.map g₂ = g₂' := by simpa only [Category.comp_id] using hg₂
  subst hf₁' hg₁' hf₂' hg₂'
  -- Reassociate, collapse `u ≫ c`, apply `mapUnit_naturality`, and cancel `mapUnitIso`.
  rw [globular_vcomp_vcomp (F.mapUnitIso a).inv (F.mapCell u) _
      (by rw [← F.map_comp, hf]) (by rw [← F.map_comp, hg]),
    ← vcomp_vcomp_globular (F.mapCell u) (F.mapCell c) (F.mapUnit b)
      (by rw [← F.map_comp, hf]) (by rw [← F.map_comp, hg]),
    ← F.mapCell_vcomp u c hf hg, huc, F.mapUnit_naturality f,
    ← globular_vcomp_vcomp (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f)),
    ← F.mapUnitIso_hom a, CellIso.inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapGlobular_sandwich_eq_cellId (F : OplaxDoubleFunctor D E)
    {x y y' z : D} {m : Loose x z}
    {p₁ : Loose x y} {p₂ : Loose y z} {q₁ : Loose x y'} {q₂ : Loose y' z}
    {rL rR : Loose (F.obj x) (F.obj z)} {g : y ⟶ y'}
    {f' : F.obj x ⟶ F.obj x} {g' : F.obj z ⟶ F.obj z}
    (uL : Globular m (p₁ ⊙ p₂)) (uR : Globular (q₁ ⊙ q₂) m)
    (uLF : Globular (F.mapLoose m) rL) (wL : Globular rL (F.mapLoose p₁ ⊙ F.mapLoose p₂))
    (wR : Globular (F.mapLoose q₁ ⊙ F.mapLoose q₂) rR) (uRF : Globular rR (F.mapLoose m))
    (α : Cell p₁ q₁ (𝟙 x) g) (β : Cell p₂ q₂ g (𝟙 z))
    (hf₂ : F.map (𝟙 x) ≫ 𝟙 (F.obj x) = f') (hg₂ : F.map (𝟙 z) ≫ 𝟙 (F.obj z) = g')
    (hf₁ : 𝟙 (F.obj x) ≫ f' = 𝟙 (F.obj x)) (hg₁ : 𝟙 (F.obj z) ≫ g' = 𝟙 (F.obj z))
    (hL : Globular.comp uLF wL = Globular.comp (F.mapGlobular uL) (F.mapComp p₁ p₂))
    (hR : Globular.comp (F.mapComp q₁ q₂) (Globular.comp wR uRF) = F.mapGlobular uR)
    (htri : Globular.comp (Globular.comp uL (hcomp α β)) uR = cellId m) :
    vcomp
      (vcomp uLF
        (vcomp wL (vcomp (hcomp (F.mapCell α) (F.mapCell β)) wR hf₂ hg₂) hf₁ hg₁)
        (Category.id_comp _) (Category.id_comp _))
      uRF (Category.id_comp _) (Category.id_comp _) = cellId (F.mapLoose m) := by
  set H : Globular (F.mapLoose p₁ ⊙ F.mapLoose p₂) (F.mapLoose q₁ ⊙ F.mapLoose q₂) :=
    (hcomp (F.mapCell α) (F.mapCell β)).cast (F.map_id x) (F.map_id z)
  have hcast :
      vcomp wL (vcomp (hcomp (F.mapCell α) (F.mapCell β)) wR hf₂ hg₂) hf₁ hg₁ =
        Globular.comp wL (Globular.comp H wR) := by
    have hf' : f' = 𝟙 (F.obj x) := by simpa only [Category.id_comp] using hf₁
    have hg' : g' = 𝟙 (F.obj z) := by simpa only [Category.id_comp] using hg₁
    subst hf' hg'
    have hH : hcomp (F.mapCell α) (F.mapCell β) = H.cast (F.map_id x).symm (F.map_id z).symm := by
      simp [H]
    rw [hH, PseudoDoubleCategory.vcomp_cast_left, ← Globular.comp_def, ← Globular.comp_def]
  have hnat :
      Globular.comp (F.mapComp p₁ p₂) H =
        Globular.comp (F.mapGlobular (hcomp α β)) (F.mapComp q₁ q₂) := by
    have h := congrArg (Cell.cast · (F.map_id x) (F.map_id z)) (F.mapComp_naturality α β).symm
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      F.mapCell_globular (hcomp α β), PseudoDoubleCategory.vcomp_cast_left] at h
    simpa only [H, Globular.comp_def, PseudoDoubleCategory.vcomp_cast_right] using h
  -- Express as `Globular.comp`, absorb `uLF`/`wL` via `hL`, slide `mapComp` right via `hnat`,
  -- absorb `wR`/`uRF` via `hR`, and collapse via `htri`.
  rw [hcast, ← Globular.comp_def uLF, ← Globular.comp_def (Globular.comp uLF _),
    ← Globular.comp_assoc uLF, hL,
    Globular.comp_assoc (F.mapGlobular uL) (F.mapComp p₁ p₂),
    ← Globular.comp_assoc (F.mapComp p₁ p₂) H, hnat,
    Globular.comp_assoc (F.mapGlobular (hcomp α β)) (F.mapComp q₁ q₂),
    Globular.comp_assoc (F.mapGlobular uL),
    Globular.comp_assoc (F.mapGlobular (hcomp α β)),
    Globular.comp_assoc (F.mapComp q₁ q₂), hR,
    ← F.mapGlobular_comp, ← F.mapGlobular_comp, ← Globular.comp_assoc, htri,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal oplax double functor sends a companion of `f` to a companion of `F.map f`.
Exposed so `loose` computes to `F.mapLoose C.loose` in downstream signatures. -/
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by
    exact mapUnit_vcomp_counit F C.unit C.counit C.unit_vcomp_counit _ _ _ _ _ _
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    rw [PseudoDoubleCategory.hcomp_globular_vcomp_vcomp_globular]
    exact mapGlobular_sandwich_eq_cellId F (leftUnitorInv C.loose) (rightUnitor C.loose)
      (leftUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
      (rightUnitor (F.mapLoose C.loose)) C.unit C.counit _ _ _ _
      (F.mapUnitIso_inv_left C.loose) (F.mapUnit_right C.loose)
      (by simpa only [Globular.comp_def] using
        C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor)

@[simp] theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := rfl

@[simp] theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit = vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := rfl

@[simp] theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit = vcomp (F.mapCell C.counit) (F.mapUnit b)
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) := rfl

@[simp] theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by subst h; simp

/-- Preserving companions commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapGlobular_companionUniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, C₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal oplax double functor maps `Companion.cellOfCommSq` to the canonical cell between
preserved companions for the mapped commutative square. -/
theorem mapCell_companionCellOfCommSq (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Companion.cellOfCommSq C₁ C₂ sq) =
      Companion.cellOfCommSq (F.mapCompanion C₁) (F.mapCompanion C₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ _ ?_
  dsimp only [mapCompanion]
  calc vcomp (vcomp (F.mapUnitIso a₁).inv (F.mapCell C₁.unit)
          ((Category.id_comp _).trans (F.map_id a₁)) (Category.id_comp _))
        (F.mapCell (Companion.cellOfCommSq C₁ C₂ sq)) (Category.id_comp (F.map h))
        (by rw [← F.map_comp, sq, F.map_comp])
      = vcomp (F.mapUnitIso a₁).inv (F.mapCell (vcomp C₁.unit (Companion.cellOfCommSq C₁ C₂ sq)
          (Category.id_comp h) sq)) (Category.id_comp (F.map h))
          ((Category.id_comp _).trans (F.map_comp h f₂)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell C₁.unit)
              (F.mapCell (Companion.cellOfCommSq C₁ C₂ sq))
              (hf₁₂ := (Category.id_comp _).trans (F.map_id a₁)) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp h)))
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map sq))
              (hf := Category.id_comp (F.map h)) (hg := by rw [← F.map_comp, sq, F.map_comp])
              (hf' := Category.id_comp (F.map h))
              (hg' := (Category.id_comp _).trans (F.map_comp h f₂)),
            ← F.mapCell_vcomp C₁.unit (Companion.cellOfCommSq C₁ C₂ sq)
              (Category.id_comp h) sq]
    _ = vcomp (unitCell (F.map h))
          (vcomp (F.mapUnitIso a₂).inv (F.mapCell C₂.unit)
            ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _))
          (Category.comp_id (F.map h)) rfl := by
          rw [Companion.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl,
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell (unitCell h))
              (F.mapCell C₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hg₂₃ := (F.map_comp _ _).symm)
              (hf := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hg := rfl)
              (hf' := Category.id_comp (F.map h))
              (hg' := (Category.id_comp _).trans (F.map_comp h f₂)),
            ← F.mapUnitIso_inv_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnitIso a₂).inv
              (F.mapCell C₂.unit) (Category.comp_id _) (Category.comp_id _)
              ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _)]

/-- The identity oplax double functor preserves companions strictly. -/
@[simp] theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (OplaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_counit rfl ?_
  rw [mapCompanion_counit]
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.vcomp_id C.counit)

/-- Preserving companions along a composite of normal oplax double functors agrees with preserving
them in two steps. -/
@[simp] theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  rw [mapCompanion_counit, mapCompanion_counit, mapCompanion_counit]
  exact F.comp_mapCell_vcomp_comp_mapUnit G C.counit _ _ _ _

private theorem mapComp_vcomp_hcomp_mapCell_vcomp (F : OplaxDoubleFunctor D E)
    {a b c a' b' c' : D} {m₁ : Loose a b} {m₂ : Loose b c}
    {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    {q₁ : Loose (F.obj a') (F.obj b')} {q₂ : Loose (F.obj b') (F.obj c')}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {f' : F.obj a ⟶ F.obj a'} {g' : F.obj b ⟶ F.obj b'} {h' : F.obj c ⟶ F.obj c'}
    {f'' : F.obj a ⟶ F.obj a'} {h'' : F.obj c ⟶ F.obj c'}
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h)
    (γ₁ : Globular (F.mapLoose n₁) q₁) (γ₂ : Globular (F.mapLoose n₂) q₂)
    (hf : F.map f ≫ 𝟙 (F.obj a') = f') (hg : F.map g ≫ 𝟙 (F.obj b') = g')
    (hh : F.map h ≫ 𝟙 (F.obj c') = h')
    (hf₀ : 𝟙 (F.obj a) ≫ f' = f'') (hh₀ : 𝟙 (F.obj c) ≫ h' = h'') :
    vcomp (F.mapComp m₁ m₂)
        (hcomp (vcomp (F.mapCell α) γ₁ hf hg) (vcomp (F.mapCell β) γ₂ hg hh)) hf₀ hh₀ =
      vcomp
        (vcomp (F.mapCell (hcomp α β)) (F.mapComp n₁ n₂)
          (hf.trans ((Category.id_comp _).symm.trans hf₀))
          (hh.trans ((Category.id_comp _).symm.trans hh₀)))
        (hcomp γ₁ γ₂) (Category.comp_id _) (Category.comp_id _) := by
  have hf'' : f' = f'' := by simpa only [Category.id_comp] using hf₀
  have hh'' : h' = h'' := by simpa only [Category.id_comp] using hh₀
  have hf' : F.map f = f' := by simpa only [Category.comp_id] using hf
  have hg' : F.map g = g' := by simpa only [Category.comp_id] using hg
  have hh' : F.map h = h' := by simpa only [Category.comp_id] using hh
  subst hf'' hh'' hf' hg' hh'
  rw [PseudoDoubleCategory.interchange (F.mapCell α) γ₁ (F.mapCell β) γ₂
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp m₁ m₂) (hcomp (F.mapCell α) (F.mapCell β))
      (hcomp γ₁ γ₂) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    ← F.mapComp_naturality α β,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp α β)) (F.mapComp n₁ n₂) (hcomp γ₁ γ₂)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]

/-- For companions `C : Companion f` and `G : Companion g`, the compositor
`F.mapComp C.loose G.loose` equals the forward cell of the canonical comparison isomorphism from
`(F.mapCompanion (C.comp G)).cast (F.map_comp f g)` to
`(F.mapCompanion C).comp (F.mapCompanion G)`. -/
theorem mapComp_companion_eq_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Companion f) (G : Companion g) :
    F.mapComp C.loose G.loose =
      (((F.mapCompanion (C.comp G)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapCompanion C).comp (F.mapCompanion G))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit
    ((F.mapCompanion (C.comp G)).cast (F.map_comp f g))
    ((F.mapCompanion C).comp (F.mapCompanion G)) (F.mapComp C.loose G.loose) ?_
  have hid : cellId (F.mapLoose G.loose) =
      vcomp (F.mapCell (cellId G.loose)) (cellId (F.mapLoose G.loose))
        ((Category.comp_id _).trans (F.map_id b)) ((Category.comp_id _).trans (F.map_id c)) := by
    rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_id]
  have hslide := mapComp_vcomp_hcomp_mapCell_vcomp F
    C.counit (cellId G.loose) (F.mapUnit b) (cellId (F.mapLoose G.loose))
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
    ((Category.comp_id _).trans (F.map_id c)) (Category.id_comp _) (Category.id_comp _)
  rw [← hid, ← Globular.whiskerRight_def] at hslide
  -- Reassociate, slide `F.mapComp` right via `hslide`, absorb `leftUnitor` via `mapUnit_left`,
  -- then collapse the remaining `F.mapCell` factors.
  rw [Companion.cast_counit, mapCompanion_counit, Companion.comp_counit]
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapComp C.loose G.loose) _
      (vcomp (F.mapCell G.counit) (F.mapUnit c) _ _)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := rfl) (hg₂₃ := Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C.loose G.loose) _
      (leftUnitor (F.mapLoose G.loose))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    hslide,
    vcomp_vcomp_globular (vcomp (F.mapCell (hcomp C.counit (cellId G.loose)))
      (F.mapComp (looseId b) G.loose) _ _),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp C.counit (cellId G.loose)))
      (F.mapComp (looseId b) G.loose) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := (Category.comp_id _).trans (F.map_id c))
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← Globular.comp_def, ← Globular.comp_def, F.mapUnit_left G.loose,
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.cast_mapCell_vcomp (hcomp C.counit (cellId G.loose)) (leftUnitor G.loose)
      (Category.comp_id _) (Category.comp_id _) rfl (F.map_id c),
    PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc _ (F.mapCell G.counit) (F.mapUnit c)
      (hf₁₂ := (F.map_comp _ _).symm)
      (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id _)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (F.map_id c)),
    ← F.cast_mapCell_vcomp (vcomp (hcomp C.counit (cellId G.loose)) (leftUnitor G.loose) _ _)
      G.counit rfl (Category.comp_id _) rfl rfl,
    Cell.cast_rfl, PseudoDoubleCategory.cast_vcomp]

/-- A normal oplax double functor sends a conjoint of `f` to a conjoint of `F.map f`.
Exposed so `loose` computes to `F.mapLoose G.loose` in downstream signatures. -/
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnit b)
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by
    exact mapUnit_vcomp_counit F G.unit G.counit G.unit_vcomp_counit _ _ _ _ _ _
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    rw [PseudoDoubleCategory.hcomp_vcomp_globular_globular_vcomp]
    exact mapGlobular_sandwich_eq_cellId F (rightUnitorInv G.loose) (leftUnitor G.loose)
      (rightUnitorInv (F.mapLoose G.loose))
      (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnitIso a).inv)
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose G.loose))
      (leftUnitor (F.mapLoose G.loose)) G.counit G.unit _ _ _ _
      (F.mapUnitIso_inv_right G.loose) (F.mapUnit_left G.loose)
      (by simpa only [Globular.comp_def] using
        G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor)

@[simp] theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := rfl

@[simp] theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit = vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := rfl

@[simp] theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit = vcomp (F.mapCell G.counit) (F.mapUnit b)
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) := rfl

@[simp] theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by subst h; simp

/-- Preserving conjoints commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapGlobular_conjointUniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, G₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal oplax double functor maps `Conjoint.cellOfCommSq` to the canonical cell between
preserved conjoints for the mapped commutative square. -/
theorem mapCell_conjointCellOfCommSq (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq) =
      Conjoint.cellOfCommSq (F.mapConjoint G₁) (F.mapConjoint G₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ _ ?_
  dsimp only [mapConjoint]
  calc vcomp (vcomp (F.mapUnitIso a₁).inv (F.mapCell G₁.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₁)))
        (F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq))
        (by rw [← F.map_comp, sq, F.map_comp]) (Category.id_comp (F.map h))
      = vcomp (F.mapUnitIso a₁).inv (F.mapCell (vcomp G₁.unit (Conjoint.cellOfCommSq G₁ G₂ sq)
          sq (Category.id_comp h))) ((Category.id_comp _).trans (F.map_comp h f₂))
          (Category.id_comp (F.map h)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell G₁.unit)
              (F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq))
              (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a₁))
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map sq))
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp h)))
              (hf := by rw [← F.map_comp, sq, F.map_comp]) (hg := Category.id_comp (F.map h))
              (hf' := (Category.id_comp _).trans (F.map_comp h f₂))
              (hg' := Category.id_comp (F.map h)),
            ← F.mapCell_vcomp G₁.unit (Conjoint.cellOfCommSq G₁ G₂ sq)
              sq (Category.id_comp h)]
    _ = vcomp (unitCell (F.map h))
          (vcomp (F.mapUnitIso a₂).inv (F.mapCell G₂.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂)))
          rfl (Category.comp_id (F.map h)) := by
          rw [Conjoint.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) G₂.unit rfl (Category.comp_id h),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a₁).inv (F.mapCell (unitCell h))
              (F.mapCell G₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm)
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hf := rfl)
              (hg := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hf' := (Category.id_comp _).trans (F.map_comp h f₂))
              (hg' := Category.id_comp (F.map h)),
            ← F.mapUnitIso_inv_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnitIso a₂).inv
              (F.mapCell G₂.unit) (Category.comp_id _) (Category.comp_id _)
              (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂))]

/-- The identity oplax double functor preserves conjoints strictly. -/
@[simp] theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (OplaxDoubleFunctor.id D).mapConjoint G = G := by
  refine Conjoint.ext_of_counit rfl ?_
  rw [mapConjoint_counit]
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.vcomp_id G.counit)

/-- Preserving conjoints along a composite of normal oplax double functors agrees with preserving
them in two steps. -/
@[simp] theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  rw [mapConjoint_counit, mapConjoint_counit, mapConjoint_counit]
  exact F.comp_mapCell_vcomp_comp_mapUnit G C.counit _ _ _ _

/-- For conjoints `C : Conjoint f` and `G : Conjoint g`, the compositor `F.mapComp G.loose C.loose`
equals the forward cell of the canonical comparison isomorphism from
`(F.mapConjoint (C.comp G)).cast (F.map_comp f g)` to `(F.mapConjoint C).comp (F.mapConjoint G)`.
-/
theorem mapComp_conjoint_eq_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Conjoint f) (G : Conjoint g) :
    F.mapComp G.loose C.loose =
      (((F.mapConjoint (C.comp G)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapConjoint C).comp (F.mapConjoint G))).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit
    ((F.mapConjoint (C.comp G)).cast (F.map_comp f g))
    ((F.mapConjoint C).comp (F.mapConjoint G)) (F.mapComp G.loose C.loose) ?_
  have hid : cellId (F.mapLoose G.loose) =
      vcomp (F.mapCell (cellId G.loose)) (cellId (F.mapLoose G.loose))
        ((Category.comp_id _).trans (F.map_id c)) ((Category.comp_id _).trans (F.map_id b)) := by
    rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_id]
  have hslide := mapComp_vcomp_hcomp_mapCell_vcomp F
    (cellId G.loose) C.counit (cellId (F.mapLoose G.loose)) (F.mapUnit b)
    ((Category.comp_id _).trans (F.map_id c)) ((Category.comp_id _).trans (F.map_id b))
    (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  rw [← hid, ← Globular.whiskerLeft_def] at hslide
  -- Reassociate, slide `F.mapComp` right via `hslide`, absorb `rightUnitor` via `mapUnit_right`,
  -- then collapse the remaining `F.mapCell` factors.
  rw [Conjoint.cast_counit, mapConjoint_counit, Conjoint.comp_counit]
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapComp G.loose C.loose) _
      (vcomp (F.mapCell G.counit) (F.mapUnit c) _ _)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := rfl),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp G.loose C.loose) _
      (rightUnitor (F.mapLoose G.loose))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    hslide,
    vcomp_vcomp_globular (vcomp (F.mapCell (hcomp (cellId G.loose) C.counit))
      (F.mapComp G.loose (looseId b)) _ _),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp (cellId G.loose) C.counit))
      (F.mapComp G.loose (looseId b)) _
      (hf₁₂ := (Category.comp_id _).trans (F.map_id c)) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← Globular.comp_def, ← Globular.comp_def, F.mapUnit_right G.loose,
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.cast_mapCell_vcomp (hcomp (cellId G.loose) C.counit) (rightUnitor G.loose)
      (Category.comp_id _) (Category.comp_id _) (F.map_id c) rfl,
    PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc _ (F.mapCell G.counit) (F.mapUnit c)
      (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id _)))
      (hg₁₂ := (F.map_comp _ _).symm)
      (hf₂₃ := (Category.comp_id _).trans (F.map_id c)) (hg₂₃ := Category.comp_id _),
    ← F.cast_mapCell_vcomp (vcomp (hcomp (cellId G.loose) C.counit) (rightUnitor G.loose) _ _)
      G.counit (Category.comp_id _) rfl rfl rfl,
    Cell.cast_rfl, PseudoDoubleCategory.cast_vcomp]

end

end OplaxDoubleFunctor

end TauCeti
