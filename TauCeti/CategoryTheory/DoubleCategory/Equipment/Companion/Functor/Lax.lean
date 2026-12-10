/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.CommSq
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Preservation of companions and conjoints by normal lax double functors

Normal lax double functors preserve companions and conjoints of tight arrows: given a companion
`C` of `f : a ⟶ b` and a normal lax double functor `F`, the loose arrow `F.mapLoose C.loose`
carries a companion `F.mapCompanion C` of `F.map f` whose unit and counit are obtained by composing
`F.mapCell C.unit` and `F.mapCell C.counit` with `F.mapUnit a` and `(F.mapUnitIso b).inv`, and
dually for conjoints.

Preservation commutes with canonical comparisons `uniqueUpToIso`, `cellOfCommSq`, compositors,
tight frame casts, identities, and composition of normal lax double functors.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`: preservation
  of companions and conjoints by normal lax double functors, compatible with `uniqueUpToIso`
  (`mapGlobular_companionUniqueUpToIso_hom`, `mapGlobular_conjointUniqueUpToIso_hom`),
  `cellOfCommSq` (`mapCell_companionCellOfCommSq`, `mapCell_conjointCellOfCommSq`), compositor
  comparisons (`mapComp_companion_eq_uniqueUpToIso_hom`, `mapComp_conjoint_eq_uniqueUpToIso_hom`),
  tight frame casts, identity (`id_mapCompanion`, `id_mapConjoint`), and composition
  (`comp_mapCompanion`, `comp_mapConjoint`).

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

namespace LaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapUnit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b x y : D} {m : Loose x y} {f : a ⟶ b}
    {f₁ : a ⟶ x} {g₁ : a ⟶ y} {f₂ : x ⟶ b} {g₂ : y ⟶ b}
    (u : Cell (looseId a) m f₁ g₁) (c : Cell m (looseId b) f₂ g₂)
    {hf : f₁ ≫ f₂ = f} {hg : g₁ ≫ g₂ = f} (huc : vcomp u c hf hg = unitCell f)
    {f₁' : F.obj a ⟶ F.obj x} {g₁' : F.obj a ⟶ F.obj y}
    {f₂' : F.obj x ⟶ F.obj b} {g₂' : F.obj y ⟶ F.obj b}
    (hf₁ : 𝟙 (F.obj a) ≫ F.map f₁ = f₁') (hg₁ : 𝟙 (F.obj a) ≫ F.map g₁ = g₁')
    (hf₂ : F.map f₂ ≫ 𝟙 (F.obj b) = f₂') (hg₂ : F.map g₂ ≫ 𝟙 (F.obj b) = g₂')
    (hf' : f₁' ≫ f₂' = F.map f) (hg' : g₁' ≫ g₂' = F.map f) :
    vcomp (vcomp (F.mapUnit a) (F.mapCell u) hf₁ hg₁)
      (vcomp (F.mapCell c) (F.mapUnitIso b).inv hf₂ hg₂) hf' hg' = unitCell (F.map f) := by
  have hf₁' : F.map f₁ = f₁' := by simpa only [Category.id_comp] using hf₁
  have hg₁' : F.map g₁ = g₁' := by simpa only [Category.id_comp] using hg₁
  have hf₂' : F.map f₂ = f₂' := by simpa only [Category.comp_id] using hf₂
  have hg₂' : F.map g₂ = g₂' := by simpa only [Category.comp_id] using hg₂
  subst hf₁' hg₁' hf₂' hg₂'
  -- Reassociate, collapse `u ≫ c`, apply `mapUnit_naturality`, and cancel `mapUnitIso`.
  rw [globular_vcomp_vcomp (F.mapUnit a) (F.mapCell u) _
      (by rw [← F.map_comp, hf]) (by rw [← F.map_comp, hg]),
    ← vcomp_vcomp_globular (F.mapCell u) (F.mapCell c) (F.mapUnitIso b).inv
      (by rw [← F.map_comp, hf]) (by rw [← F.map_comp, hg]),
    ← F.mapCell_vcomp u c hf hg, huc,
    ← vcomp_vcomp_globular (F.mapUnit a) (F.mapCell (unitCell f)) (F.mapUnitIso b).inv
      (Category.id_comp _) (Category.id_comp _),
    ← F.mapUnit_naturality f,
    vcomp_globular_vcomp (unitCell (F.map f)) (F.mapUnit b) (F.mapUnitIso b).inv,
    ← F.mapUnitIso_hom b, CellIso.hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapGlobular_sandwich_eq_cellId (F : LaxDoubleFunctor D E)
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
    (hL : Globular.comp uLF (Globular.comp wL (F.mapComp p₁ p₂)) = F.mapGlobular uL)
    (hR : Globular.comp wR uRF = Globular.comp (F.mapComp q₁ q₂) (F.mapGlobular uR))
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
      Globular.comp H (F.mapComp q₁ q₂) =
        Globular.comp (F.mapComp p₁ p₂) (F.mapGlobular (hcomp α β)) := by
    have h := congrArg (Cell.cast · (F.map_id x) (F.map_id z)) (F.mapComp_naturality α β)
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      F.mapCell_globular (hcomp α β), PseudoDoubleCategory.vcomp_cast_right] at h
    simpa only [H, Globular.comp_def, PseudoDoubleCategory.vcomp_cast_left] using h
  -- Express as `Globular.comp`, absorb `uRF`/`wR` via `hR`, slide `mapComp` left via `hnat`,
  -- absorb `uLF`/`wL` via `hL`, and collapse via `htri`.
  rw [hcast, ← Globular.comp_def uLF, ← Globular.comp_def (Globular.comp uLF _),
    Globular.comp_assoc, Globular.comp_assoc, Globular.comp_assoc, hR,
    ← Globular.comp_assoc H, hnat, Globular.comp_assoc (F.mapComp p₁ p₂),
    ← F.mapGlobular_comp, ← Globular.comp_assoc wL, ← Globular.comp_assoc uLF, hL,
    ← F.mapGlobular_comp, ← Globular.comp_assoc, htri,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal lax double functor sends a companion of `f` to a companion of `F.map f`.
Exposed so `loose` computes to `F.mapLoose C.loose` in downstream signatures. -/
@[expose] noncomputable def mapCompanion (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by
    exact mapUnit_vcomp_counit F C.unit C.counit C.unit_vcomp_counit _ _ _ _ _ _
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    rw [PseudoDoubleCategory.hcomp_globular_vcomp_vcomp_globular]
    exact mapGlobular_sandwich_eq_cellId F (leftUnitorInv C.loose) (rightUnitor C.loose)
      (leftUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso b).inv)
      (rightUnitor (F.mapLoose C.loose)) C.unit C.counit _ _ _ _
      (F.mapUnit_left_inv C.loose) (F.mapUnitIso_inv_right C.loose)
      (by simpa only [Globular.comp_def] using
        C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor)

@[simp] theorem mapCompanion_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := rfl

@[simp] theorem mapCompanion_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit = vcomp (F.mapUnit a) (F.mapCell C.unit)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := rfl

@[simp] theorem mapCompanion_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit = vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) := rfl

@[simp] theorem mapCompanion_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by subst h; simp

/-- Preserving companions commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapGlobular_companionUniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, C₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal lax double functor maps `Companion.cellOfCommSq` to the canonical cell between
preserved companions for the mapped commutative square. -/
theorem mapCell_companionCellOfCommSq (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Companion.cellOfCommSq C₁ C₂ sq) =
      Companion.cellOfCommSq (F.mapCompanion C₁) (F.mapCompanion C₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ _ ?_
  dsimp only [mapCompanion]
  calc vcomp (vcomp (F.mapUnit a₁) (F.mapCell C₁.unit)
          ((Category.id_comp _).trans (F.map_id a₁)) (Category.id_comp _))
        (F.mapCell (Companion.cellOfCommSq C₁ C₂ sq)) (Category.id_comp (F.map h))
        (by rw [← F.map_comp, sq, F.map_comp])
      = vcomp (F.mapUnit a₁) (F.mapCell (vcomp C₁.unit (Companion.cellOfCommSq C₁ C₂ sq)
          (Category.id_comp h) sq)) (Category.id_comp (F.map h))
          ((Category.id_comp _).trans (F.map_comp h f₂)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell C₁.unit)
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
          (vcomp (F.mapUnit a₂) (F.mapCell C₂.unit)
            ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _))
          (Category.comp_id (F.map h)) rfl := by
          rw [Companion.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl,
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell (unitCell h))
              (F.mapCell C₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hg₂₃ := (F.map_comp _ _).symm)
              (hf := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hg := rfl)
              (hf' := Category.id_comp (F.map h))
              (hg' := (Category.id_comp _).trans (F.map_comp h f₂)),
            ← F.mapUnit_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnit a₂)
              (F.mapCell C₂.unit) (Category.comp_id _) (Category.comp_id _)
              ((Category.id_comp _).trans (F.map_id a₂)) (Category.id_comp _)]

/-- The identity lax double functor preserves companions strictly. -/
@[simp] theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (LaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_unit rfl ?_
  rw [mapCompanion_unit]
  dsimp only [LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.id_vcomp C.unit)

/-- Preserving companions along a composite of normal lax double functors agrees with preserving
them in two steps. -/
@[simp] theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  rw [mapCompanion_unit, mapCompanion_unit, mapCompanion_unit]
  exact F.comp_mapUnit_vcomp_comp_mapCell G C.unit _ _ _ _

private theorem hcomp_vcomp_mapCell_vcomp_mapComp (F : LaxDoubleFunctor D E)
    {a b c a' b' c' : D} {m₁ : Loose a b} {m₂ : Loose b c}
    {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    {p₁ : Loose (F.obj a) (F.obj b)} {p₂ : Loose (F.obj b) (F.obj c)}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {f' : F.obj a ⟶ F.obj a'} {g' : F.obj b ⟶ F.obj b'} {h' : F.obj c ⟶ F.obj c'}
    {f'' : F.obj a ⟶ F.obj a'} {h'' : F.obj c ⟶ F.obj c'}
    (γ₁ : Globular p₁ (F.mapLoose m₁)) (γ₂ : Globular p₂ (F.mapLoose m₂))
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h)
    (hf : 𝟙 (F.obj a) ≫ F.map f = f') (hg : 𝟙 (F.obj b) ≫ F.map g = g')
    (hh : 𝟙 (F.obj c) ≫ F.map h = h')
    (hf₀ : f' ≫ 𝟙 (F.obj a') = f'') (hh₀ : h' ≫ 𝟙 (F.obj c') = h'') :
    vcomp (hcomp (vcomp γ₁ (F.mapCell α) hf hg) (vcomp γ₂ (F.mapCell β) hg hh))
        (F.mapComp n₁ n₂) hf₀ hh₀ =
      vcomp (hcomp γ₁ γ₂)
        (vcomp (F.mapComp m₁ m₂) (F.mapCell (hcomp α β))
          (hf.trans ((Category.comp_id _).symm.trans hf₀))
          (hh.trans ((Category.comp_id _).symm.trans hh₀)))
        (Category.id_comp _) (Category.id_comp _) := by
  have hf' : F.map f = f' := by simpa only [Category.id_comp] using hf
  have hg' : F.map g = g' := by simpa only [Category.id_comp] using hg
  have hh' : F.map h = h' := by simpa only [Category.id_comp] using hh
  have hf'' : f' = f'' := by simpa only [Category.comp_id] using hf₀
  have hh'' : h' = h'' := by simpa only [Category.comp_id] using hh₀
  subst hf'' hh'' hf' hg' hh'
  rw [PseudoDoubleCategory.interchange γ₁ (F.mapCell α) γ₂ (F.mapCell β)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc (hcomp γ₁ γ₂) (hcomp (F.mapCell α) (F.mapCell β))
      (F.mapComp n₁ n₂) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    F.mapComp_naturality α β]

/-- For companions `C : Companion f` and `G : Companion g`, the compositor
`F.mapComp C.loose G.loose` equals the forward cell of the canonical comparison isomorphism from
`(F.mapCompanion C).comp (F.mapCompanion G)` to
`(F.mapCompanion (C.comp G)).cast (F.map_comp f g)`. -/
theorem mapComp_companion_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Companion f) (G : Companion g) :
    F.mapComp C.loose G.loose =
      (((F.mapCompanion C).comp (F.mapCompanion G)).uniqueUpToIso
        ((F.mapCompanion (C.comp G)).cast (F.map_comp f g))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((F.mapCompanion C).comp (F.mapCompanion G))
    ((F.mapCompanion (C.comp G)).cast (F.map_comp f g)) (F.mapComp C.loose G.loose) ?_
  have hid : cellId (F.mapLoose C.loose) =
      vcomp (cellId (F.mapLoose C.loose)) (F.mapCell (cellId C.loose))
        ((Category.id_comp _).trans (F.map_id a)) ((Category.id_comp _).trans (F.map_id b)) := by
    rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.id_vcomp]
  have hslide := hcomp_vcomp_mapCell_vcomp_mapComp F
    (cellId (F.mapLoose C.loose)) (F.mapUnit b) (cellId C.loose) G.unit
    ((Category.id_comp _).trans (F.map_id a)) ((Category.id_comp _).trans (F.map_id b))
    (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  rw [← hid, ← Globular.whiskerLeft_def] at hslide
  -- Reassociate, slide `F.mapComp` left via `hslide`, absorb `rightUnitorInv` via
  -- `mapUnit_right_inv`, then collapse the remaining `F.mapCell` factors.
  rw [Companion.cast_unit, mapCompanion_unit, Companion.comp_unit]
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  rw [PseudoDoubleCategory.vcomp_assoc _ _ (F.mapComp C.loose G.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := rfl)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.comp_id _),
    hslide,
    PseudoDoubleCategory.vcomp_assoc (vcomp (F.mapUnit a) (F.mapCell C.unit) _ _)
      (rightUnitorInv (F.mapLoose C.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← globular_vcomp_vcomp (rightUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b)),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b)) _ _)
      (F.mapComp C.loose (looseId b)) (F.mapCell (hcomp (cellId C.loose) G.unit))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (Category.id_comp _).trans (F.map_id a)) (hg₂₃ := Category.id_comp _),
    ← Globular.comp_def, ← Globular.comp_def, Globular.comp_assoc, F.mapUnit_right_inv C.loose,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit)
      (vcomp (F.mapGlobular (rightUnitorInv C.loose))
        (F.mapCell (hcomp (cellId C.loose) G.unit)) _ _)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := rfl),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit)
      (F.mapGlobular (rightUnitorInv C.loose)) (F.mapCell (hcomp (cellId C.loose) G.unit))
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    ← F.cast_mapCell_vcomp (vcomp C.unit (rightUnitorInv C.loose) _ _)
      (hcomp (cellId C.loose) G.unit) (Category.id_comp _) rfl rfl (F.map_comp f g),
    PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.cast_vcomp]

/-- A normal lax double functor sends a conjoint of `f` to a conjoint of `F.map f`.
Exposed so `loose` computes to `F.mapLoose G.loose` in downstream signatures. -/
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell G.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by
    exact mapUnit_vcomp_counit F G.unit G.counit G.unit_vcomp_counit _ _ _ _ _ _
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    rw [PseudoDoubleCategory.hcomp_vcomp_globular_globular_vcomp]
    exact mapGlobular_sandwich_eq_cellId F (rightUnitorInv G.loose) (leftUnitor G.loose)
      (rightUnitorInv (F.mapLoose G.loose))
      (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
      (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose G.loose))
      (leftUnitor (F.mapLoose G.loose)) G.counit G.unit _ _ _ _
      (F.mapUnit_right_inv G.loose) (F.mapUnitIso_inv_left G.loose)
      (by simpa only [Globular.comp_def] using
        G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor)

@[simp] theorem mapConjoint_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := rfl

@[simp] theorem mapConjoint_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit = vcomp (F.mapUnit a) (F.mapCell G.unit)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := rfl

@[simp] theorem mapConjoint_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit = vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) := rfl

@[simp] theorem mapConjoint_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by subst h; simp

/-- Preserving conjoints commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapGlobular_conjointUniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, G₁.unit_vcomp_uniqueUpToIso_hom]

/-- A normal lax double functor maps `Conjoint.cellOfCommSq` to the canonical cell between
preserved conjoints for the mapped commutative square. -/
theorem mapCell_conjointCellOfCommSq (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq) =
      Conjoint.cellOfCommSq (F.mapConjoint G₁) (F.mapConjoint G₂)
        (by rw [← F.map_comp, sq, F.map_comp]) := by
  refine Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ _ ?_
  dsimp only [mapConjoint]
  calc vcomp (vcomp (F.mapUnit a₁) (F.mapCell G₁.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₁)))
        (F.mapCell (Conjoint.cellOfCommSq G₁ G₂ sq))
        (by rw [← F.map_comp, sq, F.map_comp]) (Category.id_comp (F.map h))
      = vcomp (F.mapUnit a₁) (F.mapCell (vcomp G₁.unit (Conjoint.cellOfCommSq G₁ G₂ sq)
          sq (Category.id_comp h))) ((Category.id_comp _).trans (F.map_comp h f₂))
          (Category.id_comp (F.map h)) := by
          rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell G₁.unit)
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
          (vcomp (F.mapUnit a₂) (F.mapCell G₂.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂)))
          rfl (Category.comp_id (F.map h)) := by
          rw [Conjoint.unit_vcomp_cellOfCommSq,
            F.mapCell_vcomp (unitCell h) G₂.unit rfl (Category.comp_id h),
            ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a₁) (F.mapCell (unitCell h))
              (F.mapCell G₂.unit)
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := (F.map_comp _ _).symm)
              (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id h)))
              (hf := rfl)
              (hg := (congrArg (F.map h ≫ ·) (F.map_id a₂)).trans (Category.comp_id (F.map h)))
              (hf' := (Category.id_comp _).trans (F.map_comp h f₂))
              (hg' := Category.id_comp (F.map h)),
            ← F.mapUnit_naturality h,
            PseudoDoubleCategory.vcomp_assoc (unitCell (F.map h)) (F.mapUnit a₂)
              (F.mapCell G₂.unit) (Category.comp_id _) (Category.comp_id _)
              (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a₂))]

/-- The identity lax double functor preserves conjoints strictly. -/
@[simp] theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (LaxDoubleFunctor.id D).mapConjoint G = G := by
  refine Conjoint.ext_of_unit rfl ?_
  rw [mapConjoint_unit]
  dsimp only [LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.id_vcomp G.unit)

/-- Preserving conjoints along a composite of normal lax double functors agrees with preserving
them in two steps. -/
@[simp] theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  rw [mapConjoint_unit, mapConjoint_unit, mapConjoint_unit]
  exact F.comp_mapUnit_vcomp_comp_mapCell G C.unit _ _ _ _

/-- For conjoints `C : Conjoint f` and `G : Conjoint g`, the compositor `F.mapComp G.loose C.loose`
equals the forward cell of the canonical comparison isomorphism from
`(F.mapConjoint C).comp (F.mapConjoint G)` to `(F.mapConjoint (C.comp G)).cast (F.map_comp f g)`.
-/
theorem mapComp_conjoint_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C : Conjoint f) (G : Conjoint g) :
    F.mapComp G.loose C.loose =
      (((F.mapConjoint C).comp (F.mapConjoint G)).uniqueUpToIso
        ((F.mapConjoint (C.comp G)).cast (F.map_comp f g))).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit ((F.mapConjoint C).comp (F.mapConjoint G))
    ((F.mapConjoint (C.comp G)).cast (F.map_comp f g)) (F.mapComp G.loose C.loose) ?_
  have hid : cellId (F.mapLoose C.loose) =
      vcomp (cellId (F.mapLoose C.loose)) (F.mapCell (cellId C.loose))
        ((Category.id_comp _).trans (F.map_id b)) ((Category.id_comp _).trans (F.map_id a)) := by
    rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.id_vcomp]
  have hslide := hcomp_vcomp_mapCell_vcomp_mapComp F
    (F.mapUnit b) (cellId (F.mapLoose C.loose)) G.unit (cellId C.loose)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b))
    ((Category.id_comp _).trans (F.map_id a)) (Category.comp_id _) (Category.id_comp _)
  rw [← hid, ← Globular.whiskerRight_def] at hslide
  -- Reassociate, slide `F.mapComp` left via `hslide`, absorb `leftUnitorInv` via
  -- `mapUnit_left_inv`, then collapse the remaining `F.mapCell` factors.
  rw [Conjoint.cast_unit, mapConjoint_unit, Conjoint.comp_unit]
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  rw [PseudoDoubleCategory.vcomp_assoc _ _ (F.mapComp G.loose C.loose)
      (hf₁₂ := rfl) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.id_comp _),
    hslide,
    PseudoDoubleCategory.vcomp_assoc (vcomp (F.mapUnit a) (F.mapCell C.unit) _ _)
      (leftUnitorInv (F.mapLoose C.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← globular_vcomp_vcomp (leftUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose)),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose)) _ _)
      (F.mapComp (looseId b) C.loose) (F.mapCell (hcomp G.unit (cellId C.loose)))
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := (Category.id_comp _).trans (F.map_id a)),
    ← Globular.comp_def, ← Globular.comp_def, Globular.comp_assoc, F.mapUnit_left_inv C.loose,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit)
      (vcomp (F.mapGlobular (leftUnitorInv C.loose))
        (F.mapCell (hcomp G.unit (cellId C.loose))) _ _)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := rfl) (hg₂₃ := Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit)
      (F.mapGlobular (leftUnitorInv C.loose)) (F.mapCell (hcomp G.unit (cellId C.loose)))
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    ← F.cast_mapCell_vcomp (vcomp C.unit (leftUnitorInv C.loose) _ _)
      (hcomp G.unit (cellId C.loose)) rfl (Category.id_comp _) (F.map_comp f g) rfl,
    PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.cast_vcomp]

end

end LaxDoubleFunctor

end TauCeti
