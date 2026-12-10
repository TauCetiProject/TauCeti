/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic

/-!
# Adjunction transposes and restriction and extension cells

The hom equivalences of a companion–conjoint adjunction commute with pasting its one-sided
restriction and extension cells. These binding-cell identities support the sliding mate
interrelations without depending on the sliding equivalences.
-/

public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped CategoryTheory.Bicategory

universe v u

variable {D : Type u} [Category.{v, u} D] [PseudoDoubleCategory D]

private theorem adjunction_unit_vcomp_hcomp_counit {b d : D} {g : b ⟶ d}
    (G : Companion g) (G' : Conjoint g) :
    vcomp
        (vcomp (rightUnitorInv (looseId b)) (hcomp G.unit G'.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 b)))
        (hcomp (cellId G.loose) G'.counit) (Category.id_comp (𝟙 b)) (Category.id_comp g) =
      vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id g) := by
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId b)) (hcomp G.unit G'.unit)
      (hcomp (cellId G.loose) G'.counit) (f₂₃ := 𝟙 b) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 b)) (hg := Category.comp_id g)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id G.unit, G'.unit_vcomp_counit,
    ← PseudoDoubleCategory.rightUnitorInv_naturality G.unit]

private theorem whiskerLeft_rightUnitorInv_vcomp_associatorInv_rightUnitor {a b d : D}
    (m : Loose a b) (g : Loose b d) :
    vcomp (hcomp (cellId m) (rightUnitorInv g))
        (vcomp (associatorInv m g (looseId d)) (rightUnitor (m ⊙ g))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (m ⊙ g) := by
  rw [← PseudoDoubleCategory.rightUnitorInv_vcomp_associator,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator m g (looseId d))
      (associatorInv m g (looseId d)) (rightUnitor (m ⊙ g))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d),
    PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.rightUnitorInv_vcomp]

private theorem adjunction_unit_vcomp_ofConjointRight_cell {a b d : D} {g : b ⟶ d}
    (m : Loose a b) (G : Companion g) (G' : Conjoint g) :
    vcomp
        (vcomp (rightUnitorInv m)
          (vcomp (hcomp (cellId m) (G.adjunction G').unit) (associatorInv m G.loose G'.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofConjointRight (m ⊙ G.loose) G').cell
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      (Extension.ofCompanionRight m G).cell := by
  rw [Restriction.ofConjointRight_cell, Extension.ofCompanionRight_cell]
  rw [Companion.adjunction_unit,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (m ⊙ G.loose)) G'.counit)
      (rightUnitor (m ⊙ G.loose)) (f₁₂ := 𝟙 a) (g₁₂ := g),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) _ (hcomp (cellId (m ⊙ G.loose)) G'.counit)
      (f₂₃ := 𝟙 a) (g₂₃ := g),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) _) (associatorInv m G.loose G'.loose)
      (hcomp (cellId (m ⊙ G.loose)) G'.counit) (f₂₃ := 𝟙 a) (g₂₃ := g),
    ← PseudoDoubleCategory.hcomp_cellId m G.loose,
    ← PseudoDoubleCategory.associatorInv_naturality (cellId m) (cellId G.loose) G'.counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) _)
      (hcomp (cellId m) (hcomp (cellId G.loose) G'.counit))
      (associatorInv m G.loose (looseId d)) (f₁₂ := 𝟙 a) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp, adjunction_unit_vcomp_hcomp_counit]
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_id (cellId m),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id g)]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) _ (rightUnitor (m ⊙ G.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := 𝟙 a) (g₂₃ := g),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G.unit)
      (hcomp (cellId m) (rightUnitorInv G.loose)) (associatorInv m G.loose (looseId d))
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G.unit) _ (rightUnitor (m ⊙ G.loose))
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) (rightUnitorInv G.loose))
      (associatorInv m G.loose (looseId d)) (rightUnitor (m ⊙ G.loose))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    whiskerLeft_rightUnitorInv_vcomp_associatorInv_rightUnitor,
    PseudoDoubleCategory.vcomp_id]

private theorem hcomp_unit_vcomp_adjunction_counit {a c : D} {f : a ⟶ c}
    (F : Companion f) (F' : Conjoint f) :
    vcomp (hcomp F'.unit (cellId F.loose))
        (vcomp (hcomp F'.counit F.counit) (rightUnitor (looseId c))
          (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 c)))
        (Category.comp_id f) (Category.comp_id (𝟙 c)) =
      vcomp (leftUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 c)) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId F.loose))
      (hcomp F'.counit F.counit) (rightUnitor (looseId c))
      (f₁₂ := f) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp f)
      (hh := Category.id_comp (𝟙 c)),
    F'.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.leftUnitor_naturality F.counit]

private theorem leftUnitorInv_associatorInv_vcomp_whiskerRight_leftUnitor {a c d : D}
    (f : Loose a c) (p : Loose c d) :
    vcomp
        (vcomp (leftUnitorInv (f ⊙ p)) (associatorInv (looseId a) f p)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (hcomp (leftUnitor f) (cellId p))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (f ⊙ p) := by
  rw [PseudoDoubleCategory.leftUnitorInv_vcomp_associatorInv,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.hcomp_cellId]

private theorem ofConjointLeft_cell_vcomp_adjunction_counit {a c d : D} {f : a ⟶ c}
    (F : Companion f) (F' : Conjoint f) (p : Loose c d) :
    vcomp (Extension.ofConjointLeft F' (F.loose ⊙ p)).cell
        (vcomp (associatorInv F'.loose F.loose p)
          (vcomp (hcomp (F.adjunction F').counit (cellId p)) (leftUnitor p)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id f) (Category.comp_id (𝟙 d)) =
      (Restriction.ofCompanionLeft F p).cell := by
  have hleft :
      vcomp (hcomp (leftUnitor F.loose) (cellId p)) (hcomp F.counit (cellId p))
          (Category.id_comp f) (Category.id_comp (𝟙 d)) =
        hcomp (vcomp (leftUnitor F.loose) F.counit
            (Category.id_comp f) (Category.id_comp (𝟙 c))) (cellId p) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
        (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
      PseudoDoubleCategory.vcomp_id]
  rw [Extension.ofConjointLeft_cell, Restriction.ofCompanionLeft_cell, Companion.adjunction_counit]
  refine (PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ p))
      (hcomp F'.unit (cellId (F.loose ⊙ p))) _ (f₁₂ := f) (g₁₂ := 𝟙 d)
      (f₂₃ := f) (g₂₃ := 𝟙 d)).trans ?_
  refine (congrArg (vcomp (leftUnitorInv (F.loose ⊙ p)) ·
      (Category.id_comp f) (Category.id_comp (𝟙 d)))
    (PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId (F.loose ⊙ p)))
      (associatorInv F'.loose F.loose p) _
      (f₁₂ := f) (g₁₂ := 𝟙 d) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)).symm).trans ?_
  rw [← PseudoDoubleCategory.hcomp_cellId F.loose p,
    PseudoDoubleCategory.associatorInv_naturality F'.unit (cellId F.loose) (cellId p),
    PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId a) F.loose p) _ _
      (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F'.unit (cellId F.loose)) (cellId p))
      (hcomp _ (cellId p)) (leftUnitor p) (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp, hcomp_unit_vcomp_adjunction_counit, ← hleft,
    PseudoDoubleCategory.vcomp_assoc (hcomp (leftUnitor F.loose) (cellId p))
      (hcomp F.counit (cellId p)) (leftUnitor p) (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId a) F.loose p)
      (hcomp (leftUnitor F.loose) (cellId p)) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ p))
      (vcomp (associatorInv (looseId a) F.loose p) (hcomp (leftUnitor F.loose) (cellId p))
        (Category.id_comp _) (Category.id_comp _))
      _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ p))
      (associatorInv (looseId a) F.loose p) (hcomp (leftUnitor F.loose) (cellId p))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d)]
  exact (congrArg (vcomp · (vcomp (hcomp F.counit (cellId p)) (leftUnitor p)
        (Category.comp_id f) (Category.id_comp (𝟙 d)))
      (Category.id_comp f) (Category.id_comp (𝟙 d)))
    (leftUnitorInv_associatorInv_vcomp_whiskerRight_leftUnitor F.loose p)).trans
    (PseudoDoubleCategory.id_vcomp _)

/-- The right adjunction transpose followed by the conjoint restriction cell equals
the companion extension cell followed by the original globular cell. -/
theorem Restriction.homEquiv₂_vcomp_ofConjointRight_cell {a b d : D} {g : b ⟶ d}
    {p : Loose a b} {q : Loose a d} (G : Companion g) (G' : Conjoint g)
    (β : Globular (p ⊙ G.loose) q) :
    vcomp ((G.adjunction G').homEquiv₂ β) (Restriction.ofConjointRight q G').cell
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      vcomp (Extension.ofCompanionRight p G).cell β
        (Category.id_comp (𝟙 a)) (Category.comp_id g) := by
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  -- The bicategory bridge has right-associated globular composition; expose its frame proofs.
  change vcomp
      (vcomp (rightUnitorInv p)
        (vcomp (hcomp (cellId p) (G.adjunction G').unit)
          (vcomp (associatorInv p G.loose G'.loose) (hcomp β (cellId G'.loose))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofConjointRight q G').cell
      (Category.id_comp (𝟙 a)) (Category.id_comp g) = _
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId p) (G.adjunction G').unit)
      (associatorInv p G.loose G'.loose) (hcomp β (cellId G'.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv p) _ (hcomp β (cellId G'.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
  refine (PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv p)
        (vcomp (hcomp (cellId p) (G.adjunction G').unit) (associatorInv p G.loose G'.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp β (cellId G'.loose)) (Restriction.ofConjointRight q G').cell
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := g)).trans ?_
  rw [Restriction.hcomp_vcomp_ofConjointRight_cell β G']
  refine (PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv p) (vcomp (hcomp (cellId p) (G.adjunction G').unit)
        (associatorInv p G.loose G'.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Restriction.ofConjointRight (p ⊙ G.loose) G').cell β
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := 𝟙 a) (g₂₃ := g)).symm.trans ?_
  exact congrArg (vcomp · β (Category.id_comp (𝟙 a)) (Category.comp_id g))
    (adjunction_unit_vcomp_ofConjointRight_cell p G G')

/-- The conjoint extension cell followed by the left adjunction transpose equals
the original globular cell followed by the companion restriction cell. -/
theorem Extension.ofConjointLeft_cell_vcomp_homEquiv₁ {a c e : D} {f : a ⟶ c}
    {p : Loose a e} {q : Loose c e} (F : Companion f) (F' : Conjoint f)
    (β : Globular p (F.loose ⊙ q)) :
    vcomp (Extension.ofConjointLeft F' p).cell ((F.adjunction F').homEquiv₁ β)
        (Category.comp_id f) (Category.id_comp (𝟙 e)) =
      vcomp β (Restriction.ofCompanionLeft F q).cell
        (Category.id_comp f) (Category.comp_id (𝟙 e)) := by
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let e' : LooseBicat D := ⟨e⟩
  let p' : a' ⟶ e' := p; let f' : a' ⟶ c' := F.loose; let q' : c' ⟶ e' := q
  have hhe := Bicategory.Adjunction.homEquiv₁_apply (F.adjunction F') (β : p' ⟶ f' ≫ q')
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] at hhe
  refine (congrArg (vcomp (Extension.ofConjointLeft F' p).cell ·
      (Category.comp_id f) (Category.id_comp (𝟙 e))) hhe).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' p).cell
      (hcomp (cellId F'.loose) β) _ (f₁₂ := f) (g₁₂ := 𝟙 e) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 e)).symm.trans ?_
  rw [Extension.ofConjointLeft_cell_vcomp_hcomp]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left β
      (Extension.ofConjointLeft F' (F.loose ⊙ q)).cell _ _ _ _ _).trans ?_
  refine (congrArg (vcomp β · (Category.id_comp f) (Category.comp_id (𝟙 e)))
    (ofConjointLeft_cell_vcomp_adjunction_counit F F' q)).trans rfl

end TauCeti
