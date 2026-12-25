/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Restriction.Opposite
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Equipments and their fibration characterizations

A pseudo double category `D` is an *equipment* (`TauCeti.IsEquipment D`) when every tight arrow
admits a companion and a conjoint. By Shulman's characterization theorem, the following three
conditions are equivalent:

1. `PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` is a fibration (`Functor.IsFibered`);
2. `PseudoDoubleCategory.srcTgt D` is an opfibration (`(srcTgt D).op.IsFibered`);
3. every tight arrow in `D` has both a companion and a conjoint (`IsEquipment D`).

In an equipment, a companion `f_!` of `f : a ⟶ c` and a conjoint `g^*` of `g : b ⟶ d` yield a
cartesian restriction `(f_! ⊙ n) ⊙ g^*` of `n : Loose c d`, and a conjoint `f^*` and companion
`g_!` yield an opcartesian extension `(f^* ⊙ m) ⊙ g_!` of `m : Loose a b`. Conversely,
restrictions and extensions of loose identities along `(f, 𝟙)` and `(𝟙, f)` recover companions
and conjoints, and passing to the tight opposite `Dᵒᵖ` dualizes condition (1) to condition (2).

## Main declarations

* `TauCeti.Extension.ofConjointLeft` and `TauCeti.Extension.ofCompanionRight`: one-sided
  extensions `f^* ⊙ m` and `m ⊙ g_!`, with their factorization and composition laws. Composing
  them gives `TauCeti.Extension.ofConjointCompanion`.
* `TauCeti.Restriction.ofCompanionConjoint` and `TauCeti.Extension.ofConjointCompanion`: explicit
  restriction and extension formulas `(f_! ⊙ n) ⊙ g^*` and `(f^* ⊙ m) ⊙ g_!`, packaged in
  `TauCeti.exists_restriction_of_companion_of_conjoint` and
  `TauCeti.exists_extension_of_conjoint_of_companion`.
* `TauCeti.Companion.ofRestriction`, `TauCeti.Conjoint.ofRestriction`,
  `TauCeti.Companion.ofExtension`, and `TauCeti.Conjoint.ofExtension`: extraction of companions
  and conjoints from restrictions and extensions of loose identities.
* `TauCeti.IsEquipment`: the equipment typeclass (`HasCompanions D` and `HasConjoints D`).
* `TauCeti.isEquipment_iff_isFibered_srcTgt`, `TauCeti.isEquipment_iff_isFibered_srcTgt_op`, and
  `TauCeti.isFibered_srcTgt_iff_isFibered_srcTgt_op`: Shulman's characterization of equipments.
* `TauCeti.IsEquipment.restrict`, `TauCeti.IsEquipment.extend`, and the canonical globular
  isomorphisms comparing chosen companions and conjoints with restrictions and extensions of loose
  identities.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1, Definition 4.8, and equations (4.9)–(4.12) (Definition 4.2 and equations
  (10)–(13) in the published version).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

/-! ### Restrictions and extensions from companions and conjoints -/

section CompanionConjointFormulas

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem Restriction.ofCompanionLeft_globular_aux {a c d : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) :
    vcomp (leftUnitorInv (F.loose ⊙ n))
        (hcomp F.unit (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d))))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (F.loose ⊙ n) := by
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ n))
      (hcomp F.unit (hcomp F.counit (cellId n))) (hcomp (cellId F.loose) (leftUnitor n))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
  have h : hcomp F.unit (hcomp F.counit (cellId n)) =
      vcomp (vcomp (associatorInv (looseId a) F.loose n)
          (hcomp (hcomp F.unit F.counit) (cellId n))
          (Category.id_comp _) (Category.id_comp _))
        (associator F.loose (looseId c) n) (Category.id_comp _) (Category.id_comp _) :=
    hcomp_hcomp_eq_associatorInv_vcomp _ _ _
  rw [h, F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let f' : a' ⟶ c' := F.loose; let n' : c' ⟶ d' := n
  have hbicat : ((λ_ (f' ≫ n')).inv ≫
      (((α_ (𝟙 a') f' n').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ n') ≫
        (α_ f' (𝟙 c') n').hom)) ≫ f' ◁ (λ_ n').hom = 𝟙 (f' ≫ n') := by bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a', c', d', f', n'] at hbicat
  exact hbicat

/-- A companion `F` of `f : a ⟶ c` gives a restriction of `n : Loose c d` along `(f, 𝟙 d)` with
underlying loose arrow `F.loose ⊙ n`. Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
def Restriction.ofCompanionLeft {a c d : D} {f : a ⟶ c} (F : Companion f) (n : Loose c d) :
    Restriction f n (𝟙 d) where
  loose := F.loose ⊙ n
  cell := vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
    (Category.comp_id f) (Category.comp_id (𝟙 d))
  lift {a' b' p h k f' g'} θ hf hg :=
    vcomp (leftUnitorInv p)
      (hcomp (vcomp (unitCell h) F.unit (Category.comp_id h) hf) θ)
      (Category.id_comp h) (by rw [Category.id_comp, ← hg, Category.comp_id])
  lift_vcomp {a' b' p h k f' g'} θ hf hg := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp F.counit (cellId n)) (leftUnitor n)
        (f₁₂ := f') (g₁₂ := g'),
      PseudoDoubleCategory.vcomp_assoc (leftUnitorInv p) _ (hcomp F.counit (cellId n))
        (f₂₃ := f') (g₂₃ := g'),
      ← PseudoDoubleCategory.interchange (hf := hf) (hg := Category.comp_id f')
        (hh := Category.comp_id g'),
      PseudoDoubleCategory.vcomp_assoc (unitCell h) F.unit F.counit (f₂₃ := f) (g₂₃ := f),
      F.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp h f hf, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]
  lift_unique {a' b' p h k f' g'} θ hf hg φ hφ := by
    subst hφ
    rw [PseudoDoubleCategory.interchange (hf := Category.comp_id h) (hg := hf) (hh := hg),
      ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv p) (hcomp (unitCell h) φ) _
        (f₁₂ := h) (g₁₂ := k),
      ← PseudoDoubleCategory.leftUnitorInv_naturality φ,
      PseudoDoubleCategory.vcomp_assoc φ (leftUnitorInv (F.loose ⊙ n)) _
        (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
      Restriction.ofCompanionLeft_globular_aux F n, PseudoDoubleCategory.vcomp_id]

@[simp]
theorem Restriction.ofCompanionLeft_loose {a c d : D} {f : a ⟶ c} (F : Companion f)
    (n : Loose c d) : (Restriction.ofCompanionLeft F n).loose = F.loose ⊙ n := (rfl)

@[simp]
theorem Restriction.ofCompanionLeft_cell {a c d : D} {f : a ⟶ c} (F : Companion f)
    (n : Loose c d) :
    (Restriction.ofCompanionLeft F n).cell =
      vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)) := (rfl)

@[simp]
theorem Restriction.ofCompanionLeft_lift {a c d a' b' : D} {f : a ⟶ c} (F : Companion f)
    (n : Loose c d) {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ d} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ f = f') (hg : k ≫ 𝟙 d = g') :
    (Restriction.ofCompanionLeft F n).lift θ hf hg =
      vcomp (leftUnitorInv p)
        (hcomp (vcomp (unitCell h) F.unit (Category.comp_id h) hf) θ)
        (Category.id_comp h) (by rw [Category.id_comp, ← hg, Category.comp_id]) := (rfl)

/-- Composing `leftUnitorInv` with `hcomp F.unit (Restriction.ofCompanionLeft F n).cell` gives the
identity globular cell on `(Restriction.ofCompanionLeft F n).loose`. -/
theorem Restriction.ofCompanionLeft_leftUnitorInv_vcomp_hcomp_unit_cell {a c d : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) :
    vcomp (leftUnitorInv (Restriction.ofCompanionLeft F n).loose)
        (hcomp F.unit (Restriction.ofCompanionLeft F n).cell)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (Restriction.ofCompanionLeft F n).loose := by
  have h := (Restriction.ofCompanionLeft F n).lift_self
  simp only [Restriction.ofCompanionLeft_lift, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.id_vcomp] at h
  exact h

/-- The left-companion restriction cell on a loose identity absorbs the right unitor. -/
theorem Restriction.ofCompanionLeft_looseId_cell {a b : D} {g : a ⟶ b} (G : Companion g) :
    (Restriction.ofCompanionLeft G (looseId b)).cell =
      vcomp (rightUnitor G.loose) G.counit (Category.id_comp g) (Category.id_comp (𝟙 b)) := by
  rw [Restriction.ofCompanionLeft_cell,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality G.counit]

/-- The inverse associator factors a composite companion restriction into two restrictions. -/
theorem Restriction.associatorInv_vcomp_ofCompanionLeft_comp {a b c d : D} {f : a ⟶ b} {f' : b ⟶ c}
    (F : Companion f) (F' : Companion f') (p : Loose c d) :
    vcomp (associatorInv F.loose F'.loose p)
        (vcomp (hcomp (vcomp (vcomp (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose)
            (Category.comp_id f) (Category.comp_id (𝟙 c))) F'.counit rfl (Category.comp_id (𝟙 c)))
          (cellId p)) (leftUnitor p) (Category.comp_id (f ≫ f')) (Category.id_comp (𝟙 d)))
        (Category.id_comp (f ≫ f')) (Category.id_comp (𝟙 d)) =
      vcomp
        (vcomp (hcomp F.counit (cellId (F'.loose ⊙ p))) (leftUnitor (F'.loose ⊙ p))
          (Category.comp_id f) (Category.id_comp (𝟙 d)))
        (vcomp (hcomp F'.counit (cellId p)) (leftUnitor p)
          (Category.comp_id f') (Category.id_comp (𝟙 d)))
        rfl (Category.id_comp (𝟙 d)) := by
  -- Distribute right whiskering over the two counits, slide the associator past the first
  -- counit, and cancel its unitor before reassembling the two restriction cells.
  have hF :
      hcomp (vcomp (vcomp (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 c))) F'.counit rfl (Category.comp_id (𝟙 c)))
        (cellId p) =
      vcomp (hcomp (hcomp F.counit (cellId F'.loose)) (cellId p))
        (vcomp (hcomp (leftUnitor F'.loose) (cellId p)) (hcomp F'.counit (cellId p))
          (Category.id_comp f') (Category.id_comp (𝟙 d)))
        rfl (Category.id_comp (𝟙 d)) := by
    rw [PseudoDoubleCategory.hcomp_vcomp_cellId,
      PseudoDoubleCategory.hcomp_vcomp_cellId,
      PseudoDoubleCategory.vcomp_assoc _ (hcomp (leftUnitor F'.loose) (cellId p))
        (hcomp F'.counit (cellId p)) (f₁₂ := f) (g₁₂ := 𝟙 d) (f₂₃ := f') (g₂₃ := 𝟙 d)]
  rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp _ (cellId p)) (leftUnitor p)
      (f₁₂ := f ≫ f') (g₁₂ := 𝟙 d),
    hF,
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv F.loose F'.loose p)
      (hcomp (hcomp F.counit (cellId F'.loose)) (cellId p)) _
      (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.associatorInv_naturality F.counit (cellId F'.loose) (cellId p),
    PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (F'.loose ⊙ p)))
      (associatorInv (looseId b) F'.loose p) _ (f₂₃ := f') (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId b) F'.loose p)
      (hcomp (leftUnitor F'.loose) (cellId p)) (hcomp F'.counit (cellId p))
      (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.associator_vcomp_leftUnitor F'.loose p,
    PseudoDoubleCategory.vcomp_assoc_globular_left (associatorInv (looseId b) F'.loose p)
      (associator (looseId b) F'.loose p) (leftUnitor (F'.loose ⊙ p))
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (F'.loose ⊙ p)))
      (leftUnitor (F'.loose ⊙ p)) (hcomp F'.counit (cellId p)) (f₁₂ := f) (g₁₂ := 𝟙 d),
    PseudoDoubleCategory.vcomp_vcomp_globular _ (hcomp F'.counit (cellId p)) (leftUnitor p)]

/-- The associator identifies a restriction on a loose composite with a whiskered restriction. -/
theorem Restriction.associator_vcomp_ofCompanionLeft {a c d e : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) (p : Loose d e) :
    vcomp (associator F.loose n p)
        (vcomp (hcomp F.counit (cellId (n ⊙ p))) (leftUnitor (n ⊙ p))
          (Category.comp_id f) (Category.id_comp (𝟙 e)))
        (Category.id_comp f) (Category.id_comp (𝟙 e)) =
      hcomp (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.id_comp (𝟙 d))) (cellId p) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (associator F.loose n p)
      (hcomp F.counit (cellId (n ⊙ p))) (leftUnitor (n ⊙ p)) (f₁₂ := f) (g₁₂ := 𝟙 e),
    ← PseudoDoubleCategory.hcomp_cellId n p,
    ← PseudoDoubleCategory.associator_naturality F.counit (cellId n) (cellId p),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId n)) (cellId p))
      (associator (looseId c) n p) (leftUnitor (n ⊙ p)) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 e),
    PseudoDoubleCategory.associator_vcomp_leftUnitor,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 d))
      (hh := Category.id_comp (𝟙 e)),
    PseudoDoubleCategory.id_vcomp]

/-- Sliding a globular cell `α : Globular n n'` past the left-companion restriction cell
`(Restriction.ofCompanionLeft F _).cell`. -/
theorem Restriction.hcomp_vcomp_ofCompanionLeft_cell {a c d : D} {f : a ⟶ c}
    (F : Companion f) {n n' : Loose c d} (α : Globular n n') :
    vcomp (hcomp (cellId F.loose) α) (Restriction.ofCompanionLeft F n').cell
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (Restriction.ofCompanionLeft F n).cell α
        (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  -- Reduce the exposed restriction's cell and loose projections together, so all cell indices
  -- agree before reassociating. Move through the unitor, then simplify the interchange squares.
  dsimp only [Restriction.ofCompanionLeft]
  rw [PseudoDoubleCategory.vcomp_vcomp_globular (hcomp F.counit (cellId n)) (leftUnitor n) α,
    ← PseudoDoubleCategory.leftUnitor_naturality α]
  simp only [PseudoDoubleCategory.unitCell_id, ← PseudoDoubleCategory.globular_vcomp_vcomp,
    ← PseudoDoubleCategory.vcomp_globular_vcomp,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f)
      (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Slide a globular cell past a left-companion restriction with an arbitrary trailing cell. -/
theorem Restriction.hcomp_vcomp_ofCompanionLeft_cell_vcomp {a c d e b : D}
    {f : a ⟶ c} {h : c ⟶ e} {k : d ⟶ b} {fh : a ⟶ e}
    (F : Companion f) {n n' : Loose c d} {p : Loose e b} (α : Globular n n')
    (τ : Cell n' p h k) (hf : f ≫ h = fh) :
    vcomp (hcomp (cellId F.loose) α)
        (vcomp (Restriction.ofCompanionLeft F n').cell τ hf (Category.id_comp k))
        (Category.id_comp fh) (Category.id_comp k) =
      vcomp (Restriction.ofCompanionLeft F n).cell
        (vcomp α τ (Category.id_comp h) (Category.id_comp k)) hf (Category.id_comp k) := by
  refine (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := f) (g₁₂ := 𝟙 d)
    (f₂₃ := fh) (g₂₃ := k)).symm.trans ?_
  refine (congrArg (fun z : Cell (F.loose ⊙ n) n' f (𝟙 d) ↦ vcomp z τ hf
    (Category.id_comp k)) (Restriction.hcomp_vcomp_ofCompanionLeft_cell F α)).trans ?_
  exact PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := h) (g₂₃ := k)

/-- A conjoint `G` of `g : b ⟶ d` gives a restriction of `m : Loose a d` along `(𝟙 a, g)` with
underlying loose arrow `m ⊙ G.loose`. Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
def Restriction.ofConjointRight {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    Restriction (𝟙 a) m g :=
  Restriction.looseOpEquiv (𝟙 a) m g
    (Restriction.ofCompanionLeft ((Companion.looseOpEquivConjoint g).symm G) (LooseOp.lopLoose m))

@[simp]
theorem Restriction.ofConjointRight_loose {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    (Restriction.ofConjointRight m G).loose = m ⊙ G.loose := (rfl)

@[simp]
theorem Restriction.ofConjointRight_cell {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    (Restriction.ofConjointRight m G).cell =
      vcomp (hcomp (cellId m) G.counit) (rightUnitor m)
        (Category.comp_id (𝟙 a)) (Category.comp_id g) := (rfl)

@[simp]
theorem Restriction.ofConjointRight_lift {a b d a' b' : D} {g : b ⟶ d} (m : Loose a d)
    (G : Conjoint g) {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ a} {g' : b' ⟶ d}
    (θ : Cell p m f' g') (hf : h ≫ 𝟙 a = f') (hg : k ≫ g = g') :
    (Restriction.ofConjointRight m G).lift θ hf hg =
      vcomp (rightUnitorInv p)
        (hcomp θ (vcomp (unitCell k) G.unit hg (Category.comp_id k)))
        (by rw [Category.id_comp, ← hf, Category.comp_id]) (Category.id_comp k) := (rfl)

/-- Composing `rightUnitorInv` with `hcomp (Restriction.ofConjointRight m G).cell G.unit` gives
the identity globular cell on `(Restriction.ofConjointRight m G).loose`. -/
theorem Restriction.ofConjointRight_rightUnitorInv_vcomp_hcomp_cell_unit {a b d : D} {g : b ⟶ d}
    (m : Loose a d) (G : Conjoint g) :
    vcomp (rightUnitorInv (Restriction.ofConjointRight m G).loose)
        (hcomp (Restriction.ofConjointRight m G).cell G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
      cellId (Restriction.ofConjointRight m G).loose := by
  have h := (Restriction.ofConjointRight m G).lift_self
  simp only [Restriction.ofConjointRight_lift, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.id_vcomp] at h
  exact h

/-- Sliding a globular cell `β : Globular m m'` past the right-conjoint restriction cell
`(Restriction.ofConjointRight _ G).cell`. -/
theorem Restriction.hcomp_vcomp_ofConjointRight_cell {a b d : D} {g : b ⟶ d}
    {m m' : Loose a d} (β : Globular m m') (G : Conjoint g) :
    vcomp (hcomp β (cellId G.loose)) (Restriction.ofConjointRight m' G).cell
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      vcomp (Restriction.ofConjointRight m G).cell β
        (Category.comp_id (𝟙 a)) (Category.comp_id g) :=
  congrArg LooseOp.Cell.unlop
    (Restriction.hcomp_vcomp_ofCompanionLeft_cell
      ((Companion.looseOpEquivConjoint g).symm G) (LooseOp.Cell.lop β))

/-- Slide a globular cell past a right-conjoint restriction with an arbitrary trailing cell. -/
theorem Restriction.hcomp_vcomp_ofConjointRight_cell_vcomp {a b c d e : D}
    {g : b ⟶ d} {f : a ⟶ c} {h : d ⟶ e} {gh : b ⟶ e}
    {m m' : Loose a d} {n : Loose c e} (β : Globular m m') (G : Conjoint g)
    (τ : Cell m' n f h) (hg : g ≫ h = gh) :
    vcomp (hcomp β (cellId G.loose))
        (vcomp (Restriction.ofConjointRight m' G).cell τ (Category.id_comp f) hg)
        (Category.id_comp f) (Category.id_comp gh) =
      vcomp (Restriction.ofConjointRight m G).cell
        (vcomp β τ (Category.id_comp f) (Category.id_comp h)) (Category.id_comp f) hg :=
  congrArg LooseOp.Cell.unlop
    (Restriction.hcomp_vcomp_ofCompanionLeft_cell_vcomp
      ((Companion.looseOpEquivConjoint g).symm G) (LooseOp.Cell.lop β) (LooseOp.Cell.lop τ)
      (by
        apply LooseOp.hom_ext
        simpa only [LooseOp.hom_comp, LooseOp.hom_lopHom] using hg))

/-- A companion `F` of `f : a ⟶ c` and a conjoint `G` of `g : b ⟶ d` give a restriction of
`n : Loose c d` along `(f, g)` with loose arrow `(F.loose ⊙ n) ⊙ G.loose`. Exposed so `loose`
and `cell` types reduce definitionally. -/
@[expose]
def Restriction.ofCompanionConjoint {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) : Restriction f n g :=
  (Restriction.ofCompanionLeft F n).comp
    (Restriction.ofConjointRight (F.loose ⊙ n) G)
    (Category.id_comp f) (Category.comp_id g)

@[simp]
theorem Restriction.ofCompanionConjoint_loose {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) :
    (Restriction.ofCompanionConjoint F n G).loose = (F.loose ⊙ n) ⊙ G.loose := (rfl)

/-- The cell of `Restriction.ofCompanionConjoint` as the vertical composite of the right
conjoint and left companion restriction cells. -/
theorem Restriction.ofCompanionConjoint_cell {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) :
    (Restriction.ofCompanionConjoint F n G).cell =
      vcomp (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
        (Restriction.ofCompanionLeft F n).cell
        (Category.id_comp f) (Category.comp_id g) := (rfl)

/-- The cartesian cell of `Restriction.ofCompanionConjoint` expressed as the horizontal composite of
the two binding counits and `cellId n` followed by the two unitors. -/
theorem Restriction.ofCompanionConjoint_cell_eq {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) :
    (Restriction.ofCompanionConjoint F n G).cell =
      vcomp
        (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
          (Category.comp_id f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) := by
  -- `ofCompanionConjoint` is `(ofCompanionLeft F n).comp (ofConjointRight (F.loose ⊙ n) G)`.
  -- Expose the concrete loose arrows `(F.loose ⊙ n) ⊙ G.loose` and `F.loose ⊙ n` in the cell
  -- indices so `vcomp_assoc` and `rightUnitor_naturality` match at `implicit` transparency.
  change vcomp
      (vcomp (hcomp (cellId (F.loose ⊙ n)) G.counit) (rightUnitor (F.loose ⊙ n))
        (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)))
      (Category.id_comp f) (Category.comp_id g) = _
  rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp F.counit (cellId n)) (leftUnitor n)
      (f₁₂ := f) (g₁₂ := g),
    PseudoDoubleCategory.vcomp_assoc _ (rightUnitor (F.loose ⊙ n))
      (hcomp F.counit (cellId n)) (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.rightUnitor_naturality (hcomp F.counit (cellId n)),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (F.loose ⊙ n)) G.counit) _
      (rightUnitor (looseId c ⊙ n)) (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp (𝟙 d)) (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_id]

@[simp]
theorem Restriction.ofCompanionConjoint_lift {a b c d a' b' : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g)
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ f = f') (hg : k ≫ g = g') :
    (Restriction.ofCompanionConjoint F n G).lift θ hf hg =
      vcomp (rightUnitorInv p)
        (hcomp
          (vcomp (leftUnitorInv p)
            (hcomp (vcomp (unitCell h) F.unit (Category.comp_id h) hf) θ)
            (Category.id_comp h) (Category.id_comp g'))
          (vcomp (unitCell k) G.unit hg (Category.comp_id k)))
        (Category.id_comp h) (Category.id_comp k) := by
  have hlift : (Restriction.ofCompanionConjoint F n G).lift θ hf hg =
      (Restriction.ofConjointRight (F.loose ⊙ n) G).lift
        ((Restriction.ofCompanionLeft F n).lift θ
          (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, hg]))
        rfl rfl :=
    Restriction.comp_lift ..
  rw [hlift, Restriction.ofCompanionLeft_lift, Restriction.ofConjointRight_lift]
  grind only [Category.comp_id]

private theorem associator_leftUnitor_ofConjointRight_mid {a c b : D}
    (m : Loose a c) {g : b ⟶ c} (G : Conjoint g) :
    vcomp (vcomp (associator (looseId a) m G.loose) (leftUnitor (m ⊙ G.loose))
        (Category.id_comp _) (Category.id_comp _))
      (Restriction.ofConjointRight m G).cell
      (Category.id_comp (𝟙 a)) (Category.id_comp g) =
    vcomp (hcomp (cellId (looseId a ⊙ m)) G.counit)
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c)))
      (Category.comp_id (𝟙 a)) (Category.comp_id g) := by
  rw [PseudoDoubleCategory.associator_vcomp_leftUnitor,
    Restriction.hcomp_vcomp_ofConjointRight_cell (leftUnitor m) G,
    Restriction.ofConjointRight_cell,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a ⊙ m)) G.counit)
      (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (f₁₂ := 𝟙 a) (g₁₂ := g)]
  -- Both sides agree up to proof irrelevance on the tight frame equality arguments of `vcomp`.
  rfl

/-- Associating `(H.loose ⊙ m) ⊙ G.loose` to `H.loose ⊙ (m ⊙ G.loose)` swaps a left companion
restriction along `H` past a right conjoint restriction along `G`. -/
theorem Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell
    {a' a c b : D} {h : a' ⟶ a} (H : Companion h) (m : Loose a c) {g : b ⟶ c} (G : Conjoint g) :
    vcomp (associator H.loose m G.loose)
        (vcomp (Restriction.ofCompanionLeft H (m ⊙ G.loose)).cell
          (Restriction.ofConjointRight m G).cell (Category.comp_id h) (Category.id_comp g))
        (Category.id_comp h) (Category.id_comp g) =
      vcomp (Restriction.ofConjointRight (H.loose ⊙ m) G).cell
        (Restriction.ofCompanionLeft H m).cell (Category.id_comp h) (Category.comp_id g) := by
  -- Rewrite the RHS via `Restriction.ofCompanionConjoint_cell_eq`, then pull `H.counit` past
  -- the associator and rewrite the middle composite via
  -- `associator_leftUnitor_ofConjointRight_mid`.
  rw [← Restriction.ofCompanionConjoint_cell H m G,
    Restriction.ofCompanionConjoint_cell_eq H m G,
    Restriction.ofCompanionLeft_cell, Restriction.ofConjointRight_cell,
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose m G.loose)
      (vcomp (hcomp H.counit (cellId (m ⊙ G.loose))) (leftUnitor (m ⊙ G.loose)))
      (vcomp (hcomp (cellId m) G.counit) (rightUnitor m)) (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose m G.loose)
      (hcomp H.counit (cellId (m ⊙ G.loose))) (leftUnitor (m ⊙ G.loose))
      (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.hcomp_cellId m G.loose,
    ← PseudoDoubleCategory.associator_naturality H.counit (cellId m) (cellId G.loose),
    PseudoDoubleCategory.vcomp_assoc _ (associator (looseId a) m G.loose)
      (leftUnitor (m ⊙ G.loose)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) (cellId G.loose)) _
      (vcomp (hcomp (cellId m) G.counit) (rightUnitor m)) (f₂₃ := 𝟙 a) (g₂₃ := g),
    ← Restriction.ofConjointRight_cell m G,
    associator_leftUnitor_ofConjointRight_mid,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) (cellId G.loose))
      (hcomp (cellId (looseId a ⊙ m)) G.counit) _ (f₁₂ := h) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id h) (hg := Category.id_comp (𝟙 c))
      (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc _ (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
      (f₁₂ := h) (g₁₂ := g)]

/-- Pasting the left companion restriction cell with a conjoint counit equals pasting the
right conjoint restriction cell with the companion counit. -/
theorem Restriction.ofCompanionLeft_cell_vcomp_conjoint_counit
    {a x' x : D} {u : x' ⟶ x} {p : a ⟶ x} (U : Companion u) (P' : Conjoint p) :
    vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
        (Category.comp_id u) (Category.id_comp p) =
      vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
        (Category.id_comp u) (Category.comp_id p) := by
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofConjointRight_cell]
  calc
    vcomp (vcomp (hcomp U.counit (cellId P'.loose)) (leftUnitor P'.loose)
          (Category.comp_id u) (Category.comp_id (𝟙 a)))
        P'.counit (Category.comp_id u) (Category.id_comp p)
      = vcomp (hcomp U.counit (cellId P'.loose))
          (vcomp (leftUnitor P'.loose) P'.counit (Category.id_comp (𝟙 x)) (Category.id_comp p))
          (Category.comp_id u) (Category.id_comp p) :=
        PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := 𝟙 x) (g₂₃ := p)
    _ = vcomp (hcomp U.counit (cellId P'.loose))
          (vcomp (hcomp (unitCell (𝟙 x)) P'.counit) (leftUnitor (looseId x))
            (Category.comp_id (𝟙 x)) (Category.comp_id p))
          (Category.comp_id u) (Category.id_comp p) := by
        rw [← PseudoDoubleCategory.leftUnitor_naturality P'.counit]
    _ = vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x))
          (Category.comp_id u) (Category.comp_id p) := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor (looseId x))
            (f₁₂ := u) (g₁₂ := p),
          PseudoDoubleCategory.unitCell_id x,
          ← PseudoDoubleCategory.interchange (hf := Category.comp_id u)
            (hg := Category.id_comp (𝟙 x)) (hh := Category.id_comp p),
          PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
    _ = vcomp (hcomp U.counit P'.counit) (rightUnitor (looseId x))
          (Category.comp_id u) (Category.comp_id p) := by
        rw [PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
    _ = vcomp (hcomp (cellId U.loose) P'.counit)
          (vcomp (hcomp U.counit (unitCell (𝟙 x))) (rightUnitor (looseId x))
            (Category.comp_id u) (Category.comp_id (𝟙 x)))
          (Category.id_comp u) (Category.comp_id p) := by
        rw [PseudoDoubleCategory.unitCell_id x,
          ← PseudoDoubleCategory.vcomp_assoc _ _ (rightUnitor (looseId x))
            (f₁₂ := u) (g₁₂ := p),
          ← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
            (hg := Category.comp_id (𝟙 x)) (hh := Category.comp_id p),
          PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
    _ = vcomp (hcomp (cellId U.loose) P'.counit)
          (vcomp (rightUnitor U.loose) U.counit (Category.id_comp u) (Category.id_comp (𝟙 x)))
          (Category.id_comp u) (Category.comp_id p) := by
        rw [PseudoDoubleCategory.rightUnitor_naturality U.counit]
    _ = vcomp (vcomp (hcomp (cellId U.loose) P'.counit) (rightUnitor U.loose)
          (Category.comp_id (𝟙 x')) (Category.comp_id p))
        U.counit (Category.id_comp u) (Category.comp_id p) :=
        (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 x') (g₁₂ := p)).symm

/-- A conjoint `F` of `f : a ⟶ c` gives an extension of `m : Loose a b` along `(f, 𝟙 b)` with
underlying loose arrow `F.loose ⊙ m`. Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
def Extension.ofConjointLeft {a b c : D} {f : a ⟶ c} (F : Conjoint f) (m : Loose a b) :
    Extension f m (𝟙 b) :=
  Restriction.tightOpEquivExtension f m (𝟙 b)
    (Restriction.ofCompanionLeft ((Companion.tightOpEquivConjoint f).symm F) (TightOp.opLoose m))

@[simp]
theorem Extension.ofConjointLeft_loose {a b c : D} {f : a ⟶ c} (F : Conjoint f) (m : Loose a b) :
    (Extension.ofConjointLeft F m).loose = F.loose ⊙ m := (rfl)

@[simp]
theorem Extension.ofConjointLeft_cell {a b c : D} {f : a ⟶ c} (F : Conjoint f) (m : Loose a b) :
    (Extension.ofConjointLeft F m).cell =
      vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
        (Category.id_comp f) (Category.id_comp (𝟙 b)) := (rfl)

@[simp]
theorem Extension.ofConjointLeft_desc {a b c c' d' : D} {f : a ⟶ c} (F : Conjoint f)
    (m : Loose a b) {p : Loose c' d'} {h : c ⟶ c'} {k : b ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : f ≫ h = f') (hg : 𝟙 b ≫ k = g') :
    (Extension.ofConjointLeft F m).desc θ hf hg =
      vcomp
        (hcomp (vcomp F.counit (unitCell h) (Category.id_comp h) hf) θ)
        (leftUnitor p) (Category.comp_id h)
        (by rw [Category.comp_id, ← hg, Category.id_comp]) := by
  have h0 := congrArg TightOp.Cell.unop
    (Restriction.ofCompanionLeft_lift ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m) (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
      (congrArg Quiver.Hom.op hg))
  simp only [TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_leftUnitorInv,
    TightOp.unop_unitCell, Companion.tightOpEquivConjoint_symm_unit,
    Quiver.Hom.unop_op, unop_op] at h0
  exact h0

/-- Composing `hcomp F.counit (Extension.ofConjointLeft F m).cell` with `leftUnitor` gives the
identity globular cell on `(Extension.ofConjointLeft F m).loose`. -/
theorem Extension.ofConjointLeft_hcomp_counit_cell_vcomp_leftUnitor {a b c : D} {f : a ⟶ c}
    (F : Conjoint f) (m : Loose a b) :
    vcomp (hcomp F.counit (Extension.ofConjointLeft F m).cell)
        (leftUnitor (Extension.ofConjointLeft F m).loose)
        (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b)) =
      cellId (Extension.ofConjointLeft F m).loose := by
  have h := (Extension.ofConjointLeft F m).desc_self
  simp only [Extension.ofConjointLeft_desc, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_id] at h
  exact h

/-- The left-conjoint extension cell followed by `hcomp F'.counit α` and
`leftUnitor n` recovers `α` exactly. -/
theorem Extension.ofConjointLeft_cell_vcomp_hcomp_counit {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F' : Conjoint f) (α : Cell m n f g) :
    vcomp (Extension.ofConjointLeft F' m).cell
        (vcomp (hcomp F'.counit α) (leftUnitor n) (Category.comp_id (𝟙 c)) (Category.comp_id g))
        (Category.comp_id f) (Category.id_comp g) = α := by
  have h := (Extension.ofConjointLeft F' m).vcomp_desc α
    (h := 𝟙 c) (k := g) (Category.comp_id f) (Category.id_comp g)
  simp only [Extension.ofConjointLeft_desc, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_id] at h
  exact h

/-- Sliding a globular cell `α : Globular m m'` past the left-conjoint extension cell
`(Extension.ofConjointLeft F _).cell`. -/
theorem Extension.ofConjointLeft_cell_vcomp_hcomp {a b c : D} {f : a ⟶ c}
    (F : Conjoint f) {m m' : Loose a b} (α : Globular m m') :
    vcomp (Extension.ofConjointLeft F m).cell (hcomp (cellId F.loose) α)
        (Category.comp_id f) (Category.comp_id (𝟙 b)) =
      vcomp α (Extension.ofConjointLeft F m').cell
        (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
  -- The constructors are the tight-opposite transports of these restrictions.
  have h := congrArg TightOp.Cell.unop
    (Restriction.hcomp_vcomp_ofCompanionLeft_cell
      ((Companion.tightOpEquivConjoint f).symm F) (TightOp.Cell.op α))
  rw [TightOp.unop_vcomp] at h
  exact h

/-- A companion `G` of `g : b ⟶ d` gives an extension of `m : Loose a b` along `(𝟙 a, g)` with
underlying loose arrow `m ⊙ G.loose`. Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
def Extension.ofCompanionRight {a b d : D} {g : b ⟶ d} (m : Loose a b) (G : Companion g) :
    Extension (𝟙 a) m g :=
  Restriction.tightOpEquivExtension (𝟙 a) m g
    (Restriction.ofConjointRight (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G))

@[simp]
theorem Extension.ofCompanionRight_loose {a b d : D} {g : b ⟶ d} (m : Loose a b) (G : Companion g) :
    (Extension.ofCompanionRight m G).loose = m ⊙ G.loose := (rfl)

@[simp]
theorem Extension.ofCompanionRight_cell {a b d : D} {g : b ⟶ d} (m : Loose a b) (G : Companion g) :
    (Extension.ofCompanionRight m G).cell =
      vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g) := (rfl)

@[simp]
theorem Extension.ofCompanionRight_desc {a b d c' d' : D} {g : b ⟶ d} (m : Loose a b)
    (G : Companion g) {p : Loose c' d'} {h : a ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : 𝟙 a ≫ h = f') (hg : g ≫ k = g') :
    (Extension.ofCompanionRight m G).desc θ hf hg =
      vcomp
        (hcomp θ (vcomp G.counit (unitCell k) hg (Category.id_comp k)))
        (rightUnitor p) (by rw [Category.comp_id, ← hf, Category.id_comp])
        (Category.comp_id k) := by
  have h0 := congrArg TightOp.Cell.unop
    (Restriction.ofConjointRight_lift (TightOp.opLoose m)
      ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.Cell.op θ)
      (congrArg Quiver.Hom.op hf) (congrArg Quiver.Hom.op hg))
  simp only [TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_rightUnitorInv,
    TightOp.unop_unitCell, Conjoint.tightOpEquivCompanion_symm_unit,
    Quiver.Hom.unop_op, unop_op] at h0
  exact h0

/-- Composing `hcomp (Extension.ofCompanionRight m G).cell G.counit` with `rightUnitor` gives
the identity globular cell on `(Extension.ofCompanionRight m G).loose`. -/
theorem Extension.ofCompanionRight_hcomp_cell_counit_vcomp_rightUnitor {a b d : D} {g : b ⟶ d}
    (m : Loose a b) (G : Companion g) :
    vcomp (hcomp (Extension.ofCompanionRight m G).cell G.counit)
        (rightUnitor (Extension.ofCompanionRight m G).loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d)) =
      cellId (Extension.ofCompanionRight m G).loose := by
  have h := (Extension.ofCompanionRight m G).desc_self
  simp only [Extension.ofCompanionRight_desc, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_id] at h
  exact h

/-- The right-companion extension cell followed by `hcomp α G.counit` and
`rightUnitor n` recovers `α` exactly. -/
theorem Extension.ofCompanionRight_cell_vcomp_hcomp_counit {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (G : Companion g) (α : Cell m n f g) :
    vcomp (Extension.ofCompanionRight m G).cell
        (vcomp (hcomp α G.counit) (rightUnitor n) (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.comp_id g) = α := by
  have h := (Extension.ofCompanionRight m G).vcomp_desc α
    (h := f) (k := 𝟙 d) (Category.id_comp f) (Category.comp_id g)
  simp only [Extension.ofCompanionRight_desc, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_id] at h
  exact h

/-- Sliding a globular cell `β : Globular m m'` past the right-companion extension cell
`(Extension.ofCompanionRight _ G).cell`. -/
theorem Extension.ofCompanionRight_cell_vcomp_hcomp {a b d : D} {g : b ⟶ d}
    {m m' : Loose a b} (β : Globular m m') (G : Companion g) :
    vcomp (Extension.ofCompanionRight m G).cell (hcomp β (cellId G.loose))
        (Category.comp_id (𝟙 a)) (Category.comp_id g) =
      vcomp β (Extension.ofCompanionRight m' G).cell
        (Category.id_comp (𝟙 a)) (Category.id_comp g) := by
  -- The constructors are the tight-opposite transports of these restrictions.
  have h := congrArg TightOp.Cell.unop
    (Restriction.hcomp_vcomp_ofConjointRight_cell
      (TightOp.Cell.op β) ((Conjoint.tightOpEquivCompanion g).symm G))
  rw [TightOp.unop_vcomp] at h
  exact h

/-- A conjoint `F` of `f : a ⟶ c` and a companion `G` of `g : b ⟶ d` give an extension of
`m : Loose a b` along `(f, g)` with loose arrow `(F.loose ⊙ m) ⊙ G.loose`. Exposed so `loose`
and `cell` types reduce definitionally. -/
@[expose]
def Extension.ofConjointCompanion {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g) : Extension f m g :=
  Restriction.tightOpEquivExtension f m g
    (Restriction.ofCompanionConjoint ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G))

@[simp]
theorem Extension.ofConjointCompanion_loose {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g) :
    (Extension.ofConjointCompanion F m G).loose = (F.loose ⊙ m) ⊙ G.loose := (rfl)

@[simp]
theorem Extension.ofConjointCompanion_desc {a b c d c' d' : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g)
    {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : f ≫ h = f') (hg : g ≫ k = g') :
    (Extension.ofConjointCompanion F m G).desc θ hf hg =
      vcomp
        (hcomp
          (vcomp
            (hcomp (vcomp F.counit (unitCell h) (Category.id_comp h) hf) θ)
            (leftUnitor p) (Category.comp_id h) (Category.comp_id g'))
          (vcomp G.counit (unitCell k) hg (Category.id_comp k)))
        (rightUnitor p) (Category.comp_id h) (Category.comp_id k) := by
  have h := congrArg TightOp.Cell.unop
    (Restriction.ofCompanionConjoint_lift ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G)
      (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf) (congrArg Quiver.Hom.op hg))
  simp only [TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_rightUnitorInv,
    TightOp.unop_leftUnitorInv, TightOp.unop_unitCell,
    Companion.tightOpEquivConjoint_symm_unit, Conjoint.tightOpEquivCompanion_symm_unit,
    Quiver.Hom.unop_op, unop_op] at h
  exact h

/-- The opcartesian cell of `Extension.ofConjointCompanion` expressed as the two inverse unitors
followed by the horizontal composite of `F.unit`, `cellId m`, and `G.unit`. -/
theorem Extension.ofConjointCompanion_cell_eq {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g) :
    (Extension.ofConjointCompanion F m G).cell =
      vcomp
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp F.unit (cellId m)) G.unit) (Category.id_comp f) (Category.id_comp g) := by
  have h := congrArg TightOp.Cell.unop
    (Restriction.ofCompanionConjoint_cell_eq ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G))
  simp only [TightOp.unop_vcomp, TightOp.unop_leftUnitor, TightOp.unop_rightUnitor,
    TightOp.unop_hcomp, TightOp.unop_cellId, unop_id, unop_op] at h
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)] at h
  exact h

/-- Pasting a two-sided companion–conjoint restriction cell with a two-sided conjoint–companion
extension cell cancels the intermediate unitors. -/
theorem Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell
    {a' b' a b x y : D} {h : a' ⟶ a} {k : b' ⟶ b} {p : a ⟶ x} {q : b ⟶ y}
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (Restriction.ofCompanionConjoint H m K').cell
        (Extension.ofConjointCompanion P' m Q).cell rfl rfl =
      vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl := by
  suffices hcell :
      vcomp
          (vcomp (vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
              (rightUnitor (looseId a ⊙ m)) (Category.comp_id h) (Category.comp_id k))
            (leftUnitor m) (Category.comp_id h) (Category.comp_id k))
          (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
              (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
            (hcomp (hcomp P'.unit (cellId m)) Q.unit) (Category.id_comp p) (Category.id_comp q))
          rfl rfl =
        vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
          (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl by
    rw [Restriction.ofCompanionConjoint_cell_eq, Extension.ofConjointCompanion_cell_eq]
    exact hcell
  rw [PseudoDoubleCategory.vcomp_assoc
      (vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit) (rightUnitor (looseId a ⊙ m))
        (Category.comp_id h) (Category.comp_id k))
      (leftUnitor m) _ (f₂₃ := p) (g₂₃ := q),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (hcomp (hcomp P'.unit (cellId m)) Q.unit) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m) (leftUnitorInv m)
      (rightUnitorInv (looseId a ⊙ m)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp H.counit (cellId m)) K'.counit) (rightUnitor (looseId a ⊙ m)) _
      (f₂₃ := p) (g₂₃ := q),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId a ⊙ m))
      (rightUnitorInv (looseId a ⊙ m)) (hcomp (hcomp P'.unit (cellId m)) Q.unit)
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]

/-- Reassociating the two-sided extension cell factors it as right then left extension. -/
theorem Extension.ofConjointCompanion_cell_vcomp_associator {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} (F' : Conjoint f) (m : Loose a b) (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' m G).cell (associator F'.loose m G.loose)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (Extension.ofCompanionRight m G).cell
        (Extension.ofConjointLeft F' (m ⊙ G.loose)).cell
        (Category.id_comp f) (Category.comp_id g) := by
  have h := congrArg TightOp.Cell.unop
    (Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell
      ((Companion.tightOpEquivConjoint f).symm F') (TightOp.opLoose m)
      ((Conjoint.tightOpEquivCompanion g).symm G))
  -- The one-sided constructors are defined by this tight-opposite transport.
  change vcomp
    (vcomp (Extension.ofCompanionRight m G).cell
      (Extension.ofConjointLeft F' (m ⊙ G.loose)).cell
      (Category.id_comp f) (Category.comp_id g))
    (associatorInv F'.loose m G.loose) (Category.comp_id f) (Category.comp_id g) =
      (Extension.ofConjointCompanion F' m G).cell at h
  rw [← h]
  refine (PseudoDoubleCategory.vcomp_assoc
    (vcomp (Extension.ofCompanionRight m G).cell
      (Extension.ofConjointLeft F' (m ⊙ G.loose)).cell
      (Category.id_comp f) (Category.comp_id g))
    (associatorInv F'.loose m G.loose) (associator F'.loose m G.loose)
    (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)).trans ?_
  exact (congrArg (vcomp _ · (Category.comp_id f) (Category.comp_id g))
    (PseudoDoubleCategory.associatorInv_vcomp F'.loose m G.loose)).trans
    (PseudoDoubleCategory.vcomp_id _)

/-- Left then right one-sided extension cells compose to the two-sided extension cell. -/
theorem Extension.ofConjointLeft_cell_vcomp_ofCompanionRight_cell {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} (F' : Conjoint f) (m : Loose a b) (G : Companion g) :
    vcomp (Extension.ofConjointLeft F' m).cell
        (Extension.ofCompanionRight (F'.loose ⊙ m) G).cell
        (Category.comp_id f) (Category.id_comp g) =
      (Extension.ofConjointCompanion F' m G).cell := by
  exact (congrArg TightOp.Cell.unop
    (Restriction.ofCompanionConjoint_cell ((Companion.tightOpEquivConjoint f).symm F')
      (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G))).symm


/-- A companion of `f` and a conjoint of `g` give a restriction of `n` along `(f, g)` whose
loose arrow is `(F.loose ⊙ n) ⊙ G.loose`. -/
theorem exists_restriction_of_companion_of_conjoint {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (n : Loose c d) :
    ∃ R : Restriction f n g, R.loose = (F.loose ⊙ n) ⊙ G.loose :=
  ⟨Restriction.ofCompanionConjoint F n G, rfl⟩

/-- A conjoint of `f` and a companion of `g` give an extension of `m` along `(f, g)` whose
loose arrow is `(F.loose ⊙ m) ⊙ G.loose`. -/
theorem exists_extension_of_conjoint_of_companion {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) :
    ∃ E : Extension f m g, E.loose = (F.loose ⊙ m) ⊙ G.loose :=
  ⟨Extension.ofConjointCompanion F m G, rfl⟩

/-- The counit cell of a companion is cartesian. -/
instance isCartesianCell_companion_counit {a b : D} {f : a ⟶ b} (F : Companion f) :
    IsCartesianCell F.counit := by
  have hcell : (Restriction.ofCompanionLeft F (looseId b)).cell =
      vcomp (rightUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
    rw [Restriction.ofCompanionLeft_cell, ← PseudoDoubleCategory.unitCell_id b,
      PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
      PseudoDoubleCategory.rightUnitor_naturality F.counit]
  have hc : IsCartesianCell
      (vcomp (rightUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 b))) := by
    rw [← hcell]
    exact (Restriction.ofCompanionLeft F (looseId b)).isCartesianCell
  exact (IsCartesianCell.iso_vcomp_iff (rightUnitor F.loose) F.counit).mp hc

/-- The counit cell of a conjoint is cartesian. -/
instance isCartesianCell_conjoint_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    IsCartesianCell G.counit :=
  (isCartesianCell_looseOp_iff ((Companion.looseOpEquivConjoint f).symm G).counit).mp inferInstance

/-- The unit cell of a companion is opcartesian. -/
instance isOpcartesianCell_companion_unit {a b : D} {f : a ⟶ b} (F : Companion f) :
    IsOpcartesianCell F.unit :=
  (isCartesianCell_tightOp_iff ((Conjoint.tightOpEquivCompanion f).symm F).counit).mp inferInstance

/-- The unit cell of a conjoint is opcartesian. -/
instance isOpcartesianCell_conjoint_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    IsOpcartesianCell G.unit :=
  (isCartesianCell_tightOp_iff ((Companion.tightOpEquivConjoint f).symm G).counit).mp inferInstance

/-- Package a companion `F` of `f : a ⟶ b` as a restriction of `looseId b` along `(f, 𝟙 b)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Restriction.ofCompanion {a b : D} {f : a ⟶ b} (F : Companion f) :
    Restriction f (looseId b) (𝟙 b) :=
  Restriction.ofIsCartesianCell F.counit

@[simp]
theorem Restriction.ofCompanion_loose {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Restriction.ofCompanion F).loose = F.loose := (rfl)

@[simp]
theorem Restriction.ofCompanion_cell {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Restriction.ofCompanion F).cell = F.counit := (rfl)

@[simp]
theorem Restriction.ofCompanion_lift {a b a' b' : D} {f : a ⟶ b} (F : Companion f)
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ b} {g' : b' ⟶ b}
    (θ : Cell p (looseId b) f' g') (hf : h ≫ f = f') (hg : k ≫ 𝟙 b = g') :
    (Restriction.ofCompanion F).lift θ hf hg =
      IsCartesianCell.lift F.counit θ hf hg := (rfl)

/-- Package a conjoint `G` of `f : a ⟶ b` as a restriction of `looseId b` along `(𝟙 b, f)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Restriction.ofConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Restriction (𝟙 b) (looseId b) f :=
  Restriction.ofIsCartesianCell G.counit

@[simp]
theorem Restriction.ofConjoint_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Restriction.ofConjoint G).loose = G.loose := (rfl)

@[simp]
theorem Restriction.ofConjoint_cell {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Restriction.ofConjoint G).cell = G.counit := (rfl)

@[simp]
theorem Restriction.ofConjoint_lift {a b a' b' : D} {f : a ⟶ b} (G : Conjoint f)
    {p : Loose a' b'} {h : a' ⟶ b} {k : b' ⟶ a} {f' : a' ⟶ b} {g' : b' ⟶ b}
    (θ : Cell p (looseId b) f' g') (hf : h ≫ 𝟙 b = f') (hg : k ≫ f = g') :
    (Restriction.ofConjoint G).lift θ hf hg =
      IsCartesianCell.lift G.counit θ hf hg := (rfl)

/-- Package a companion `F` of `f : a ⟶ b` as an extension of `looseId a` along `(𝟙 a, f)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Extension.ofCompanion {a b : D} {f : a ⟶ b} (F : Companion f) :
    Extension (𝟙 a) (looseId a) f :=
  Extension.ofIsOpcartesianCell F.unit

@[simp]
theorem Extension.ofCompanion_loose {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Extension.ofCompanion F).loose = F.loose := (rfl)

@[simp]
theorem Extension.ofCompanion_cell {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Extension.ofCompanion F).cell = F.unit := (rfl)

@[simp]
theorem Extension.ofCompanion_desc {a b c' d' : D} {f : a ⟶ b} (F : Companion f)
    {p : Loose c' d'} {h : a ⟶ c'} {k : b ⟶ d'} {f' : a ⟶ c'} {g' : a ⟶ d'}
    (θ : Cell (looseId a) p f' g') (hf : 𝟙 a ≫ h = f') (hg : f ≫ k = g') :
    (Extension.ofCompanion F).desc θ hf hg =
      IsOpcartesianCell.desc F.unit θ hf hg := (rfl)

/-- Package a conjoint `G` of `f : a ⟶ b` as an extension of `looseId a` along `(f, 𝟙 a)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Extension.ofConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Extension f (looseId a) (𝟙 a) :=
  Extension.ofIsOpcartesianCell G.unit

@[simp]
theorem Extension.ofConjoint_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Extension.ofConjoint G).loose = G.loose := (rfl)

@[simp]
theorem Extension.ofConjoint_cell {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Extension.ofConjoint G).cell = G.unit := (rfl)

@[simp]
theorem Extension.ofConjoint_desc {a b c' d' : D} {f : a ⟶ b} (G : Conjoint f)
    {p : Loose c' d'} {h : b ⟶ c'} {k : a ⟶ d'} {f' : a ⟶ c'} {g' : a ⟶ d'}
    (θ : Cell (looseId a) p f' g') (hf : f ≫ h = f') (hg : 𝟙 a ≫ k = g') :
    (Extension.ofConjoint G).desc θ hf hg =
      IsOpcartesianCell.desc G.unit θ hf hg := (rfl)

end CompanionConjointFormulas

/-! ### Companions and conjoints from restrictions and extensions -/

section OfRestrictionExtension

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem Companion.ofRestriction_horizontal_zigzag {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) :
    vcomp (vcomp (leftUnitorInv R.loose)
        (hcomp (R.lift (unitCell f) (Category.id_comp f) (Category.comp_id f)) R.cell)
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor R.loose) (Category.id_comp _) (Category.id_comp _) = cellId R.loose := by
  refine IsCartesianCell.vcomp_ext R.cell (Category.id_comp f) (Category.id_comp (𝟙 b)) ?_
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc _ (rightUnitor R.loose) R.cell
      (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.rightUnitor_naturality R.cell,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp R.cell (unitCell (𝟙 b))) (rightUnitor (looseId b))
      (f₁₂ := f) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv R.loose) _ (hcomp R.cell (unitCell (𝟙 b)))
      (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id f)
      (hh := Category.comp_id (𝟙 b)),
    R.lift_vcomp, PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- A restriction of `looseId b` along `(f, 𝟙 b)` exhibits a companion of `f : a ⟶ b`. Exposed
so consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Companion.ofRestriction {a b : D} {f : a ⟶ b} (R : Restriction f (looseId b) (𝟙 b)) :
    Companion f where
  loose := R.loose
  counit := R.cell
  unit := R.lift (unitCell f) (Category.id_comp f) (Category.comp_id f)
  unit_vcomp_counit := R.lift_vcomp (unitCell f) (Category.id_comp f) (Category.comp_id f)
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact Companion.ofRestriction_horizontal_zigzag R

@[simp]
theorem Companion.ofRestriction_loose {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) : (Companion.ofRestriction R).loose = R.loose := (rfl)

@[simp]
theorem Companion.ofRestriction_counit {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) : (Companion.ofRestriction R).counit = R.cell := (rfl)

@[simp]
theorem Companion.ofRestriction_unit {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) :
    (Companion.ofRestriction R).unit =
      R.lift (unitCell f) (Category.id_comp f) (Category.comp_id f) := (rfl)

/-- A restriction of `looseId b` along `(𝟙 b, f)` exhibits a conjoint of `f : a ⟶ b`. Exposed so
consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Conjoint.ofRestriction {a b : D} {f : a ⟶ b} (R : Restriction (𝟙 b) (looseId b) f) :
    Conjoint f :=
  Companion.looseOpEquivConjoint f
    (Companion.ofRestriction ((Restriction.looseOpEquiv (𝟙 b) (looseId b) f).symm R))

@[simp]
theorem Conjoint.ofRestriction_loose {a b : D} {f : a ⟶ b}
    (R : Restriction (𝟙 b) (looseId b) f) : (Conjoint.ofRestriction R).loose = R.loose := (rfl)

@[simp]
theorem Conjoint.ofRestriction_counit {a b : D} {f : a ⟶ b}
    (R : Restriction (𝟙 b) (looseId b) f) : (Conjoint.ofRestriction R).counit = R.cell := (rfl)

@[simp]
theorem Conjoint.ofRestriction_unit {a b : D} {f : a ⟶ b}
    (R : Restriction (𝟙 b) (looseId b) f) :
    (Conjoint.ofRestriction R).unit =
      R.lift (unitCell f) (Category.comp_id f) (Category.id_comp f) := (rfl)

/-- An extension of `looseId a` along `(𝟙 a, f)` exhibits a companion of `f : a ⟶ b`. Exposed so
consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Companion.ofExtension {a b : D} {f : a ⟶ b} (E : Extension (𝟙 a) (looseId a) f) :
    Companion f :=
  Conjoint.tightOpEquivCompanion f
    (Conjoint.ofRestriction ((Restriction.tightOpEquivExtension (𝟙 a) (looseId a) f).symm E))

@[simp]
theorem Companion.ofExtension_loose {a b : D} {f : a ⟶ b}
    (E : Extension (𝟙 a) (looseId a) f) : (Companion.ofExtension E).loose = E.loose := (rfl)

@[simp]
theorem Companion.ofExtension_counit {a b : D} {f : a ⟶ b}
    (E : Extension (𝟙 a) (looseId a) f) :
    (Companion.ofExtension E).counit =
      E.desc (unitCell f) (Category.id_comp f) (Category.comp_id f) := (rfl)

@[simp]
theorem Companion.ofExtension_unit {a b : D} {f : a ⟶ b}
    (E : Extension (𝟙 a) (looseId a) f) : (Companion.ofExtension E).unit = E.cell := (rfl)

/-- An extension of `looseId a` along `(f, 𝟙 a)` exhibits a conjoint of `f : a ⟶ b`. Exposed so
consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Conjoint.ofExtension {a b : D} {f : a ⟶ b} (E : Extension f (looseId a) (𝟙 a)) :
    Conjoint f :=
  Companion.tightOpEquivConjoint f
    (Companion.ofRestriction ((Restriction.tightOpEquivExtension f (looseId a) (𝟙 a)).symm E))

@[simp]
theorem Conjoint.ofExtension_loose {a b : D} {f : a ⟶ b}
    (E : Extension f (looseId a) (𝟙 a)) : (Conjoint.ofExtension E).loose = E.loose := (rfl)

@[simp]
theorem Conjoint.ofExtension_counit {a b : D} {f : a ⟶ b}
    (E : Extension f (looseId a) (𝟙 a)) :
    (Conjoint.ofExtension E).counit =
      E.desc (unitCell f) (Category.comp_id f) (Category.id_comp f) := (rfl)

@[simp]
theorem Conjoint.ofExtension_unit {a b : D} {f : a ⟶ b}
    (E : Extension f (looseId a) (𝟙 a)) : (Conjoint.ofExtension E).unit = E.cell := (rfl)

end OfRestrictionExtension

/-! ### Equipments and Shulman's characterization theorem -/

section EquipmentStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A pseudo double category is an *equipment* (framed bicategory / fibrant double category)
when every tight arrow has a companion and a conjoint. -/
class IsEquipment (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] : Prop
    extends HasCompanions.{u, v, w, x} D, HasConjoints.{u, v, w, x} D

theorem isEquipment_iff :
    IsEquipment.{u, v, w, x} D ↔ HasCompanions.{u, v, w, x} D ∧ HasConjoints.{u, v, w, x} D :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => ⟨⟩⟩

/-- Construct `IsEquipment D` from `HasCompanions D` and `HasConjoints D`. -/
theorem IsEquipment.of_hasCompanions_hasConjoints [HasCompanions D] [HasConjoints D] :
    IsEquipment D :=
  ⟨⟩

@[simp]
theorem isEquipment_looseOp_iff : IsEquipment (LooseOp D) ↔ IsEquipment D := by
  simp [isEquipment_iff, and_comm]

instance LooseOp.isEquipment [IsEquipment D] : IsEquipment (LooseOp D) :=
  (isEquipment_looseOp_iff (D := D)).mpr inferInstance

end EquipmentStruct

section EquipmentCharacterization

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

@[simp]
theorem isEquipment_tightOp_iff : IsEquipment Dᵒᵖ ↔ IsEquipment D := by
  simp [isEquipment_iff, and_comm]

instance TightOp.isEquipment [IsEquipment D] : IsEquipment Dᵒᵖ :=
  (isEquipment_tightOp_iff (D := D)).mpr inferInstance

/-- Shulman's characterization of equipments (conditions 1 and 3): a pseudo double category is
an equipment iff `srcTgt D : LooseArrow D ⥤ D × D` is a fibration. -/
theorem isEquipment_iff_isFibered_srcTgt :
    IsEquipment.{u, v, w, x} D ↔ (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered := by
  rw [isEquipment_iff, isFibered_srcTgt_iff_nonempty_restriction]
  constructor
  · rintro ⟨_, _⟩ _ _ _ _ f n g
    exact ⟨Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)⟩
  · intro h
    refine ⟨⟨fun {a b} f => ⟨Companion.ofRestriction (h f (looseId b) (𝟙 b)).some⟩⟩,
      ⟨fun {a b} f => ⟨Conjoint.ofRestriction (h (𝟙 b) (looseId b) f).some⟩⟩⟩

/-- Shulman's characterization of equipments (conditions 2 and 3): a pseudo double category is
an equipment iff `srcTgt D` is an opfibration, stated as `(srcTgt D).op.IsFibered`. -/
theorem isEquipment_iff_isFibered_srcTgt_op :
    IsEquipment.{u, v, w, x} D ↔ (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered := by
  rw [← isEquipment_tightOp_iff, isEquipment_iff_isFibered_srcTgt,
    isFibered_srcTgt_tightOp_iff_isFibered_srcTgt_op]

/-- `srcTgt D` is a fibration iff `(srcTgt D).op` is a fibration. -/
theorem isFibered_srcTgt_iff_isFibered_srcTgt_op :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered ↔
      (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered :=
  (isEquipment_iff_isFibered_srcTgt D).symm.trans (isEquipment_iff_isFibered_srcTgt_op D)

variable {D}

instance IsEquipment.isFibered_srcTgt [h : IsEquipment D] :
    (PseudoDoubleCategory.srcTgt D).IsFibered :=
  (isEquipment_iff_isFibered_srcTgt D).mp h

instance IsEquipment.isFibered_srcTgt_op [h : IsEquipment D] :
    (PseudoDoubleCategory.srcTgt D).op.IsFibered :=
  (isEquipment_iff_isFibered_srcTgt_op D).mp h

/-- Any pseudo double category whose tight category is subsingleton and thin is an equipment,
since every tight arrow is equal to an identity arrow. -/
theorem IsEquipment.of_subsingleton_isThin [Subsingleton D] [Quiver.IsThin D] :
    IsEquipment D where
  nonempty_companion {a b} f := by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact ⟨(Companion.id a).cast (Subsingleton.elim _ f)⟩
  nonempty_conjoint {a b} f := by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact ⟨(Conjoint.id a).cast (Subsingleton.elim _ f)⟩

end EquipmentCharacterization

/-! ### Chosen restrictions, extensions, and companion/conjoint comparisons -/

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- The chosen restriction `(f_! ⊙ n) ⊙ g^*` of `n : Loose c d` along `f : a ⟶ c` and
`g : b ⟶ d` in an equipment. Exposed so cells into and out of `restrict` have their concrete
composite endpoints. -/
@[expose]
noncomputable def restrict {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) : Loose a b :=
  ((Companion.choose f).loose ⊙ n) ⊙ (Conjoint.choose g).loose

/-- The cartesian cell witnessing `IsEquipment.restrict f n g` as a restriction of `n` along
`(f, g)`. -/
noncomputable def restrictCell {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    Cell (restrict f n g) n f g :=
  (Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)).cell

/-- Explicit pasting formula for `IsEquipment.restrictCell`. -/
theorem restrictCell_eq {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    restrictCell f n g =
      vcomp
        (vcomp (hcomp (hcomp (Companion.choose f).counit (cellId n)) (Conjoint.choose g).counit)
          (rightUnitor (looseId c ⊙ n)) (Category.comp_id f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) :=
  Restriction.ofCompanionConjoint_cell_eq (Companion.choose f) n (Conjoint.choose g)

/-- Rewriting bridge between `restrictCell` and `Restriction.ofCompanionConjoint`. -/
theorem restrictCell_eq_ofCompanionConjoint {a b c d : D} (f : a ⟶ c) (n : Loose c d)
    (g : b ⟶ d) :
    restrictCell f n g =
      (Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)).cell :=
  (restrictCell_eq f n g).trans
    (Restriction.ofCompanionConjoint_cell_eq (Companion.choose f) n (Conjoint.choose g)).symm

instance isCartesianCell_restrictCell {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    IsCartesianCell (restrictCell f n g) :=
  (Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)).isCartesianCell

/-- The chosen extension `(f^* ⊙ m) ⊙ g_!` of `m : Loose a b` along `f : a ⟶ c` and
`g : b ⟶ d` in an equipment. Exposed so cells into and out of `extend` have their concrete
composite endpoints. -/
@[expose]
noncomputable def extend {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) : Loose c d :=
  ((Conjoint.choose f).loose ⊙ m) ⊙ (Companion.choose g).loose

/-- The opcartesian cell witnessing `IsEquipment.extend f m g` as an extension of `m` along
`(f, g)`. -/
noncomputable def extendCell {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    Cell m (extend f m g) f g :=
  (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose g)).cell

/-- Explicit pasting formula for `IsEquipment.extendCell`. -/
theorem extendCell_eq {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    extendCell f m g =
      vcomp
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp (Conjoint.choose f).unit (cellId m)) (Companion.choose g).unit)
        (Category.id_comp f) (Category.id_comp g) :=
  Extension.ofConjointCompanion_cell_eq (Conjoint.choose f) m (Companion.choose g)

/-- Rewriting bridge between `extendCell` and `Extension.ofConjointCompanion`. -/
theorem extendCell_eq_ofConjointCompanion {a b c d : D} (f : a ⟶ c) (m : Loose a b)
    (g : b ⟶ d) :
    extendCell f m g =
      (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose g)).cell :=
  (extendCell_eq f m g).trans
    (Extension.ofConjointCompanion_cell_eq (Conjoint.choose f) m (Companion.choose g)).symm

instance isOpcartesianCell_extendCell {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    IsOpcartesianCell (extendCell f m g) :=
  (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose g)).isOpcartesianCell

/-- Canonical globular isomorphism `f_! ≅ restrict f (looseId c) (𝟙 c)`. -/
noncomputable def companionIsoRestrict {a c : D} (f : a ⟶ c) :
    GlobularIso (Companion.choose f).loose (restrict f (looseId c) (𝟙 c)) :=
  (Restriction.ofCompanion (Companion.choose f)).uniqueUpToIso
    (Restriction.ofCompanionConjoint (Companion.choose f) (looseId c) (Conjoint.choose (𝟙 c)))

@[simp]
theorem companionIsoRestrict_hom_vcomp_restrictCell {a c : D} (f : a ⟶ c) :
    vcomp (companionIsoRestrict f).hom (restrictCell f (looseId c) (𝟙 c))
        (Category.id_comp f) (Category.id_comp (𝟙 c)) =
      (Companion.choose f).counit :=
  Restriction.uniqueUpToIso_hom_vcomp_cell _ _

@[simp]
theorem companionIsoRestrict_inv_vcomp_counit {a c : D} (f : a ⟶ c) :
    vcomp (companionIsoRestrict f).inv (Companion.choose f).counit
        (Category.id_comp f) (Category.id_comp (𝟙 c)) =
      restrictCell f (looseId c) (𝟙 c) :=
  Restriction.uniqueUpToIso_inv_vcomp_cell _ _

/-- Canonical globular isomorphism `f_! ≅ extend (𝟙 a) (looseId a) f`. -/
noncomputable def companionIsoExtend {a c : D} (f : a ⟶ c) :
    GlobularIso (Companion.choose f).loose (extend (𝟙 a) (looseId a) f) :=
  (Extension.ofCompanion (Companion.choose f)).uniqueUpToIso
    (Extension.ofConjointCompanion (Conjoint.choose (𝟙 a)) (looseId a) (Companion.choose f))

@[simp]
theorem unit_vcomp_companionIsoExtend_hom {a c : D} (f : a ⟶ c) :
    vcomp (Companion.choose f).unit (companionIsoExtend f).hom
        (Category.comp_id (𝟙 a)) (Category.comp_id f) =
      extendCell (𝟙 a) (looseId a) f :=
  Extension.cell_vcomp_uniqueUpToIso_hom (Extension.ofCompanion (Companion.choose f))
    (Extension.ofConjointCompanion (Conjoint.choose (𝟙 a)) (looseId a) (Companion.choose f))

@[simp]
theorem extendCell_vcomp_companionIsoExtend_inv {a c : D} (f : a ⟶ c) :
    vcomp (extendCell (𝟙 a) (looseId a) f) (companionIsoExtend f).inv
        (Category.comp_id (𝟙 a)) (Category.comp_id f) =
      (Companion.choose f).unit :=
  Extension.cell_vcomp_uniqueUpToIso_inv _ _

/-- Canonical globular isomorphism `restrict f (looseId c) (𝟙 c) ≅ extend (𝟙 a) (looseId a) f`. -/
noncomputable def restrictIsoExtendCompanion {a c : D} (f : a ⟶ c) :
    GlobularIso (restrict f (looseId c) (𝟙 c)) (extend (𝟙 a) (looseId a) f) :=
  (companionIsoRestrict f).symm.trans (companionIsoExtend f) (Iso.refl_trans _) (Iso.refl_trans _)

@[simp]
theorem restrictIsoExtendCompanion_hom {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendCompanion f).hom =
      Globular.comp (companionIsoRestrict f).inv (companionIsoExtend f).hom := by
  unfold restrictIsoExtendCompanion
  rw [GlobularIso.trans_hom (companionIsoRestrict f).symm (companionIsoExtend f), CellIso.symm_hom]

@[simp]
theorem restrictIsoExtendCompanion_inv {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendCompanion f).inv =
      Globular.comp (companionIsoExtend f).inv (companionIsoRestrict f).hom := by
  unfold restrictIsoExtendCompanion
  rw [GlobularIso.trans_inv (companionIsoRestrict f).symm (companionIsoExtend f), CellIso.symm_inv]

/-- Canonical globular isomorphism `f^* ≅ restrict (𝟙 c) (looseId c) f`. -/
noncomputable def conjointIsoRestrict {a c : D} (f : a ⟶ c) :
    GlobularIso (Conjoint.choose f).loose (restrict (𝟙 c) (looseId c) f) :=
  (Restriction.ofConjoint (Conjoint.choose f)).uniqueUpToIso
    (Restriction.ofCompanionConjoint (Companion.choose (𝟙 c)) (looseId c) (Conjoint.choose f))

@[simp]
theorem conjointIsoRestrict_hom_vcomp_restrictCell {a c : D} (f : a ⟶ c) :
    vcomp (conjointIsoRestrict f).hom (restrictCell (𝟙 c) (looseId c) f)
        (Category.id_comp (𝟙 c)) (Category.id_comp f) =
      (Conjoint.choose f).counit :=
  Restriction.uniqueUpToIso_hom_vcomp_cell _ _

@[simp]
theorem conjointIsoRestrict_inv_vcomp_counit {a c : D} (f : a ⟶ c) :
    vcomp (conjointIsoRestrict f).inv (Conjoint.choose f).counit
        (Category.id_comp (𝟙 c)) (Category.id_comp f) =
      restrictCell (𝟙 c) (looseId c) f :=
  Restriction.uniqueUpToIso_inv_vcomp_cell _ _

/-- Canonical globular isomorphism `f^* ≅ extend f (looseId a) (𝟙 a)`. -/
noncomputable def conjointIsoExtend {a c : D} (f : a ⟶ c) :
    GlobularIso (Conjoint.choose f).loose (extend f (looseId a) (𝟙 a)) :=
  (Extension.ofConjoint (Conjoint.choose f)).uniqueUpToIso
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose (𝟙 a)))

@[simp]
theorem unit_vcomp_conjointIsoExtend_hom {a c : D} (f : a ⟶ c) :
    vcomp (Conjoint.choose f).unit (conjointIsoExtend f).hom
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      extendCell f (looseId a) (𝟙 a) :=
  Extension.cell_vcomp_uniqueUpToIso_hom (Extension.ofConjoint (Conjoint.choose f))
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose (𝟙 a)))

@[simp]
theorem extendCell_vcomp_conjointIsoExtend_inv {a c : D} (f : a ⟶ c) :
    vcomp (extendCell f (looseId a) (𝟙 a)) (conjointIsoExtend f).inv
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      (Conjoint.choose f).unit :=
  Extension.cell_vcomp_uniqueUpToIso_inv _ _

/-- Canonical globular isomorphism `restrict (𝟙 c) (looseId c) f ≅ extend f (looseId a) (𝟙 a)`. -/
noncomputable def restrictIsoExtendConjoint {a c : D} (f : a ⟶ c) :
    GlobularIso (restrict (𝟙 c) (looseId c) f) (extend f (looseId a) (𝟙 a)) :=
  (conjointIsoRestrict f).symm.trans (conjointIsoExtend f) (Iso.refl_trans _) (Iso.refl_trans _)

@[simp]
theorem restrictIsoExtendConjoint_hom {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendConjoint f).hom =
      Globular.comp (conjointIsoRestrict f).inv (conjointIsoExtend f).hom := by
  unfold restrictIsoExtendConjoint
  rw [GlobularIso.trans_hom (conjointIsoRestrict f).symm (conjointIsoExtend f), CellIso.symm_hom]

@[simp]
theorem restrictIsoExtendConjoint_inv {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendConjoint f).inv =
      Globular.comp (conjointIsoExtend f).inv (conjointIsoRestrict f).hom := by
  unfold restrictIsoExtendConjoint
  rw [GlobularIso.trans_inv (conjointIsoRestrict f).symm (conjointIsoExtend f), CellIso.symm_inv]

/-- Precomposing `restrictCell f₂ n g₂` with the globular `eqToIso` induced by equal tight frames
`f₁ = f₂` and `g₁ = g₂` gives `restrictCell f₁ n g₁`. -/
theorem eqToIso_restrict_hom_vcomp_restrictCell {a b c d : D}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} (hf : f₁ = f₂) (hg : g₁ = g₂) (n : Loose c d) :
    vcomp (GlobularIso.eqToIso (by rw [hf, hg])).hom (IsEquipment.restrictCell f₂ n g₂)
        (by rw [Iso.refl_hom, Category.id_comp, hf])
        (by rw [Iso.refl_hom, Category.id_comp, hg]) =
      IsEquipment.restrictCell f₁ n g₁ := by
  subst hf hg
  simp [GlobularIso.eqToIso_rfl]

/-- Postcomposing `extendCell f₁ m g₁` with the globular `eqToIso` induced by equal tight frames
`f₁ = f₂` and `g₁ = g₂` gives `extendCell f₂ m g₂`. -/
theorem extendCell_vcomp_eqToIso_extend_hom {a b c d : D}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} (hf : f₁ = f₂) (hg : g₁ = g₂) (m : Loose a b) :
    vcomp (IsEquipment.extendCell f₁ m g₁)
        (GlobularIso.eqToIso (by rw [hf, hg])).hom
        (by rw [Iso.refl_hom, Category.comp_id, hf])
        (by rw [Iso.refl_hom, Category.comp_id, hg]) =
      IsEquipment.extendCell f₂ m g₂ := by
  subst hf hg
  simp [GlobularIso.eqToIso_rfl]

end IsEquipment

end TauCeti
