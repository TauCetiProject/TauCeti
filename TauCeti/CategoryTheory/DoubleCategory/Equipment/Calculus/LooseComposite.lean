/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.BeckChevalley.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley

/-!
# Beck–Chevalley comparison as a loose composite

Consider commuting squares of tight arrows `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v`, with
`h : a' ⟶ a`, `k : b' ⟶ b`, and a loose arrow `m : Loose a b`. In an equipment, restriction and
extension are given by the formulas `restrict h m k = (h_! ⊙ m) ⊙ k^*` and
`extend f n g = (f^* ⊙ n) ⊙ g_!`. Under these formulas the Beck–Chevalley comparison
`extend f (restrict h m k) g ⟶ restrict u (extend p m q) v` is a loose composite of five cells:
the counit of `f^*` followed by the unit of `u_!`, the counit of `h_!` followed by the unit of
`p^*`, the identity cell of `m`, the counit of `k^*` followed by the unit of `q_!`, and the counit
of `g_!` followed by the unit of `v^*`. Grouping the first two and the last two, this says that
the comparison is the loose composite of the comparison cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` of the first
square (`TauCeti.beckChevalleyCell`), the identity cell of `m`, and the comparison cell
`k^* ⊙ g_! ⟶ q_! ⊙ v^*` of the second square, up to associators.

No invertibility assumption is involved: the comparison, defined by the universal property of
restriction and extension cells, is identified with an explicit pasting of binding cells of
companions and conjoints. The first three statements below hold for arbitrary companions and
conjoints, with no equipment assumption.

## Main statements

* `TauCeti.Extension.ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell`:
  pasting the extension cell along `(f, g)` above and the restriction cell along `(u, v)` below
  the loose composite of a cell `α` with binding cells recovers `α`.
* `TauCeti.Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell`: a restriction
  cell followed by an extension cell, both given by the formulas, is a loose composite.
* `TauCeti.Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp`: the Beck–Chevalley comparison
  of the formula restrictions and extensions is a loose composite of binding cells.
* `TauCeti.IsEquipment.beckChevalley_eq_hcomp`: the same for the chosen calculus of an equipment.
* `TauCeti.IsEquipment.beckChevalley_eq_comp_hcomp_beckChevalleyCell`: the chosen comparison is
  the loose composite of the comparison cells of the two squares and the identity cell of `m`,
  conjugated by associators.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Pasting with binding cells -/

/-- The unit of a conjoint `F` of `f`, the counit of `F` followed by the unit of a companion `U`
of `u`, and the counit of `U` paste to the unit cell of `f ≫ u`. -/
private theorem Conjoint.unit_vcomp_vcomp_counit_unit_vcomp_counit {a x' x : D}
    {f : a ⟶ x'} {u : x' ⟶ x} {φ : a ⟶ x} (hφ : f ≫ u = φ) (F : Conjoint f) (U : Companion u) :
    vcomp F.unit (vcomp (vcomp F.counit U.unit (Category.id_comp _) hφ) U.counit
      (Category.id_comp u) (Category.comp_id φ)) hφ (Category.id_comp φ) = unitCell φ := by
  rw [PseudoDoubleCategory.vcomp_assoc F.counit U.unit U.counit (hf₂₃ := Category.id_comp u)
      (hg₂₃ := Category.comp_id u) (hf' := Category.id_comp u) (hg' := hφ),
    U.unit_vcomp_counit, F.unit_vcomp_counit_assoc, PseudoDoubleCategory.unitCell_comp f u hφ]

/-- The unit of a companion `G` of `g`, the counit of `G` followed by the unit of a conjoint `V`
of `v`, and the counit of `V` paste to the unit cell of `g ≫ v`. -/
private theorem Companion.unit_vcomp_vcomp_counit_unit_vcomp_counit {b y' y : D}
    {g : b ⟶ y'} {v : y' ⟶ y} {ψ : b ⟶ y} (hψ : g ≫ v = ψ) (G : Companion g) (V : Conjoint v) :
    vcomp G.unit (vcomp (vcomp G.counit V.unit hψ (Category.id_comp _)) V.counit
      (Category.comp_id ψ) (Category.id_comp v)) (Category.id_comp ψ) hψ = unitCell ψ := by
  rw [PseudoDoubleCategory.vcomp_assoc G.counit V.unit V.counit (hf₂₃ := Category.comp_id v)
      (hg₂₃ := Category.id_comp v) (hf' := hψ) (hg' := Category.id_comp v),
    V.unit_vcomp_counit, G.unit_vcomp_counit_assoc, PseudoDoubleCategory.unitCell_comp g v hψ]

/-- The middle of the pasting in
`TauCeti.Extension.ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell`, before
the unitors: by interchange, the binding cells cancel to unit cells on both sides of `α`. -/
private theorem hcomp_binding_vcomp_eq_hcomp_unitCell {a b x' y' x y : D}
    {f : a ⟶ x'} {g : b ⟶ y'} {u : x' ⟶ x} {v : y' ⟶ y} {φ : a ⟶ x} {ψ : b ⟶ y}
    (hφ : f ≫ u = φ) (hψ : g ≫ v = ψ) (F : Conjoint f) (G : Companion g) (U : Companion u)
    (V : Conjoint v) {m : Loose a b} {n : Loose x y} (α : Cell m n φ ψ) :
    vcomp (hcomp (hcomp F.unit (cellId m)) G.unit)
      (vcomp (hcomp (hcomp (vcomp F.counit U.unit (Category.id_comp _) hφ) α)
          (vcomp G.counit V.unit hψ (Category.id_comp _)))
        (hcomp (hcomp U.counit (cellId n)) V.counit)
        (Category.id_comp u) (Category.id_comp v)) hφ hψ =
      hcomp (hcomp (unitCell φ) α) (unitCell ψ) := by
  rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id ψ),
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id φ),
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp ψ),
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp φ),
    Conjoint.unit_vcomp_vcomp_counit_unit_vcomp_counit,
    Companion.unit_vcomp_vcomp_counit_unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.id_vcomp]

/-- `TauCeti.Extension.ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell` with
the extension and restriction cells unfolded to their pasting formulas. -/
private theorem ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell_aux
    {a b x' y' x y : D}
    {f : a ⟶ x'} {g : b ⟶ y'} {u : x' ⟶ x} {v : y' ⟶ y} {φ : a ⟶ x} {ψ : b ⟶ y}
    (hφ : f ≫ u = φ) (hψ : g ≫ v = ψ) (F : Conjoint f) (G : Companion g) (U : Companion u)
    (V : Conjoint v) {m : Loose a b} {n : Loose x y} (α : Cell m n φ ψ) :
    vcomp (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp F.unit (cellId m)) G.unit) (Category.id_comp f) (Category.id_comp g))
      (vcomp (hcomp (hcomp (vcomp F.counit U.unit (Category.id_comp _) hφ) α)
          (vcomp G.counit V.unit hψ (Category.id_comp _)))
        (vcomp (vcomp (hcomp (hcomp U.counit (cellId n)) V.counit)
          (rightUnitor (looseId x ⊙ n)) (Category.comp_id u) (Category.comp_id v))
          (leftUnitor n) (Category.comp_id u) (Category.comp_id v))
        (Category.id_comp u) (Category.id_comp v)) hφ hψ = α := by
  rw [globular_vcomp_vcomp, vcomp_vcomp_globular (hcomp (hcomp U.counit (cellId n)) V.counit),
    ← vcomp_vcomp_globular _ (hcomp (hcomp U.counit (cellId n)) V.counit),
    ← vcomp_vcomp_globular (hcomp (hcomp F.unit (cellId m)) G.unit),
    hcomp_binding_vcomp_eq_hcomp_unitCell,
    globular_vcomp_vcomp (leftUnitorInv m), ← globular_vcomp_vcomp (rightUnitorInv _),
    ← vcomp_vcomp_globular _ (rightUnitor _),
    rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor, ← globular_vcomp_vcomp,
    leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- Let `f : a ⟶ x'`, `u : x' ⟶ x`, `g : b ⟶ y'`, `v : y' ⟶ y`, with a conjoint `F` of `f`, a
companion `G` of `g`, a companion `U` of `u` and a conjoint `V` of `v`. For a cell
`α : Cell m n φ ψ` with `φ = f ≫ u` and `ψ = g ≫ v`, form the globular cell
`(F.loose ⊙ m) ⊙ G.loose ⟶ (U.loose ⊙ n) ⊙ V.loose` as the loose composite of `α` with the
counit of `F` followed by the unit of `U` on the left and the counit of `G` followed by the unit
of `V` on the right. Pasting it below the extension cell of `m` along `(f, g)` and above the
restriction cell of `n` along `(u, v)` recovers `α`. -/
theorem Extension.ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell
    {a b x' y' x y : D}
    {f : a ⟶ x'} {g : b ⟶ y'} {u : x' ⟶ x} {v : y' ⟶ y} {φ : a ⟶ x} {ψ : b ⟶ y}
    (hφ : f ≫ u = φ) (hψ : g ≫ v = ψ) (F : Conjoint f) (G : Companion g) (U : Companion u)
    (V : Conjoint v) {m : Loose a b} {n : Loose x y} (α : Cell m n φ ψ) :
    vcomp (Extension.ofConjointCompanion F m G).cell
      (vcomp (hcomp (hcomp (vcomp F.counit U.unit (Category.id_comp _) hφ) α)
          (vcomp G.counit V.unit hψ (Category.id_comp _)))
        (Restriction.ofCompanionConjoint U n V).cell
        (Category.id_comp u) (Category.id_comp v)) hφ hψ = α := by
  rw [Extension.ofConjointCompanion_cell_eq, Restriction.ofCompanionConjoint_cell_eq]
  -- The cells now have the concrete loose arrows `(F.loose ⊙ m) ⊙ G.loose` and
  -- `(U.loose ⊙ n) ⊙ V.loose` as endpoints, which are the `loose` fields of the two structures.
  exact ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell_aux hφ hψ F G U V α

/-- `TauCeti.Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell` with the
restriction and extension cells unfolded to their pasting formulas. -/
private theorem ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell_aux {a' b' a b x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {p : a ⟶ x} {q : b ⟶ y} {φ : a' ⟶ x} {ψ : b' ⟶ y}
    (hφ : h ≫ p = φ) (hψ : k ≫ q = ψ) (H : Companion h) (K : Conjoint k) (P : Conjoint p)
    (Q : Companion q) (m : Loose a b) :
    vcomp
      (vcomp (vcomp (hcomp (hcomp H.counit (cellId m)) K.counit) (rightUnitor (looseId a ⊙ m))
          (Category.comp_id h) (Category.comp_id k))
        (leftUnitor m) (Category.comp_id h) (Category.comp_id k))
      (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp P.unit (cellId m)) Q.unit) (Category.id_comp p) (Category.id_comp q))
      hφ hψ =
      hcomp (hcomp (vcomp H.counit P.unit hφ (Category.id_comp _)) (cellId m))
        (vcomp K.counit Q.unit (Category.id_comp _) hψ) := by
  rw [vcomp_vcomp_globular (hcomp (hcomp H.counit (cellId m)) K.counit), vcomp_globular_vcomp,
    ← globular_vcomp_vcomp (vcomp (rightUnitor _) (leftUnitor m)), globular_vcomp_vcomp
      (rightUnitor _), ← globular_vcomp_vcomp (leftUnitor m), leftUnitor_vcomp_inv,
    PseudoDoubleCategory.id_vcomp, rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp (𝟙 b)),
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp (𝟙 a)),
    PseudoDoubleCategory.id_vcomp]

/-- The restriction cell of `m` along `(h, k)` given by a companion `H` of `h` and a conjoint `K`
of `k`, followed by the extension cell of `m` along `(p, q)` given by a conjoint `P` of `p` and a
companion `Q` of `q`, is the loose composite of the counit of `H` followed by the unit of `P`,
the identity cell of `m`, and the counit of `K` followed by the unit of `Q`. -/
theorem Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell {a' b' a b x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {p : a ⟶ x} {q : b ⟶ y} {φ : a' ⟶ x} {ψ : b' ⟶ y}
    (hφ : h ≫ p = φ) (hψ : k ≫ q = ψ) (H : Companion h) (K : Conjoint k) (P : Conjoint p)
    (Q : Companion q) (m : Loose a b) :
    vcomp (Restriction.ofCompanionConjoint H m K).cell (Extension.ofConjointCompanion P m Q).cell
      hφ hψ =
      hcomp (hcomp (vcomp H.counit P.unit hφ (Category.id_comp _)) (cellId m))
        (vcomp K.counit Q.unit (Category.id_comp _) hψ) := by
  rw [Extension.ofConjointCompanion_cell_eq, Restriction.ofCompanionConjoint_cell_eq]
  -- The cells now have the concrete loose arrows `(H.loose ⊙ m) ⊙ K.loose` and
  -- `(P.loose ⊙ m) ⊙ Q.loose` as endpoints, which are the `loose` fields of the two structures.
  exact ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell_aux hφ hψ H K P Q m

/-! ### The Beck–Chevalley comparison -/

/-- For commuting squares `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v` and companions and conjoints of
their sides, the Beck–Chevalley comparison of the restrictions and extensions given by the
formulas `(h_! ⊙ m) ⊙ k^*`, `(p^* ⊙ m) ⊙ q_!`, `(f^* ⊙ n) ⊙ g_!` and `(u_! ⊙ n) ⊙ v^*` is the
loose composite of five cells: the counit of `f^*` followed by the unit of `u_!`, the counit of
`h_!` followed by the unit of `p^*`, the identity cell of `m`, the counit of `k^*` followed by
the unit of `q_!`, and the counit of `g_!` followed by the unit of `v^*`. The common frames
`φ` and `ψ` of the inner cells are arbitrary composites of the two squares. -/
theorem Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp
    {a' b' a b x' y' x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y} {φ : a' ⟶ x} {ψ : b' ⟶ y}
    (s : CommSq h f p u) (t : CommSq k g q v)
    (hφ : f ≫ u = φ) (hφ' : h ≫ p = φ) (hψ : g ≫ v = ψ) (hψ' : k ≫ q = ψ)
    (H : Companion h) (K : Conjoint k) (F : Conjoint f) (G : Companion g)
    (P : Conjoint p) (Q : Companion q) (U : Companion u) (V : Conjoint v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K).beckChevalley (Extension.ofConjointCompanion P m Q)
        (Extension.ofConjointCompanion F (Restriction.ofCompanionConjoint H m K).loose G)
        (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P m Q).loose V) s t =
      hcomp (hcomp (vcomp F.counit U.unit (Category.id_comp _) hφ)
          (hcomp (hcomp (vcomp H.counit P.unit hφ' (Category.id_comp _)) (cellId m))
            (vcomp K.counit Q.unit (Category.id_comp _) hψ')))
        (vcomp G.counit V.unit hψ (Category.id_comp _)) := by
  subst hφ' hψ'
  refine (Restriction.beckChevalley_unique (Restriction.ofCompanionConjoint H m K)
    (Extension.ofConjointCompanion P m Q)
    (Extension.ofConjointCompanion F (Restriction.ofCompanionConjoint H m K).loose G)
    (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P m Q).loose V) s t _
    ?_).symm
  rw [Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell]
  exact Extension.ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell hφ hψ
    F G U V _

/-- Loose composition on the right with a cell `B` sends a cell `K` conjugated by globular cells
`φ` and `ψ` to `hcomp K B` conjugated by the right whiskerings of `φ` and `ψ`. -/
private theorem hcomp_vcomp_vcomp_globular {a b c a' b' c' : D} {m₀ m₁ : Loose a b}
    {n₀ n₁ : Loose a' b'}
    {p : Loose b c} {q : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (φ : Globular m₀ m₁) (K : Cell m₁ n₀ f g) (ψ : Globular n₀ n₁) (B : Cell p q g h) :
    hcomp (vcomp (vcomp φ K (Category.id_comp f) (Category.id_comp g)) ψ
        (Category.comp_id f) (Category.comp_id g)) B =
      vcomp (vcomp (Globular.whiskerRight φ p) (hcomp K B)
          (Category.id_comp f) (Category.id_comp h))
        (Globular.whiskerRight ψ q) (Category.comp_id f) (Category.comp_id h) := by
  have h₁ := PseudoDoubleCategory.interchange (vcomp φ K (Category.id_comp f) (Category.id_comp g))
    ψ (vcomp (cellId p) B (Category.id_comp g) (Category.id_comp h)) (cellId q)
    (Category.comp_id f) (Category.comp_id g) (Category.comp_id h)
  have h₂ := PseudoDoubleCategory.interchange φ K (cellId p) B
    (Category.id_comp f) (Category.id_comp g) (Category.id_comp h)
  rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id] at h₁
  rw [PseudoDoubleCategory.id_vcomp] at h₂
  rw [h₁, h₂, Globular.whiskerRight_def, Globular.whiskerRight_def]

namespace IsEquipment

variable [IsEquipment D] {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The chosen Beck–Chevalley comparison of an equipment is the loose composite of the counit of
`f^*` followed by the unit of `u_!`, the counit of `h_!` followed by the unit of `p^*`, the
identity cell of `m`, the counit of `k^*` followed by the unit of `q_!`, and the counit of `g_!`
followed by the unit of `v^*`. -/
theorem beckChevalley_eq_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      hcomp (hcomp (vcomp (Conjoint.choose f).counit (Companion.choose u).unit
            (Category.id_comp _) rfl)
          (hcomp (hcomp (vcomp (Companion.choose h).counit (Conjoint.choose p).unit s.w
                (Category.id_comp _)) (cellId m))
            (vcomp (Conjoint.choose k).counit (Companion.choose q).unit (Category.id_comp _) rfl)))
        (vcomp (Companion.choose g).counit (Conjoint.choose v).unit t.w.symm
          (Category.id_comp _)) := by
  refine Eq.trans ?_ (Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp s t rfl s.w
    t.w.symm rfl _ _ _ _ _ _ _ _ m)
  -- Both comparisons satisfy the pasting equation of the chosen universal cells, which are the
  -- cells of the formula restrictions and extensions.
  refine (beckChevalley_unique s t m _ ?_).symm
  rw [extendCell_eq_ofConjointCompanion, restrictCell_eq_ofCompanionConjoint,
    restrictCell_eq_ofCompanionConjoint, extendCell_eq_ofConjointCompanion]
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v)) s t

/-- Under the formulas `extend f n g = (f^* ⊙ n) ⊙ g_!` and `restrict u n v = (u_! ⊙ n) ⊙ v^*`,
the chosen Beck–Chevalley comparison is the loose composite of the comparison cell
`f^* ⊙ h_! ⟶ u_! ⊙ p^*` of the square `h ≫ p = f ≫ u`, the identity cell of `m`, and the
comparison cell `k^* ⊙ g_! ⟶ q_! ⊙ v^*` of the square `k ≫ q = g ≫ v`, preceded by the
reassociation `(f^* ⊙ ((h_! ⊙ m) ⊙ k^*)) ⊙ g_! ⟶ ((f^* ⊙ h_!) ⊙ m) ⊙ (k^* ⊙ g_!)` and followed by
the reassociation `((u_! ⊙ p^*) ⊙ m) ⊙ (q_! ⊙ v^*) ⟶ (u_! ⊙ ((p^* ⊙ m) ⊙ q_!)) ⊙ v^*`. -/
theorem beckChevalley_eq_comp_hcomp_beckChevalleyCell (s : CommSq h f p u)
    (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      Globular.comp
        (Globular.comp
          (Globular.whiskerRight (associatorInv (Conjoint.choose f).loose
            ((Companion.choose h).loose ⊙ m) (Conjoint.choose k).loose) (Companion.choose g).loose)
          (Globular.comp
            (Globular.whiskerRight (Globular.whiskerRight (associatorInv (Conjoint.choose f).loose
              (Companion.choose h).loose m) (Conjoint.choose k).loose) (Companion.choose g).loose)
            (associator (((Conjoint.choose f).loose ⊙ (Companion.choose h).loose) ⊙ m)
              (Conjoint.choose k).loose (Companion.choose g).loose)))
        (Globular.comp
          (hcomp (hcomp (beckChevalleyCell s.w.symm (Conjoint.choose f) (Companion.choose h)
              (Companion.choose u) (Conjoint.choose p)) (cellId m))
            (beckChevalleyCell t.w (Conjoint.choose k) (Companion.choose g) (Companion.choose q)
              (Conjoint.choose v)))
          (Globular.comp
            (associatorInv (((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) ⊙ m)
              (Companion.choose q).loose (Conjoint.choose v).loose)
            (Globular.comp
              (Globular.whiskerRight (Globular.whiskerRight (associator (Companion.choose u).loose
                (Conjoint.choose p).loose m) (Companion.choose q).loose) (Conjoint.choose v).loose)
              (Globular.whiskerRight (associator (Companion.choose u).loose
                ((Conjoint.choose p).loose ⊙ m) (Companion.choose q).loose)
                (Conjoint.choose v).loose)))) := by
  rw [beckChevalley_eq_hcomp, beckChevalleyCell_def, beckChevalleyCell_def,
    hcomp_hcomp_eq_associatorInv_vcomp _ (hcomp _ (cellId m)), hcomp_vcomp_vcomp_globular,
    hcomp_hcomp_eq_associatorInv_vcomp _ _ (cellId m), hcomp_vcomp_vcomp_globular,
    hcomp_vcomp_vcomp_globular,
    hcomp_hcomp_eq_associator_vcomp (hcomp (hcomp _ _) (cellId m))]
  -- Every remaining cell is globular; normalize to right-nested globular composites. The two
  -- sides then differ only in their endpoints, written with `restrict` and `extend` on the left.
  simp only [← Globular.comp_def, Globular.comp_assoc, restrict, extend]

end IsEquipment

end TauCeti
