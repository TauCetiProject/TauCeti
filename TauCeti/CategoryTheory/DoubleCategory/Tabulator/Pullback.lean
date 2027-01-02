/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Pullbacks from tabulators

Let `f : b ⟶ d` and `g : c ⟶ d` be tight arrows of a pseudo double category and let
`R : Restriction f (looseId d) g` be a restriction of the loose identity on `d` along `(f, g)`;
in an equipment, `f_! ⊙ g^*` is one. Cells from a loose identity `looseId h` to `R.loose` with
frames `(u, v)` correspond to cells `Cell (looseId h) (looseId d) (u ≫ f) (v ≫ g)`, which are the
2-cells `v ≫ g ⟶ u ≫ f` of the tight 2-category `TauCeti.TightBicat D`. Composing with the
universal property of a tabulator `T` of `R.loose`, the tight arrows `k : h ⟶ T.pt` with
`k ≫ T.left = u` and `k ≫ T.right = v` correspond to such 2-cells, naturally in `h`
(`TauCeti.Restriction.tabulatorLiftEquiv`, `TauCeti.Restriction.tabulatorLiftEquiv_comp`): `T` has
the one-dimensional universal property of a comma object of the cospan `(f, g)` in the tight
2-category. The bijection holds for a restriction of any loose arrow `n` in place of `looseId d`.

When `D` is unit-pure, there is exactly one cell between loose identities with frames `(x, y)`
when `x = y` and none otherwise. Cells from `looseId h` to `R.loose` with frames `(u, v)` then form
a subsingleton (`TauCeti.Restriction.subsingleton_cell_looseId`), inhabited exactly when
`u ≫ f = v ≫ g` (`TauCeti.Restriction.nonempty_cell_looseId_iff`). Consequently the legs of every
tabulator of `R.loose` form a pullback square over `(f, g)`
(`TauCeti.Restriction.isPullback_tabulator`), and conversely every pullback square of `f` and `g`
is the square of legs of a tabulator of `R.loose` (`TauCeti.Restriction.tabulatorOfIsPullback`),
whose cell is then unique. In particular a unit-pure equipment with tabulators has pullbacks in its
tight category (`TauCeti.hasPullbacks_of_hasTabulators`).

Without unit-purity, tabulators of `f_! ⊙ g^*` have this comma property and need not be pullbacks:
in the double category of profunctors, for instance, they are comma categories.

## Main declarations

* `TauCeti.Restriction.tabulatorLiftEquiv`: tight arrows into a tabulator of a restriction of `n`
  along `(f, g)` correspond to cells from loose identities to `n`. For `n` a loose identity this is
  the one-dimensional universal property of a comma object of `(f, g)` in the tight 2-category.
* `TauCeti.Restriction.tabulatorLiftEquiv_comp`,
  `TauCeti.Restriction.tabulatorLiftEquiv_symm_comp`: this correspondence is natural in the domain.
* `TauCeti.Restriction.isPullback_tabulator`: in a unit-pure pseudo double category the legs of a
  tabulator of such a restriction form a pullback square.
* `TauCeti.Restriction.tabulatorOfIsPullback`: conversely, a pullback square of `f` and `g` is the
  square of legs of a tabulator of the restriction.
* `TauCeti.hasPullbacks_of_hasTabulators`: a unit-pure equipment with tabulators has pullbacks.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Proposition 5.2.3. Aleiferi composes loose arrows in applicative order.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)), Lemma 7.2.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Lemma 4.1.2 (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Limits PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Restriction

/-! ### Tight arrows into a tabulator of a restriction -/

section TabulatorLift

variable {b c d e : D} {f : b ⟶ d} {g : c ⟶ e} {n : Loose d e} (R : Restriction f n g)
  (T : Tabulator R.loose)

/-- For a restriction `R` of a loose arrow `n` along `(f, g)` and a tabulator `T` of `R.loose`, the
tight arrows `k : h ⟶ T.pt` with `k ≫ T.left = u` and `k ≫ T.right = v` correspond to the cells
`Cell (looseId h) n (u ≫ f) (v ≫ g)`, naturally in `h`
(`TauCeti.Restriction.tabulatorLiftEquiv_comp`).

For `n = looseId d` these cells are the 2-cells `v ≫ g ⟶ u ≫ f` of the tight 2-category, and this
is the one-dimensional universal property of a comma object of the cospan `(f, g)` there. -/
def tabulatorLiftEquiv {h : D} (u : h ⟶ b) (v : h ⟶ c) :
    {k : h ⟶ T.pt // k ≫ T.left = u ∧ k ≫ T.right = v} ≃
      Cell (looseId h) n (u ≫ f) (v ≫ g) where
  toFun k := vcomp (vcomp (unitCell k.val) T.cell k.property.1 k.property.2) R.cell rfl rfl
  invFun σ := ⟨T.lift (R.lift σ rfl rfl), T.lift_left _, T.lift_right _⟩
  left_inv k := Subtype.ext (by simp)
  right_inv σ := by simp

@[simp]
theorem tabulatorLiftEquiv_apply {h : D} {u : h ⟶ b} {v : h ⟶ c}
    (k : {k : h ⟶ T.pt // k ≫ T.left = u ∧ k ≫ T.right = v}) :
    R.tabulatorLiftEquiv T u v k =
      vcomp (vcomp (unitCell k.val) T.cell k.property.1 k.property.2) R.cell rfl rfl := (rfl)

@[simp]
theorem tabulatorLiftEquiv_symm_apply_coe {h : D} {u : h ⟶ b} {v : h ⟶ c}
    (σ : Cell (looseId h) n (u ≫ f) (v ≫ g)) :
    ((R.tabulatorLiftEquiv T u v).symm σ : h ⟶ T.pt) = T.lift (R.lift σ rfl rfl) := (rfl)

/-- The inverse of `TauCeti.Restriction.tabulatorLiftEquiv` is natural in the domain: precomposing
a cell with the unit cell of `k` precomposes the corresponding tight arrow with `k`. -/
theorem tabulatorLiftEquiv_symm_comp {h' h : D} (k : h' ⟶ h) {u : h ⟶ b} {v : h ⟶ c}
    (σ : Cell (looseId h) n (u ≫ f) (v ≫ g)) :
    ((R.tabulatorLiftEquiv T (k ≫ u) (k ≫ v)).symm
        (vcomp (unitCell k) σ (Category.assoc k u f).symm (Category.assoc k v g).symm) :
          h' ⟶ T.pt) =
      k ≫ ((R.tabulatorLiftEquiv T u v).symm σ : h ⟶ T.pt) := by
  rw [tabulatorLiftEquiv_symm_apply_coe, tabulatorLiftEquiv_symm_apply_coe,
    ← T.lift_unitCell_vcomp k _ rfl rfl,
    R.vcomp_lift (unitCell k) σ rfl rfl rfl rfl (Category.assoc k u f).symm
      (Category.assoc k v g).symm rfl rfl]

/-- The bijection `TauCeti.Restriction.tabulatorLiftEquiv` is natural in the domain: precomposing a
tight arrow into the apex with `k` precomposes the corresponding cell with the unit cell of `k`. -/
theorem tabulatorLiftEquiv_comp {h' h : D} (k : h' ⟶ h) {u : h ⟶ b} {v : h ⟶ c}
    (x : {x : h ⟶ T.pt // x ≫ T.left = u ∧ x ≫ T.right = v}) :
    R.tabulatorLiftEquiv T (k ≫ u) (k ≫ v)
        ⟨k ≫ x.val, by rw [Category.assoc, x.property.1], by rw [Category.assoc, x.property.2]⟩ =
      vcomp (unitCell k) (R.tabulatorLiftEquiv T u v x) (Category.assoc k u f).symm
        (Category.assoc k v g).symm := by
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext (by rw [tabulatorLiftEquiv_symm_comp, Equiv.symm_apply_apply])

end TabulatorLift

/-! ### Unit-pure pseudo double categories -/

section UnitPure

variable {b c d : D} {f : b ⟶ d} {g : c ⟶ d} (R : Restriction f (looseId d) g)
variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category, for a restriction `R` of the loose identity on `d`
along `(f, g)`, there is at most one cell from a loose identity to `R.loose` with given frames. -/
theorem subsingleton_cell_looseId {h : D} (u : h ⟶ b) (v : h ⟶ c) :
    Subsingleton (Cell (looseId h) R.loose u v) :=
  (R.homEquiv (looseId h) u v rfl rfl).subsingleton

/-- In a unit-pure pseudo double category, for a restriction `R` of the loose identity on `d`
along `(f, g)`, there is a cell from `looseId h` to `R.loose` with frames `(u, v)` iff
`u ≫ f = v ≫ g`. -/
theorem nonempty_cell_looseId_iff {h : D} {u : h ⟶ b} {v : h ⟶ c} :
    Nonempty (Cell (looseId h) R.loose u v) ↔ u ≫ f = v ≫ g :=
  ⟨fun ⟨θ⟩ => eq_of_cell_looseId (vcomp θ R.cell rfl rfl),
    fun hw => ⟨R.lift (unitCell (u ≫ f)) rfl hw.symm⟩⟩

/-- In a unit-pure pseudo double category, the legs of a tabulator of a restriction `R` of the
loose identity on `d` along `(f, g)` form a pullback square over `(f, g)`. In an equipment this
applies to the tabulators of `f_! ⊙ g^*`. -/
theorem isPullback_tabulator (T : Tabulator R.loose) : IsPullback T.left T.right f g :=
  IsPullback.of_isLimit' ⟨(R.nonempty_cell_looseId_iff).mp ⟨T.cell⟩⟩
    (PullbackCone.IsLimit.mk _
      (fun s => T.lift (R.lift (unitCell (s.fst ≫ f)) rfl s.condition.symm))
      (fun _ => T.lift_left _) (fun _ => T.lift_right _)
      (fun s _ hl hr => T.hom_ext hl hr (T.lift_left _) (T.lift_right _)
        ((R.subsingleton_cell_looseId s.fst s.snd).allEq _ _)))

variable {a : D} {p : a ⟶ b} {q : a ⟶ c}

/-- In a unit-pure pseudo double category, a pullback square `p ≫ f = q ≫ g` is the square of legs
of a tabulator of a restriction `R` of the loose identity on `d` along `(f, g)`. The tabulating
cell is the factorization of the unit cell of `p ≫ f` through `R`; by
`TauCeti.Restriction.subsingleton_cell_looseId` it is the only cell
`Cell (looseId a) R.loose p q`. -/
-- Exposed so that the apex, the legs and the cell of `R.tabulatorOfIsPullback sq` reduce to `a`,
-- `p`, `q` and the factorization of `unitCell (p ≫ f)`, which the statements of the
-- `tabulatorOfIsPullback_*` lemmas below and their consumers require.
@[expose]
noncomputable def tabulatorOfIsPullback (sq : IsPullback p q f g) : Tabulator R.loose where
  pt := a
  left := p
  right := q
  cell := R.lift (unitCell (p ≫ f)) rfl sq.w.symm
  lift {_ u v} θ := sq.lift u v ((R.nonempty_cell_looseId_iff).mp ⟨θ⟩)
  lift_left _ := sq.lift_fst _ _ _
  lift_right _ := sq.lift_snd _ _ _
  unitCell_lift_vcomp {_ u v} _ := (R.subsingleton_cell_looseId u v).allEq _ _
  lift_unique _ _ hl hr _ := sq.hom_ext (by rw [hl, sq.lift_fst]) (by rw [hr, sq.lift_snd])

@[simp]
theorem tabulatorOfIsPullback_pt (sq : IsPullback p q f g) : (R.tabulatorOfIsPullback sq).pt = a :=
  (rfl)

@[simp]
theorem tabulatorOfIsPullback_left (sq : IsPullback p q f g) :
    (R.tabulatorOfIsPullback sq).left = p := (rfl)

@[simp]
theorem tabulatorOfIsPullback_right (sq : IsPullback p q f g) :
    (R.tabulatorOfIsPullback sq).right = q := (rfl)

@[simp]
theorem tabulatorOfIsPullback_cell (sq : IsPullback p q f g) :
    (R.tabulatorOfIsPullback sq).cell = R.lift (unitCell (p ≫ f)) rfl sq.w.symm := (rfl)

@[simp]
theorem tabulatorOfIsPullback_lift (sq : IsPullback p q f g) {h : D} {u : h ⟶ b} {v : h ⟶ c}
    (θ : Cell (looseId h) R.loose u v) :
    (R.tabulatorOfIsPullback sq).lift θ = sq.lift u v ((R.nonempty_cell_looseId_iff).mp ⟨θ⟩) :=
  (rfl)

end UnitPure

end Restriction

/-- A unit-pure equipment with tabulators has pullbacks in its tight category: the pullback of
`f` and `g` is the apex of a tabulator of a restriction of the loose identity along `(f, g)`, such
as `f_! ⊙ g^*`. -/
theorem hasPullbacks_of_hasTabulators [(PseudoDoubleCategory.unit D).Full] [IsEquipment D]
    [HasTabulators D] : HasPullbacks D :=
  @hasPullbacks_of_hasLimit_cospan _ _ fun {_ _ d f g} =>
    let R := Restriction.ofCompanionConjoint (Companion.choose f) (looseId d) (Conjoint.choose g)
    (R.isPullback_tabulator (tabulator R.loose)).hasPullback

end TauCeti
