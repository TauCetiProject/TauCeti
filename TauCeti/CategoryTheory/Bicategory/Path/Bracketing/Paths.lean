/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Bracketing
public import TauCeti.CategoryTheory.Bicategory.Path.Strict
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict bicategories of paths parameterized by a formal bracketing

In `TauCeti.Bicategory.Paths B`, every path of `1`-morphisms of a bicategory `B` is
evaluated by left association via `Quiver.Path.eval`. This file generalizes that
construction to an arbitrary formal bracketing `PathBracketing B`: a section `toFree` of
`CategoryTheory.FreeBicategory.normalizeAux Quiver.Path.nil` associating a formal
parenthesization in `FreeBicategory B` to each path in `B`.

Evaluating a formal bracketing produces `br.eval p : a ⟶ b` equipped with a canonical
coherence isomorphism `br.evalIso p : p.eval ≅ br.eval p` obtained from
`CategoryTheory.Prefunctor.evalNormalizeIso`. These comparisons induce a concatenation
comparison `br.evalComp p q : br.eval (p.comp q) ≅ br.eval p ≫ br.eval q` and whiskering
operations `br.whiskerLeft` and `br.whiskerRight`, yielding a strict bicategory
`BracketedPaths br` with objects of `B`, paths as `1`-morphisms, and `2`-morphisms
`br.eval p ⟶ br.eval q`.

Any two formal bracketings `br₁` and `br₂` determine a canonical comparison isomorphism
`br₁.rebracketIso br₂ p : br₁.eval p ≅ br₂.eval p`, which commutes with concatenation
comparisons and whiskering. Consequently, `Paths B` and every `BracketedPaths br` are
strictly `2`-isomorphic (`toBracketedPaths`, `ofBracketedPaths`), and any two bracketings
are strictly `2`-isomorphic via `rebracketStrictPseudofunctor br₁ br₂`, whose action on
`2`-morphisms is conjugation `Iso.homCongr (br₁.rebracketIso br₂ p) (br₁.rebracketIso br₂ q)`.

## Main definitions

* `TauCeti.Bicategory.PathBracketing`: a section of free-bicategory path normalization on a
  quiver, with canonical instances `left`, `right`, and `inclusion`.
* `TauCeti.Bicategory.PathBracketing.eval`, `evalIso`, `evalComp`, `rebracketIso`,
  `whiskerLeft`, `whiskerRight`: evaluation and cell operations for a formal bracketing.
* `TauCeti.Bicategory.BracketedPaths`: the strict bicategory of paths evaluated under a
  formal bracketing `br`.
* `TauCeti.Bicategory.BracketedPaths.toBracketedPaths`, `ofBracketedPaths`,
  `rebracketStrictPseudofunctor`: two-sided strict `2`-isomorphisms comparing different
  bracketings.
* `TauCeti.Bicategory.BracketedPaths.evaluation`: the evaluation pseudofunctor from
  `BracketedPaths br` to `B`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651, Proposition 2.5 and
  comparisons 2.9–2.10.
* Y. Mizuno and J. Xu, `Mathlib.CategoryTheory.Bicategory.Coherence`.
-/

public section

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver

universe w v u

/-- A formal bracketing of paths on a quiver `Q`: a choice of formal composite in
`FreeBicategory Q` for every path `p`, normalizing back to `p`. -/
@[ext]
structure PathBracketing (Q : Type u) [Quiver.{v} Q] where
  /-- The formal bracketing in `FreeBicategory Q` assigned to a path in `Q`. -/
  toFree : ∀ {a b : Q}, Path a b → FreeBicategory.Hom a b
  /-- Normalizing the formal bracketing recovers the original path. -/
  normalizeAux_toFree :
    ∀ {a b : Q} (p : Path a b), FreeBicategory.normalizeAux Path.nil (toFree p) = p

namespace PathBracketing

section QuiverInstances

variable (Q : Type u) [Quiver.{v} Q]

/-- Left-associated formal composite of a path in `FreeBicategory Q`.
Exposed so `(PathBracketing.left Q).toFree` reduces definitionally on concrete paths. -/
@[expose]
def leftToFree {a : Q} :
    ∀ {b : Q}, Path a b → FreeBicategory.Hom a b
  | _, .nil => FreeBicategory.Hom.id _
  | _, .cons .nil f => FreeBicategory.Hom.of f
  | _, .cons (.cons p f) g =>
    FreeBicategory.Hom.comp (leftToFree (.cons p f)) (FreeBicategory.Hom.of g)

/-- Normalization of `leftToFree` recovers the original path. -/
theorem normalizeAux_leftToFree {a : Q} :
    ∀ {b : Q} (p : Path a b), FreeBicategory.normalizeAux Path.nil (leftToFree Q p) = p
  | _, .nil => rfl
  | _, .cons .nil _ => rfl
  | _, .cons (.cons p f) g => by
    simp only [leftToFree, FreeBicategory.normalizeAux, normalizeAux_leftToFree (p.cons f)]

/-- The standard left-associated formal bracketing `(⋯(f₁ ≫ f₂) ≫ ⋯) ≫ fₙ`, with `𝟙` for
the empty path and `Hom.of f` for a singleton path. -/
@[expose]
def left : PathBracketing Q where
  toFree := leftToFree Q
  normalizeAux_toFree := normalizeAux_leftToFree Q

@[simp]
theorem left_toFree_nil (a : Q) :
    (left Q).toFree (Path.nil : Path a a) = FreeBicategory.Hom.id a := (rfl)

@[simp]
theorem left_toFree_toPath {a b : Q} (f : a ⟶ b) :
    (left Q).toFree f.toPath = FreeBicategory.Hom.of f := (rfl)

@[simp]
theorem left_toFree_cons_cons {a b c d : Q} (p : Path a b) (f : b ⟶ c) (g : c ⟶ d) :
    (left Q).toFree ((p.cons f).cons g) =
      FreeBicategory.Hom.comp ((left Q).toFree (p.cons f)) (FreeBicategory.Hom.of g) :=
  (rfl)

/-- Tail-recursive auxiliary for right-associated formal bracketing.
Exposed so `(PathBracketing.right Q).toFree` reduces definitionally on concrete paths. -/
@[expose]
def rightAux {a : Q} :
    ∀ {b c : Q}, Path a b → FreeBicategory.Hom b c → FreeBicategory.Hom a c
  | _, _, .nil, t => t
  | _, _, .cons p e, t => rightAux p (FreeBicategory.Hom.comp (FreeBicategory.Hom.of e) t)

/-- Right-associated formal composite of a path in `FreeBicategory Q`.
Exposed so `(PathBracketing.right Q).toFree` reduces definitionally on concrete paths. -/
@[expose]
def rightToFree {a : Q} :
    ∀ {b : Q}, Path a b → FreeBicategory.Hom a b
  | _, .nil => FreeBicategory.Hom.id _
  | _, .cons p e => rightAux Q p (FreeBicategory.Hom.of e)

private theorem normalizeAux_p_eq {b c : Q} (f : FreeBicategory.Hom b c) :
    ∀ {a : Q} (p : Path a b),
      FreeBicategory.normalizeAux p f = p.comp (FreeBicategory.normalizeAux Path.nil f) := by
  induction f with
  | of g => intro _ _; rfl
  | id => intro _ _; simp
  | comp f g ihf ihg =>
    intro a p
    rw [FreeBicategory.normalizeAux, ihf, ihg, Path.comp_assoc,
      ← ihg, ← FreeBicategory.normalizeAux]

private theorem normalizeAux_rightAux {a b c : Q} (r : Path a b) (t : FreeBicategory.Hom b c) :
    FreeBicategory.normalizeAux Path.nil (rightAux Q r t) =
      r.comp (FreeBicategory.normalizeAux Path.nil t) := by
  induction r with
  | nil => exact (Path.nil_comp _).symm
  | cons r e ih =>
    rw [rightAux, ih, FreeBicategory.normalizeAux, FreeBicategory.normalizeAux,
      normalizeAux_p_eq Q t (Path.nil.cons e), ← Path.comp_assoc]
    rfl

/-- Normalization of `rightToFree` recovers the original path. -/
theorem normalizeAux_rightToFree {a : Q} :
    ∀ {b : Q} (p : Path a b), FreeBicategory.normalizeAux Path.nil (rightToFree Q p) = p
  | _, .nil => rfl
  | _, .cons p e => normalizeAux_rightAux Q p (FreeBicategory.Hom.of e)

/-- The right-associated formal bracketing `f₁ ≫ (f₂ ≫ (⋯ ≫ fₙ))`, with `𝟙` for the empty
path and `Hom.of f` for a singleton path. -/
@[expose]
def right : PathBracketing Q where
  toFree := rightToFree Q
  normalizeAux_toFree := normalizeAux_rightToFree Q

@[simp]
theorem right_toFree_nil (a : Q) :
    (right Q).toFree (Path.nil : Path a a) = FreeBicategory.Hom.id a := (rfl)

@[simp]
theorem right_toFree_toPath {a b : Q} (f : a ⟶ b) :
    (right Q).toFree f.toPath = FreeBicategory.Hom.of f := (rfl)

@[simp]
theorem right_toFree_pair {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    (right Q).toFree (f.toPath.cons g) =
      FreeBicategory.Hom.comp (FreeBicategory.Hom.of f) (FreeBicategory.Hom.of g) :=
  (rfl)

@[simp]
theorem right_toFree_triple {a b c d : Q} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (right Q).toFree ((f.toPath.cons g).cons h) =
      FreeBicategory.Hom.comp (FreeBicategory.Hom.of f)
        (FreeBicategory.Hom.comp (FreeBicategory.Hom.of g) (FreeBicategory.Hom.of h)) :=
  (rfl)

/-- Normalization of `FreeBicategory.inclusionPathAux` recovers the original path. -/
theorem normalizeAux_inclusionPathAux {a : Q} :
    ∀ {b : Q} (p : Path a b),
      FreeBicategory.normalizeAux Path.nil (FreeBicategory.inclusionPathAux p) = p
  | _, .nil => rfl
  | _, .cons p f => by simp [FreeBicategory.inclusionPathAux, normalizeAux_inclusionPathAux p]

/-- Mathlib's `FreeBicategory.inclusionPathAux` bracketing, with leading `𝟙` on every nonempty
path. -/
@[expose]
def inclusion : PathBracketing Q where
  toFree := FreeBicategory.inclusionPathAux
  normalizeAux_toFree := normalizeAux_inclusionPathAux Q

@[simp]
theorem inclusion_toFree {a b : Q} (p : Path a b) :
    (inclusion Q).toFree p = FreeBicategory.inclusionPathAux p := (rfl)

end QuiverInstances

section BicategoryEval

variable {B : Type u} [Bicategory.{w, v} B]

/-- The evaluation of a path in `B` according to a formal bracketing `br`.
Exposed because it appears in the `2`-morphism hom types of `BracketedPaths br`. -/
@[expose]
def eval (br : PathBracketing B) {a b : B} (p : Path a b) : a ⟶ b :=
  FreeBicategory.liftHom (Prefunctor.id B) (br.toFree p)

@[simp]
theorem left_eval {a : B} : ∀ {b : B} (p : Path a b), (left B).eval p = p.eval
  | _, .nil => rfl
  | _, .cons .nil _ => rfl
  | _, .cons (.cons p g) f => by
    -- Unfold `FreeBicategory.liftHom` on the left-associated formal composite.
    change (left B).eval (p.cons g) ≫ f = (p.cons g).eval ≫ f
    rw [left_eval (p.cons g)]

@[simp]
theorem right_eval_nil (a : B) : (right B).eval (Path.nil : Path a a) = 𝟙 a := (rfl)

@[simp]
theorem right_eval_toPath {a b : B} (f : a ⟶ b) : (right B).eval f.toPath = f := (rfl)

@[simp]
theorem right_eval_pair {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (right B).eval (f.toPath.cons g) = f ≫ g := (rfl)

@[simp]
theorem right_eval_triple {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (right B).eval ((f.toPath.cons g).cons h) = f ≫ (g ≫ h) := (rfl)

private theorem mapPath_normalizeAux_toFree (br : PathBracketing B) {a b : B} (p : Path a b) :
    (Prefunctor.id B).mapPath (FreeBicategory.normalizeAux Path.nil (br.toFree p)) = p := by
  rw [br.normalizeAux_toFree, Prefunctor.mapPath_id]

/-- The canonical coherence isomorphism comparing `Quiver.Path.eval p` with `br.eval p`. -/
def evalIso (br : PathBracketing B) {a b : B} (p : Path a b) : p.eval ≅ br.eval p :=
  eqToIso (congrArg Path.eval (mapPath_normalizeAux_toFree br p).symm) ≪≫
    Prefunctor.evalNormalizeIso (Prefunctor.id B) (br.toFree p)

@[simp]
theorem left_evalIso {a : B} :
    ∀ {b : B} (p : Path a b), (left B).evalIso p = eqToIso (left_eval p).symm
  | _, .nil => by
    ext
    dsimp only [evalIso, eqToIso.hom]
    -- `FreeBicategory` objects are defeq to `B` at default transparency.
    erw [Iso.trans_hom, Prefunctor.evalNormalizeIso_id (Prefunctor.id B) a, Iso.refl_hom,
      Category.comp_id]
    rfl
  | _, .cons .nil f => by
    ext
    dsimp only [evalIso, eqToIso.hom]
    erw [Iso.trans_hom, Prefunctor.evalNormalizeIso_of (Prefunctor.id B) f, Iso.refl_hom,
      Category.comp_id]
    rfl
  | _, .cons (.cons p g) f => by
    ext
    dsimp only [evalIso]
    erw [Iso.trans_hom, eqToIso.hom]
    have hcomp := congrArg Iso.hom (Prefunctor.evalNormalizeIso_comp (Prefunctor.id B)
      ((left B).toFree (p.cons g)) (FreeBicategory.Hom.of f))
    have hih := congrArg Iso.hom (left_evalIso (p.cons g))
    dsimp only [evalIso, Iso.trans_hom, eqToIso.hom] at hih
    -- Align `((left B).toFree ((p.cons g).cons f))` with `((left B).toFree (p.cons g)) ≫ Hom.of f`.
    conv_lhs =>
      rhs
      erw [hcomp]
    simp only [Iso.trans_hom, whiskerRightIso_hom, eqToIso.hom, Prefunctor.evalNormalizeIso_of]
    have hsub :
        (Prefunctor.evalNormalizeIso (Prefunctor.id B) ((left B).toFree (p.cons g))).hom =
          eqToHom (congrArg Path.eval (mapPath_normalizeAux_toFree (left B) (p.cons g))) ≫
            eqToHom (left_eval (p.cons g)).symm :=
      (Iso.eq_inv_comp
        (eqToIso (congrArg Path.eval (mapPath_normalizeAux_toFree (left B) (p.cons g)).symm))).mpr
        hih
    have hcongr : ∀ {q : Path a _} (hq : q = p.cons g),
        (Path.evalComp q f.toPath).hom =
          eqToHom (congrArg (fun r ↦ (r.comp f.toPath).eval) hq) ≫
            eqToHom (congrArg Path.eval hq.symm) ▷ f.toPath.eval := by
      rintro q rfl
      rw [eqToHom_refl, eqToHom_refl, id_whiskerRight]
      erw [Category.id_comp, Path.evalComp_toPath, Path.evalCons_cons, Iso.refl_hom]
      rfl
    erw [hsub, hcongr (mapPath_normalizeAux_toFree (left B) (p.cons g))]
    erw [whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, Category.comp_id,
      eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans, eqToHom_whiskerRight,
      eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The comparison `br.eval (p.comp q) ≅ br.eval p ≫ br.eval q` induced by `Path.evalComp`
and `evalIso`. -/
def evalComp (br : PathBracketing B) {a b c : B} (p : Path a b) (q : Path b c) :
    br.eval (p.comp q) ≅ br.eval p ≫ br.eval q :=
  (br.evalIso (p.comp q)).symm ≪≫ Path.evalComp p q ≪≫
    whiskerRightIso (br.evalIso p) q.eval ≪≫ whiskerLeftIso (br.eval p) (br.evalIso q)

theorem evalIso_comp (br : PathBracketing B) {a b c : B} (p : Path a b) (q : Path b c) :
    br.evalIso (p.comp q) ≪≫ br.evalComp p q =
      Path.evalComp p q ≪≫ whiskerRightIso (br.evalIso p) q.eval ≪≫
        whiskerLeftIso (br.eval p) (br.evalIso q) := by
  ext
  simp [evalComp]

private theorem evalIso_comp_hom (br : PathBracketing B) {a b c : B}
    (p : Path a b) (q : Path b c) :
    (br.evalIso (p.comp q)).hom ≫ (br.evalComp p q).hom =
      (Path.evalComp p q).hom ≫ (br.evalIso p).hom ▷ q.eval ≫ br.eval p ◁ (br.evalIso q).hom := by
  have h := congrArg Iso.hom (evalIso_comp br p q)
  simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] using h

/-- The canonical coherence isomorphism comparing two formal bracketings of the same path. -/
def rebracketIso (br₁ br₂ : PathBracketing B) {a b : B} (p : Path a b) :
    br₁.eval p ≅ br₂.eval p :=
  Prefunctor.rebracketIso (Prefunctor.id B)
    ((br₁.normalizeAux_toFree p).trans (br₂.normalizeAux_toFree p).symm)

theorem rebracketIso_eq_evalIso_symm_trans (br₁ br₂ : PathBracketing B) {a b : B} (p : Path a b) :
    br₁.rebracketIso br₂ p = (br₁.evalIso p).symm ≪≫ br₂.evalIso p := by
  ext
  dsimp only [rebracketIso, evalIso]
  -- `Prefunctor.rebracketIso` uses `(a : FreeBicategory B)` at default transparency.
  conv_lhs =>
    erw [Prefunctor.rebracketIso_eq, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  conv_rhs =>
    erw [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom,
      eqToIso.inv, eqToIso.hom, Category.assoc]
  erw [eqToHom_trans_assoc]
  rfl

@[simp]
theorem rebracketIso_refl (br : PathBracketing B) {a b : B} (p : Path a b) :
    br.rebracketIso br p = Iso.refl (br.eval p) := by
  simp [rebracketIso_eq_evalIso_symm_trans]

theorem rebracketIso_symm (br₁ br₂ : PathBracketing B) {a b : B} (p : Path a b) :
    br₂.rebracketIso br₁ p = (br₁.rebracketIso br₂ p).symm := by
  ext
  simp [rebracketIso_eq_evalIso_symm_trans]

@[simp]
theorem rebracketIso_trans (br₁ br₂ br₃ : PathBracketing B) {a b : B} (p : Path a b) :
    br₁.rebracketIso br₂ p ≪≫ br₂.rebracketIso br₃ p = br₁.rebracketIso br₃ p := by
  ext
  simp [rebracketIso_eq_evalIso_symm_trans]

/-- Rebracketing a concatenated path intertwines the concatenation comparisons `evalComp`. -/
theorem rebracketIso_comp (br₁ br₂ : PathBracketing B) {a b c : B} (p : Path a b) (q : Path b c) :
    br₁.rebracketIso br₂ (p.comp q) ≪≫ br₂.evalComp p q =
      br₁.evalComp p q ≪≫ whiskerRightIso (br₁.rebracketIso br₂ p) (br₁.eval q) ≪≫
        whiskerLeftIso (br₂.eval p) (br₁.rebracketIso br₂ q) := by
  ext
  simp only [rebracketIso_eq_evalIso_symm_trans, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  slice_lhs 2 3 => rw [evalIso_comp_hom br₂ p q]
  simp only [evalComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  slice_rhs 4 5 => rw [whisker_exchange]
  slice_rhs 3 4 => rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  simp only [Category.id_comp, Category.assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id]

/-- Rebracketing a three-arrow path from left association to right association is the
associator of `B`. -/
@[simp]
theorem left_rebracketIso_right_triple {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (left B).rebracketIso (right B) ((f.toPath.cons g).cons h) = α_ f g h :=
  Prefunctor.rebracketIso_assoc (Prefunctor.id B)
    (FreeBicategory.Hom.of f) (FreeBicategory.Hom.of g) (FreeBicategory.Hom.of h)

/-- Left whiskering of `2`-morphisms between bracketed path evaluations. -/
def whiskerLeft (br : PathBracketing B) {a b c : B} (p : Path a b) {q q' : Path b c}
    (θ : br.eval q ⟶ br.eval q') : br.eval (p.comp q) ⟶ br.eval (p.comp q') :=
  (br.evalComp p q).hom ≫ (br.eval p ◁ θ) ≫ (br.evalComp p q').inv

/-- Right whiskering of `2`-morphisms between bracketed path evaluations. -/
def whiskerRight (br : PathBracketing B) {a b c : B} {p p' : Path a b}
    (θ : br.eval p ⟶ br.eval p') (q : Path b c) : br.eval (p.comp q) ⟶ br.eval (p'.comp q) :=
  (br.evalComp p q).hom ≫ (θ ▷ br.eval q) ≫ (br.evalComp p' q).inv

theorem whiskerLeft_def (br : PathBracketing B) {a b c : B} (p : Path a b) {q q' : Path b c}
    (θ : br.eval q ⟶ br.eval q') :
    br.whiskerLeft p θ = (br.evalComp p q).hom ≫ (br.eval p ◁ θ) ≫ (br.evalComp p q').inv :=
  (rfl)

theorem whiskerRight_def (br : PathBracketing B) {a b c : B} {p p' : Path a b}
    (θ : br.eval p ⟶ br.eval p') (q : Path b c) :
    br.whiskerRight θ q = (br.evalComp p q).hom ≫ (θ ▷ br.eval q) ≫ (br.evalComp p' q).inv :=
  (rfl)

/-- Conjugating `Quiver.Path.whiskerLeftEval` along `br.evalIso` gives `br.whiskerLeft`. -/
theorem homCongr_evalIso_whiskerLeftEval (br : PathBracketing B) {a b c : B} (p : Path a b)
    {q q' : Path b c} (θ : q.eval ⟶ q'.eval) :
    Iso.homCongr (br.evalIso (p.comp q)) (br.evalIso (p.comp q')) (p.whiskerLeftEval θ) =
      br.whiskerLeft p (Iso.homCongr (br.evalIso q) (br.evalIso q') θ) := by
  symm
  simp only [whiskerLeft_def, evalComp, Iso.homCongr_apply, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc]
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
  slice_lhs 4 5 => rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  simp only [Category.id_comp, Category.assoc]
  slice_lhs 5 6 => rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  simp only [Category.id_comp, Category.assoc]
  slice_lhs 4 5 => rw [whisker_exchange]
  slice_lhs 3 4 => rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  simp only [Category.id_comp, Path.whiskerLeftEval_def, Category.assoc]

/-- Conjugating `Quiver.Path.whiskerRightEval` along `br.evalIso` gives `br.whiskerRight`. -/
theorem homCongr_evalIso_whiskerRightEval (br : PathBracketing B) {a b c : B} {p p' : Path a b}
    (θ : p.eval ⟶ p'.eval) (q : Path b c) :
    Iso.homCongr (br.evalIso (p.comp q)) (br.evalIso (p'.comp q)) (Path.whiskerRightEval θ q) =
      br.whiskerRight (Iso.homCongr (br.evalIso p) (br.evalIso p') θ) q := by
  symm
  simp only [whiskerRight_def, evalComp, Iso.homCongr_apply, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc, comp_whiskerRight]
  slice_lhs 4 5 => rw [whisker_exchange]
  slice_lhs 5 6 => rw [whisker_exchange]
  slice_lhs 6 7 => rw [whisker_exchange]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp, ← whiskerLeft_comp, whiskerLeft_id, Category.comp_id,
    Path.whiskerRightEval_def]

/-- Conjugating horizontal pasting of path evaluations along `br.evalIso` agrees with
horizontal pasting in `br`. -/
theorem homCongr_evalIso_hcomp (br : PathBracketing B) {a b c : B} {p p' : Path a b}
    {q q' : Path b c} (α : p.eval ⟶ p'.eval) (β : q.eval ⟶ q'.eval) :
    Iso.homCongr (br.evalIso (p.comp q)) (br.evalIso (p'.comp q'))
        (Path.whiskerRightEval α q ≫ p'.whiskerLeftEval β) =
      br.whiskerRight (Iso.homCongr (br.evalIso p) (br.evalIso p') α) q ≫
        br.whiskerLeft p' (Iso.homCongr (br.evalIso q) (br.evalIso q') β) := by
  rw [Iso.homCongr_comp, homCongr_evalIso_whiskerRightEval, homCongr_evalIso_whiskerLeftEval]

private lemma homCongr_evalIso_whiskerLeftEval_symm (br : PathBracketing B) {a b c : B}
    (p : Path a b) {q q' : Path b c} (θ : br.eval q ⟶ br.eval q') :
    Iso.homCongr (br.evalIso (p.comp q)).symm (br.evalIso (p.comp q')).symm (br.whiskerLeft p θ) =
      p.whiskerLeftEval (Iso.homCongr (br.evalIso q).symm (br.evalIso q').symm θ) := by
  have h := congrArg (Iso.homCongr (br.evalIso (p.comp q)).symm (br.evalIso (p.comp q')).symm)
    (br.homCongr_evalIso_whiskerLeftEval p
      (Iso.homCongr (br.evalIso q).symm (br.evalIso q').symm θ))
  simpa using h.symm

private lemma homCongr_evalIso_whiskerRightEval_symm (br : PathBracketing B) {a b c : B}
    {p p' : Path a b} (θ : br.eval p ⟶ br.eval p') (q : Path b c) :
    Iso.homCongr (br.evalIso (p.comp q)).symm (br.evalIso (p'.comp q)).symm (br.whiskerRight θ q) =
      Path.whiskerRightEval (Iso.homCongr (br.evalIso p).symm (br.evalIso p').symm θ) q := by
  have h := congrArg (Iso.homCongr (br.evalIso (p.comp q)).symm (br.evalIso (p'.comp q)).symm)
    (br.homCongr_evalIso_whiskerRightEval
      (Iso.homCongr (br.evalIso p).symm (br.evalIso p').symm θ) q)
  simpa using h.symm

/-- Changing the formal bracketing commutes with left whiskering of path evaluations. -/
theorem homCongr_rebracketIso_whiskerLeft (br₁ br₂ : PathBracketing B) {a b c : B}
    (p : Path a b) {q q' : Path b c} (θ : br₁.eval q ⟶ br₁.eval q') :
    Iso.homCongr (br₁.rebracketIso br₂ (p.comp q)) (br₁.rebracketIso br₂ (p.comp q'))
        (br₁.whiskerLeft p θ) =
      br₂.whiskerLeft p (Iso.homCongr (br₁.rebracketIso br₂ q) (br₁.rebracketIso br₂ q') θ) := by
  simp only [rebracketIso_eq_evalIso_symm_trans, Iso.homCongr_trans, Equiv.trans_apply]
  rw [homCongr_evalIso_whiskerLeftEval_symm br₁, br₂.homCongr_evalIso_whiskerLeftEval]

/-- Changing the formal bracketing commutes with right whiskering of path evaluations. -/
theorem homCongr_rebracketIso_whiskerRight (br₁ br₂ : PathBracketing B) {a b c : B}
    {p p' : Path a b} (θ : br₁.eval p ⟶ br₁.eval p') (q : Path b c) :
    Iso.homCongr (br₁.rebracketIso br₂ (p.comp q)) (br₁.rebracketIso br₂ (p'.comp q))
        (br₁.whiskerRight θ q) =
      br₂.whiskerRight (Iso.homCongr (br₁.rebracketIso br₂ p) (br₁.rebracketIso br₂ p') θ) q := by
  simp only [rebracketIso_eq_evalIso_symm_trans, Iso.homCongr_trans, Equiv.trans_apply]
  rw [homCongr_evalIso_whiskerRightEval_symm br₁, br₂.homCongr_evalIso_whiskerRightEval]

theorem homCongr_evalIso_eqToHom (br : PathBracketing B) {a b : B}
    {p q : Path a b} (h : p = q) (he : p.eval = q.eval) :
    Iso.homCongr (br.evalIso p) (br.evalIso q) (eqToHom he) =
      eqToHom (congrArg br.eval h) := by
  subst h
  simp

theorem nil_whiskerLeft (br : PathBracketing B) {a b : B} {q q' : Path a b}
    (θ : br.eval q ⟶ br.eval q') :
    br.whiskerLeft Path.nil θ =
      eqToHom (congrArg br.eval (Path.nil_comp q)) ≫ θ ≫
        eqToHom (congrArg br.eval (Path.nil_comp q')).symm := by
  have h := congrArg (Iso.homCongr (br.evalIso (Path.nil.comp q)) (br.evalIso (Path.nil.comp q')))
    (Path.nil_whiskerLeftEval (Iso.homCongr (br.evalIso q).symm (br.evalIso q').symm θ))
  rw [Iso.homCongr_comp _ (br.evalIso q), Iso.homCongr_comp _ (br.evalIso q'),
    homCongr_evalIso_eqToHom br (Path.nil_comp q),
    homCongr_evalIso_eqToHom br (Path.nil_comp q').symm] at h
  simpa only [homCongr_evalIso_whiskerLeftEval, ← Iso.homCongr_symm,
    Equiv.apply_symm_apply] using h

theorem comp_whiskerLeft (br : PathBracketing B) {a b c d : B} (p : Path a b) (q : Path b c)
    {r r' : Path c d} (θ : br.eval r ⟶ br.eval r') :
    br.whiskerLeft (p.comp q) θ =
      eqToHom (congrArg br.eval (Path.comp_assoc p q r)) ≫
        br.whiskerLeft p (br.whiskerLeft q θ) ≫
        eqToHom (congrArg br.eval (Path.comp_assoc p q r')).symm := by
  have h := congrArg (Iso.homCongr (br.evalIso ((p.comp q).comp r))
      (br.evalIso ((p.comp q).comp r')))
    (Path.comp_whiskerLeftEval p q (Iso.homCongr (br.evalIso r).symm (br.evalIso r').symm θ))
  rw [Iso.homCongr_comp _ (br.evalIso (p.comp (q.comp r))),
    Iso.homCongr_comp _ (br.evalIso (p.comp (q.comp r'))),
    homCongr_evalIso_eqToHom br (Path.comp_assoc p q r),
    homCongr_evalIso_eqToHom br (Path.comp_assoc p q r').symm] at h
  simpa only [homCongr_evalIso_whiskerLeftEval, ← Iso.homCongr_symm,
    Equiv.apply_symm_apply] using h

theorem whiskerRight_nil (br : PathBracketing B) {a b : B} {p p' : Path a b}
    (θ : br.eval p ⟶ br.eval p') :
    br.whiskerRight θ Path.nil =
      eqToHom (congrArg br.eval (Path.comp_nil p)) ≫ θ ≫
        eqToHom (congrArg br.eval (Path.comp_nil p')).symm := by
  have h := congrArg (Iso.homCongr (br.evalIso (p.comp Path.nil))
      (br.evalIso (p'.comp Path.nil)))
    (Path.whiskerRightEval_nil (Iso.homCongr (br.evalIso p).symm (br.evalIso p').symm θ))
  rw [Iso.homCongr_comp _ (br.evalIso p), Iso.homCongr_comp _ (br.evalIso p'),
    homCongr_evalIso_eqToHom br (Path.comp_nil p),
    homCongr_evalIso_eqToHom br (Path.comp_nil p').symm] at h
  simpa only [homCongr_evalIso_whiskerRightEval, ← Iso.homCongr_symm,
    Equiv.apply_symm_apply] using h

theorem whiskerRight_comp (br : PathBracketing B) {a b c d : B} {p p' : Path a b}
    (θ : br.eval p ⟶ br.eval p') (q : Path b c) (r : Path c d) :
    br.whiskerRight θ (q.comp r) =
      eqToHom (congrArg br.eval (Path.comp_assoc p q r)).symm ≫
        br.whiskerRight (br.whiskerRight θ q) r ≫
        eqToHom (congrArg br.eval (Path.comp_assoc p' q r)) := by
  have h := congrArg (Iso.homCongr (br.evalIso (p.comp (q.comp r)))
      (br.evalIso (p'.comp (q.comp r))))
    (Path.whiskerRightEval_comp (Iso.homCongr (br.evalIso p).symm (br.evalIso p').symm θ) q r)
  rw [Iso.homCongr_comp _ (br.evalIso ((p.comp q).comp r)),
    Iso.homCongr_comp _ (br.evalIso ((p'.comp q).comp r)),
    homCongr_evalIso_eqToHom br (Path.comp_assoc p q r).symm,
    homCongr_evalIso_eqToHom br (Path.comp_assoc p' q r)] at h
  simpa only [homCongr_evalIso_whiskerRightEval, ← Iso.homCongr_symm,
    Equiv.apply_symm_apply] using h

theorem whiskerRight_whiskerLeft (br : PathBracketing B) {a b c d : B} (p : Path a b)
    {q q' : Path b c} (θ : br.eval q ⟶ br.eval q') (r : Path c d) :
    br.whiskerRight (br.whiskerLeft p θ) r =
      eqToHom (congrArg br.eval (Path.comp_assoc p q r)) ≫
        br.whiskerLeft p (br.whiskerRight θ r) ≫
        eqToHom (congrArg br.eval (Path.comp_assoc p q' r)).symm := by
  have h := congrArg (Iso.homCongr (br.evalIso ((p.comp q).comp r))
      (br.evalIso ((p.comp q').comp r)))
    (Path.whiskerRightEval_whiskerLeftEval p
      (Iso.homCongr (br.evalIso q).symm (br.evalIso q').symm θ) r)
  rw [Iso.homCongr_comp _ (br.evalIso (p.comp (q.comp r))),
    Iso.homCongr_comp _ (br.evalIso (p.comp (q'.comp r))),
    homCongr_evalIso_eqToHom br (Path.comp_assoc p q r),
    homCongr_evalIso_eqToHom br (Path.comp_assoc p q' r).symm] at h
  simpa only [homCongr_evalIso_whiskerRightEval, homCongr_evalIso_whiskerLeftEval,
    ← Iso.homCongr_symm, Equiv.apply_symm_apply] using h

theorem whiskerLeft_comp_whiskerRight (br : PathBracketing B) {a b c : B}
    {p p' : Path a b} {q q' : Path b c}
    (η : br.eval p ⟶ br.eval p') (θ : br.eval q ⟶ br.eval q') :
    br.whiskerLeft p θ ≫ br.whiskerRight η q' =
      br.whiskerRight η q ≫ br.whiskerLeft p' θ := by
  have h := congrArg (Iso.homCongr (br.evalIso (p.comp q)) (br.evalIso (p'.comp q')))
    (Path.whiskerLeftEval_comp_whiskerRightEval
      (Iso.homCongr (br.evalIso p).symm (br.evalIso p').symm η)
      (Iso.homCongr (br.evalIso q).symm (br.evalIso q').symm θ))
  rw [Iso.homCongr_comp _ (br.evalIso (p.comp q'))] at h
  rw [Iso.homCongr_comp _ (br.evalIso (p'.comp q))] at h
  simpa only [homCongr_evalIso_whiskerLeftEval, homCongr_evalIso_whiskerRightEval,
    ← Iso.homCongr_symm, Equiv.apply_symm_apply] using h

end BicategoryEval

end PathBracketing

/-- A copy of the objects of `Q` equipped with the strict bicategory of paths evaluated
under a fixed formal bracketing `br`. -/
@[ext]
structure BracketedPaths {Q : Type u} [Quiver.{v} Q] (br : PathBracketing Q) where
  /-- The underlying object. -/
  as : Q

namespace BracketedPaths

section Structure

variable {B : Type u} [Bicategory.{w, v} B] {br : PathBracketing B}

/-- The `1`-morphisms of `BracketedPaths br` are paths, composed by concatenation. -/
instance : CategoryStruct.{max u v} (BracketedPaths br) where
  Hom x y := Path x.as y.as
  id x := Path.nil (a := x.as)
  comp p q := p.comp q

/-- The `2`-morphisms `p ⟶ q` of `BracketedPaths br` are the `2`-morphisms
`br.eval p ⟶ br.eval q` in `B`. -/
instance homCategory (a b : BracketedPaths br) : Category.{w} (a ⟶ b) where
  Hom p q := br.eval p ⟶ br.eval q
  id p := 𝟙 (br.eval p)
  comp θ θ' := θ ≫ θ'
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

private lemma eqToHom_def' {a b : BracketedPaths br} {p q : a ⟶ b} (h : p = q) :
    eqToHom h = eqToHom (congrArg br.eval h) := by
  subst h
  rfl

/-- The strict bicategory of paths evaluated under the formal bracketing `br`.
Its axioms are transported from `Paths B` via `br.evalIso`. -/
instance instBicategory : Bicategory.{w, max u v} (BracketedPaths br) where
  whiskerLeft p _ _ θ := br.whiskerLeft p θ
  whiskerRight θ q := br.whiskerRight θ q
  associator p q r := eqToIso (Path.comp_assoc p q r)
  leftUnitor p := eqToIso (Path.nil_comp p)
  rightUnitor p := eqToIso (Path.comp_nil p)
  whiskerLeft_id p q := by
    change br.whiskerLeft p (𝟙 (br.eval q)) = 𝟙 (br.eval (p.comp q))
    simp [PathBracketing.whiskerLeft]
  whiskerLeft_comp p _ _ _ η θ := by
    change br.whiskerLeft p (η ≫ θ) = br.whiskerLeft p η ≫ br.whiskerLeft p θ
    simp [PathBracketing.whiskerLeft]
  id_whiskerLeft θ := by
    change br.whiskerLeft Path.nil θ = _
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_def']
    exact PathBracketing.nil_whiskerLeft br θ
  comp_whiskerLeft p q _ _ θ := by
    change br.whiskerLeft (p.comp q) θ = _
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_def']
    exact PathBracketing.comp_whiskerLeft br p q θ
  id_whiskerRight p q := by
    change br.whiskerRight (𝟙 (br.eval p)) q = 𝟙 (br.eval (p.comp q))
    simp [PathBracketing.whiskerRight]
  comp_whiskerRight η θ q := by
    change br.whiskerRight (η ≫ θ) q = br.whiskerRight η q ≫ br.whiskerRight θ q
    simp [PathBracketing.whiskerRight]
  whiskerRight_id θ := by
    change br.whiskerRight θ Path.nil = _
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_def']
    exact PathBracketing.whiskerRight_nil br θ
  whiskerRight_comp θ q r := by
    change br.whiskerRight θ (q.comp r) = _
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_def']
    exact PathBracketing.whiskerRight_comp br θ q r
  whisker_assoc p _ _ θ r := by
    change br.whiskerRight (br.whiskerLeft p θ) r = _
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_def']
    exact PathBracketing.whiskerRight_whiskerLeft br p θ r
  whisker_exchange η θ := by exact PathBracketing.whiskerLeft_comp_whiskerRight br η θ
  pentagon p q r s := by
    have hp :
        Path.whiskerRightEval (eqToHom (congrArg Path.eval (Path.comp_assoc p q r))) s ≫
          eqToHom (congrArg Path.eval (Path.comp_assoc p (q.comp r) s)) ≫
            p.whiskerLeftEval (eqToHom (congrArg Path.eval (Path.comp_assoc q r s))) =
          eqToHom (congrArg Path.eval (Path.comp_assoc (p.comp q) r s)) ≫
            eqToHom (congrArg Path.eval (Path.comp_assoc p q (r.comp s))) := by
      simp
    have h := congrArg (Iso.homCongr (br.evalIso (((p.comp q).comp r).comp s))
      (br.evalIso (p.comp (q.comp (r.comp s))))) hp
    rw [Iso.homCongr_comp _ (br.evalIso ((p.comp (q.comp r)).comp s)),
      Iso.homCongr_comp _ (br.evalIso (p.comp ((q.comp r).comp s))),
      Iso.homCongr_comp _ (br.evalIso ((p.comp q).comp (r.comp s))),
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_assoc p (q.comp r) s),
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_assoc (p.comp q) r s),
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_assoc p q (r.comp s))] at h
    rw [br.homCongr_evalIso_whiskerRightEval, br.homCongr_evalIso_whiskerLeftEval,
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_assoc p q r),
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_assoc q r s)] at h
    exact h
  triangle p q := by
    have ht :
        eqToHom (congrArg Path.eval (Path.comp_assoc p .nil q)) ≫
          p.whiskerLeftEval (eqToHom (congrArg Path.eval (Path.nil_comp q))) =
          Path.whiskerRightEval (eqToHom (congrArg Path.eval (Path.comp_nil p))) q := by
      rw [Path.eqToHom_whiskerRightEval (Path.comp_nil p),
        Path.whiskerLeftEval_eqToHom _ (Path.nil_comp q), eqToHom_trans]
    have h := congrArg (Iso.homCongr (br.evalIso ((p.comp .nil).comp q))
      (br.evalIso (p.comp q))) ht
    rw [Iso.homCongr_comp _ (br.evalIso (p.comp (Path.nil.comp q))),
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_assoc p Path.nil q),
      br.homCongr_evalIso_whiskerLeftEval, br.homCongr_evalIso_whiskerRightEval,
      PathBracketing.homCongr_evalIso_eqToHom br (Path.nil_comp q),
      PathBracketing.homCongr_evalIso_eqToHom br (Path.comp_nil p)] at h
    exact h

/-- `BracketedPaths br` is a strict bicategory. -/
instance instStrict : Bicategory.Strict (BracketedPaths br) where
  id_comp := Path.nil_comp
  comp_id := Path.comp_nil
  assoc := Path.comp_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

variable {a b c : BracketedPaths br}

lemma id_def (a : BracketedPaths br) : 𝟙 a = (Path.nil : Path a.as a.as) := (rfl)

lemma comp_def (p : a ⟶ b) (q : b ⟶ c) : p ≫ q = Path.comp p q := (rfl)

lemma id₂_def (p : a ⟶ b) : 𝟙 p = 𝟙 (br.eval p) := (rfl)

lemma comp₂_def {p q r : a ⟶ b} (θ : p ⟶ q) (θ' : q ⟶ r) :
    θ ≫ θ' = (θ ≫ θ' : br.eval p ⟶ br.eval r) := (rfl)

lemma whiskerLeft_def (p : a ⟶ b) {q q' : b ⟶ c} (θ : q ⟶ q') :
    p ◁ θ = br.whiskerLeft p θ := (rfl)

lemma whiskerRight_def {p p' : a ⟶ b} (θ : p ⟶ p') (q : b ⟶ c) :
    θ ▷ q = br.whiskerRight θ q := (rfl)

lemma eqToHom_def {p q : a ⟶ b} (h : p = q) :
    eqToHom h = eqToHom (congrArg br.eval h) :=
  eqToHom_def' h

end Structure

section Comparisons

variable {B : Type u} [Bicategory.{w, v} B]

private theorem evalIso_eqToHom_naturality (br : PathBracketing B) {a b : B}
    {x y : Path a b} (h : x = y) :
    (br.evalIso x).hom ≫ eqToHom (congrArg br.eval h) =
      eqToHom (congrArg Path.eval h) ≫ (br.evalIso y).hom := by
  subst h
  simp

private theorem evalComp_assoc_hom (br : PathBracketing B) {a b c d : B}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    (br.evalComp (p.comp q) r).hom ≫ (br.evalComp p q).hom ▷ br.eval r ≫
        (α_ (br.eval p) (br.eval q) (br.eval r)).hom =
      eqToHom (congrArg br.eval (Path.comp_assoc p q r)) ≫
        (br.evalComp p (q.comp r)).hom ≫ br.eval p ◁ (br.evalComp q r).hom := by
  rw [← cancel_epi (br.evalIso ((p.comp q).comp r)).hom]
  rw [← Category.assoc (br.evalIso _).hom (br.evalComp (p.comp q) r).hom]
  rw [PathBracketing.evalIso_comp_hom br (p.comp q) r]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [← comp_whiskerRight, PathBracketing.evalIso_comp_hom br p q]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 5 6 => rw [associator_naturality_right]
  slice_lhs 4 5 => rw [associator_naturality_middle]
  slice_lhs 3 4 => rw [associator_naturality_left]
  slice_lhs 1 3 => rw [Path.evalComp_assoc_hom p q r]
  rw [← Category.assoc (br.evalIso _).hom (eqToHom _),
    evalIso_eqToHom_naturality br (Path.comp_assoc p q r), Category.assoc]
  slice_rhs 2 3 => rw [PathBracketing.evalIso_comp_hom br p (q.comp r)]
  simp only [Category.assoc]
  slice_rhs 4 5 => rw [← whiskerLeft_comp, PathBracketing.evalIso_comp_hom br q r]
  simp only [whiskerLeft_comp]
  slice_rhs 3 4 => rw [← whisker_exchange]
  simp only [Category.assoc]

private theorem evalComp_left_unitor (br : PathBracketing B) {a b : B} (p : Path a b) :
    eqToHom (congrArg br.eval (Path.nil_comp p)) =
      (br.evalComp Path.nil p).hom ≫ (br.evalIso Path.nil).inv ▷ br.eval p ≫
        (λ_ (br.eval p)).hom := by
  rw [← cancel_epi (br.evalIso (Path.nil.comp p)).hom]
  rw [evalIso_eqToHom_naturality br (Path.nil_comp p),
    ← Category.assoc (br.evalIso _).hom (br.evalComp Path.nil p).hom,
    PathBracketing.evalIso_comp_hom br Path.nil p]
  simp only [Path.nil_evalComp_hom]
  -- `Path.nil.eval` is `𝟙 a` at default transparency; reassociate and use `erw` for naturality.
  erw [Category.assoc, Category.assoc, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Evaluation of bracketed paths as a pseudofunctor from `BracketedPaths br` to `B`. -/
@[expose, implicit_reducible]
def evaluation (br : PathBracketing B) : BracketedPaths br ⥤ᵖ B where
  obj a := a.as
  map p := br.eval p
  map₂ θ := θ
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := (br.evalIso Path.nil).symm
  mapComp p q := br.evalComp p q
  map₂_whisker_left p _ _ θ := br.whiskerLeft_def p θ
  map₂_whisker_right θ q := br.whiskerRight_def θ q
  map₂_associator p q r := by
    change eqToHom (congrArg br.eval (Path.comp_assoc p q r)) =
      (br.evalComp (Path.comp p q) r).hom ≫ (br.evalComp p q).hom ▷ br.eval r ≫
        (α_ (br.eval p) (br.eval q) (br.eval r)).hom ≫
        br.eval p ◁ (br.evalComp q r).inv ≫ (br.evalComp p (Path.comp q r)).inv
    rw [← cancel_mono ((br.evalComp p (Path.comp q r)).hom ≫ br.eval p ◁ (br.evalComp q r).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    slice_rhs 4 5 => rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
    rw [Category.comp_id]
    exact (evalComp_assoc_hom br p q r).symm
  map₂_left_unitor p := by
    change eqToHom (congrArg br.eval (Path.nil_comp p)) = _
    exact evalComp_left_unitor br p
  map₂_right_unitor p := by
    rw [← cancel_epi (br.evalIso (Path.comp p Path.nil)).hom,
      ← Category.assoc (br.evalIso (Path.comp p Path.nil)).hom]
    change (br.evalIso p).hom ≫ 𝟙 (br.eval p) =
      ((br.evalIso (Path.comp p Path.nil)).hom ≫ (br.evalComp p Path.nil).hom) ≫
        br.eval p ◁ (br.evalIso Path.nil).symm.hom ≫ (ρ_ (br.eval p)).hom
    rw [Category.comp_id, PathBracketing.evalIso_comp_hom br p Path.nil, Path.evalComp_nil]
    -- `Path.nil.eval` is `𝟙 _` at default transparency, so finish reassociation via `erw`.
    erw [Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]

@[simp]
theorem evaluation_obj (br : PathBracketing B) (a : BracketedPaths br) :
    (evaluation br).obj a = a.as := (rfl)

@[simp]
theorem evaluation_map (br : PathBracketing B) {a b : BracketedPaths br} (p : a ⟶ b) :
    (evaluation br).map p = br.eval p := (rfl)

@[simp]
theorem evaluation_map₂ (br : PathBracketing B) {a b : BracketedPaths br} {p q : a ⟶ b}
    (θ : p ⟶ q) : (evaluation br).map₂ θ = θ := (rfl)

@[simp]
theorem evaluation_mapId (br : PathBracketing B) (a : BracketedPaths br) :
    (evaluation br).mapId a = (br.evalIso Path.nil).symm := (rfl)

@[simp]
theorem evaluation_mapComp (br : PathBracketing B) {a b c : BracketedPaths br}
    (p : a ⟶ b) (q : b ⟶ c) :
    (evaluation br).mapComp p q = br.evalComp p q := (rfl)

/-- The canonical strict `2`-functor from `Paths B` to `BracketedPaths br`, conjugating each
`2`-morphism by `br.evalIso`. Exposed for projection reduction under `module`. -/
@[expose, implicit_reducible]
def toBracketedPaths (br : PathBracketing B) : StrictPseudofunctor (Paths B) (BracketedPaths br) :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ ⟨a.as⟩
      map := fun {a b} (p : a ⟶ b) ↦ (p : (⟨a.as⟩ : BracketedPaths br) ⟶ ⟨b.as⟩)
      map₂ := fun {a b} {p q} θ ↦ Iso.homCongr (br.evalIso p) (br.evalIso q) θ
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_id := fun p ↦ by
        change Iso.homCongr (br.evalIso p) (br.evalIso p) (𝟙 p.eval) = 𝟙 (br.eval p)
        simp
      map₂_comp := fun α β ↦ by
        change Iso.homCongr (br.evalIso _) (br.evalIso _) (α ≫ β) =
          Iso.homCongr (br.evalIso _) (br.evalIso _) α ≫
            Iso.homCongr (br.evalIso _) (br.evalIso _) β
        simp
      map₂_whisker_left := fun {a b c} p {q q'} η ↦ by
        simpa [Paths.whiskerLeft_def, BracketedPaths.whiskerLeft_def, Paths.comp_def,
          BracketedPaths.comp_def] using br.homCongr_evalIso_whiskerLeftEval p η
      map₂_whisker_right := fun {a b c} {p p'} η q ↦ by
        simpa [Paths.whiskerRight_def, BracketedPaths.whiskerRight_def, Paths.comp_def,
          BracketedPaths.comp_def] using br.homCongr_evalIso_whiskerRightEval η q }

/-- The inverse strict `2`-functor from `BracketedPaths br` to `Paths B`, conjugating each
`2`-morphism by `(br.evalIso _).symm`. Exposed for projection reduction under `module`. -/
@[expose, implicit_reducible]
def ofBracketedPaths (br : PathBracketing B) : StrictPseudofunctor (BracketedPaths br) (Paths B) :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ ⟨a.as⟩
      map := fun {a b} (p : a ⟶ b) ↦ (p : (⟨a.as⟩ : Paths B) ⟶ ⟨b.as⟩)
      map₂ := fun {a b} {p q} θ ↦ Iso.homCongr (br.evalIso p).symm (br.evalIso q).symm θ
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_id := fun p ↦ by
        change Iso.homCongr (br.evalIso p).symm (br.evalIso p).symm (𝟙 (br.eval p)) = 𝟙 p.eval
        simp
      map₂_comp := fun α β ↦ by
        change Iso.homCongr (br.evalIso _).symm (br.evalIso _).symm (α ≫ β) =
          Iso.homCongr (br.evalIso _).symm (br.evalIso _).symm α ≫
            Iso.homCongr (br.evalIso _).symm (br.evalIso _).symm β
        simp
      map₂_whisker_left := fun {a b c} p {q q'} η ↦ by
        simp only [Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, eqToHom_refl,
          Category.comp_id, Category.id_comp]
        exact br.homCongr_evalIso_whiskerLeftEval_symm p η
      map₂_whisker_right := fun {a b c} {p p'} η q ↦ by
        simp only [Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, eqToHom_refl,
          Category.comp_id, Category.id_comp]
        exact br.homCongr_evalIso_whiskerRightEval_symm η q }

@[simp]
theorem toBracketedPaths_obj (br : PathBracketing B) (a : Paths B) :
    (toBracketedPaths br).obj a = ⟨a.as⟩ := (rfl)

@[simp]
theorem toBracketedPaths_map (br : PathBracketing B) {a b : Paths B} (p : a ⟶ b) :
    (toBracketedPaths br).map p = (p : (⟨a.as⟩ : BracketedPaths br) ⟶ ⟨b.as⟩) := (rfl)

@[simp]
theorem toBracketedPaths_map₂ (br : PathBracketing B) {a b : Paths B} {p q : a ⟶ b} (θ : p ⟶ q) :
    (toBracketedPaths br).map₂ θ = Iso.homCongr (br.evalIso p) (br.evalIso q) θ := (rfl)

@[simp]
theorem ofBracketedPaths_obj (br : PathBracketing B) (a : BracketedPaths br) :
    (ofBracketedPaths br).obj a = ⟨a.as⟩ := (rfl)

@[simp]
theorem ofBracketedPaths_map (br : PathBracketing B) {a b : BracketedPaths br} (p : a ⟶ b) :
    (ofBracketedPaths br).map p = (p : (⟨a.as⟩ : Paths B) ⟶ ⟨b.as⟩) := (rfl)

@[simp]
theorem ofBracketedPaths_map₂ (br : PathBracketing B) {a b : BracketedPaths br} {p q : a ⟶ b}
    (θ : p ⟶ q) :
    (ofBracketedPaths br).map₂ θ =
      Iso.homCongr (br.evalIso p).symm (br.evalIso q).symm θ := (rfl)

/-- `toBracketedPaths` followed by `ofBracketedPaths` is strictly the identity on `Paths B`. -/
@[simp]
theorem toBracketedPaths_comp_ofBracketedPaths (br : PathBracketing B) :
    (toBracketedPaths br).comp (ofBracketedPaths br) = StrictPseudofunctor.id (Paths B) := by
  refine StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {a b} {f g} α ↦ heq_of_eq ?_
  change Iso.homCongr (br.evalIso f).symm (br.evalIso g).symm
      (Iso.homCongr (br.evalIso f) (br.evalIso g) α) = α
  simp

/-- `ofBracketedPaths` followed by `toBracketedPaths` is strictly the identity on
`BracketedPaths br`. -/
@[simp]
theorem ofBracketedPaths_comp_toBracketedPaths (br : PathBracketing B) :
    (ofBracketedPaths br).comp (toBracketedPaths br) =
      StrictPseudofunctor.id (BracketedPaths br) := by
  refine StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {a b} {f g} α ↦ heq_of_eq ?_
  change Iso.homCongr (br.evalIso f) (br.evalIso g)
      (Iso.homCongr (br.evalIso f).symm (br.evalIso g).symm α) = α
  simp

/-- Changing the formal bracketing of paths induces a strict `2`-isomorphism
`BracketedPaths br₁ ⥤ᵖ BracketedPaths br₂`. Exposed for projection reduction under `module`. -/
@[expose, implicit_reducible]
def rebracketStrictPseudofunctor (br₁ br₂ : PathBracketing B) :
    StrictPseudofunctor (BracketedPaths br₁) (BracketedPaths br₂) :=
  (ofBracketedPaths br₁).comp (toBracketedPaths br₂)

@[simp]
theorem rebracketStrictPseudofunctor_obj (br₁ br₂ : PathBracketing B) (a : BracketedPaths br₁) :
    (rebracketStrictPseudofunctor br₁ br₂).obj a = ⟨a.as⟩ := (rfl)

@[simp]
theorem rebracketStrictPseudofunctor_map (br₁ br₂ : PathBracketing B)
    {a b : BracketedPaths br₁} (p : a ⟶ b) :
    (rebracketStrictPseudofunctor br₁ br₂).map p =
      (p : (⟨a.as⟩ : BracketedPaths br₂) ⟶ ⟨b.as⟩) := (rfl)

@[simp]
theorem rebracketStrictPseudofunctor_map₂ (br₁ br₂ : PathBracketing B)
    {a b : BracketedPaths br₁} {p q : a ⟶ b} (θ : p ⟶ q) :
    (rebracketStrictPseudofunctor br₁ br₂).map₂ θ =
      Iso.homCongr (br₁.rebracketIso br₂ p) (br₁.rebracketIso br₂ q) θ := by
  change Iso.homCongr (br₂.evalIso p) (br₂.evalIso q)
      (Iso.homCongr (br₁.evalIso p).symm (br₁.evalIso q).symm θ) = _
  simp [PathBracketing.rebracketIso_eq_evalIso_symm_trans]

@[simp]
theorem rebracketStrictPseudofunctor_refl (br : PathBracketing B) :
    rebracketStrictPseudofunctor br br = StrictPseudofunctor.id (BracketedPaths br) :=
  ofBracketedPaths_comp_toBracketedPaths br

@[simp]
theorem rebracketStrictPseudofunctor_comp (br₁ br₂ br₃ : PathBracketing B) :
    (rebracketStrictPseudofunctor br₁ br₂).comp (rebracketStrictPseudofunctor br₂ br₃) =
      rebracketStrictPseudofunctor br₁ br₃ := by
  refine StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {a b} {f g} α ↦ heq_of_eq ?_
  change Iso.homCongr (br₃.evalIso f) (br₃.evalIso g)
      (Iso.homCongr (br₂.evalIso f).symm (br₂.evalIso g).symm
        (Iso.homCongr (br₂.evalIso f) (br₂.evalIso g)
          (Iso.homCongr (br₁.evalIso f).symm (br₁.evalIso g).symm α))) =
    Iso.homCongr (br₃.evalIso f) (br₃.evalIso g)
      (Iso.homCongr (br₁.evalIso f).symm (br₁.evalIso g).symm α)
  simp

/-- On a three-arrow path, changing from left bracketing to right bracketing conjugates any
`2`-morphism `(f ≫ g) ≫ h ⟶ (f' ≫ g') ≫ h'` by the associators of `B`. -/
theorem rebracketStrictPseudofunctor_left_right_triple {a b c d : B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (θ : (f ≫ g) ≫ h ⟶ (f' ≫ g') ≫ h') :
    (rebracketStrictPseudofunctor (PathBracketing.left B) (PathBracketing.right B)).map₂
        (f := (f.toPath.cons g).cons h) (g := (f'.toPath.cons g').cons h') θ =
      Iso.homCongr (α_ f g h) (α_ f' g' h') θ := by
  -- `left`/`right` evaluations reduce to `(f ≫ g) ≫ h` and `f ≫ g ≫ h` at default transparency.
  erw [rebracketStrictPseudofunctor_map₂, PathBracketing.left_rebracketIso_right_triple,
    PathBracketing.left_rebracketIso_right_triple]
  rfl

end Comparisons

end BracketedPaths

end TauCeti.Bicategory
