/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Rational points of a scheme over a base

A `k`-rational point of a scheme `X` over a field `k` is a morphism `Spec k ⟶ X` over `Spec k`,
that is, a *section* of the structure morphism `f : X ⟶ Spec k`. This file records what such a
section gives at the level of points and residue fields. The residue-degree results hold for a
section `s` of an arbitrary morphism of schemes `f : X ⟶ S`, with hypothesis `s ≫ f = 𝟙 S`.
Stalk evaluation is surjective over any commutative local ring; the final results identify residue
fields and global functions over a field.

## Main results

* `residueDegree_eq_one_of_section`: the residue degree of `f` at a point in the image of a
  section is `1`. Over `S = Spec k` this is the statement `[κ(x₀) : k] = 1` at a `k`-rational
  point `x₀`, and it is the reason a rational point is the right normalization datum.
* `residueFieldIsoOfSection`: consequently the residue field of `X` at such a point *is* the
  residue field of the base, `κ(y) ≅ κ(s y)`, with inverse the residue-field map of `s`.
* `residueDegree_comp_of_section`: residue degrees over a further base are computed on the base,
  `[κ(s y) : κ(g y)] = [κ(y) : κ(g y)]` for `g : S ⟶ Z`.
* `residueFieldMap_bijective_of_section_comp`: a morphism `g : X ⟶ Y` over `S` induces a bijection
  of residue fields at a point in the image of a section of the source; over `S = Spec k`, `g` maps
  a `k`-rational point of `X` to one of `Y` with the same residue field `k`.
* `residueFieldRingEquivOfSection`: over a base `Spec K` with `K` a field, the residue field at a
  `K`-rational point *is* `K`, through the evaluation map that Mathlib attaches to any `K`-point,
  `X.descResidueField (Scheme.stalkClosedPointTo s)`. The section hypothesis makes that map
  bijective (`descResidueField_bijective_of_section`), which is what lets a `K`-rational point
  transport `K`-structures to the fibre data at the point.
* `comp_eq_comp_iff_of_section`: two sections agree at a point of the base with values in a
  field exactly when they take the same value at its underlying point; the general statement is
  `hom_ext_of_isIso_residueFieldMap`.
* `eq_comp_comp_iff_of_section`: a field-valued point of `X` factors through a section exactly
  when its underlying point lies on the section.
* `left_apply_eq_iff_comp_eq`: two sections, as morphisms from the unit of `Over S`, meet at a point
  of `S` exactly when they agree over its residue field; over a field, sections which meet are equal
  (`left_apply_eq_iff_eq`).
* `eq_iff_forall_left_apply_eq`: sections over a reduced base are equal exactly when they
  meet everywhere.
* `left_apply_eq_iff_of_isPullback`: a section of a base change meets the base change of a section
  `y` at a point exactly when its image in the original scheme lies on `y`.
* `disjoint_range_left_iff`: two sections have disjoint images exactly when they meet nowhere.
* `isClosed_singleton_of_section`: over `Spec K`, the section gives a closed point of `X`.
* `appTop_bijective_of_section`: if moreover `X` is integral and universally closed over `Spec K`,
  a `K`-rational point forces the global functions of `X` to be the constants, that is,
  `f.appTop : Γ(Spec K, ⊤) ⟶ Γ(X, ⊤)` is bijective. Mathlib's `isField_of_universallyClosed`
  makes `Γ(X, ⊤)` a field, and evaluation at the point is a retraction of `f.appTop`.
* `exists_section_of_residueDegree_eq_one`: conversely, over `Spec K`, any point of residue
  degree one is the image of a `K`-rational section.
* `AlgebraicGeometry.Scheme.Hom.appTop_subschemeι_ker_fromSpecResidueField_surjective`: every
  global function on the closed subscheme of a point of residue degree one extends to `X`.

The divisor-level consequences live in `TauCeti.AlgebraicGeometry.RationalPoint.Degree`, which
keeps the results here independent of Weil divisor theory. They are the geometric source of the
weight-one base point hypothesis in divisor degree theory: the weight of a point of a curve over
`k` is its residue degree `[κ(x) : k]`, and both the class-group splitting
`OrderSystem.classGroupAddEquivPicZeroProdInt` and the Abel-Jacobi class
`OrderSystem.weightedAbelJacobiClass` require a base point of weight one.

No external mathematics is vendored; the proofs reuse Mathlib's `Scheme.Hom.residueFieldMap`,
`Scheme.residueFieldCongr` and `Scheme.Hom.residueDegree` API, `CategoryTheory.asIso` and
`CategoryTheory.Iso.inv_ext` for the isomorphism, Mathlib's `Scheme.descResidueField`,
`Scheme.stalkClosedPointTo` and `Scheme.residue_descResidueField` for the rational-point
evaluation map, and Tau Ceti's `Scheme.Hom.residueDegree_comp` and
`Scheme.Hom.residueDegree_eq_one_iff`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {X S Z : Scheme.{u}} {f : X ⟶ S} {s : S ⟶ X}

/-! ### Points in the image of a section -/

/-- On underlying points, a section of `f` is a right inverse of `f`. -/
lemma leftInverse_of_section (hs : s ≫ f = 𝟙 S) : Function.LeftInverse f s := fun y ↦ by
  have h : (s ≫ f).base y = (𝟙 S : S ⟶ S).base y := by rw [hs]
  simpa using h

/-- A section of `f` is a one-sided inverse of `f` at every point of the base. -/
@[simp]
lemma section_apply (hs : s ≫ f = 𝟙 S) (y : S) : f (s y) = y :=
  leftInverse_of_section hs y

/-! ### Residue degrees at a section -/

/-- The two residue degrees attached to a section multiply to one: the residue-field extensions
`κ(y) → κ(s y) → κ(y)` compose to the identity of `κ(y)`. -/
private lemma residueDegree_mul_residueDegree_of_section (hs : s ≫ f = 𝟙 S) (y : S) :
    f.residueDegree (s y) * s.residueDegree y = 1 := by
  rw [← s.residueDegree_comp f y, hs, Scheme.Hom.residueDegree_id]

/-- The residue degree of `f` at a point in the image of a section is one.

For `S = Spec k` this says that a `k`-rational point `x₀` of `X` has residue field `κ(x₀)` of
degree one over `k`. -/
@[simp]
theorem residueDegree_eq_one_of_section (hs : s ≫ f = 𝟙 S) (y : S) :
    f.residueDegree (s y) = 1 :=
  Nat.dvd_one.mp ⟨_, (residueDegree_mul_residueDegree_of_section hs y).symm⟩

-- `section_apply` and `residueDegree_eq_one_of_section` above are the normal-form lemmas of this
-- file and carry `@[simp]`; their consequences are deliberately *not* annotated. `simpNF` rejects
-- `@[simp]` on `residueDegree_section_eq_one` outright, since its `f` cannot be inferred from the
-- left-hand side so the lemma would never apply, and reports the other consequences as already
-- provable by `simp` from the two lemmas above — `simp [hs]` reaches them with no annotation.

/-- A section has residue degree one at every point of the base. -/
theorem residueDegree_section_eq_one (hs : s ≫ f = 𝟙 S) (y : S) :
    s.residueDegree y = 1 := by
  have h := residueDegree_mul_residueDegree_of_section hs y
  rwa [residueDegree_eq_one_of_section hs y, Nat.one_mul] at h

/-- Residue degrees over a further base are computed on the base: at a point in the image of a
section of `f : X ⟶ S`, the residue degree of `f ≫ g` agrees with that of `g : S ⟶ Z`. -/
theorem residueDegree_comp_of_section (hs : s ≫ f = 𝟙 S) (g : S ⟶ Z) (y : S) :
    (f ≫ g).residueDegree (s y) = g.residueDegree y := by
  rw [Scheme.Hom.residueDegree_comp, residueDegree_eq_one_of_section hs, Nat.mul_one,
    section_apply hs]

/-! ### Residue fields at a section -/

/-- The residue-field map of `f` at a point in the image of a section is bijective. -/
theorem residueFieldMap_bijective_of_section (hs : s ≫ f = 𝟙 S) (y : S) :
    Function.Bijective (f.residueFieldMap (s y)) :=
  (f.residueDegree_eq_one_iff (s y)).mp (residueDegree_eq_one_of_section hs y)

/-- The residue-field map of a section is bijective at every point of the base. -/
theorem residueFieldMap_section_bijective (hs : s ≫ f = 𝟙 S) (y : S) :
    Function.Bijective (s.residueFieldMap y) :=
  (s.residueDegree_eq_one_iff y).mp (residueDegree_section_eq_one hs y)

/-- The residue-field map of `f` at a point in the image of a section is an isomorphism. -/
lemma isIso_residueFieldMap_of_section (hs : s ≫ f = 𝟙 S) (y : S) :
    IsIso (f.residueFieldMap (s y)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective_of_section hs y)

/-- The residue-field map of a section is an isomorphism at every point of the base. -/
lemma isIso_residueFieldMap_section (hs : s ≫ f = 𝟙 S) (y : S) :
    IsIso (s.residueFieldMap y) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_section_bijective hs y)

/-- The residue-field map of `f` at a point in the image of a section, followed by the
residue-field map of the section, is the identity of `κ(y)`. -/
lemma residueFieldMap_comp_residueFieldMap_of_section (hs : s ≫ f = 𝟙 S) (y : S) :
    (S.residueFieldCongr (section_apply hs y).symm).hom ≫
        f.residueFieldMap (s y) ≫ s.residueFieldMap y = 𝟙 (S.residueField y) := by
  rw [← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr hs y]
  simp only [Scheme.residueFieldMap_id]
  exact (S.residueFieldCongr (section_apply hs y)).inv_hom_id

/-- The residue field of `X` at a point in the image of a section is the residue field of the
base at the corresponding point of the base. The inverse is the residue-field map of the
section. -/
noncomputable def residueFieldIsoOfSection (hs : s ≫ f = 𝟙 S) (y : S) :
    S.residueField y ≅ X.residueField (s y) :=
  haveI := isIso_residueFieldMap_of_section hs y
  asIso ((S.residueFieldCongr (section_apply hs y).symm).hom ≫ f.residueFieldMap (s y))

-- The isomorphism is intentionally not `@[expose]`, so downstream modules cannot unfold it; the
-- two lemmas below are its public characterization, which keeps consumers from having to rely on
-- the definitional unfolding.

/-- The forward map of `residueFieldIsoOfSection` is the residue-field map of `f`, transported
along `f (s y) = y`. -/
@[simp]
lemma residueFieldIsoOfSection_hom (hs : s ≫ f = 𝟙 S) (y : S) :
    (residueFieldIsoOfSection hs y).hom =
      (S.residueFieldCongr (section_apply hs y).symm).hom ≫ f.residueFieldMap (s y) :=
  (rfl)

/-- The inverse of `residueFieldIsoOfSection` is the residue-field map of the section. -/
@[simp]
lemma residueFieldIsoOfSection_inv (hs : s ≫ f = 𝟙 S) (y : S) :
    (residueFieldIsoOfSection hs y).inv = s.residueFieldMap y :=
  Iso.inv_ext <| by
    rw [residueFieldIsoOfSection_hom, Category.assoc,
      residueFieldMap_comp_residueFieldMap_of_section hs y]

/-! ### Morphisms over the base at sections

Let `g : X ⟶ Y` be a morphism over `S`, with structure morphism `h : Y ⟶ S`, and let `s` be a
section of `g ≫ h`, so that `s ≫ g` is a section of `h`. Then `g` has residue degree one at the
marked point `s y`, so its residue-field map `κ(g (s y)) ⟶ κ(s y)` is an isomorphism. It is
compatible with the identifications of both residue fields with `κ(y)`: their inverses are the
residue-field maps of `s` and `s ≫ g` (`residueFieldIsoOfSection_inv`), related by Mathlib's
`Scheme.residueFieldMap_comp`. Over `S = Spec k`, at a `k`-rational point `c` of `X` and its image
`c ≫ g`, the evaluation maps to `k` are related by Mathlib's
`Scheme.descResidueField_stalkClosedPointTo_comp`, so `g` induces the identity of `k` on residue
fields at the two marks. -/

section CompSection

variable {Y : Scheme.{u}} {g : X ⟶ Y} {h : Y ⟶ S}

/-- A morphism over the base has residue degree one at a point in the image of a section of the
source: if `s` is a section of `g ≫ h`, then `[κ(s y) : κ(g (s y))] = 1`. -/
theorem residueDegree_eq_one_of_section_comp (hs : s ≫ g ≫ h = 𝟙 S) (y : S) :
    g.residueDegree (s y) = 1 := by
  have key := residueDegree_eq_one_of_section hs y
  rw [Scheme.Hom.residueDegree_comp] at key
  exact Nat.eq_one_of_mul_eq_one_left key

/-- The residue-field map of a morphism over the base is bijective at a point in the image of a
section of the source. -/
theorem residueFieldMap_bijective_of_section_comp (hs : s ≫ g ≫ h = 𝟙 S) (y : S) :
    Function.Bijective (g.residueFieldMap (s y)) :=
  (g.residueDegree_eq_one_iff (s y)).mp (residueDegree_eq_one_of_section_comp hs y)

/-- The residue-field map of a morphism over the base is an isomorphism at a point in the image of
a section of the source. -/
lemma isIso_residueFieldMap_of_section_comp (hs : s ≫ g ≫ h = 𝟙 S) (y : S) :
    IsIso (g.residueFieldMap (s y)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective_of_section_comp hs y)

end CompSection

/-! ### Field-valued points through a section -/

/-- **Field-valued points are determined by their underlying point and their image in the base
when the residue fields agree.** Let `a` and `b` be points of `X` with values in a field `K` with
the same composite with `f : X ⟶ S` and the same underlying point `x`. If `f` induces an
isomorphism of residue fields `κ(f x) ≅ κ(x)`, then `a = b`. -/
theorem hom_ext_of_isIso_residueFieldMap {K : Type u} [Field K] {a b : Spec (.of K) ⟶ X}
    (hab : a ≫ f = b ≫ f) (hpt : a (IsLocalRing.closedPoint K) = b (IsLocalRing.closedPoint K))
    [IsIso (f.residueFieldMap (a (IsLocalRing.closedPoint K)))] : a = b := by
  rw [← (Scheme.SpecToEquivOfField K X).injective.eq_iff, Scheme.SpecToEquivOfField_eq_iff]
  simp only [Scheme.SpecToEquivOfField_apply_fst, Scheme.SpecToEquivOfField_apply_snd]
  refine ⟨hpt, (cancel_epi (f.residueFieldMap (a (IsLocalRing.closedPoint K)))).mp ?_⟩
  -- both sides are the map `κ(f x) ⟶ K` of the common composite `a ≫ f = b ≫ f`; the steps are
  -- combined with `Eq.trans` since the point `IsLocalRing.closedPoint K` of `Spec K` is only
  -- defeq, not syntactically equal, to a point of the scheme `Spec K`, which blocks `rw`
  have key : ∀ (v w : Spec (.of K) ⟶ S) (e : v = w),
      S.descResidueField (Scheme.stalkClosedPointTo v) =
        (S.residueFieldCongr (by rw [e])).hom ≫
          S.descResidueField (Scheme.stalkClosedPointTo w) := by
    rintro v _ rfl
    simp
  exact (Scheme.descResidueField_stalkClosedPointTo_comp (f := f) a).symm.trans
    ((key _ _ hab).trans ((Scheme.Hom.residueFieldMap_congr'_assoc hpt _).trans
      (congrArg (_ ≫ ·) (Scheme.descResidueField_stalkClosedPointTo_comp (f := f) b).symm)).symm)

/-- **Two sections agree at a field-valued point of the base exactly when they agree at its
underlying point.** For sections `s₁` and `s₂` of `f : X ⟶ S` and a point `t` of `S` with values
in a field `K`, the points `t ≫ s₁` and `t ≫ s₂` of `X` agree if and only if `s₁` and `s₂` take
the same value at the image under `t` of the point `p` of `Spec K`. -/
theorem comp_eq_comp_iff_of_section {s₁ s₂ : S ⟶ X} (h₁ : s₁ ≫ f = 𝟙 S) (h₂ : s₂ ≫ f = 𝟙 S)
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) (p : Spec (.of K)) :
    t ≫ s₁ = t ≫ s₂ ↔ s₁ (t p) = s₂ (t p) := by
  obtain rfl : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  refine ⟨fun h ↦ congrArg (fun φ : Spec (.of K) ⟶ X ↦ φ (IsLocalRing.closedPoint K)) h,
    fun h ↦ ?_⟩
  have : IsIso (f.residueFieldMap ((t ≫ s₁) (IsLocalRing.closedPoint K))) :=
    isIso_residueFieldMap_of_section h₁ _
  exact hom_ext_of_isIso_residueFieldMap (f := f) (by simp [h₁, h₂]) h

/-- **Field-valued points on a section.** A point `a` of `X` with values in a field `K` factors
through the section `s` of `f : X ⟶ S`, as `a = (a ≫ f) ≫ s`, if and only if its underlying point
`a p` lies on `s`, that is, `a p = s (f (a p))`: the section induces an isomorphism of residue
fields there. -/
theorem eq_comp_comp_iff_of_section (hs : s ≫ f = 𝟙 S) {K : Type u} [Field K]
    (a : Spec (.of K) ⟶ X) (p : Spec (.of K)) : a = (a ≫ f) ≫ s ↔ a p = s (f (a p)) := by
  obtain rfl : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  refine ⟨fun h ↦ congrArg (fun b : Spec (.of K) ⟶ X ↦ b (IsLocalRing.closedPoint K)) h,
    fun h ↦ ?_⟩
  have : IsIso (f.residueFieldMap (a (IsLocalRing.closedPoint K))) := by
    -- the residue field map at a point of the section is an isomorphism; the point is
    -- generalized since the type of `f.residueFieldMap y` depends on `y`
    have key : ∀ y, y = s (f (a (IsLocalRing.closedPoint K))) → IsIso (f.residueFieldMap y) := by
      rintro _ rfl
      exact isIso_residueFieldMap_of_section hs _
    exact key _ h
  exact hom_ext_of_isIso_residueFieldMap (f := f) (by simp [hs]) h

section Over

/-! ### Sections as morphisms from the unit of the slice category -/

open MonoidalCategory

variable {G H : Over S}

/-- Two sections of a scheme over `S` meet at `s` exactly when they have the same restriction to
the spectrum of the residue field of `s`. -/
theorem left_apply_eq_iff_comp_eq (x y : 𝟙_ (Over S) ⟶ G) (s : S) :
    x.left s = y.left s ↔
      (Over.homMk (S.fromSpecResidueField s) : Over.mk (S.fromSpecResidueField s) ⟶ 𝟙_ (Over S)) ≫
          x =
        (Over.homMk (S.fromSpecResidueField s) :
          Over.mk (S.fromSpecResidueField s) ⟶ 𝟙_ (Over S)) ≫ y := by
  obtain ⟨p⟩ : Nonempty (Spec (S.residueField s)) := inferInstance
  have hp : S.fromSpecResidueField s p = s := Scheme.fromSpecResidueField_apply s p
  have h : S.fromSpecResidueField s ≫ x.left = S.fromSpecResidueField s ≫ y.left ↔
      x.left s = y.left s := by
    have h := comp_eq_comp_iff_of_section (f := G.hom) (Over.w x) (Over.w y)
      (S.fromSpecResidueField s) p
    -- `x.left` starts at `(𝟙_ (Over S)).left`, which is `S` by definition of the slice category
    exact h.trans (iff_of_eq (congrArg₂ (· = ·) (congrArg x.left hp) (congrArg y.left hp)))
  exact h.symm.trans ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg (·.left) h⟩

/-- **Sections over a reduced base are determined by their values at points.** -/
theorem eq_iff_forall_left_apply_eq [IsReduced S] {x y : 𝟙_ (Over S) ⟶ G} :
    x = y ↔ ∀ s : S, x.left s = y.left s := by
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ ?_⟩
  -- `x.left` and `y.left` start at `(𝟙_ (Over S)).left`, which is `S` by definition of the slice
  -- category
  exact Over.OverMorphism.ext (ext_of_forall_fromSpecResidueField_eq (X := S) fun s ↦
    congrArg Over.Hom.left ((left_apply_eq_iff_comp_eq x y s).mp (h s)))

/-- **A section of a base change meets a base-changed section where its image does.** Let `G'` be
the base change of `G` along `f : S' ⟶ S`, with projection `g`, and let the section `y'` of `G'` lie
over the section `y` of `G`. Then a section `x` of `G'` meets `y'` at a point `s'` of `S'` exactly
when `g` sends `x s'` to `y (f s')`. -/
theorem left_apply_eq_iff_of_isPullback {S' : Scheme.{u}} {G' : Over S'} {f : S' ⟶ S}
    {g : G'.left ⟶ G.left} (hg : IsPullback g G'.hom G.hom f) (x : 𝟙_ (Over S') ⟶ G')
    {y' : 𝟙_ (Over S') ⟶ G'} {y : 𝟙_ (Over S) ⟶ G} (hy : y'.left ≫ g = f ≫ y.left) (s' : S') :
    x.left s' = y'.left s' ↔ g (x.left s') = y.left (f s') := by
  have hy' : g (y'.left s') = y.left (f s') := by
    -- `y'.left` starts at `(𝟙_ (Over S')).left`, which is `S'` by definition of the slice category
    exact congrArg (fun k : S' ⟶ G.left ↦ k s') hy
  refine ⟨fun h ↦ by rw [h, hy'], fun h ↦ ?_⟩
  -- the restriction `a` of `x` to `Spec κ(s')`, mapped to `G`, is the restriction of `y`
  let a := S'.fromSpecResidueField s' ≫ x.left ≫ g
  obtain ⟨p⟩ : Nonempty (Spec (S'.residueField s')) := inferInstance
  have hp : a p = g (x.left s') := by
    simp only [a, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have ha : a ≫ G.hom = S'.fromSpecResidueField s' ≫ f := by simp [a, hg.w]
  have hGh : G.hom (a p) = f s' := by
    rw [hp, h, section_apply (Over.w y)]
  have key : a = (S'.fromSpecResidueField s' ≫ f) ≫ y.left :=
    ((eq_comp_comp_iff_of_section (Over.w y) a p).mpr
      (hp.trans (h.trans (congrArg y.left hGh.symm)))).trans (congrArg (· ≫ y.left) ha)
  rw [left_apply_eq_iff_comp_eq]
  exact Over.hom_ext_of_isPullback hg (by simpa [a, hy] using key)

/-- Two sections meet at `s` exactly when their images under a monomorphism over `S` do. -/
theorem comp_left_apply_eq_iff_of_mono (f : G ⟶ H) [Mono f] (x y : 𝟙_ (Over S) ⟶ G) (s : S) :
    (x ≫ f).left s = (y ≫ f).left s ↔ x.left s = y.left s := by
  simp only [left_apply_eq_iff_comp_eq, ← Category.assoc, cancel_mono]

/-- Two sections of a scheme over `S` have disjoint images exactly when they meet at no point of
`S`. -/
theorem disjoint_range_left_iff (x y : 𝟙_ (Over S) ⟶ G) :
    Disjoint (Set.range x.left) (Set.range y.left) ↔ ∀ s : S, x.left s ≠ y.left s := by
  rw [Set.disjoint_range_iff]
  refine ⟨fun h s ↦ h s s, fun h s t hst ↦ ?_⟩
  obtain rfl : s = t := by
    have hst' := congrArg G.hom hst
    rwa [section_apply (Over.w x), section_apply (Over.w y)] at hst'
  exact h s hst

/-- Over a field, two sections which meet are equal. -/
theorem left_apply_eq_iff_eq {K : Type u} [Field K] {G : Over (Spec (.of K))}
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ G) (s : Spec (.of K)) :
    x.left s = y.left s ↔ x = y := by
  -- `x.left` starts at `(𝟙_ (Over _)).left`, which is `Spec K` by definition of the slice category
  have h := comp_eq_comp_iff_of_section (s₁ := x.left) (s₂ := y.left) (Over.w x) (Over.w y)
    (𝟙 (Spec (.of K))) s
  simp only [Category.id_comp, Scheme.Hom.id_base, TopCat.id_app] at h
  exact h.symm.trans Over.OverMorphism.ext_iff.symm

end Over

/-! ### Stalk evaluation over a local ring -/

section OverLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of R)} {s : Spec (.of R) ⟶ X}

/-- A section over a commutative local ring `R` induces a surjection from the stalk at the
image of the closed point of `Spec R` onto `R`. -/
lemma stalkClosedPointTo_surjective_of_section (hs : s ≫ f = 𝟙 (Spec (.of R))) :
    Function.Surjective (Scheme.stalkClosedPointTo s) := by
  -- The hypothesis is used through a universally quantified morphism, since the *type* of
  -- `Scheme.stalkClosedPointTo t` depends on `t`; substituting `t := 𝟙 _` avoids a transport.
  have key : ∀ t : Spec (.of R) ⟶ Spec (.of R), t = 𝟙 (Spec (.of R)) →
      Function.Surjective (Scheme.stalkClosedPointTo t) := by
    rintro t rfl
    have H : ∀ x : (Spec (.of R) : Scheme.{u}),
        IsIso (Scheme.Hom.stalkMap (𝟙 (Spec (.of R))) x) := fun _ ↦ inferInstance
    have : IsIso (Scheme.stalkClosedPointTo (𝟙 (Spec (.of R)))) := by
      rw [Scheme.stalkClosedPointTo]
      have := H (IsLocalRing.closedPoint R)
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso _).2
  have hcomp := key _ hs
  rw [Scheme.stalkClosedPointTo_comp] at hcomp
  exact Function.Surjective.of_comp hcomp

end OverLocalRing

/-! ### The residue field at a rational point

Over a field `K`, the residue field at a rational point is canonically isomorphic to `K`
through the evaluation map `X.descResidueField (Scheme.stalkClosedPointTo s)`. -/

section OverField

variable {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)} {s : Spec (.of K) ⟶ X}

/-- The image of a rational-point section is a closed point. -/
lemma isClosed_singleton_of_section
    (hs : s ≫ f = 𝟙 (Spec (.of K))) : IsClosed {s (IsLocalRing.closedPoint K)} := by
  have := isClosedImmersion_of_comp_eq_id f s hs
  rw [← Set.range_eq_singleton fun y ↦ congrArg s
    (Subsingleton.elim y (IsLocalRing.closedPoint K))]
  exact s.isClosedEmbedding.isClosed_range

/-- The canonical evaluation map `κ(s 0) ⟶ K` at a `K`-rational point is bijective: it is
injective as a map of fields, and surjective because the stalk already surjects onto `K`. -/
lemma descResidueField_bijective_of_section (hs : s ≫ f = 𝟙 (Spec (.of K))) :
    Function.Bijective (X.descResidueField (Scheme.stalkClosedPointTo s)) := by
  refine ⟨(X.descResidueField (Scheme.stalkClosedPointTo s)).hom.injective, fun k ↦ ?_⟩
  obtain ⟨a, ha⟩ := stalkClosedPointTo_surjective_of_section hs k
  refine ⟨X.residue _ a, ?_⟩
  rw [← ha, ← ConcreteCategory.comp_apply, Scheme.residue_descResidueField]

/-- The residue field of `X` at a `K`-rational point is canonically the ground field `K`, through
the evaluation map of the point. -/
noncomputable def residueFieldRingEquivOfSection (hs : s ≫ f = 𝟙 (Spec (.of K))) :
    IsLocalRing.ResidueField (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) ≃+* K :=
  RingEquiv.ofBijective (X.descResidueField (Scheme.stalkClosedPointTo s)).hom
    (descResidueField_bijective_of_section hs)

/-- `residueFieldRingEquivOfSection` is the evaluation map of the rational point. -/
@[simp]
lemma residueFieldRingEquivOfSection_apply (hs : s ≫ f = 𝟙 (Spec (.of K)))
    (z : IsLocalRing.ResidueField (X.presheaf.stalk (s (IsLocalRing.closedPoint K)))) :
    residueFieldRingEquivOfSection hs z =
      X.descResidueField (Scheme.stalkClosedPointTo s) z :=
  (rfl)

/-- **Global functions on a proper integral scheme with a rational point are constant.** If `X`
is integral and universally closed over `Spec K` and has a `K`-rational point, then pulling back
along the structure morphism identifies the global functions on `Spec K` with those on `X`. -/
theorem appTop_bijective_of_section [IsIntegral X] [UniversallyClosed f]
    (hs : s ≫ f = 𝟙 (Spec (.of K))) : Function.Bijective f.appTop := by
  -- Evaluation at the point is left inverse to `f.appTop`, and injective since `Γ(X, ⊤)` is a
  -- field.
  have hsf (a : Γ(Spec (.of K), ⊤)) : s.appTop (f.appTop a) = a := by
    simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply,
      CommRingCat.id_apply] using
      ConcreteCategory.congr_hom (congrArg (fun g : Spec (.of K) ⟶ Spec (.of K) ↦
        g.appTop) hs) a
  let := (isField_of_universallyClosed K f).toField
  have hinj : Function.Injective s.appTop := s.appTop.hom.injective
  exact ⟨Function.LeftInverse.injective hsf, fun a ↦ ⟨s.appTop a, hinj (hsf _)⟩⟩

/-- A point of a scheme over a field `K` with residue degree one is the image of a `K`-rational
section. -/
theorem exists_section_of_residueDegree_eq_one {x : X} (h : f.residueDegree x = 1) :
    ∃ σ : Spec (.of K) ⟶ X, σ ≫ f = 𝟙 (Spec (.of K)) ∧ σ (IsLocalRing.closedPoint K) = x := by
  have : IsIso (f.residueFieldMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ((f.residueDegree_eq_one_iff x).mp h)
  have : IsIso (Spec.map (f.residueFieldMap x)) := inferInstance
  have hcomp : Spec.map (f.residueFieldMap x) ≫ (Spec (.of K)).fromSpecResidueField (f x) =
      X.fromSpecResidueField x ≫ f :=
    f.SpecMap_residueFieldMap_fromSpecResidueField x
  have : IsIso (X.fromSpecResidueField x ≫ f) := hcomp ▸ inferInstance
  refine ⟨inv (X.fromSpecResidueField x ≫ f) ≫ X.fromSpecResidueField x, by simp, ?_⟩
  exact (Scheme.Hom.comp_apply (inv (X.fromSpecResidueField x ≫ f))
    (X.fromSpecResidueField x) (IsLocalRing.closedPoint K)).trans
    (X.fromSpecResidueField_apply x _)

end OverField

end AlgebraicGeometry

end TauCeti

/-- Let `x` be a point of residue degree one of a scheme `X` over a field. Every global function on
the closed subscheme of `X` cut out by the ideal of `x` is the restriction of a global function on
`X`. -/
theorem AlgebraicGeometry.Scheme.Hom.appTop_subschemeι_ker_fromSpecResidueField_surjective
    {K : Type*} [Field K] {X : Scheme} (f : X ⟶ Spec (.of K)) {x : X} (hx : f.residueDegree x = 1) :
    Function.Surjective (X.fromSpecResidueField x).ker.subschemeι.appTop := by
  have := (f.isIso_fromSpecResidueField_comp_iff_residueDegree_eq_one x).mpr hx
  -- The structure morphism gives a retraction `r` of the inclusion of `x`.
  let r := f ≫ inv (X.fromSpecResidueField x ≫ f)
  have hr : X.fromSpecResidueField x ≫ r = 𝟙 _ := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have := isClosedImmersion_of_comp_eq_id r _ hr
  exact (X.fromSpecResidueField x).ker_subschemeι_appTop_surjective
    (Scheme.Hom.leftInverse_appTop_of_comp_eq_id hr).surjective
