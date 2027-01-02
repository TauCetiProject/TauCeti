/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic

/-!
# Adjunctions and adjoint equivalences in a bicategory

The composite unit and counit of two specified adjunctions are expressed with explicit
associators and unitors by `Adjunction.compUnit_eq` and `Adjunction.compCounit_eq`, and
`leftZigzag_eq` and `rightZigzag_eq` expand `leftZigzag` and `rightZigzag` with an explicit
associator. The left unitors of an identity `1`-morphism satisfy the left triangle identity
(`leftZigzag_leftUnitor_id`). Heterogeneous equality of specified adjunctions across equal
endpoints is characterized by `Adjunction.heq_iff_unit_counit`, `Adjunction.heq_of_eqToIso`
deduces heterogeneous equality from unit transport along `eqToIso`, and `Adjunction.ofEq`
transports a specified adjunction along equalities of its left and right adjoints.

An adjoint equivalence `a ≌ b` in a bicategory (Mathlib's `Bicategory.Equivalence`) has an
inverse `e.symm : b ≌ a`, exchanging the two `1`-morphisms and inverting the counit and unit, and
equivalences `a ≌ b` and `b ≌ c` compose to `e₁.trans e₂ : a ≌ c`, with `1`-morphisms the
composites. The composite is built with `Bicategory.Equivalence.mkOfAdjointifyCounit`, so only the
unit and counit isomorphisms are given and the counit is adjointified; the given counit already
satisfies the left triangle identity, so adjointification leaves it unchanged
(`adjointifyCounit_eq_of_left_triangle`), and `trans_counit` states it directly. In general the
adjointified counit is given by an explicit formula (`adjointifyCounit_hom`).

A pseudofunctor faithful on the hom-categories from `a` to `b` and from `b` to `a`
reflects specified adjunction data with supplied unit and counit lifts
(`CategoryTheory.Pseudofunctor.adjunctionOfMap`), reversing the comparison formulas of
Mathlib's `CategoryTheory.Pseudofunctor.mapAdjunction`, and faithfulness on the endomorphism
hom-category at `a` makes `CategoryTheory.Pseudofunctor.mapAdjunction` injective
(`CategoryTheory.Pseudofunctor.mapAdjunction_injective`).

## Main definitions

* `CategoryTheory.Bicategory.Equivalence.ext`, `CategoryTheory.Bicategory.Equivalence.hext`,
  `CategoryTheory.Bicategory.Equivalence.id_adj`: extensionality and identity adjunction for
  adjoint equivalences;
* `CategoryTheory.Bicategory.Equivalence.symm`, `CategoryTheory.Bicategory.Equivalence.trans`:
  the inverse and the composite of adjoint equivalences in a bicategory;
* `CategoryTheory.Bicategory.Equivalence.compCompInvIso`,
  `CategoryTheory.Bicategory.Equivalence.invCompCompIso`: the isomorphisms `(φ ≫ e) ≫ e⁻¹ ≅ φ` and
  `e⁻¹ ≫ e ≫ φ ≅ φ`, given by the unit and the counit.
* `CategoryTheory.Bicategory.right_triangle_of_left_triangle_of_injective`,
  `CategoryTheory.Bicategory.Adjunction.mkOfLeftTriangle`: the left triangle identity suffices for
  an adjunction if `t ↦ t ▷ f ≫ ε` is injective on the endomorphisms of the right adjoint.
* `CategoryTheory.Pseudofunctor.adjunctionOfMap`: reflects a specified adjunction along a
  pseudofunctor faithful on the hom-categories between the adjoint endpoints when unit and
  counit lifts are supplied.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): internal adjoint equivalences in
  bicategories.
-/

public section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

namespace Adjunction

variable {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- The unit of a composite adjunction, with all coherence maps explicit. -/
lemma compUnit_eq (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    Adjunction.compUnit adj₁ adj₂ =
      adj₁.unit ≫ (ρ_ f₁).inv ▷ g₁ ≫ (f₁ ◁ adj₂.unit) ▷ g₁ ≫
        (α_ f₁ f₂ g₂).inv ▷ g₁ ≫ (α_ (f₁ ≫ f₂) g₂ g₁).hom := by
  dsimp only [Adjunction.compUnit]
  bicategory

/-- The counit of a composite adjunction, with all coherence maps explicit. -/
lemma compCounit_eq (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    Adjunction.compCounit adj₁ adj₂ =
      (α_ (g₂ ≫ g₁) f₁ f₂).inv ≫ (α_ g₂ g₁ f₁).hom ▷ f₂ ≫
        (g₂ ◁ adj₁.counit) ▷ f₂ ≫ (ρ_ g₂).hom ▷ f₂ ≫ adj₂.counit := by
  dsimp only [Adjunction.compCounit]
  bicategory

/-- Two adjunctions between equal `1`-morphisms are heterogeneously equal when their units and
counits are heterogeneously equal. -/
theorem hext {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ a} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {A₁ : f₁ ⊣ g₁} {A₂ : f₂ ⊣ g₂}
    (hunit : A₁.unit ≍ A₂.unit) (hcounit : A₁.counit ≍ A₂.counit) :
    HEq A₁ A₂ := by
  subst hf hg
  exact heq_of_eq (Adjunction.ext (eq_of_heq hunit) (eq_of_heq hcounit))

/-- Two specified adjunctions across equal endpoints and heterogeneously equal adjoints are
heterogeneously equal if and only if their units and counits are heterogeneously equal. -/
theorem heq_iff_unit_counit {a₁ a₂ b₁ b₂ : B} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {l₁ : a₁ ⟶ b₁} {l₂ : a₂ ⟶ b₂} {r₁ : b₁ ⟶ a₁} {r₂ : b₂ ⟶ a₂}
    (hl : HEq l₁ l₂) (hr : HEq r₁ r₂) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) :
    HEq adj₁ adj₂ ↔ HEq adj₁.unit adj₂.unit ∧ HEq adj₁.counit adj₂.counit := by
  subst ha hb
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  constructor
  · intro h
    cases eq_of_heq h
    exact ⟨HEq.rfl, HEq.rfl⟩
  · rintro ⟨hu, hc⟩
    exact heq_of_eq (Adjunction.ext (eq_of_heq hu) (eq_of_heq hc))

/-- Transport a specified adjunction along equalities of its left and right adjoints,
conjugating its unit and counit by the induced equality 2-cells. -/
def ofEq {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj : l₁ ⊣ r₁) (hl : l₁ = l₂) (hr : r₁ = r₂) :
    l₂ ⊣ r₂ where
  unit := adj.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hl hr)
  counit := eqToHom (congrArg₂ (· ≫ ·) hr hl).symm ≫ adj.counit
  left_triangle := by subst hl hr; simp
  right_triangle := by subst hl hr; simp

/-- The unit of a transported adjunction is the original unit followed by the induced
equality 2-cell. -/
@[simp]
theorem ofEq_unit {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj : l₁ ⊣ r₁) (hl : l₁ = l₂) (hr : r₁ = r₂) :
    (adj.ofEq hl hr).unit = adj.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hl hr) := (rfl)

/-- The counit of a transported adjunction is the induced equality 2-cell followed by the
original counit. -/
@[simp]
theorem ofEq_counit {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj : l₁ ⊣ r₁) (hl : l₁ = l₂) (hr : r₁ = r₂) :
    (adj.ofEq hl hr).counit = eqToHom (congrArg₂ (· ≫ ·) hr hl).symm ≫ adj.counit := (rfl)

/-- Transporting a specified adjunction along equalities of its adjoints produces a
heterogeneously equal adjunction. -/
theorem ofEq_heq {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj : l₁ ⊣ r₁) (hl : l₁ = l₂) (hr : r₁ = r₂) :
    HEq (adj.ofEq hl hr) adj := by
  subst hl hr
  exact heq_of_eq (by ext <;> simp)

/-- Two specified adjunctions between fixed `1`-morphisms are equal when their units agree. -/
theorem ext_of_unit {f : a ⟶ b} {g : b ⟶ a} {adj₁ adj₂ : f ⊣ g}
    (hunit : adj₁.unit = adj₂.unit) : adj₁ = adj₂ := by
  have hpost : adj₁.postcomp b = adj₂.postcomp b := by
    apply CategoryTheory.Adjunction.ext
    ext p
    exact (postcomp_unit_app adj₁ b p).trans
      ((congrArg (fun η ↦ (ρ_ p).inv ≫ p ◁ η ≫ (α_ p f g).inv) hunit).trans
        (postcomp_unit_app adj₂ b p).symm)
  have hcounit : adj₁.counit = adj₂.counit := by
    have hc : (α_ (𝟙 b) g f).hom ≫ 𝟙 b ◁ adj₁.counit ≫ (ρ_ (𝟙 b)).hom =
        (α_ (𝟙 b) g f).hom ≫ 𝟙 b ◁ adj₂.counit ≫ (ρ_ (𝟙 b)).hom := by
      have := congrArg (fun A ↦ A.counit.app (𝟙 b)) hpost
      simp only [postcomp_counit_app] at this
      exact this
    rw [cancel_epi, cancel_mono] at hc
    rw [← cancel_epi (λ_ (g ≫ f)).hom, ← leftUnitor_naturality, ← leftUnitor_naturality, hc]
  exact Adjunction.ext hunit hcounit

/-- Two specified adjunctions between equal `1`-morphisms are heterogeneously equal when
transporting the unit of the first along the induced `eqToIso` `2`-cells gives the unit of
the second (the unit uniquely determines the counit). -/
theorem heq_of_eqToIso {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ a} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {adj₁ : f₁ ⊣ g₁} {adj₂ : f₂ ⊣ g₂}
    (hu : adj₁.unit ≫ (eqToIso hf).hom ▷ g₁ ≫ f₂ ◁ (eqToIso hg).hom = adj₂.unit) :
    HEq adj₁ adj₂ := by
  subst hf hg
  exact heq_of_eq (ext_of_unit (by simpa using hu))

end Adjunction

/-- Explicit associator expansion of `Bicategory.leftZigzag`. -/
@[reassoc]
lemma leftZigzag_eq {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  dsimp only [leftZigzag]
  bicategory

/-- Explicit associator expansion of `Bicategory.rightZigzag`. -/
@[reassoc]
lemma rightZigzag_eq {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  dsimp only [rightZigzag]
  bicategory

/-- The left unitors of an identity `1`-morphism satisfy the left triangle identity. Mathlib's
`Adjunction.id`, whose unit and counit are the right unitors, states this for those. -/
lemma leftZigzag_leftUnitor_id (a : B) :
    leftZigzag (λ_ (𝟙 a)).inv (λ_ (𝟙 a)).hom = (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  (congrArg₂ leftZigzag unitors_inv_equal unitors_equal).trans (Adjunction.id a).left_triangle

/-- The adjointified counit of isomorphisms `η : 𝟙 a ≅ f ≫ g` and `ε : g ≫ f ≅ 𝟙 b` is `ε`
precomposed with `g` whiskered by the right zigzag of `ε⁻¹` and `η⁻¹` (the inverse of the left
zigzag of `η` and `ε`), with all coherence maps explicit. -/
lemma adjointifyCounit_hom {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (adjointifyCounit η ε).hom =
      g ◁ ((ρ_ f).inv ≫ f ◁ ε.inv ≫ (α_ f g f).inv ≫ η.inv ▷ f ≫ (λ_ f).hom) ≫ ε.hom := by
  simp [adjointifyCounit, rightZigzag_eq]

/-- Adjointifying a counit which already satisfies the left triangle identity with `η` does not
change it. -/
lemma adjointifyCounit_eq_of_left_triangle {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ≅ f ≫ g}
    {ε : g ≫ f ≅ 𝟙 b} (h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm) :
    adjointifyCounit η ε = ε := by
  rw [adjointifyCounit, ← leftZigzagIso_symm, h]
  ext
  simp

/-- If `η` and `ε` satisfy the left triangle identity and the map `t ↦ t ▷ f ≫ ε` from
endomorphisms of `g` to 2-morphisms `g ≫ f ⟶ 𝟙 b` is injective, then they satisfy the right
triangle identity. -/
theorem right_triangle_of_left_triangle_of_injective {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (hinj : Function.Injective fun t : g ⟶ g => t ▷ f ≫ ε) :
    rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  -- the endomorphism of `g` given by the second zigzag, with unitors inserted
  have key : (𝟙 g ⊗≫ g ◁ η ⊗≫ ε ▷ g ⊗≫ 𝟙 g : g ⟶ g) ▷ f ≫ ε = (𝟙 g) ▷ f ≫ ε := by
    calc
      _ = 𝟙 (g ≫ f) ⊗≫ (g ◁ η) ▷ f ⊗≫ (ε ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 (𝟙 b) := by bicategory
      _ = 𝟙 (g ≫ f) ⊗≫ (g ◁ η) ▷ f ⊗≫ ((g ≫ f) ◁ ε ≫ ε ▷ 𝟙 b) ⊗≫ 𝟙 (𝟙 b) := by
        rw [← whisker_exchange]
      _ = 𝟙 (g ≫ f) ⊗≫ g ◁ leftZigzag η ε ⊗≫ ε ▷ 𝟙 b ⊗≫ 𝟙 (𝟙 b) := by
        dsimp only [leftZigzag]
        bicategory
      _ = (𝟙 g) ▷ f ≫ ε := by
        rw [h]
        bicategory
  have h₂ := hinj key
  calc
    _ = 𝟙 (g ≫ 𝟙 a) ⊗≫ (𝟙 g ⊗≫ g ◁ η ⊗≫ ε ▷ g ⊗≫ 𝟙 g : g ⟶ g) ⊗≫ 𝟙 (𝟙 b ≫ g) := by
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by
      rw [h₂]
      bicategory

namespace Adjunction

/-- A unit and a counit that satisfy the left triangle identity form an adjunction as soon as
the map `t ↦ t ▷ f ≫ ε` from endomorphisms of `g` to 2-morphisms `g ≫ f ⟶ 𝟙 b` is injective. -/
def mkOfLeftTriangle {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (hinj : Function.Injective fun t : g ⟶ g => t ▷ f ≫ ε) : f ⊣ g where
  unit := η
  counit := ε
  left_triangle := h
  right_triangle := right_triangle_of_left_triangle_of_injective η ε h hinj

@[simp]
theorem mkOfLeftTriangle_unit {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (hinj : Function.Injective fun t : g ⟶ g => t ▷ f ≫ ε) :
    (mkOfLeftTriangle η ε h hinj).unit = η := (rfl)

@[simp]
theorem mkOfLeftTriangle_counit {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (hinj : Function.Injective fun t : g ⟶ g => t ▷ f ≫ ε) :
    (mkOfLeftTriangle η ε h hinj).counit = ε := (rfl)

end Adjunction

namespace Equivalence

/-- Two adjoint equivalences between the same objects are equal when their 1-morphisms agree
and their units and counits agree heterogeneously. -/
@[ext]
theorem ext {e₁ e₂ : a ≌ b} (hhom : e₁.hom = e₂.hom) (hinv : e₁.inv = e₂.inv)
    (hunit : HEq e₁.unit e₂.unit) (hcounit : HEq e₁.counit e₂.counit) : e₁ = e₂ := by
  cases e₁
  cases e₂
  subst hhom hinv
  cases eq_of_heq hunit
  cases eq_of_heq hcounit
  rfl

/-- Two adjoint equivalences across equal endpoints are heterogeneously equal when their
1-morphisms, units, and counits agree heterogeneously. -/
theorem hext {a₁ a₂ b₁ b₂ : B} (ha : a₁ = a₂) (hb : b₁ = b₂) {e₁ : a₁ ≌ b₁} {e₂ : a₂ ≌ b₂}
    (hhom : HEq e₁.hom e₂.hom) (hinv : HEq e₁.inv e₂.inv)
    (hunit : HEq e₁.unit e₂.unit) (hcounit : HEq e₁.counit e₂.counit) : HEq e₁ e₂ := by
  subst ha hb
  exact heq_of_eq (ext (eq_of_heq hhom) (eq_of_heq hinv) hunit hcounit)

/-- The underlying specified adjunction of the identity equivalence is the identity adjunction. -/
@[simp]
theorem id_adj (a : B) : (Equivalence.id a).adj = Adjunction.id a := by
  ext <;> simp [Equivalence.id, Adjunction.id]

/-- The inverse of an adjoint equivalence in a bicategory: its `1`-morphisms are exchanged, and
its unit and counit are the inverses of the counit and the unit. -/
-- The body is exposed so that the types of `symm_unit` and `symm_counit`, which mention the
-- `1`-morphisms of `e.symm`, can be computed.
@[implicit_reducible, expose] def symm (e : a ≌ b) : b ≌ a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm
  left_triangle := by
    rw [← Iso.symm_symm_eq (leftZigzagIso _ _), leftZigzagIso_symm, Iso.symm_symm_eq,
      Iso.symm_symm_eq, e.right_triangle]
    ext
    simp

@[simp]
lemma symm_hom (e : a ≌ b) : e.symm.hom = e.inv :=
  (rfl)

@[simp]
lemma symm_inv (e : a ≌ b) : e.symm.inv = e.hom :=
  (rfl)

@[simp]
lemma symm_unit (e : a ≌ b) : e.symm.unit = e.counit.symm :=
  (rfl)

/-- The counit of `e.symm` is the inverse of the unit of `e`. -/
@[simp]
lemma symm_counit (e : a ≌ b) : e.symm.counit = e.unit.symm :=
  (rfl)

/-- Composing with `e` and then with its inverse does not change `φ`, up to isomorphism. -/
def compCompInvIso (e : a ≌ b) (φ : c ⟶ a) : (φ ≫ e.hom) ≫ e.inv ≅ φ :=
  α_ _ _ _ ≪≫ whiskerLeftIso φ e.unit.symm ≪≫ ρ_ φ

/-- The forward isomorphism of `compCompInvIso` is given by the inverse of the unit. -/
@[simp]
lemma compCompInvIso_hom (e : a ≌ b) (φ : c ⟶ a) :
    (e.compCompInvIso φ).hom = (α_ φ e.hom e.inv).hom ≫ φ ◁ e.unit.inv ≫ (ρ_ φ).hom :=
  (rfl)

/-- The inverse isomorphism of `compCompInvIso` is given by the unit. -/
@[simp]
lemma compCompInvIso_inv (e : a ≌ b) (φ : c ⟶ a) :
    (e.compCompInvIso φ).inv = (ρ_ φ).inv ≫ φ ◁ e.unit.hom ≫ (α_ φ e.hom e.inv).inv :=
  Category.assoc _ _ _

/-- Composing the inverse of `e` with `e` and then with `φ` gives `φ`, up to isomorphism. -/
def invCompCompIso (e : a ≌ b) (φ : b ⟶ c) : e.inv ≫ e.hom ≫ φ ≅ φ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit φ ≪≫ λ_ φ

/-- The forward isomorphism of `invCompCompIso` is given by the counit. -/
@[simp]
lemma invCompCompIso_hom (e : a ≌ b) (φ : b ⟶ c) :
    (e.invCompCompIso φ).hom = (α_ e.inv e.hom φ).inv ≫ e.counit.hom ▷ φ ≫ (λ_ φ).hom :=
  (rfl)

/-- The inverse isomorphism of `invCompCompIso` is given by the inverse of the counit. -/
@[simp]
lemma invCompCompIso_inv (e : a ≌ b) (φ : b ⟶ c) :
    (e.invCompCompIso φ).inv = (λ_ φ).inv ≫ e.counit.inv ▷ φ ≫ (α_ e.inv e.hom φ).hom :=
  Category.assoc _ _ _

/-- The composite of adjoint equivalences `e₁ : a ≌ b` and `e₂ : b ≌ c` in a bicategory. Its
`1`-morphisms are `e₁.hom ≫ e₂.hom` and `e₂.inv ≫ e₁.inv`; its unit inserts the unit of `e₂`
inside the unit of `e₁`, and its counit, before adjointification, inserts the counit of `e₁`
inside the counit of `e₂`. -/
-- The body is exposed so that the types of `trans_unit` and `trans_counit`, which mention the
-- `1`-morphisms of `e₁.trans e₂`, can be computed.
@[expose] def trans (e₁ : a ≌ b) (e₂ : b ≌ c) : a ≌ c :=
  mkOfAdjointifyCounit
    (e₁.unit ≪≫ whiskerLeftIso e₁.hom ((λ_ e₁.inv).symm ≪≫ whiskerRightIso e₂.unit e₁.inv ≪≫
      α_ e₂.hom e₂.inv e₁.inv) ≪≫ (α_ e₁.hom e₂.hom (e₂.inv ≫ e₁.inv)).symm)
    (α_ e₂.inv e₁.inv (e₁.hom ≫ e₂.hom) ≪≫ whiskerLeftIso e₂.inv
      (e₁.invCompCompIso e₂.hom) ≪≫ e₂.counit)

@[simp]
lemma trans_hom (e₁ : a ≌ b) (e₂ : b ≌ c) : (e₁.trans e₂).hom = e₁.hom ≫ e₂.hom :=
  (rfl)

@[simp]
lemma trans_inv (e₁ : a ≌ b) (e₂ : b ≌ c) : (e₁.trans e₂).inv = e₂.inv ≫ e₁.inv :=
  (rfl)

@[simp]
lemma trans_unit (e₁ : a ≌ b) (e₂ : b ≌ c) :
    (e₁.trans e₂).unit = e₁.unit ≪≫ whiskerLeftIso e₁.hom ((λ_ e₁.inv).symm ≪≫
      whiskerRightIso e₂.unit e₁.inv ≪≫ α_ e₂.hom e₂.inv e₁.inv) ≪≫
        (α_ e₁.hom e₂.hom (e₂.inv ≫ e₁.inv)).symm :=
  (rfl)

/-- The counit of `e₁.trans e₂` inserts the counit of `e₁` inside the counit of `e₂`:
adjointification does not change it, since these units and counits are those of the composite
of the adjunctions `e₁.adj` and `e₂.adj`. -/
@[simp]
lemma trans_counit (e₁ : a ≌ b) (e₂ : b ≌ c) :
    (e₁.trans e₂).counit = α_ e₂.inv e₁.inv (e₁.hom ≫ e₂.hom) ≪≫ whiskerLeftIso e₂.inv
      (e₁.invCompCompIso e₂.hom) ≪≫ e₂.counit :=
  adjointifyCounit_eq_of_left_triangle <| by
    apply Iso.ext
    refine Eq.trans ?_ (Adjunction.comp_left_triangle_aux e₁.adj e₂.adj)
    simp only [leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, leftZigzag,
      Adjunction.compUnit, Adjunction.compCounit, adj_unit, adj_counit, invCompCompIso_hom]
    bicategory

variable {d : B}

/-- Rebracketing a triple composite transports its specified unit. -/
theorem trans_assoc_unit (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d) :
    (((e₁.trans e₂).trans e₃).unit.hom ≫
      (α_ e₁.hom e₂.hom e₃.hom).hom ▷ (e₃.inv ≫ (e₂.inv ≫ e₁.inv))) ≫
        (e₁.hom ≫ (e₂.hom ≫ e₃.hom)) ◁ (α_ e₃.inv e₂.inv e₁.inv).inv =
          (e₁.trans (e₂.trans e₃)).unit.hom := by
  simp only [trans_unit]
  dsimp only [Equivalence.trans, mkOfAdjointifyCounit, Iso.trans, Iso.symm,
    whiskerLeftIso, whiskerRightIso]
  bicategory


/-- Rebracketing a triple composite transports its specified counit. -/
theorem trans_assoc_counit (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d) :
    ((α_ e₃.inv e₂.inv e₁.inv).inv ▷ ((e₁.hom ≫ e₂.hom) ≫ e₃.hom) ≫
      ((e₃.inv ≫ e₂.inv) ≫ e₁.inv) ◁ (α_ e₁.hom e₂.hom e₃.hom).hom) ≫
        (e₁.trans (e₂.trans e₃)).counit.hom =
          ((e₁.trans e₂).trans e₃).counit.hom := by
  simp only [trans_counit]
  dsimp only [Equivalence.trans, mkOfAdjointifyCounit, Iso.trans, Iso.symm,
    whiskerLeftIso, whiskerRightIso]
  bicategory


/-- The specified left identity composite transports its unit by the native unitors. -/
theorem id_trans_unit (e : a ≌ b) :
    ((((Equivalence.id a).trans e).unit.hom ≫
      (λ_ e.hom).hom ▷ (e.inv ≫ 𝟙 a)) ≫ e.hom ◁ (ρ_ e.inv).hom) = e.unit.hom := by
  simp only [trans_unit]
  dsimp only [Equivalence.id, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory


/-- The specified left identity composite transports its counit by the native unitors. -/
theorem id_trans_counit (e : a ≌ b) :
    ((ρ_ e.inv).hom ▷ (𝟙 a ≫ e.hom) ≫ e.inv ◁ (λ_ e.hom).hom) ≫ e.counit.hom =
      ((Equivalence.id a).trans e).counit.hom := by
  simp only [trans_counit]
  dsimp only [Equivalence.id, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory


/-- The specified right identity composite transports its unit by the native unitors. -/
theorem trans_id_unit (e : a ≌ b) :
    ((e.trans (Equivalence.id b)).unit.hom ≫ (ρ_ e.hom).hom ▷ (𝟙 b ≫ e.inv)) ≫
      e.hom ◁ (λ_ e.inv).hom = e.unit.hom := by
  simp only [trans_unit]
  dsimp only [Equivalence.id, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory


/-- The specified right identity composite transports its counit by the native unitors. -/
theorem trans_id_counit (e : a ≌ b) :
    ((λ_ e.inv).hom ▷ (e.hom ≫ 𝟙 b) ≫ e.inv ◁ (ρ_ e.hom).hom) ≫ e.counit.hom =
      (e.trans (Equivalence.id b)).counit.hom := by
  simp only [trans_counit]
  dsimp only [Equivalence.id, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory


end Equivalence

end CategoryTheory.Bicategory

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (P : Pseudofunctor B C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The left zigzag of the images of arbitrary candidate unit and counit cells is the
image of their left zigzag, conjugated by the identity and composition comparisons.
Unlike Mathlib's `Pseudofunctor.leftZigzag_map`, this requires no prior `Adjunction` structure
on `η` and `ε`. -/
theorem leftZigzag_map₂ (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag ((P.mapId a).inv ≫ P.map₂ η ≫ (P.mapComp f g).hom)
      ((P.mapComp g f).inv ≫ P.map₂ ε ≫ (P.mapId b).hom) =
    (P.mapId a).inv ▷ P.map f ≫ (P.mapComp (𝟙 a) f).inv ≫
      P.map₂ (leftZigzag η ε) ≫ (P.mapComp f (𝟙 b)).hom ≫
        P.map f ◁ (P.mapId b).hom := by
  simp [leftZigzag, bicategoricalComp]

/-- The right zigzag of the images of arbitrary candidate unit and counit cells is the
image of their right zigzag, conjugated by the identity and composition comparisons.
Unlike Mathlib's `Pseudofunctor.rightZigzag_map`, this requires no prior `Adjunction` structure
on `η` and `ε`. -/
theorem rightZigzag_map₂ (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag ((P.mapId a).inv ≫ P.map₂ η ≫ (P.mapComp f g).hom)
      ((P.mapComp g f).inv ≫ P.map₂ ε ≫ (P.mapId b).hom) =
    P.map g ◁ (P.mapId a).inv ≫ (P.mapComp g (𝟙 a)).inv ≫
      P.map₂ (rightZigzag η ε) ≫ (P.mapComp (𝟙 b) g).hom ≫
        (P.mapId b).hom ▷ P.map g := by
  simp [rightZigzag, bicategoricalComp, P.map₂_iso_inv]

/-- Reflect an adjunction with given unit and counit lifts along a pseudofunctor faithful on
the two hom-categories from `a` to `b` and from `b` to `a`. The comparison isomorphisms
account for preservation of identities and composition up to isomorphism. -/
def adjunctionOfMap [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    Adjunction f g where
  unit := η
  counit := ε
  left_triangle := by
    apply (P.mapFunctor a b).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    rw [← cancel_epi ((P.mapComp (𝟙 a) f).inv),
      ← cancel_epi ((P.mapId a).inv ▷ P.map f),
      ← cancel_mono ((P.mapComp f (𝟙 b)).hom ≫ P.map f ◁ (P.mapId b).hom)]
    simp only [Category.assoc, ← P.leftZigzag_map₂]
    simp [hη, hε, P.map₂_iso_inv, Category.assoc]
  right_triangle := by
    apply (P.mapFunctor b a).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    rw [← cancel_epi ((P.mapComp g (𝟙 a)).inv),
      ← cancel_epi (P.map g ◁ (P.mapId a).inv),
      ← cancel_mono ((P.mapComp (𝟙 b) g).hom ≫ (P.mapId b).hom ▷ P.map g)]
    simp only [Category.assoc, ← P.rightZigzag_map₂]
    simp [hη, hε, P.map₂_iso_inv, Category.assoc]

@[simp]
theorem adjunctionOfMap_unit [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    (P.adjunctionOfMap η ε adj hη hε).unit = η := (rfl)

@[simp]
theorem adjunctionOfMap_counit [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    (P.adjunctionOfMap η ε adj hη hε).counit = ε := (rfl)

/-- Mapping the reflected adjunction recovers the specified target adjunction. -/
@[simp]
theorem mapAdjunction_adjunctionOfMap [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    P.mapAdjunction (P.adjunctionOfMap η ε adj hη hε) = adj := by
  ext <;> simp [hη, hε]

/-- A pseudofunctor faithful on the endomorphism hom-category at `a` acts injectively on
specified adjunctions from `a` to `b`, because the unit uniquely determines the counit. -/
theorem mapAdjunction_injective [(P.mapFunctor a a).Faithful] :
    Function.Injective (P.mapAdjunction (f := f) (g := g)) := by
  intro adj₁ adj₂ h
  have hunit : adj₁.unit = adj₂.unit := by
    apply (P.mapFunctor a a).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    have hu := congrArg Bicategory.Adjunction.unit h
    simp only [mapAdjunction_unit, cancel_epi, cancel_mono] at hu
    exact hu
  exact Adjunction.ext_of_unit hunit

end CategoryTheory.Pseudofunctor
