/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Cartesian.LooseProduct
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Local products of loose arrows

For loose arrows `m n : Loose a b` in a pseudo double category `D`, a *local product*
(`TauCeti.LocalProduct m n`) is a loose arrow `m ∧ n : Loose a b` with globular projections to
`m` and `n` such that, for every loose arrow `p : Loose c d` and tight arrows `f : c ⟶ a`,
`g : d ⟶ b`, composition with the projections is a bijection

```text
Cell p (m ∧ n) f g  ≃  Cell p m f g × Cell p n f g
```

(`TauCeti.LocalProduct.homEquiv`). A *local terminal* loose arrow `⊤_{a,b} : Loose a b`
(`TauCeti.LocalTerminal a b`) is one into which every set of cells `Cell p ⊤_{a,b} f g` has
exactly one element. Taking `f` and `g` to be identities shows that these are a binary product
and a terminal object of the category `LooseHom a b` of loose arrows from `a` to `b` and
globular cells (`TauCeti.LocalProduct.isLimit`, `TauCeti.LocalTerminal.isTerminal`). A local
terminal loose arrow `Loose (⊤_ D) (⊤_ D)` is the same thing as a terminal object of the category
of loose arrows, since the frames of a cell into it are forced.

The main construction computes local products from products of loose arrows: if `m × n` is a
product of loose arrows over `a ⨯ a` and `b ⨯ b` (`TauCeti.LooseProduct`), then any restriction

```text
m ∧ n  :=  (Δ_a, Δ_b)^* (m × n)
```

of `m × n` along the diagonals is a local product of `m` and `n`
(`TauCeti.LooseProduct.localProduct`), with projections the composites of the cartesian cell with
the projection cells of `m × n`. In an equipment this restriction is
`(Δ_a)_! ⊙ (m × n) ⊙ (Δ_b)^*` (`TauCeti.exists_localProduct_of_looseProduct`). Likewise every
restriction of a local terminal loose arrow is local terminal (`TauCeti.LocalTerminal.restrict`),
so `⊤_{a,b} := (!_a, !_b)^* I` for a terminal loose arrow `I : Loose (⊤_ D) (⊤_ D)`. Hence in an
equipment whose loose arrows have binary products and a terminal object, every `LooseHom a b`
has finite products (`TauCeti.hasFiniteProducts_looseHom`).

## Main declarations

* `TauCeti.LocalProduct` and `TauCeti.LocalTerminal`: local products and local terminal loose
  arrows, with their universal properties for cells with arbitrary frames.
* `TauCeti.LocalProduct.homEquiv`: `Cell p (m ∧ n) f g ≃ Cell p m f g × Cell p n f g`.
* `TauCeti.LocalProduct.isLimit` and `TauCeti.LocalTerminal.isTerminal`: the corresponding
  Mathlib limits in `LooseHom a b`.
* `TauCeti.LocalProduct.whiskerRightComparison` and
  `TauCeti.LocalProduct.whiskerLeftComparison`: the globular comparison cells
  `(m ∧ n) ⊙ p ⟶ (m ⊙ p) ∧ (n ⊙ p)` and `p ⊙ (m ∧ n) ⟶ (p ⊙ m) ∧ (p ⊙ n)`.
* `TauCeti.LooseProduct.localProduct`: the local product `(Δ_a, Δ_b)^* (m × n)`.
* `TauCeti.LocalTerminal.restrict`: restrictions of local terminal loose arrows.
* `TauCeti.exists_localProduct_of_looseProduct`: the formula
  `m ∧ n = (Δ_a)_! ⊙ (m × n) ⊙ (Δ_b)^*`.
* `TauCeti.hasFiniteProducts_looseHom`: finite products in the hom-categories of an equipment
  whose loose arrows have finite products.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*,
  PhD thesis, Dalhousie University (2018), [arXiv:1809.06940](https://arxiv.org/abs/1809.06940),
  Propositions 3.4.13 and 4.3.2 and Corollary 4.3.3.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)), Lemma 2.7.
* E. Patterson, *Products in double categories, revisited* (2024),
  [arXiv:2401.08990](https://arxiv.org/abs/2401.08990), Example 6.10.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Limits PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A local product of loose arrows `m n : Loose a b`: a loose arrow `loose : Loose a b` with
globular projections `fst` and `snd` to `m` and `n` such that every pair of cells
`α : Cell p m f g` and `β : Cell p n f g` with common frames factors uniquely as a cell
`lift α β : Cell p loose f g` through the projections. -/
structure LocalProduct {a b : D} (m n : Loose a b) where
  /-- The local product loose arrow `m ∧ n`. -/
  loose : Loose a b
  /-- The first projection. -/
  fst : Globular loose m
  /-- The second projection. -/
  snd : Globular loose n
  /-- Pairing of two cells with common frames. -/
  lift : ∀ {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b},
    Cell p m f g → Cell p n f g → Cell p loose f g
  lift_fst : ∀ {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b}
    (α : Cell p m f g) (β : Cell p n f g),
    vcomp (lift α β) fst (Category.comp_id f) (Category.comp_id g) = α
  lift_snd : ∀ {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b}
    (α : Cell p m f g) (β : Cell p n f g),
    vcomp (lift α β) snd (Category.comp_id f) (Category.comp_id g) = β
  lift_unique : ∀ {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b}
    (α : Cell p m f g) (β : Cell p n f g) (φ : Cell p loose f g),
    vcomp φ fst (Category.comp_id f) (Category.comp_id g) = α →
    vcomp φ snd (Category.comp_id f) (Category.comp_id g) = β → φ = lift α β

attribute [simp] LocalProduct.lift_fst LocalProduct.lift_snd

/-- A local terminal loose arrow from `a` to `b`: a loose arrow `loose : Loose a b` such that for
every `p : Loose c d` and all tight arrows `f : c ⟶ a`, `g : d ⟶ b` there is exactly one cell
`Cell p loose f g`. For `a = b = ⊤_ D` this is a terminal object of the category of loose
arrows. -/
structure LocalTerminal (a b : D) where
  /-- The local terminal loose arrow `⊤_{a,b}`. -/
  loose : Loose a b
  /-- The unique cell into `loose` with given top and frames. -/
  lift : ∀ {c d : D} (p : Loose c d) (f : c ⟶ a) (g : d ⟶ b), Cell p loose f g
  lift_unique : ∀ {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b} (φ : Cell p loose f g),
    φ = lift p f g

namespace LocalProduct

variable {a b : D} {m n : Loose a b}

/-- Two cells into a local product agree when their composites with both projections agree. -/
theorem hom_ext (L : LocalProduct m n) {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b}
    {φ ψ : Cell p L.loose f g}
    (hfst : vcomp φ L.fst (Category.comp_id f) (Category.comp_id g) =
      vcomp ψ L.fst (Category.comp_id f) (Category.comp_id g))
    (hsnd : vcomp φ L.snd (Category.comp_id f) (Category.comp_id g) =
      vcomp ψ L.snd (Category.comp_id f) (Category.comp_id g)) : φ = ψ :=
  (L.lift_unique _ _ φ rfl rfl).trans (L.lift_unique _ _ ψ hfst.symm hsnd.symm).symm

/-- Pairing the projections of a cell into a local product recovers the cell. -/
@[simp]
theorem lift_vcomp_fst_vcomp_snd (L : LocalProduct m n) {c d : D} {p : Loose c d}
    {f : c ⟶ a} {g : d ⟶ b} (φ : Cell p L.loose f g) :
    L.lift (vcomp φ L.fst (Category.comp_id f) (Category.comp_id g))
      (vcomp φ L.snd (Category.comp_id f) (Category.comp_id g)) = φ :=
  (L.lift_unique _ _ φ rfl rfl).symm

/-- Two local products with the same loose arrow and projections are equal. -/
@[ext (iff := false)]
theorem ext {L₁ L₂ : LocalProduct m n} (hl : L₁.loose = L₂.loose) (hfst : L₁.fst ≍ L₂.fst)
    (hsnd : L₁.snd ≍ L₂.snd) : L₁ = L₂ := by
  rcases L₁ with ⟨l₁, fst₁, snd₁, lift₁, hl₁, hr₁, hu₁⟩
  rcases L₂ with ⟨l₂, fst₂, snd₂, lift₂, hl₂, hr₂, hu₂⟩
  dsimp at hl hfst hsnd
  subst hl
  obtain rfl := eq_of_heq hfst
  obtain rfl := eq_of_heq hsnd
  congr
  funext c d p f g α β
  exact (hu₁ α β _ (hl₂ α β) (hr₂ α β)).symm

/-- The universal property of a local product: cells into `m ∧ n` with frames `f` and `g`
correspond to pairs of cells into `m` and `n` with the same frames. -/
def homEquiv (L : LocalProduct m n) {c d : D} (p : Loose c d) (f : c ⟶ a) (g : d ⟶ b) :
    Cell p L.loose f g ≃ Cell p m f g × Cell p n f g where
  toFun φ := (vcomp φ L.fst (Category.comp_id f) (Category.comp_id g),
    vcomp φ L.snd (Category.comp_id f) (Category.comp_id g))
  invFun α := L.lift α.1 α.2
  left_inv φ := L.lift_vcomp_fst_vcomp_snd φ
  right_inv α := Prod.ext (L.lift_fst α.1 α.2) (L.lift_snd α.1 α.2)

@[simp]
theorem homEquiv_apply (L : LocalProduct m n) {c d : D} (p : Loose c d) (f : c ⟶ a)
    (g : d ⟶ b) (φ : Cell p L.loose f g) :
    L.homEquiv p f g φ = (vcomp φ L.fst (Category.comp_id f) (Category.comp_id g),
      vcomp φ L.snd (Category.comp_id f) (Category.comp_id g)) := (rfl)

@[simp]
theorem homEquiv_symm_apply (L : LocalProduct m n) {c d : D} (p : Loose c d) (f : c ⟶ a)
    (g : d ⟶ b) (α : Cell p m f g × Cell p n f g) :
    (L.homEquiv p f g).symm α = L.lift α.1 α.2 := (rfl)

end LocalProduct

namespace LocalTerminal

variable {a b : D}

/-- Any two cells into a local terminal loose arrow with the same top and frames are equal. -/
theorem hom_ext (T : LocalTerminal a b) {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b}
    (φ ψ : Cell p T.loose f g) : φ = ψ :=
  (T.lift_unique φ).trans (T.lift_unique ψ).symm

/-- Two local terminal loose arrows with the same loose arrow are equal. -/
@[ext (iff := false)]
theorem ext {T₁ T₂ : LocalTerminal a b} (hl : T₁.loose = T₂.loose) : T₁ = T₂ := by
  rcases T₁ with ⟨l₁, lift₁, hu₁⟩
  rcases T₂ with ⟨l₂, lift₂, hu₂⟩
  dsimp at hl
  subst hl
  congr
  funext c d p f g
  exact (hu₁ _).symm

/-- Cells into a local terminal loose arrow form a one-element type. -/
@[instance_reducible]
def uniqueCell (T : LocalTerminal a b) {c d : D} (p : Loose c d) (f : c ⟶ a) (g : d ⟶ b) :
    Unique (Cell p T.loose f g) where
  default := T.lift p f g
  uniq := T.lift_unique

/-- A restriction of a local terminal loose arrow along any tight arrows is local terminal.
Exposed so its loose arrow is definitionally `R.loose`, as for `TauCeti.Restriction.comp`. -/
@[expose]
def restrict {a' b' : D} (T : LocalTerminal a b) {f : a' ⟶ a} {g : b' ⟶ b}
    (R : Restriction f T.loose g) : LocalTerminal a' b' where
  loose := R.loose
  lift p h k := R.lift (T.lift p (h ≫ f) (k ≫ g)) rfl rfl
  lift_unique φ := R.lift_unique _ rfl rfl φ (T.hom_ext _ _)

@[simp]
theorem restrict_loose {a' b' : D} (T : LocalTerminal a b) {f : a' ⟶ a} {g : b' ⟶ b}
    (R : Restriction f T.loose g) : (T.restrict R).loose = R.loose := (rfl)

end LocalTerminal

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace LocalProduct

variable {a b : D} {m n : Loose a b}

/-- Pairing is natural for tight precomposition: precomposing a pairing with a cell `φ` pairs the
precomposites of the two cells with `φ`. -/
theorem vcomp_lift (L : LocalProduct m n) {c d c' d' : D} {p : Loose c d} {q : Loose c' d'}
    {f : c ⟶ a} {g : d ⟶ b} {u : c' ⟶ c} {v : d' ⟶ d} {f' : c' ⟶ a} {g' : d' ⟶ b}
    (φ : Cell q p u v) (α : Cell p m f g) (β : Cell p n f g)
    (hf : u ≫ f = f' := by cat_disch) (hg : v ≫ g = g' := by cat_disch) :
    vcomp φ (L.lift α β) hf hg = L.lift (vcomp φ α hf hg) (vcomp φ β hf hg) := by
  apply L.lift_unique
  · rw [PseudoDoubleCategory.vcomp_assoc φ (L.lift α β) L.fst hf hg (Category.comp_id f)
      (Category.comp_id g), L.lift_fst]
  · rw [PseudoDoubleCategory.vcomp_assoc φ (L.lift α β) L.snd hf hg (Category.comp_id f)
      (Category.comp_id g), L.lift_snd]

/-- Pairing the two projections gives the identity cell of the local product. -/
@[simp]
theorem lift_fst_snd (L : LocalProduct m n) : L.lift L.fst L.snd = cellId L.loose :=
  (L.lift_unique _ _ (cellId L.loose) (PseudoDoubleCategory.id_vcomp _)
    (PseudoDoubleCategory.id_vcomp _)).symm

/-- A local product is a binary product in the category `LooseHom a b` of loose arrows from `a`
to `b` and globular cells. -/
def isLimit (L : LocalProduct m n) :
    IsLimit (BinaryFan.mk (C := LooseHom a b) (P := L.loose) (X := m) (Y := n) L.fst L.snd) :=
  BinaryFan.IsLimit.mk _ (fun α β => L.lift α β)
    (fun α β => (LooseHom.comp_def _ _).trans (L.lift_fst α β))
    (fun α β => (LooseHom.comp_def _ _).trans (L.lift_snd α β))
    (fun α β φ hα hβ => L.lift_unique α β φ ((LooseHom.comp_def _ _).symm.trans hα)
      ((LooseHom.comp_def _ _).symm.trans hβ))

/-- The existence of a local product gives a binary product in `LooseHom a b`. -/
theorem hasBinaryProduct (L : LocalProduct m n) : HasBinaryProduct (C := LooseHom a b) m n :=
  HasLimit.mk ⟨_, L.isLimit⟩

/-- The globular comparison cell `(m ∧ n) ⊙ p ⟶ (m ⊙ p) ∧ (n ⊙ p)` pairing the right whiskerings
of the two projections. -/
def whiskerRightComparison {c : D} (L : LocalProduct m n) (p : Loose b c)
    (L' : LocalProduct (m ⊙ p) (n ⊙ p)) : Globular (L.loose ⊙ p) L'.loose :=
  L'.lift (Globular.whiskerRight L.fst p) (Globular.whiskerRight L.snd p)

@[simp]
theorem whiskerRightComparison_fst {c : D} (L : LocalProduct m n) (p : Loose b c)
    (L' : LocalProduct (m ⊙ p) (n ⊙ p)) :
    vcomp (L.whiskerRightComparison p L') L'.fst (Category.comp_id _) (Category.comp_id _) =
      Globular.whiskerRight L.fst p :=
  L'.lift_fst _ _

@[simp]
theorem whiskerRightComparison_snd {c : D} (L : LocalProduct m n) (p : Loose b c)
    (L' : LocalProduct (m ⊙ p) (n ⊙ p)) :
    vcomp (L.whiskerRightComparison p L') L'.snd (Category.comp_id _) (Category.comp_id _) =
      Globular.whiskerRight L.snd p :=
  L'.lift_snd _ _

/-- The globular comparison cell `p ⊙ (m ∧ n) ⟶ (p ⊙ m) ∧ (p ⊙ n)` pairing the left whiskerings
of the two projections. -/
def whiskerLeftComparison {c : D} (p : Loose c a) (L : LocalProduct m n)
    (L' : LocalProduct (p ⊙ m) (p ⊙ n)) : Globular (p ⊙ L.loose) L'.loose :=
  L'.lift (Globular.whiskerLeft p L.fst) (Globular.whiskerLeft p L.snd)

@[simp]
theorem whiskerLeftComparison_fst {c : D} (p : Loose c a) (L : LocalProduct m n)
    (L' : LocalProduct (p ⊙ m) (p ⊙ n)) :
    vcomp (whiskerLeftComparison p L L') L'.fst (Category.comp_id _) (Category.comp_id _) =
      Globular.whiskerLeft p L.fst :=
  L'.lift_fst _ _

@[simp]
theorem whiskerLeftComparison_snd {c : D} (p : Loose c a) (L : LocalProduct m n)
    (L' : LocalProduct (p ⊙ m) (p ⊙ n)) :
    vcomp (whiskerLeftComparison p L L') L'.snd (Category.comp_id _) (Category.comp_id _) =
      Globular.whiskerLeft p L.snd :=
  L'.lift_snd _ _

end LocalProduct

namespace LocalTerminal

variable {a b : D}

/-- A local terminal loose arrow is a terminal object of the category `LooseHom a b` of loose
arrows from `a` to `b` and globular cells. -/
def isTerminal (T : LocalTerminal a b) : IsTerminal (C := LooseHom a b) T.loose :=
  IsTerminal.ofUniqueHom (fun p => T.lift p (𝟙 a) (𝟙 b)) (fun _ φ => T.lift_unique φ)

end LocalTerminal

/-! ### Local products as restrictions of products of loose arrows -/

namespace LooseProduct

variable {a b : D} [HasBinaryProduct a a] [HasBinaryProduct b b] {m n : Loose a b}

/-- A restriction `(Δ_a, Δ_b)^* (m × n)` of a product of loose arrows along the diagonals is a
local product of `m` and `n`, with projections the composites of the cartesian cell with the
projection cells of `m × n`. Exposed so the local product's loose arrow is definitionally
`R.loose`, as for `TauCeti.Restriction.comp`. -/
@[expose]
noncomputable def localProduct (P : LooseProduct m n) (R : Restriction (diag a) P.loose (diag b)) :
    LocalProduct m n where
  loose := R.loose
  fst := vcomp R.cell P.fst (by simp) (by simp)
  snd := vcomp R.cell P.snd (by simp) (by simp)
  lift {_ _ _ f g} α β := R.lift (P.lift (h := f ≫ diag a) (k := g ≫ diag b) α β) rfl rfl
  lift_fst {_ _ _ f g} α β := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ R.cell P.fst (f₁₂ := f ≫ diag a)
      (g₁₂ := g ≫ diag b) (hf₁₂ := rfl) (hg₁₂ := rfl)]
    simp
  lift_snd {_ _ _ f g} α β := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ R.cell P.snd (f₁₂ := f ≫ diag a)
      (g₁₂ := g ≫ diag b) (hf₁₂ := rfl) (hg₁₂ := rfl)]
    simp
  lift_unique {_ _ _ f g} α β φ hα hβ := by
    refine R.lift_unique _ rfl rfl φ (P.lift_unique _ _ _ _ _ _ _ ?_ ?_)
    · rw [PseudoDoubleCategory.vcomp_assoc φ R.cell P.fst rfl rfl (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)
        (by simp) (by simp)]
      exact hα
    · rw [PseudoDoubleCategory.vcomp_assoc φ R.cell P.snd rfl rfl (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)
        (by simp) (by simp)]
      exact hβ

@[simp]
theorem localProduct_loose (P : LooseProduct m n) (R : Restriction (diag a) P.loose (diag b)) :
    (P.localProduct R).loose = R.loose := (rfl)

@[simp]
theorem localProduct_fst (P : LooseProduct m n) (R : Restriction (diag a) P.loose (diag b)) :
    (P.localProduct R).fst = vcomp R.cell P.fst (by simp) (by simp) := (rfl)

@[simp]
theorem localProduct_snd (P : LooseProduct m n) (R : Restriction (diag a) P.loose (diag b)) :
    (P.localProduct R).snd = vcomp R.cell P.snd (by simp) (by simp) := (rfl)

@[simp]
theorem localProduct_lift (P : LooseProduct m n) (R : Restriction (diag a) P.loose (diag b))
    {c d : D} {p : Loose c d} {f : c ⟶ a} {g : d ⟶ b} (α : Cell p m f g) (β : Cell p n f g) :
    (P.localProduct R).lift α β =
      R.lift (P.lift (h := f ≫ diag a) (k := g ≫ diag b) α β) rfl rfl := (rfl)

end LooseProduct

/-- A product `m × n` of loose arrows, a companion of the diagonal of `a` and a conjoint of the
diagonal of `b` give a local product of `m` and `n` whose loose arrow is
`(Δ_a)_! ⊙ (m × n) ⊙ (Δ_b)^*`. -/
theorem exists_localProduct_of_looseProduct {a b : D} [HasBinaryProduct a a]
    [HasBinaryProduct b b] {m n : Loose a b} (P : LooseProduct m n) (Δa : Companion (diag a))
    (Δb : Conjoint (diag b)) :
    ∃ L : LocalProduct m n, L.loose = (Δa.loose ⊙ P.loose) ⊙ Δb.loose :=
  ⟨P.localProduct (Restriction.ofCompanionConjoint Δa P.loose Δb), rfl⟩

/-- In an equipment whose loose arrows from `a` to `b` have binary products over `a ⨯ a` and
`b ⨯ b`, and which has a terminal loose arrow over the terminal object, every hom-category
`LooseHom a b` has finite products. -/
theorem hasFiniteProducts_looseHom [IsEquipment D] [HasTerminal D] {a b : D}
    [HasBinaryProduct a a] [HasBinaryProduct b b]
    (hP : ∀ m n : Loose a b, Nonempty (LooseProduct m n))
    (hI : Nonempty (LocalTerminal (⊤_ D) (⊤_ D))) : HasFiniteProducts (LooseHom a b) := by
  have : ∀ {m n : LooseHom a b}, HasLimit (pair m n) := fun {m n} =>
    ((hP m n).some.localProduct (Restriction.ofCompanionConjoint (Companion.choose _) _
      (Conjoint.choose _))).hasBinaryProduct
  have := hasBinaryProducts_of_hasLimit_pair (LooseHom a b)
  have : HasTerminal (LooseHom a b) :=
    (hI.some.restrict (Restriction.ofCompanionConjoint (Companion.choose (terminal.from a)) _
      (Conjoint.choose (terminal.from b)))).isTerminal.hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

end Lawful

end TauCeti
