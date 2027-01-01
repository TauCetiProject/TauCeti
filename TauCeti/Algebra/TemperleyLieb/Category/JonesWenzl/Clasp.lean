/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Basic
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Clasped web spaces

Let `l = [a₁, …, aₘ]` be a list of natural numbers. A *clasped web* with clasp sequences `l` and
`l'` is a morphism of the linear Temperley–Lieb category from `a₁ + ⋯ + aₘ` points to
`a'₁ + ⋯ + a'ₖ` points which is zero after composition with every Temperley–Lieb generator that
joins two adjacent strands of one clasp. When `[1], …, [a]` are units for every clasp `a`, the
Jones–Wenzl objects `X_a` exist, and this file proves that the morphisms from `X_{a₁} ⊗ ⋯ ⊗ X_{aₘ}`
to `X_{a'₁} ⊗ ⋯ ⊗ X_{a'ₖ}` are the clasped webs, in the idempotent completion
(`TauCeti.TLCat.claspedHomEquiv`) and in the additive and idempotent envelope
(`TauCeti.TLCat.envelopeClaspedHomEquiv`).

The proof is that a morphism killed by the generators of a clasp is fixed by the Jones–Wenzl
projection of the clasp (`TauCeti.TLCat.comp_map_jonesWenzlHom`). This direction needs no units.

## Main definitions

* `TauCeti.TLCat.claspedHom l l'`: the submodule of clasped webs.
* `TauCeti.TLCat.claspProj δ l`: the Jones–Wenzl projections side by side on the clasps.
* `TauCeti.TLCat.claspObj l h`: the object `X_{a₁} ⊗ ⋯ ⊗ X_{aₘ}`.
* `TauCeti.TLCat.claspedHomEquiv`, `TauCeti.TLCat.envelopeClaspedHomEquiv`: the morphisms between
  these objects are the clasped webs.

## Main results

* `TauCeti.TLCat.claspProj_comp_of_mem_claspedHom`,
  `TauCeti.TLCat.comp_claspProj_of_mem_claspedHom`: the projections on the clasps fix every clasped
  web, over every commutative ring and at every loop value.
* `TauCeti.TLCat.mem_claspedHom_iff_claspProj_comp`: a morphism is a clasped web exactly when the
  Jones–Wenzl projections on the clasps fix it.
* `TauCeti.TLCat.claspObj_cons`: `claspObj (a :: l)` is the tensor product `X_a ⊗ claspObj l`.

## References

* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), 109–151,
  arXiv:q-alg/9712003, §2.2.
-/

public section

open CategoryTheory MonoidalCategory Idempotents

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-! ### Clasped webs -/

/-- The points of a clasp sequence: `a₁ + ⋯ + aₘ` points for `[a₁, …, aₘ]`, bracketed as the tensor
product `of a₁ ⊗ (⋯ ⊗ (of aₘ ⊗ 𝟙_))`. -/
noncomputable abbrev claspPoints (R : Type u) [CommRing R] (δ : R) (l : List ℕ) : TLCat R δ :=
  listTensor of l

/-- A clasp sequence has as many points as the sum of its clasps. -/
theorem claspPoints_eq_of_sum (l : List ℕ) : claspPoints R δ l = of l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    refine (congrArg (of a ⊗ ·) ih).trans ?_
    rw [List.sum_cons, tensorObj_of]

/-- The Temperley–Lieb generators on the points of a clasp sequence which join two adjacent strands
of one clasp. -/
inductive IsClaspGenerator : (l : List ℕ) → (claspPoints R δ l ⟶ claspPoints R δ l) → Prop
  /-- A generator on the first clasp. -/
  | head (a : ℕ) (l : List ℕ) (i : Fin (a - 1)) :
      IsClaspGenerator (a :: l) ((TLAlg.e R δ i).asHom ▷ claspPoints R δ l)
  /-- A generator on a later clasp. -/
  | tail (a : ℕ) (l : List ℕ) (g : claspPoints R δ l ⟶ claspPoints R δ l) :
      IsClaspGenerator l g → IsClaspGenerator (a :: l) (of a ◁ g)

/-- The module of **clasped webs**: the morphisms between the points of two clasp sequences which
every generator on one clasp kills, on the source and on the target. -/
def claspedHom (l l' : List ℕ) : Submodule R (claspPoints R δ l ⟶ claspPoints R δ l') where
  carrier := {x | (∀ g, IsClaspGenerator l g → g ≫ x = 0) ∧ ∀ g, IsClaspGenerator l' g → x ≫ g = 0}
  add_mem' hx hy := ⟨fun g hg ↦ by rw [Preadditive.comp_add, hx.1 g hg, hy.1 g hg, add_zero],
    fun g hg ↦ by rw [Preadditive.add_comp, hx.2 g hg, hy.2 g hg, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ Limits.comp_zero, fun _ _ ↦ Limits.zero_comp⟩
  smul_mem' r x hx := ⟨fun g hg ↦ by rw [Linear.comp_smul, hx.1 g hg, smul_zero],
    fun g hg ↦ by rw [Linear.smul_comp, hx.2 g hg, smul_zero]⟩

/-- Membership in the module of clasped webs. -/
theorem mem_claspedHom {l l' : List ℕ} {x : claspPoints R δ l ⟶ claspPoints R δ l'} :
    x ∈ claspedHom l l' ↔ (∀ g, IsClaspGenerator l g → g ≫ x = 0) ∧
      ∀ g, IsClaspGenerator l' g → x ≫ g = 0 :=
  Iff.rfl

/-! ### The projection of a clasp sequence -/

variable (δ) in
/-- The Jones–Wenzl projections side by side on the clasps of a clasp sequence. -/
noncomputable abbrev claspProj (l : List ℕ) : claspPoints R δ l ⟶ claspPoints R δ l :=
  listTensorMap (jonesWenzlHom δ) l

/-- The projection of a clasp sequence is idempotent, when `[1], …, [a - 1]` are units for every
clasp `a`. -/
@[reassoc]
theorem claspProj_comp_self {l : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 (a - 1), IsUnit (qInt R δ k)) :
    claspProj δ l ≫ claspProj δ l = claspProj δ l := by
  induction l with
  | nil =>
    rw [claspProj, listTensorMap_nil]
    exact Category.comp_id _
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [claspProj, listTensorMap_cons, tensorHom_comp_tensorHom,
      jonesWenzlHom_comp_self h.1, ih h.2]

/-- Every generator on one clasp kills the projection of the clasp sequence on the target, when
`[1], …, [a]` are units for every clasp `a`. -/
theorem claspProj_comp_eq_zero {l : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    {g : claspPoints R δ l ⟶ claspPoints R δ l} (hg : IsClaspGenerator l g) :
    claspProj δ l ≫ g = 0 := by
  induction hg with
  | head a l i =>
    rw [claspProj, listTensorMap_cons, tensorHom_comp_whiskerRight,
      jonesWenzlHom_comp_asHom_e (h a List.mem_cons_self), MonoidalPreadditive.zero_tensor]
  | tail a l g _ ih =>
    rw [claspProj, listTensorMap_cons, tensorHom_comp_whiskerLeft, ih (List.forall_mem_cons.mp h).2,
      MonoidalPreadditive.tensor_zero]

/-- Every generator on one clasp kills the projection of the clasp sequence on the source, when
`[1], …, [a]` are units for every clasp `a`. -/
theorem comp_claspProj_eq_zero {l : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    {g : claspPoints R δ l ⟶ claspPoints R δ l} (hg : IsClaspGenerator l g) :
    g ≫ claspProj δ l = 0 := by
  induction hg with
  | head a l i =>
    rw [claspProj, listTensorMap_cons, whiskerRight_comp_tensorHom,
      asHom_e_comp_jonesWenzlHom (h a List.mem_cons_self), MonoidalPreadditive.zero_tensor]
  | tail a l g _ ih =>
    rw [claspProj, listTensorMap_cons, whiskerLeft_comp_tensorHom, ih (List.forall_mem_cons.mp h).2,
      MonoidalPreadditive.tensor_zero]

/-- The object `W` stands for the clasps to the left. -/
private theorem comp_whiskerLeft_claspProj (l : List ℕ) (W : TLCat R δ) {X : TLCat R δ}
    (y : X ⟶ W ⊗ claspPoints R δ l) (hy : ∀ g, IsClaspGenerator l g → y ≫ W ◁ g = 0) :
    y ≫ W ◁ claspProj δ l = y := by
  induction l generalizing W X with
  | nil =>
    rw [claspProj, listTensorMap_nil]
    exact (congrArg (y ≫ ·) (MonoidalCategory.whiskerLeft_id W _)).trans (Category.comp_id y)
  | cons a l ih =>
    have h₁ : y ≫ W ◁ jonesWenzlHom δ a ▷ claspPoints R δ l = y :=
      comp_map_jonesWenzlHom (tensorRight (claspPoints R δ l) ⋙ tensorLeft W) y
        fun i ↦ hy _ (.head a l i)
    have h₂ := ih (W ⊗ of a) (y ≫ (α_ W (of a) (claspPoints R δ l)).inv) fun g hg ↦ by
      rw [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc,
        hy _ (.tail a l g hg), Limits.zero_comp]
    rw [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc,
      cancel_mono] at h₂
    rw [claspProj, listTensorMap_cons, MonoidalCategory.tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, ← Category.assoc, h₁, h₂]

/-- The object `W` stands for the clasps to the left. -/
private theorem whiskerLeft_claspProj_comp (l : List ℕ) (W : TLCat R δ) {X : TLCat R δ}
    (y : W ⊗ claspPoints R δ l ⟶ X) (hy : ∀ g, IsClaspGenerator l g → W ◁ g ≫ y = 0) :
    W ◁ claspProj δ l ≫ y = y := by
  induction l generalizing W X with
  | nil =>
    rw [claspProj, listTensorMap_nil]
    exact (congrArg (· ≫ y) (MonoidalCategory.whiskerLeft_id W _)).trans (Category.id_comp y)
  | cons a l ih =>
    have h₁ : W ◁ jonesWenzlHom δ a ▷ claspPoints R δ l ≫ y = y :=
      map_jonesWenzlHom_comp (tensorRight (claspPoints R δ l) ⋙ tensorLeft W) y
        fun i ↦ hy _ (.head a l i)
    have h₂ := ih (W ⊗ of a) ((α_ W (of a) (claspPoints R δ l)).hom ≫ y) fun g hg ↦ by
      rw [tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        hy _ (.tail a l g hg), Limits.comp_zero]
    rw [tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      cancel_epi] at h₂
    rw [claspProj, listTensorMap_cons, MonoidalCategory.tensorHom_def',
      MonoidalCategory.whiskerLeft_comp, Category.assoc, h₁, h₂]

/-- The Jones–Wenzl projections on the clasps of the source fix every clasped web. No unit
hypothesis is needed. -/
theorem claspProj_comp_of_mem_claspedHom {l l' : List ℕ}
    {x : claspPoints R δ l ⟶ claspPoints R δ l'} (hx : x ∈ claspedHom l l') :
    claspProj δ l ≫ x = x := by
  have := whiskerLeft_claspProj_comp l (𝟙_ _) ((λ_ _).hom ≫ x) fun g hg ↦ by
    rw [leftUnitor_naturality_assoc, hx.1 g hg, Limits.comp_zero]
  rwa [leftUnitor_naturality_assoc, cancel_epi] at this

/-- The Jones–Wenzl projections on the clasps of the target fix every clasped web. No unit
hypothesis is needed. -/
theorem comp_claspProj_of_mem_claspedHom {l l' : List ℕ}
    {x : claspPoints R δ l ⟶ claspPoints R δ l'} (hx : x ∈ claspedHom l l') :
    x ≫ claspProj δ l' = x := by
  have := comp_whiskerLeft_claspProj l' (𝟙_ _) (x ≫ (λ_ _).inv) fun g hg ↦ by
    rw [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, hx.2 g hg, Limits.zero_comp]
  rwa [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, cancel_mono] at this

/-- **A morphism is a clasped web exactly when the Jones–Wenzl projections on the clasps fix it**,
when `[1], …, [a]` are units for every clasp `a`. -/
theorem mem_claspedHom_iff_claspProj_comp {l l' : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    {x : claspPoints R δ l ⟶ claspPoints R δ l'} :
    x ∈ claspedHom l l' ↔ claspProj δ l ≫ x = x ∧ x ≫ claspProj δ l' = x := by
  refine ⟨fun hx ↦ ⟨claspProj_comp_of_mem_claspedHom hx, comp_claspProj_of_mem_claspedHom hx⟩,
    fun ⟨hx, hx'⟩ ↦ mem_claspedHom.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩⟩
  · rw [← hx, ← Category.assoc, comp_claspProj_eq_zero h hg, Limits.zero_comp]
  · rw [← hx', Category.assoc, claspProj_comp_eq_zero h' hg, Limits.comp_zero]

/-! ### Tensor products of Jones–Wenzl objects -/

/-- The tensor product `X_{a₁} ⊗ ⋯ ⊗ X_{aₘ}` of the Jones–Wenzl objects of a clasp sequence, as the
direct factor of the points of the sequence which the projections side by side cut out. It exists
when `[1], …, [a]` are units for every clasp `a`. -/
@[expose]
noncomputable def claspObj (l : List ℕ)
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) : Karoubi (TLCat R δ) where
  X := claspPoints R δ l
  p := claspProj δ l
  idem := claspProj_comp_self fun a ha ↦ isUnit_qInt_of_le (Nat.sub_le _ _) (h a ha)

@[simp]
theorem claspObj_X {l : List ℕ} (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    (claspObj l h).X = claspPoints R δ l := rfl

@[simp]
theorem claspObj_p {l : List ℕ} (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    (claspObj l h).p = claspProj δ l := rfl

/-- The object of the empty clasp sequence is the tensor unit. -/
@[simp]
theorem claspObj_nil (h : ∀ a ∈ [], ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    claspObj [] h = 𝟙_ (Karoubi (TLCat R δ)) :=
  Karoubi.ext rfl <| (Category.comp_id _).trans <|
    (listTensorMap_nil (jonesWenzlHom δ)).trans (Category.id_comp _).symm

/-- The object of a clasp sequence is the tensor product of the Jones–Wenzl object of the first
clasp with the object of the rest. -/
@[simp]
theorem claspObj_cons {a : ℕ} {l : List ℕ}
    (h : ∀ b ∈ a :: l, ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    claspObj (a :: l) h = jonesWenzlObj a (List.forall_mem_cons.mp h).1 ⊗
      claspObj l (List.forall_mem_cons.mp h).2 :=
  Karoubi.ext rfl <| (Category.comp_id _).trans <|
    (listTensorMap_cons (jonesWenzlHom δ) a l).trans (Category.id_comp _).symm

/-- **The morphisms between tensor products of Jones–Wenzl objects are the clasped webs**, in the
idempotent completion of the linear Temperley–Lieb category. -/
noncomputable def claspedHomEquiv {l l' : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    (claspObj l h ⟶ claspObj l' h') ≃ₗ[R] claspedHom (R := R) (δ := δ) l l' where
  toFun f := ⟨f.f,
    (mem_claspedHom_iff_claspProj_comp h h').mpr ⟨Karoubi.p_comp f, Karoubi.comp_p f⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext (Karoubi.smul_f _ _)
  invFun x := ⟨x.val, by
    have hx := (mem_claspedHom_iff_claspProj_comp h h').mp x.property
    -- The idempotents of the two objects are the projections, by `claspObj_p`.
    exact (congrArg (claspProj δ l ≫ ·) hx.2).trans hx.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The clasped web of a morphism is its underlying morphism. -/
@[simp]
theorem claspedHomEquiv_apply_val {l l' : List ℕ}
    {h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    {h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    (f : claspObj l h ⟶ claspObj l' h') : (claspedHomEquiv h h' f).val = f.f :=
  (rfl)

/-- The underlying morphism of the morphism of a clasped web is the clasped web. -/
@[simp]
theorem claspedHomEquiv_symm_apply_f {l l' : List ℕ}
    {h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    {h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    (x : claspedHom (R := R) (δ := δ) l l') : ((claspedHomEquiv h h').symm x).f = x.val :=
  (rfl)

/-- **The morphisms between tensor products of Jones–Wenzl objects are the clasped webs**, in the
additive and idempotent envelope of the linear Temperley–Lieb category. -/
noncomputable def envelopeClaspedHomEquiv {l l' : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    ((Karoubi.toEnvelope (TLCat R δ)).obj (claspObj l h) ⟶
      (Karoubi.toEnvelope (TLCat R δ)).obj (claspObj l' h')) ≃ₗ[R]
        claspedHom (R := R) (δ := δ) l l' :=
  ((Karoubi.toEnvelope (TLCat R δ)).homLinearEquiv R _ _).symm ≪≫ₗ claspedHomEquiv h h'

/-- The clasped web of the image in the envelope of a morphism `f` is the clasped web of `f`. -/
@[simp]
theorem envelopeClaspedHomEquiv_map {l l' : List ℕ}
    {h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    {h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    (f : claspObj l h ⟶ claspObj l' h') :
    envelopeClaspedHomEquiv h h' ((Karoubi.toEnvelope (TLCat R δ)).map f) =
      claspedHomEquiv h h' f :=
  congrArg (claspedHomEquiv h h')
    ((LinearEquiv.symm_apply_eq _).mpr
      ((Karoubi.toEnvelope (TLCat R δ)).homLinearEquiv_apply R f).symm)

/-- The morphism of the envelope which a clasped web gives is the image of the morphism which it
gives in the idempotent completion. -/
@[simp]
theorem envelopeClaspedHomEquiv_symm_apply {l l' : List ℕ}
    {h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    {h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    (x : claspedHom (R := R) (δ := δ) l l') :
    (envelopeClaspedHomEquiv h h').symm x =
      (Karoubi.toEnvelope (TLCat R δ)).map ((claspedHomEquiv h h').symm x) :=
  (Karoubi.toEnvelope (TLCat R δ)).homLinearEquiv_apply R _

end TauCeti.TLCat
