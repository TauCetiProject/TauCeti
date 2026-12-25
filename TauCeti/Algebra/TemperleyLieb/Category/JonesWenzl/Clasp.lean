/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Basic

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
projection of the clasp, because the Temperley–Lieb algebra acts on it through the augmentation.

## Main definitions

* `TauCeti.TLCat.claspedHom l l'`: the submodule of clasped webs.
* `TauCeti.TLCat.claspProj δ l`: the Jones–Wenzl projections side by side on the clasps.
* `TauCeti.TLCat.claspObj l h`: the object `X_{a₁} ⊗ ⋯ ⊗ X_{aₘ}`.
* `TauCeti.TLCat.claspedHomEquiv`, `TauCeti.TLCat.envelopeClaspedHomEquiv`: the morphisms between
  these objects are the clasped webs.

## Main results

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

/-! ### The Temperley–Lieb algebra on morphisms killed by the generators -/

section Absorb

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D]
  (G : TLCat R δ ⥤ D) [G.Additive] [G.Linear R] {n : ℕ}

/-- If the generators vanish after `y`, then the Temperley–Lieb algebra acts after `y` through its
augmentation. -/
private theorem comp_map_toTLAlg {X : D} (y : X ⟶ G.obj (of n))
    (hy : ∀ i, y ≫ G.map (TLAlg.e R δ i).asHom = 0) (x : TemperleyLieb R δ n) :
    y ≫ G.map (toTLAlg R δ n x).asHom = aug x • y := by
  induction x using TemperleyLieb.induction with
  | e i => rw [toTLAlg_e, hy, aug_e, zero_smul]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, End.algebraMap_asHom, G.map_smul, G.map_id,
      Linear.comp_smul, Category.comp_id, Algebra.algebraMap_self_apply]
  | add x x' hx hx' =>
    rw [map_add, End.add_asHom, G.map_add, Preadditive.comp_add, hx, hx', map_add, add_smul]
  | mul x x' hx hx' =>
    rw [map_mul, End.mul_asHom, G.map_comp, ← Category.assoc, hx', Linear.smul_comp, hx,
      smul_smul, map_mul, mul_comm]

/-- If the generators vanish before `y`, then the Temperley–Lieb algebra acts before `y` through its
augmentation. -/
private theorem map_toTLAlg_comp {X : D} (y : G.obj (of n) ⟶ X)
    (hy : ∀ i, G.map (TLAlg.e R δ i).asHom ≫ y = 0) (x : TemperleyLieb R δ n) :
    G.map (toTLAlg R δ n x).asHom ≫ y = aug x • y := by
  induction x using TemperleyLieb.induction with
  | e i => rw [toTLAlg_e, hy, aug_e, zero_smul]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, End.algebraMap_asHom, G.map_smul, G.map_id,
      Linear.smul_comp, Category.id_comp, Algebra.algebraMap_self_apply]
  | add x x' hx hx' =>
    rw [map_add, End.add_asHom, G.map_add, Preadditive.add_comp, hx, hx', map_add, add_smul]
  | mul x x' hx hx' =>
    rw [map_mul, End.mul_asHom, G.map_comp, Category.assoc, hx, Linear.comp_smul, hx',
      smul_smul, map_mul]

/-- A morphism which the generators kill on the target is fixed by the Jones–Wenzl projection. -/
private theorem comp_map_jonesWenzlHom {X : D} (y : X ⟶ G.obj (of n))
    (hy : ∀ i, y ≫ G.map (TLAlg.e R δ i).asHom = 0) : y ≫ G.map (jonesWenzlHom δ n) = y := by
  rw [← asHom_toTLAlg_jonesWenzl, comp_map_toTLAlg G y hy, aug_jonesWenzl, one_smul]

/-- A morphism which the generators kill on the source is fixed by the Jones–Wenzl projection. -/
private theorem map_jonesWenzlHom_comp {X : D} (y : G.obj (of n) ⟶ X)
    (hy : ∀ i, G.map (TLAlg.e R δ i).asHom ≫ y = 0) : G.map (jonesWenzlHom δ n) ≫ y = y := by
  rw [← asHom_toTLAlg_jonesWenzl, map_toTLAlg_comp G y hy, aug_jonesWenzl, one_smul]

end Absorb

/-! ### Clasped webs -/

/-- The points of a clasp sequence: `a₁ + ⋯ + aₘ` points for `[a₁, …, aₘ]`, bracketed as the tensor
product `of a₁ ⊗ (⋯ ⊗ (of aₘ ⊗ 𝟙_))`. -/
noncomputable abbrev claspPoints (R : Type u) [CommRing R] (δ : R) : List ℕ → TLCat R δ
  | [] => 𝟙_ _
  | a :: l => of a ⊗ claspPoints R δ l

/-- A clasp sequence has as many points as the sum of its clasps. -/
theorem claspPoints_eq_of_sum (l : List ℕ) : claspPoints R δ l = of l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [claspPoints, ih, List.sum_cons, tensorObj_of]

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
@[expose]
noncomputable def claspProj : (l : List ℕ) → (claspPoints R δ l ⟶ claspPoints R δ l)
  | [] => 𝟙 _
  | a :: l => jonesWenzlHom δ a ⊗ₘ claspProj l

@[simp]
theorem claspProj_nil : claspProj δ [] = 𝟙 (𝟙_ (TLCat R δ)) := rfl

@[simp]
theorem claspProj_cons (a : ℕ) (l : List ℕ) :
    claspProj δ (a :: l) = jonesWenzlHom δ a ⊗ₘ claspProj δ l := rfl

/-- The projection of a clasp sequence is idempotent, when `[1], …, [a]` are units for every clasp
`a`. -/
@[reassoc]
theorem claspProj_comp_self {l : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    claspProj δ l ≫ claspProj δ l = claspProj δ l := by
  induction l with
  | nil => exact Category.comp_id _
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [claspProj_cons, tensorHom_comp_tensorHom, jonesWenzlHom_comp_self h.1, ih h.2]

private theorem jonesWenzlHom_comp_generator {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (i : Fin (n - 1)) :
    jonesWenzlHom δ n ≫ (TLAlg.e R δ i).asHom = 0 := by
  rw [← toTLAlg_e, ← asHom_toTLAlg_jonesWenzl, ← End.mul_asHom, ← map_mul, e_mul_jonesWenzl h,
    map_zero, End.zero_asHom]

private theorem generator_comp_jonesWenzlHom {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (i : Fin (n - 1)) :
    (TLAlg.e R δ i).asHom ≫ jonesWenzlHom δ n = 0 := by
  rw [← toTLAlg_e, ← asHom_toTLAlg_jonesWenzl, ← End.mul_asHom, ← map_mul, jonesWenzl_mul_e h,
    map_zero, End.zero_asHom]

/-- Every generator on one clasp kills the projection of the clasp sequence on the target, when
`[1], …, [a]` are units for every clasp `a`. -/
theorem claspProj_comp_eq_zero {l : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    {g : claspPoints R δ l ⟶ claspPoints R δ l} (hg : IsClaspGenerator l g) :
    claspProj δ l ≫ g = 0 := by
  induction hg with
  | head a l i =>
    rw [claspProj_cons, tensorHom_comp_whiskerRight,
      jonesWenzlHom_comp_generator (h a List.mem_cons_self), MonoidalPreadditive.zero_tensor]
  | tail a l g _ ih =>
    rw [claspProj_cons, tensorHom_comp_whiskerLeft, ih (List.forall_mem_cons.mp h).2,
      MonoidalPreadditive.tensor_zero]

/-- Every generator on one clasp kills the projection of the clasp sequence on the source, when
`[1], …, [a]` are units for every clasp `a`. -/
theorem comp_claspProj_eq_zero {l : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    {g : claspPoints R δ l ⟶ claspPoints R δ l} (hg : IsClaspGenerator l g) :
    g ≫ claspProj δ l = 0 := by
  induction hg with
  | head a l i =>
    rw [claspProj_cons, whiskerRight_comp_tensorHom,
      generator_comp_jonesWenzlHom (h a List.mem_cons_self), MonoidalPreadditive.zero_tensor]
  | tail a l g _ ih =>
    rw [claspProj_cons, whiskerLeft_comp_tensorHom, ih (List.forall_mem_cons.mp h).2,
      MonoidalPreadditive.tensor_zero]

/-- The object `W` stands for the clasps to the left. -/
private theorem comp_whiskerLeft_claspProj (l : List ℕ) (W : TLCat R δ) {X : TLCat R δ}
    (y : X ⟶ W ⊗ claspPoints R δ l) (hy : ∀ g, IsClaspGenerator l g → y ≫ W ◁ g = 0) :
    y ≫ W ◁ claspProj δ l = y := by
  induction l generalizing W X with
  | nil => rw [claspProj_nil, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  | cons a l ih =>
    have h₁ : y ≫ W ◁ jonesWenzlHom δ a ▷ claspPoints R δ l = y :=
      comp_map_jonesWenzlHom (tensorRight (claspPoints R δ l) ⋙ tensorLeft W) y
        fun i ↦ hy _ (.head a l i)
    have h₂ := ih (W ⊗ of a) (y ≫ (α_ W (of a) (claspPoints R δ l)).inv) fun g hg ↦ by
      rw [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc,
        hy _ (.tail a l g hg), Limits.zero_comp]
    rw [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc,
      cancel_mono] at h₂
    rw [claspProj_cons, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc, h₁, h₂]

/-- The object `W` stands for the clasps to the left. -/
private theorem whiskerLeft_claspProj_comp (l : List ℕ) (W : TLCat R δ) {X : TLCat R δ}
    (y : W ⊗ claspPoints R δ l ⟶ X) (hy : ∀ g, IsClaspGenerator l g → W ◁ g ≫ y = 0) :
    W ◁ claspProj δ l ≫ y = y := by
  induction l generalizing W X with
  | nil => rw [claspProj_nil, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  | cons a l ih =>
    have h₁ : W ◁ jonesWenzlHom δ a ▷ claspPoints R δ l ≫ y = y :=
      map_jonesWenzlHom_comp (tensorRight (claspPoints R δ l) ⋙ tensorLeft W) y
        fun i ↦ hy _ (.head a l i)
    have h₂ := ih (W ⊗ of a) ((α_ W (of a) (claspPoints R δ l)).hom ≫ y) fun g hg ↦ by
      rw [tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        hy _ (.tail a l g hg), Limits.comp_zero]
    rw [tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      cancel_epi] at h₂
    rw [claspProj_cons, MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp,
      Category.assoc, h₁, h₂]

/-- **A morphism is a clasped web exactly when the Jones–Wenzl projections on the clasps fix it**,
when `[1], …, [a]` are units for every clasp `a`. -/
theorem mem_claspedHom_iff_claspProj_comp {l l' : List ℕ}
    (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    {x : claspPoints R δ l ⟶ claspPoints R δ l'} :
    x ∈ claspedHom l l' ↔ claspProj δ l ≫ x = x ∧ x ≫ claspProj δ l' = x := by
  rw [mem_claspedHom]
  refine ⟨fun ⟨hx, hx'⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx, hx'⟩ ↦ ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩⟩
  · have := whiskerLeft_claspProj_comp l (𝟙_ _) ((λ_ _).hom ≫ x) fun g hg ↦ by
      rw [leftUnitor_naturality_assoc, hx g hg, Limits.comp_zero]
    rwa [leftUnitor_naturality_assoc, cancel_epi] at this
  · have := comp_whiskerLeft_claspProj l' (𝟙_ _) (x ≫ (λ_ _).inv) fun g hg ↦ by
      rw [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, hx' g hg, Limits.zero_comp]
    rwa [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, cancel_mono] at this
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
  idem := claspProj_comp_self h

@[simp]
theorem claspObj_X {l : List ℕ} (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    (claspObj l h).X = claspPoints R δ l := rfl

@[simp]
theorem claspObj_p {l : List ℕ} (h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    (claspObj l h).p = claspProj δ l := rfl

/-- The object of the empty clasp sequence is the tensor unit. -/
@[simp]
theorem claspObj_nil (h : ∀ a ∈ [], ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)) :
    claspObj [] h = 𝟙_ (Karoubi (TLCat R δ)) := rfl

/-- The object of a clasp sequence is the tensor product of the Jones–Wenzl object of the first
clasp with the object of the rest. -/
@[simp]
theorem claspObj_cons {a : ℕ} {l : List ℕ}
    (h : ∀ b ∈ a :: l, ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    claspObj (a :: l) h = jonesWenzlObj a (List.forall_mem_cons.mp h).1 ⊗
      claspObj l (List.forall_mem_cons.mp h).2 := rfl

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
  (LinearEquiv.ofBijective ((Karoubi.toEnvelope (TLCat R δ)).mapLinearMap R)
    ((Functor.FullyFaithful.ofFullyFaithful
      (Mat_.embedding (TLCat R δ))).functorExtension₂.map_bijective _ _)).symm ≪≫ₗ
    claspedHomEquiv h h'

/-- The clasped web of the image in the envelope of a morphism `f` is the clasped web of `f`. -/
@[simp]
theorem envelopeClaspedHomEquiv_map {l l' : List ℕ}
    {h : ∀ a ∈ l, ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    {h' : ∀ a ∈ l', ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    (f : claspObj l h ⟶ claspObj l' h') :
    envelopeClaspedHomEquiv h h' ((Karoubi.toEnvelope (TLCat R δ)).map f) =
      claspedHomEquiv h h' f :=
  congrArg (claspedHomEquiv h h') (LinearEquiv.ofBijective_symm_apply_apply _ f)

end TauCeti.TLCat
