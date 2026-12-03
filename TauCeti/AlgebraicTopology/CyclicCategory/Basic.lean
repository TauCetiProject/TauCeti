/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connes' cyclic category and cyclic objects

This file constructs the paracyclic category `Λ_∞` and Connes' cyclic category `Λ`, both with
objects `[n]` for `n : ℕ`, together with the inclusion of the simplex category `Δ ⥤ Λ_∞ ⥤ Λ`,
the cyclic operator `τ_n`, and cyclic objects, the functors `Λᵒᵖ ⥤ C`.

## The model

A morphism `[m] ⟶ [n]` of `Λ_∞` is a monotone map `f : ℤ → ℤ` with
`f (x + (m + 1)) = f x + (n + 1)`; composition is composition of maps. A morphism of `Λ` is such
a map up to translation of the target by multiples of `n + 1`. A monotone map
`α : Fin (m + 1) → Fin (n + 1)` of `Δ` gives the morphism `q (m + 1) + r ↦ q (n + 1) + α r`
(`0 ≤ r ≤ m`) of `Λ_∞`; the resulting functors `Δ ⥤ Λ_∞` and `Δ ⥤ Λ` are faithful. The cyclic
operator `τ_n : [n] ⟶ [n]` is `x ↦ x - 1`. It is an automorphism of infinite order in `Λ_∞`,
and of order exactly `n + 1` in `Λ` (`TauCeti.CyclicCategory.orderOf_τ`). It satisfies the
relation `τ_n ∘ d_0 = d_n` with the coface maps (`TauCeti.ParacyclicCategory.δ_zero_comp_τ`).

## Main definitions

* `TauCeti.ParacyclicCategory`: the paracyclic category `Λ_∞`.
* `TauCeti.CyclicCategory`: Connes' cyclic category `Λ`.
* `TauCeti.ParacyclicCategory.fromSimplex`: the inclusion `Δ ⥤ Λ_∞`.
* `TauCeti.ParacyclicCategory.toCyclic`: the quotient functor `Λ_∞ ⥤ Λ`, full.
* `TauCeti.CyclicCategory.fromSimplex`: the faithful inclusion `Δ ⥤ Λ`.
* `TauCeti.ParacyclicCategory.τ`, `TauCeti.CyclicCategory.τ`: the cyclic operator.
* `TauCeti.CyclicObject C`: the cyclic objects `Λᵒᵖ ⥤ C` of a category `C`, with
  `TauCeti.CyclicObject.toSimplicial` restricting along `Δ ⥤ Λ` and
  `TauCeti.CyclicObject.whiskering` postcomposing with a functor.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B.
* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

/-- The paracyclic category `Λ_∞`. Its objects are `[n]` for `n : ℕ`, and a morphism
`[m] ⟶ [n]` is a monotone map `f : ℤ → ℤ` with `f (x + (m + 1)) = f x + (n + 1)`. -/
structure ParacyclicCategory : Type where
  /-- The object `[len]`. -/
  mk ::
  /-- The integer `n` of the object `[n]`. -/
  len : ℕ

namespace ParacyclicCategory

/-- A morphism `[m] ⟶ [n]` of the paracyclic category: a monotone map `ℤ → ℤ` commuting with
the translations by `m + 1` on the source and by `n + 1` on the target. -/
@[ext]
structure Hom (a b : ParacyclicCategory) where
  /-- The underlying monotone map `ℤ → ℤ`. -/
  toOrderHom : ℤ →o ℤ
  map_add_len_succ' : ∀ x, toOrderHom (x + ((a.len : ℤ) + 1)) = toOrderHom x + ((b.len : ℤ) + 1)

instance : Category ParacyclicCategory where
  Hom := Hom
  id a := ⟨OrderHom.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, fun x ↦ by
    simp only [OrderHom.comp_coe, Function.comp_apply, f.map_add_len_succ', g.map_add_len_succ']⟩

variable {a b c : ParacyclicCategory}

@[ext]
lemma hom_ext {f g : a ⟶ b} (h : ∀ x, f.toOrderHom x = g.toOrderHom x) : f = g :=
  Hom.ext (OrderHom.ext _ _ (funext h))

@[simp]
lemma id_apply (x : ℤ) : (𝟙 a : a ⟶ a).toOrderHom x = x := rfl

@[simp]
lemma comp_apply (f : a ⟶ b) (g : b ⟶ c) (x : ℤ) :
    (f ≫ g).toOrderHom x = g.toOrderHom (f.toOrderHom x) := rfl

lemma map_add_len_succ (f : a ⟶ b) (x : ℤ) :
    f.toOrderHom (x + ((a.len : ℤ) + 1)) = f.toOrderHom x + ((b.len : ℤ) + 1) :=
  f.map_add_len_succ' x

/-- A morphism `[m] ⟶ [n]` sends `x + k (m + 1)` to `f x + k (n + 1)`, for every integer `k`. -/
lemma map_add_mul (f : a ⟶ b) (x k : ℤ) :
    f.toOrderHom (x + k * ((a.len : ℤ) + 1)) = f.toOrderHom x + k * ((b.len : ℤ) + 1) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_one_mul, ← add_assoc, map_add_len_succ, ih, add_one_mul, add_assoc]
  | pred k ih =>
    have h := map_add_len_succ f (x + (-(k : ℤ) - 1) * ((a.len : ℤ) + 1))
    rw [add_assoc, ← add_one_mul, sub_add_cancel, ih] at h
    linear_combination -h

/-- A morphism `[m] ⟶ [n]` is determined by its values at `0, …, m`. -/
lemma hom_ext_of_le {f g : a ⟶ b} (h : ∀ r : ℕ, r ≤ a.len → f.toOrderHom r = g.toOrderHom r) :
    f = g := by
  ext x
  have hc : (0 : ℤ) < (a.len : ℤ) + 1 := by positivity
  have hx := Int.emod_add_ediv_mul x ((a.len : ℤ) + 1)
  have h0 := Int.emod_nonneg x hc.ne'
  have h1 := Int.emod_lt_of_pos x hc
  rw [← hx, map_add_mul, map_add_mul, ← Int.toNat_of_nonneg h0, h _ (by omega)]

/-- The function `ℤ → ℤ` underlying `ofFin m n g`: it sends `r + q (m + 1)` to `g r + q (n + 1)`
for `0 ≤ r ≤ m`. -/
def ofFinFun (m n : ℕ) (g : Fin (m + 1) → ℤ) (x : ℤ) : ℤ :=
  g (Fin.ofNat (m + 1) (x % ((m : ℤ) + 1)).toNat) + x / ((m : ℤ) + 1) * ((n : ℤ) + 1)

/-- `ofFinFun m n g` sends `r + q (m + 1)` to `g r + q (n + 1)` for `0 ≤ r ≤ m`. -/
lemma ofFinFun_add_mul (m n : ℕ) (g : Fin (m + 1) → ℤ) (r : ℤ) (h0 : 0 ≤ r)
    (h1 : r < (m : ℤ) + 1) (q : ℤ) :
    ofFinFun m n g (r + q * ((m : ℤ) + 1)) =
      g (Fin.ofNat (m + 1) r.toNat) + q * ((n : ℤ) + 1) := by
  have hc : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  rw [ofFinFun, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hc.ne',
    Int.emod_eq_of_lt h0 h1, Int.ediv_eq_zero_of_lt h0 h1, zero_add]

private lemma exists_eq_add_mul (m : ℕ) (x : ℤ) :
    ∃ r q : ℤ, 0 ≤ r ∧ r < (m : ℤ) + 1 ∧ x = r + q * ((m : ℤ) + 1) :=
  have hc : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  ⟨_, _, Int.emod_nonneg x hc.ne', Int.emod_lt_of_pos x hc,
    (Int.emod_add_ediv_mul x ((m : ℤ) + 1)).symm⟩

/-- The morphism `[m] ⟶ [n]` determined by a monotone map `g : Fin (m + 1) → ℤ` with
`g m ≤ g 0 + (n + 1)`: it sends `r + q (m + 1)` to `g r + q (n + 1)` for `0 ≤ r ≤ m`. -/
def ofFin (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) : mk m ⟶ mk n where
  toOrderHom :=
    { toFun := ofFinFun m n g
      monotone' := by
        refine monotone_int_of_le_succ fun x ↦ ?_
        obtain ⟨r, q, h0, h1, rfl⟩ := exists_eq_add_mul m x
        rcases lt_or_eq_of_le (show r + 1 ≤ (m : ℤ) + 1 by omega) with hr | hr
        · rw [show r + q * ((m : ℤ) + 1) + 1 = (r + 1) + q * ((m : ℤ) + 1) by ring,
            ofFinFun_add_mul _ _ _ _ h0 h1, ofFinFun_add_mul _ _ _ _ (by omega) hr]
          gcongr
          apply hg
          simp only [Fin.le_def, Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [show r + q * ((m : ℤ) + 1) + 1 = 0 + (q + 1) * ((m : ℤ) + 1) by linear_combination hr,
            ofFinFun_add_mul _ _ _ _ h0 h1, ofFinFun_add_mul _ _ _ _ le_rfl (by positivity)]
          have hrm : Fin.ofNat (m + 1) r.toNat = Fin.last m := by
            ext
            simp only [Fin.val_ofNat, Fin.val_last]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have h0' : Fin.ofNat (m + 1) (0 : ℤ).toNat = 0 := by ext; simp
          rw [hrm, h0']
          linear_combination hlast }
  map_add_len_succ' x := by
    change ofFinFun m n g (x + ((m : ℤ) + 1)) = ofFinFun m n g x + ((n : ℤ) + 1)
    obtain ⟨r, q, h0, h1, rfl⟩ := exists_eq_add_mul m x
    rw [show r + q * ((m : ℤ) + 1) + ((m : ℤ) + 1) = r + (q + 1) * ((m : ℤ) + 1) by ring,
      ofFinFun_add_mul _ _ _ _ h0 h1, ofFinFun_add_mul _ _ _ _ h0 h1]
    ring

/-- `ofFin m n g` sends `r + q (m + 1)` to `g r + q (n + 1)`. -/
lemma ofFin_apply_add_mul (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (r : Fin (m + 1)) (q : ℤ) :
    (ofFin m n g hg hlast).toOrderHom ((r : ℤ) + q * ((m : ℤ) + 1)) = g r + q * ((n : ℤ) + 1) := by
  have hr : ((r : ℕ) : ℤ) < (m : ℤ) + 1 := by have := r.isLt; omega
  change ofFinFun m n g _ = _
  rw [ofFinFun_add_mul _ _ _ _ (by omega) hr]
  congr 2
  ext
  simp

/-- `ofFin m n g` agrees with `g` on `0, …, m`. -/
lemma ofFin_apply (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (r : Fin (m + 1)) :
    (ofFin m n g hg hlast).toOrderHom r = g r := by
  simpa using ofFin_apply_add_mul m n g hg hlast r 0

/-- `ofFin m n g` agrees with `g` at each `r ≤ m`. -/
lemma ofFin_apply_of_le (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (r : ℕ) (hr : r ≤ m) :
    (ofFin m n g hg hlast).toOrderHom r = g ⟨r, by omega⟩ :=
  ofFin_apply m n g hg hlast ⟨r, by omega⟩

/-- The values of a morphism `α : [m] ⟶ [n]` of the simplex category, as integers. -/
def simplexFun {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len + 1)) : ℤ :=
  ((α.toOrderHom r : ℕ) : ℤ)

lemma monotone_simplexFun {m n : SimplexCategory} (α : m ⟶ n) : Monotone (simplexFun α) :=
  fun _ _ h ↦ Int.ofNat_le.2 (α.toOrderHom.monotone.imp h)

lemma simplexFun_last_le {m n : SimplexCategory} (α : m ⟶ n) :
    simplexFun α (Fin.last m.len) ≤ simplexFun α 0 + ((n.len : ℤ) + 1) := by
  have := (α.toOrderHom (Fin.last m.len)).isLt
  simp only [simplexFun]
  omega

/-- The inclusion of the simplex category into the paracyclic category: a monotone map
`α : Fin (m + 1) → Fin (n + 1)` gives `r + q (m + 1) ↦ α r + q (n + 1)`. -/
def fromSimplex : SimplexCategory ⥤ ParacyclicCategory where
  obj n := mk n.len
  map {m n} α := ofFin m.len n.len (simplexFun α) (monotone_simplexFun α) (simplexFun_last_le α)
  map_id n := hom_ext_of_le fun r hr ↦ by
    rw [ofFin_apply_of_le n.len n.len _ _ _ r hr]
    rfl
  map_comp {l m n} α β := hom_ext_of_le fun r hr ↦ by
    change r ≤ l.len at hr
    rw [comp_apply, ofFin_apply_of_le l.len n.len _ _ _ r hr,
      ofFin_apply_of_le l.len m.len _ _ _ r hr]
    exact (ofFin_apply m.len n.len (simplexFun β) (monotone_simplexFun β) (simplexFun_last_le β)
      (α.toOrderHom ⟨r, by omega⟩)).symm

@[simp]
lemma fromSimplex_obj_len (n : SimplexCategory) : (fromSimplex.obj n).len = n.len := rfl

/-- On `0, …, m`, the morphism of `Λ_∞` attached to `α : [m] ⟶ [n]` is `α`. -/
lemma fromSimplex_map_apply {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len + 1)) :
    (fromSimplex.map α).toOrderHom r = ((α.toOrderHom r : ℕ) : ℤ) :=
  ofFin_apply m.len n.len _ (monotone_simplexFun α) (simplexFun_last_le α) r

/-- The inclusion of the simplex category into the paracyclic category is faithful. -/
instance : fromSimplex.Faithful where
  map_injective {m n} α β h := by
    apply SimplexCategory.Hom.ext
    ext r
    have := congrArg (fun f : fromSimplex.obj m ⟶ fromSimplex.obj n ↦ f.toOrderHom r) h
    simp only [fromSimplex_map_apply] at this
    exact_mod_cast this

/-- The cyclic operator `τ_n : [n] ⟶ [n]`, `x ↦ x - 1`. -/
def τ (n : ℕ) : mk n ⟶ mk n where
  toOrderHom := ⟨fun x ↦ x - 1, fun _ _ h ↦ by simpa using h⟩
  map_add_len_succ' x := by
    change x + ((n : ℤ) + 1) - 1 = x - 1 + ((n : ℤ) + 1)
    ring

@[simp]
lemma τ_apply (n : ℕ) (x : ℤ) : (τ n).toOrderHom x = x - 1 := rfl

/-- The `k`-th power of `τ_n` in the monoid `End [n]` is `x ↦ x - k`. -/
lemma τ_pow_apply (n k : ℕ) (x : ℤ) :
    ((End.of (τ n)) ^ k).asHom.toOrderHom x = x - k := by
  induction k generalizing x with
  | zero => simp [End.one_asHom]
  | succ k ih =>
    rw [pow_succ, End.mul_asHom, comp_apply, τ_apply, ih]
    push_cast
    ring

/-- The cyclic operator has infinite order in the paracyclic category. -/
lemma τ_pow_injective (n : ℕ) : Function.Injective fun k : ℕ ↦ (End.of (τ n)) ^ k := by
  intro k l h
  have := congrArg (fun f : End (mk n) ↦ f.asHom.toOrderHom 0) h
  simp only [τ_pow_apply] at this
  omega

/-- **`τ_n ∘ d_0 = d_n`.** The cyclic operator turns the first coface map into the last one. -/
lemma δ_zero_comp_τ (n : ℕ) :
    fromSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫ τ (n + 1) =
      fromSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) := by
  refine hom_ext_of_le fun r hr ↦ ?_
  change r ≤ n at hr
  have h1 := fromSimplex_map_apply (SimplexCategory.δ (0 : Fin (n + 2))) ⟨r, by simp; omega⟩
  have h2 := fromSimplex_map_apply (SimplexCategory.δ (Fin.last (n + 1))) ⟨r, by simp; omega⟩
  simp only at h1 h2
  change (fromSimplex.map _).toOrderHom r - 1 = (fromSimplex.map _).toOrderHom r
  rw [h1, h2]
  have hr' : r < n + 1 := by omega
  have : ((Fin.succAbove (0 : Fin (n + 2)) ⟨r, hr'⟩ : ℕ) : ℤ) - 1 =
      ((Fin.succAbove (Fin.last (n + 1)) ⟨r, hr'⟩ : ℕ) : ℤ) := by
    simp [Fin.succAbove_last]
  exact this

end ParacyclicCategory

/-- Connes' cyclic category `Λ`. Its objects are `[n]` for `n : ℕ`, and its morphisms are those
of the paracyclic category `Λ_∞` up to translation of the target by multiples of `n + 1`. -/
structure CyclicCategory : Type where
  /-- The object `[len]`. -/
  mk ::
  /-- The integer `n` of the object `[n]`. -/
  len : ℕ

namespace CyclicCategory


/-- Two morphisms `[m] ⟶ [n]` of `Λ_∞` are identified in `Λ` when they differ by a translation
of the target by a multiple of `n + 1`. -/
def homSetoid (a b : CyclicCategory) :
    Setoid (ParacyclicCategory.mk a.len ⟶ ParacyclicCategory.mk b.len) where
  r f g := ∃ k : ℤ, ∀ x, g.toOrderHom x = f.toOrderHom x + k * ((b.len : ℤ) + 1)
  iseqv :=
    { refl _ := ⟨0, by simp⟩
      symm := fun ⟨k, h⟩ ↦ ⟨-k, fun x ↦ by rw [h]; ring⟩
      trans := fun ⟨k, h⟩ ⟨l, h'⟩ ↦ ⟨k + l, fun x ↦ by rw [h', h]; ring⟩ }

/-- A morphism of the cyclic category. -/
def Hom (a b : CyclicCategory) : Type := Quotient (homSetoid a b)

/-- Composition in `Λ_∞` respects the identification of morphisms defining `Λ`. -/
lemma comp_respects {a b c : CyclicCategory}
    (f f' : ParacyclicCategory.mk a.len ⟶ ParacyclicCategory.mk b.len)
    (g g' : ParacyclicCategory.mk b.len ⟶ ParacyclicCategory.mk c.len)
    (hf : homSetoid a b f f') (hg : homSetoid b c g g') :
    homSetoid a c (f ≫ g) (f' ≫ g') := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨k + l, fun x ↦ by
    simp only [ParacyclicCategory.comp_apply]
    rw [hk, ParacyclicCategory.map_add_mul, hl]
    ring⟩

instance : Category CyclicCategory where
  Hom := Hom
  id a := Quotient.mk _ (𝟙 (ParacyclicCategory.mk a.len))
  comp := Quotient.map₂ (· ≫ ·) (fun _ _ hf _ _ hg ↦ comp_respects _ _ _ _ hf hg)
  id_comp f := Quotient.inductionOn f fun f ↦ congrArg (Quotient.mk _) (Category.id_comp f)
  comp_id f := Quotient.inductionOn f fun f ↦ congrArg (Quotient.mk _) (Category.comp_id f)
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h ↦
    congrArg (Quotient.mk _) (Category.assoc f g h)

end CyclicCategory

namespace ParacyclicCategory

/-- The quotient functor `Λ_∞ ⥤ Λ`. -/
def toCyclic : ParacyclicCategory ⥤ CyclicCategory where
  obj a := CyclicCategory.mk a.len
  map {a b} f := (Quotient.mk (CyclicCategory.homSetoid (.mk a.len) (.mk b.len)) f :)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma toCyclic_obj_len (a : ParacyclicCategory) : (toCyclic.obj a).len = a.len := rfl

/-- Two morphisms `[m] ⟶ [n]` of `Λ_∞` have the same image in `Λ` exactly when they differ by a
translation of the target by a multiple of `n + 1`. -/
lemma toCyclic_map_eq_iff {a b : ParacyclicCategory} (f g : a ⟶ b) :
    toCyclic.map f = toCyclic.map g ↔
      ∃ k : ℤ, ∀ x, g.toOrderHom x = f.toOrderHom x + k * ((b.len : ℤ) + 1) :=
  Quotient.eq (r := CyclicCategory.homSetoid (.mk a.len) (.mk b.len))

instance : toCyclic.Full where
  map_surjective f := Quotient.inductionOn f fun f ↦ ⟨f, rfl⟩

instance : toCyclic.EssSurj where
  mem_essImage a := ⟨mk a.len, ⟨Iso.refl _⟩⟩

end ParacyclicCategory

namespace CyclicCategory


/-- The inclusion `Δ ⥤ Λ` of the simplex category into Connes' cyclic category. -/
def fromSimplex : SimplexCategory ⥤ CyclicCategory :=
  ParacyclicCategory.fromSimplex ⋙ ParacyclicCategory.toCyclic

/-- **The inclusion `Δ ⥤ Λ` is faithful.** Two morphisms of `Δ` whose images in `Λ_∞` differ by
`k (n + 1)` take values in `0, …, n` at `0`, so `k = 0`. -/
instance : fromSimplex.Faithful where
  map_injective {m n} α β h := by
    obtain ⟨k, hk⟩ := (ParacyclicCategory.toCyclic_map_eq_iff _ _).1 h
    have hk' (r : Fin (m.len + 1)) := hk r
    simp only [ParacyclicCategory.fromSimplex_map_apply,
      ParacyclicCategory.fromSimplex_obj_len] at hk'
    have hk0 : k = 0 := by
      have h0 := hk' 0
      have hα : ((α.toOrderHom 0 : ℕ) : ℤ) < n.len + 1 := by exact_mod_cast (α.toOrderHom 0).isLt
      have hβ : ((β.toOrderHom 0 : ℕ) : ℤ) < n.len + 1 := by exact_mod_cast (β.toOrderHom 0).isLt
      rcases lt_trichotomy k 0 with hk | hk | hk
      · nlinarith
      · exact hk
      · nlinarith
    apply SimplexCategory.Hom.ext
    ext r
    have := hk' r
    rw [hk0, zero_mul, add_zero] at this
    exact_mod_cast this.symm

/-- The cyclic operator `τ_n : [n] ⟶ [n]` of Connes' cyclic category. -/
def τ (n : ℕ) : CyclicCategory.mk n ⟶ CyclicCategory.mk n :=
  ParacyclicCategory.toCyclic.map (ParacyclicCategory.τ n)

lemma τ_pow_asHom (n k : ℕ) :
    ((End.of (τ n)) ^ k).asHom =
      ParacyclicCategory.toCyclic.map ((End.of (ParacyclicCategory.τ n)) ^ k).asHom := by
  induction k with
  | zero => simp only [pow_zero, End.one_asHom]; exact (ParacyclicCategory.toCyclic.map_id _).symm
  | succ k ih => rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, ih, Functor.map_comp]; rfl

/-- `τ_n ^ k` is the identity of `[n]` in `Λ` exactly when `n + 1` divides `k`. -/
lemma τ_pow_eq_one_iff (n k : ℕ) : (End.of (τ n)) ^ k = 1 ↔ n + 1 ∣ k := by
  have key : (End.of (τ n)) ^ k = 1 ↔
      ParacyclicCategory.toCyclic.map (𝟙 (ParacyclicCategory.mk n)) =
        ParacyclicCategory.toCyclic.map ((End.of (ParacyclicCategory.τ n)) ^ k).asHom :=
    End.homEquiv.injective.eq_iff.symm.trans (by
      rw [End.homEquiv_apply, End.homEquiv_apply, τ_pow_asHom, End.one_asHom]
      exact eq_comm)
  rw [key, ParacyclicCategory.toCyclic_map_eq_iff]
  simp only [ParacyclicCategory.τ_pow_apply, ParacyclicCategory.id_apply]
  constructor
  · rintro ⟨j, hj⟩
    have h := hj 0
    have hk : (k : ℤ) = -j * ((n : ℤ) + 1) := by linear_combination -h
    have hj0 : 0 ≤ -j := by
      by_contra hneg
      have : (k : ℤ) < 0 := by nlinarith
      omega
    refine ⟨(-j).toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hj0, hk]
    ring
  · rintro ⟨j, rfl⟩
    exact ⟨-(j : ℤ), fun x ↦ by push_cast; ring⟩

/-- **`τ_n ^ (n + 1) = 𝟙`.** -/
@[simp]
lemma τ_pow_len_succ (n : ℕ) : (End.of (τ n)) ^ (n + 1) = 1 :=
  (τ_pow_eq_one_iff n (n + 1)).2 dvd_rfl

/-- **The cyclic operator `τ_n` has order exactly `n + 1`.** -/
lemma orderOf_τ (n : ℕ) : orderOf (End.of (τ n)) = n + 1 :=
  orderOf_eq_iff (Nat.succ_pos n) |>.2
    ⟨τ_pow_len_succ n, fun k hk hk0 h ↦ by
      have := Nat.le_of_dvd hk0 ((τ_pow_eq_one_iff n k).1 h)
      omega⟩

end CyclicCategory

/-- A cyclic object of a category `C`: a functor `Λᵒᵖ ⥤ C` out of the opposite of Connes' cyclic
category. -/
abbrev CyclicObject (C : Type*) [Category C] : Type _ := CyclicCategoryᵒᵖ ⥤ C

namespace CyclicObject

variable (C : Type*) [Category C]

/-- The underlying simplicial object of a cyclic object, by restriction along `Δ ⥤ Λ`. -/
def toSimplicial : CyclicObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj CyclicCategory.fromSimplex.op

variable {C}

@[simp]
lemma toSimplicial_obj_map (X : CyclicObject C) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((toSimplicial C).obj X).map f = X.map (CyclicCategory.fromSimplex.map f.unop).op := rfl

variable (C) in
/-- Postcomposition with a functor `C ⥤ D` sends cyclic objects of `C` to cyclic objects of `D`,
functorially in the functor (identities and compositions are preserved on the nose). -/
def whiskering (D : Type*) [Category D] : (C ⥤ D) ⥤ CyclicObject C ⥤ CyclicObject D :=
  Functor.whiskeringRight _ _ _

/-- Restriction to simplicial objects commutes with postcomposition. -/
lemma toSimplicial_comp_whiskering {D : Type*} [Category D] (F : C ⥤ D) :
    toSimplicial C ⋙ (SimplicialObject.whiskering C D).obj F =
      (whiskering C D).obj F ⋙ toSimplicial D :=
  rfl

/-- In a cyclic object `X`, the operator `t_n = X(τ_n)` on `X_n` satisfies `t_n ^ (n + 1) = id`:
the `(n + 1)`-fold composite of `t_n` is the identity. -/
lemma map_τ_pow_len_succ (X : CyclicObject C) (n : ℕ) :
    X.map ((End.of (CyclicCategory.τ n)) ^ (n + 1)).asHom.op = 𝟙 _ := by
  rw [CyclicCategory.τ_pow_len_succ, End.one_asHom, op_id, X.map_id]

end CyclicObject

end TauCeti
