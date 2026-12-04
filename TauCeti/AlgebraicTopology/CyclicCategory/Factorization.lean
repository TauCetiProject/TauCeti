/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique factorisation in the cyclic category

Every morphism `[m] ⟶ [n]` of the paracyclic category `Λ_∞` is uniquely a power `τ_m ^ j`
(`j : ℤ`) of the cyclic operator followed by a morphism of the simplex category `Δ`, and every
morphism `[m] ⟶ [n]` of Connes' cyclic category `Λ` is uniquely `τ_m ^ k` (`k : ℤ/(m + 1)`)
followed by a morphism of `Δ`:
`Λ_∞([m], [n]) ≃ ℤ × Δ([m], [n])` and `Λ([m], [n]) ≃ ℤ/(m + 1) × Δ([m], [n])`.

For `f : [m] ⟶ [n]` in `Λ_∞`, the exponent is the least `j : ℤ` with `0 ≤ f j`
(`TauCeti.ParacyclicCategory.rotationIndex`); then `f` sends `j, …, j + m` into `0, …, n`, and
the morphism of `Δ` is `r ↦ f (j + r)` (`TauCeti.ParacyclicCategory.simplexPart`).

## Main definitions and results

* `TauCeti.CyclicCategory.τZModPow`: the power `τ_m ^ k` of the cyclic operator of `Λ`, for
  `k : ℤ/(m + 1)`.
* `TauCeti.ParacyclicCategory.homEquiv`: `Λ_∞([m], [n]) ≃ ℤ × Δ([m], [n])`, inverse to
  `(j, φ) ↦ τ_m ^ j ≫ φ`.
* `TauCeti.CyclicCategory.homEquiv`: `Λ([m], [n]) ≃ ZMod (m + 1) × Δ([m], [n])`, inverse to
  `(k, φ) ↦ τ_m ^ k ≫ φ`.
* `TauCeti.CyclicCategory.existsUnique_factorization`: every morphism of `Λ` is uniquely a cyclic
  automorphism followed by a morphism of `Δ`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti

namespace ParacyclicCategory

variable {m n : ℕ}

/-- The set of `z : ℤ` with `0 ≤ f z` is bounded below. -/
private lemma rotationIndex_bdd (f : mk m ⟶ mk n) :
    ∀ z : ℤ, 0 ≤ f z → -((|f 0| + 1) * ((m : ℤ) + 1)) ≤ z := by
  intro z hz
  by_contra! h
  have key := map_add_mul f 0 (-(|f 0| + 1))
  simp only at key
  have hle : f z ≤ f (0 + -(|f 0| + 1) * ((m : ℤ) + 1)) :=
    f.monotone (by linarith)
  have : f 0 ≤ |f 0| := le_abs_self _
  have : (0 : ℤ) ≤ n := by positivity
  nlinarith [abs_nonneg (f 0)]

/-- Some `z : ℤ` has `0 ≤ f z`. -/
private lemma rotationIndex_inh (f : mk m ⟶ mk n) : ∃ z : ℤ, 0 ≤ f z := by
  refine ⟨(|f 0| + 1) * ((m : ℤ) + 1), ?_⟩
  have key := map_add_mul f 0 (|f 0| + 1)
  simp only [zero_add] at key
  rw [key]
  have : -|f 0| ≤ f 0 := neg_abs_le _
  have : (0 : ℤ) ≤ n := by positivity
  nlinarith [abs_nonneg (f 0)]

/-- The rotation index of `f : [m] ⟶ [n]` in `Λ_∞`: the least `j : ℤ` with `0 ≤ f j`. It is the
exponent of the cyclic operator in the factorisation `f = τ_m ^ j ≫ φ`. -/
def rotationIndex (f : mk m ⟶ mk n) : ℤ :=
  Int.leastOfBdd _ (rotationIndex_bdd f) (rotationIndex_inh f)

lemma apply_rotationIndex_nonneg (f : mk m ⟶ mk n) : 0 ≤ f (rotationIndex f) :=
  (Int.leastOfBdd _ (rotationIndex_bdd f) (rotationIndex_inh f)).property.1

lemma rotationIndex_le (f : mk m ⟶ mk n) {z : ℤ} (hz : 0 ≤ f z) : rotationIndex f ≤ z :=
  (Int.leastOfBdd _ (rotationIndex_bdd f) (rotationIndex_inh f)).property.2 z hz

lemma apply_rotationIndex_sub_one_neg (f : mk m ⟶ mk n) : f (rotationIndex f - 1) < 0 := by
  by_contra! h
  have := rotationIndex_le f h
  omega

/-- The rotation index is characterised by `0 ≤ f j` and `f (j - 1) < 0`. -/
lemma rotationIndex_eq_iff (f : mk m ⟶ mk n) (j : ℤ) :
    rotationIndex f = j ↔ 0 ≤ f j ∧ f (j - 1) < 0 := by
  constructor
  · rintro rfl
    exact ⟨apply_rotationIndex_nonneg f, apply_rotationIndex_sub_one_neg f⟩
  · rintro ⟨h0, h1⟩
    refine le_antisymm (rotationIndex_le f h0) ?_
    by_contra! h
    have := ParacyclicCategory.monotone f (show rotationIndex f ≤ j - 1 by omega)
    have := apply_rotationIndex_nonneg f
    omega

/-- `f` sends `j, …, j + m` into `0, …, n`, where `j` is the rotation index. -/
lemma apply_rotationIndex_add_mem (f : mk m ⟶ mk n) (r : Fin (m + 1)) :
    0 ≤ f (rotationIndex f + r) ∧ f (rotationIndex f + r) < (n : ℤ) + 1 := by
  have hr := r.isLt
  refine ⟨(apply_rotationIndex_nonneg f).trans (ParacyclicCategory.monotone f (by omega)), ?_⟩
  have key := map_add_mul f (rotationIndex f - 1) 1
  simp only [one_mul] at key
  have : f (rotationIndex f + r) ≤ f (rotationIndex f - 1 + ((m : ℤ) + 1)) :=
    ParacyclicCategory.monotone f (by omega)
  have := apply_rotationIndex_sub_one_neg f
  omega

/-- The morphism `r ↦ f (j + r)` of `Δ`, where `j` is the rotation index of `f`. -/
def simplexPart (f : mk m ⟶ mk n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun r := ⟨(f (rotationIndex f + r)).toNat, by
        have := apply_rotationIndex_add_mem f r
        omega⟩
      monotone' r s h := by
        rw [Fin.mk_le_mk]
        have : f (rotationIndex f + r) ≤ f (rotationIndex f + s) :=
          f.monotone (by have := Fin.le_def.1 h; omega)
        omega }

private lemma simplexPart_apply (f : mk m ⟶ mk n) (r : Fin (m + 1)) :
    ((simplexPart f).toOrderHom r : ℕ) = (f (rotationIndex f + r)).toNat :=
  rfl

lemma coe_simplexPart_apply (f : mk m ⟶ mk n) (r : Fin (m + 1)) :
    (((simplexPart f).toOrderHom r : ℕ) : ℤ) = f (rotationIndex f + r) := by
  have := apply_rotationIndex_add_mem f r
  rw [simplexPart_apply]
  omega

/-- A morphism `φ : [m] ⟶ [n]` of `Δ`, as a morphism `[m] ⟶ [n]` of `Λ_∞`: this is
`fromSimplex.map φ`, with source and target written `mk m` and `mk n`. -/
def ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) : mk m ⟶ mk n :=
  fromSimplex.map φ

lemma ofSimplex_eq (φ : ⦋m⦌ ⟶ ⦋n⦌) : ofSimplex φ = fromSimplex.map φ :=
  (rfl)

@[simp]
lemma ofSimplex_id (m : ℕ) : ofSimplex (𝟙 ⦋m⦌) = 𝟙 (mk m) :=
  fromSimplex.map_id _

lemma ofSimplex_comp {l : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    ofSimplex (φ ≫ ψ) = ofSimplex φ ≫ ofSimplex ψ :=
  fromSimplex.map_comp _ _

/-- The image in `Λ_∞` of `φ : [m] ⟶ [n]` in `Δ` sends `r + q (m + 1)` to `φ r + q (n + 1)`. -/
lemma ofSimplex_apply_add_mul (φ : ⦋m⦌ ⟶ ⦋n⦌) (r : Fin (m + 1)) (q : ℤ) :
    ofSimplex φ ((r : ℤ) + q * ((m : ℤ) + 1)) =
      ((φ.toOrderHom r : ℕ) : ℤ) + q * ((n : ℤ) + 1) := by
  rw [map_add_mul (ofSimplex φ) (r : ℤ) q]
  congr 1
  exact fromSimplex_map_apply φ r

@[simp]
lemma ofSimplex_apply (φ : ⦋m⦌ ⟶ ⦋n⦌) (r : Fin (m + 1)) :
    ofSimplex φ r = ((φ.toOrderHom r : ℕ) : ℤ) := by
  simpa using ofSimplex_apply_add_mul φ r 0

/-- **Factorisation in `Λ_∞`.** `f = τ_m ^ j ≫ φ` with `j` the rotation index and `φ` the
simplicial part of `f`. -/
lemma τZPow_comp_ofSimplex_simplexPart (f : mk m ⟶ mk n) :
    τZPow m (rotationIndex f) ≫ ofSimplex (simplexPart f) = f := by
  -- Both sides agree after precomposing with `τ_m ^ (-j)`, by their values at `0, …, m`.
  suffices h : ofSimplex (simplexPart f) = τZPow m (-rotationIndex f) ≫ f by
    rw [h, ← Category.assoc, ← τZPow_add, add_neg_cancel, τZPow_zero, Category.id_comp]
  refine hom_ext_of_le fun r hr ↦ ?_
  dsimp only at hr
  have := ofSimplex_apply (simplexPart f) (⟨r, by omega⟩ : Fin (m + 1))
  simp only at this
  rw [this, coe_simplexPart_apply, comp_apply, τZPow_apply]
  congr 1
  push_cast
  ring

/-- **Uniqueness of the factorisation in `Λ_∞`**, for the rotation index. -/
@[simp]
lemma rotationIndex_τZPow_comp (j : ℤ) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    rotationIndex (τZPow m j ≫ ofSimplex φ) = j := by
  rw [rotationIndex_eq_iff, comp_apply, comp_apply, τZPow_apply, τZPow_apply, sub_self,
    show j - 1 - j = ((Fin.last m : ℕ) : ℤ) + (-1) * ((m : ℤ) + 1) by rw [Fin.val_last]; ring,
    ofSimplex_apply_add_mul]
  have := ofSimplex_apply φ 0
  simp only [Fin.val_zero, Nat.cast_zero] at this
  rw [this]
  have := (φ.toOrderHom (Fin.last m)).isLt
  simp only [SimplexCategory.len_mk] at this
  omega

/-- **Uniqueness of the factorisation in `Λ_∞`**, for the simplicial part. -/
@[simp]
lemma simplexPart_τZPow_comp (j : ℤ) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    simplexPart (τZPow m j ≫ ofSimplex φ) = φ := by
  ext r : 3
  have h := coe_simplexPart_apply (τZPow m j ≫ ofSimplex φ) r
  rw [rotationIndex_τZPow_comp, comp_apply, τZPow_apply, add_sub_cancel_left,
    ofSimplex_apply] at h
  exact Fin.ext (by exact_mod_cast h)

/-- **Unique factorisation in `Λ_∞`.** `Λ_∞([m], [n]) ≃ ℤ × Δ([m], [n])`: every morphism is
uniquely `τ_m ^ j ≫ φ` with `j : ℤ` and `φ` a morphism of `Δ`. -/
def homEquiv (m n : ℕ) : (mk m ⟶ mk n) ≃ ℤ × (⦋m⦌ ⟶ ⦋n⦌) where
  toFun f := (rotationIndex f, simplexPart f)
  invFun p := τZPow m p.1 ≫ ofSimplex p.2
  left_inv f := τZPow_comp_ofSimplex_simplexPart f
  right_inv p := Prod.ext (rotationIndex_τZPow_comp p.1 p.2) (simplexPart_τZPow_comp p.1 p.2)

@[simp]
lemma homEquiv_apply (f : mk m ⟶ mk n) : homEquiv m n f = (rotationIndex f, simplexPart f) :=
  (rfl)

@[simp]
lemma homEquiv_symm_apply (p : ℤ × (⦋m⦌ ⟶ ⦋n⦌)) :
    (homEquiv m n).symm p = τZPow m p.1 ≫ ofSimplex p.2 :=
  (rfl)

/-- Translating the target of `f` by `q (n + 1)` lowers its rotation index by `q (m + 1)` and
leaves its simplicial part unchanged. -/
lemma homEquiv_of_homRel {f g : mk m ⟶ mk n} (q : ℤ) (h : ∀ x, g x = f x + q * ((n : ℤ) + 1)) :
    homEquiv m n g = (rotationIndex f - q * ((m : ℤ) + 1), simplexPart f) := by
  have hg : g = τZPow m (rotationIndex f - q * ((m : ℤ) + 1)) ≫ ofSimplex (simplexPart f) := by
    rw [sub_eq_neg_add, τZPow_add, Category.assoc, τZPow_comp_ofSimplex_simplexPart]
    ext x
    rw [h, comp_apply, τZPow_apply, sub_neg_eq_add]
    exact (map_add_mul f x q).symm
  rw [hg, homEquiv_apply, rotationIndex_τZPow_comp, simplexPart_τZPow_comp]

end ParacyclicCategory

namespace CyclicCategory

open ParacyclicCategory (rotationIndex simplexPart τZPow)

variable {m n : ℕ}

/-- A morphism `φ : [m] ⟶ [n]` of `Δ`, as a morphism `[m] ⟶ [n]` of `Λ`: this is
`fromSimplex.map φ`, with source and target written `mk m` and `mk n`. -/
def ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) : mk m ⟶ mk n :=
  fromSimplex.map φ

lemma ofSimplex_eq (φ : ⦋m⦌ ⟶ ⦋n⦌) : ofSimplex φ = fromSimplex.map φ :=
  (rfl)

@[simp]
lemma ofSimplex_id (m : ℕ) : ofSimplex (𝟙 ⦋m⦌) = 𝟙 (mk m) :=
  fromSimplex.map_id _

lemma ofSimplex_comp {l : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    ofSimplex (φ ≫ ψ) = ofSimplex φ ≫ ofSimplex ψ :=
  fromSimplex.map_comp _ _

@[simp]
lemma _root_.TauCeti.ParacyclicCategory.toCyclic_map_ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ParacyclicCategory.toCyclic.map (ParacyclicCategory.ofSimplex φ) = ofSimplex φ :=
  (rfl)

/-- The power `τ_m ^ k` of the cyclic operator of `Λ`, for `k : ℤ/(m + 1)`. -/
def τZModPow (m : ℕ) (k : ZMod (m + 1)) : mk m ⟶ mk m :=
  ((End.of (τ m)) ^ k.val).asHom

/-- The image in `Λ` of `τ_m ^ j` is `τ_m ^ (j mod (m + 1))`. -/
@[simp]
lemma _root_.TauCeti.ParacyclicCategory.toCyclic_map_τZPow (m : ℕ) (j : ℤ) :
    ParacyclicCategory.toCyclic.map (τZPow m j) = τZModPow m j := by
  rw [τZModPow, τ_pow_asHom, ← ParacyclicCategory.τZPow_natCast,
    ParacyclicCategory.toCyclic_map_eq_iff]
  refine ⟨j / ((m : ℤ) + 1), fun x ↦ ?_⟩
  have h1 : (((j : ZMod (m + 1)).val : ℕ) : ℤ) = j % ((m : ℤ) + 1) := by
    exact_mod_cast ZMod.val_intCast (n := m + 1) j
  have h2 := Int.emod_add_ediv_mul j ((m : ℤ) + 1)
  simp only [ParacyclicCategory.τZPow_apply]
  linarith

/-- For `k : ℕ`, `τZModPow m k` is the `k`-th power of `τ_m` in the monoid `End [m]`. -/
lemma τZModPow_natCast (m k : ℕ) : τZModPow m k = ((End.of (τ m)) ^ k).asHom := by
  rw [← Int.cast_natCast, ← ParacyclicCategory.toCyclic_map_τZPow,
    ParacyclicCategory.τZPow_natCast, τ_pow_asHom]

@[simp]
lemma τZModPow_zero (m : ℕ) : τZModPow m 0 = 𝟙 _ := by
  rw [τZModPow, ZMod.val_zero, pow_zero, End.one_asHom]

lemma τZModPow_add (m : ℕ) (k l : ZMod (m + 1)) :
    τZModPow m (k + l) = τZModPow m k ≫ τZModPow m l := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective l
  rw [← Int.cast_add, ← ParacyclicCategory.toCyclic_map_τZPow,
    ← ParacyclicCategory.toCyclic_map_τZPow, ← ParacyclicCategory.toCyclic_map_τZPow,
    ParacyclicCategory.τZPow_add, Functor.map_comp]
  -- The two sides differ only in the implicit objects of `≫`: `toCyclic.obj (mk m)` on the left
  -- and `CyclicCategory.mk m` on the right, equal by unfolding `CyclicCategory.mk`.
  rfl

@[simp]
lemma τZModPow_one (m : ℕ) : τZModPow m 1 = τ m := by
  rw [← Int.cast_one, ← ParacyclicCategory.toCyclic_map_τZPow, ParacyclicCategory.τZPow_one,
    ParacyclicCategory.toCyclic_map_τ]

/-- The powers `τ_m ^ k`, `k : ℤ/(m + 1)`, are automorphisms of `[m]` in `Λ`. -/
instance (m : ℕ) (k : ZMod (m + 1)) : IsIso (τZModPow m k) :=
  ⟨⟨τZModPow m (-k), by rw [← τZModPow_add, add_neg_cancel, τZModPow_zero],
    by rw [← τZModPow_add, neg_add_cancel, τZModPow_zero]⟩⟩

/-- The inverse of `τ_m ^ k` is `τ_m ^ (-k)`. -/
@[simp]
lemma inv_τZModPow (m : ℕ) (k : ZMod (m + 1)) : inv (τZModPow m k) = τZModPow m (-k) :=
  IsIso.inv_eq_of_hom_inv_id (by rw [← τZModPow_add, add_neg_cancel, τZModPow_zero])

/-- The factorisation of `f : [m] ⟶ [n]` in `Λ`: the factorisation in `Λ_∞` of a lift of `f`,
with the rotation index reduced modulo `m + 1`. It does not depend on the lift
(`TauCeti.CyclicCategory.factorization_toCyclic_map`). -/
private noncomputable def factorization (f : mk m ⟶ mk n) : ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌) :=
  let f' : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n :=
    ParacyclicCategory.toCyclic.preimage f
  ((rotationIndex f' : ZMod (m + 1)), simplexPart f')

/-- On the image of `f` of `Λ_∞`, `factorization` is the factorisation of `f` in `Λ_∞`, with the
rotation index reduced modulo `m + 1`. -/
private lemma factorization_toCyclic_map
    (f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n) :
    factorization (ParacyclicCategory.toCyclic.map f) =
      ((rotationIndex f : ZMod (m + 1)), simplexPart f) := by
  have h := ParacyclicCategory.toCyclic.map_preimage (X := ParacyclicCategory.mk m)
    (Y := ParacyclicCategory.mk n) (ParacyclicCategory.toCyclic.map f)
  obtain ⟨q, hq⟩ := (ParacyclicCategory.toCyclic_map_eq_iff _ _).1 h
  have := ParacyclicCategory.homEquiv_of_homRel q hq
  rw [ParacyclicCategory.homEquiv_apply, Prod.mk.injEq] at this
  simp only [factorization, this.1, this.2, Prod.mk.injEq, and_true]
  have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (m + 1)
  push_cast
  rw [h0, mul_zero, sub_zero]

/-- The image in `Λ` of `τ_m ^ j ≫ φ` is `τ_m ^ (j mod (m + 1)) ≫ φ`. -/
private lemma toCyclic_map_τZPow_comp (j : ℤ) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ParacyclicCategory.toCyclic.map (τZPow m j ≫ ParacyclicCategory.ofSimplex φ) =
      τZModPow m j ≫ ofSimplex φ := by
  rw [Functor.map_comp, ParacyclicCategory.toCyclic_map_τZPow,
    ParacyclicCategory.toCyclic_map_ofSimplex]
  -- The two sides differ only in the implicit objects of `≫`: `toCyclic.obj (mk m)` on the left
  -- and `CyclicCategory.mk m` on the right, equal by unfolding `CyclicCategory.mk`.
  rfl

/-- `factorization` recovers `(k, φ)` from `τ_m ^ k ≫ φ`. -/
private lemma factorization_τZModPow_comp (k : ZMod (m + 1)) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    factorization (τZModPow m k ≫ ofSimplex φ) = (k, φ) := by
  have hk : ((k.val : ℤ) : ZMod (m + 1)) = k := by simp
  rw [← hk, ← toCyclic_map_τZPow_comp, factorization_toCyclic_map,
    ParacyclicCategory.rotationIndex_τZPow_comp, ParacyclicCategory.simplexPart_τZPow_comp]

/-- **Unique factorisation in `Λ`.** `Λ([m], [n]) ≃ ℤ/(m + 1) × Δ([m], [n])`: every morphism is
uniquely `τ_m ^ k ≫ φ` with `k : ℤ/(m + 1)` and `φ` a morphism of `Δ`. -/
noncomputable def homEquiv (m n : ℕ) : (mk m ⟶ mk n) ≃ ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌) where
  toFun := factorization
  invFun p := τZModPow m p.1 ≫ ofSimplex p.2
  left_inv f := by
    obtain ⟨f', rfl⟩ := ParacyclicCategory.toCyclic.map_surjective f
    rw [factorization_toCyclic_map]
    exact (toCyclic_map_τZPow_comp _ _).symm.trans
      (congrArg _ (ParacyclicCategory.τZPow_comp_ofSimplex_simplexPart f'))
  right_inv p := factorization_τZModPow_comp p.1 p.2

@[simp]
lemma homEquiv_symm_apply (p : ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌)) :
    (homEquiv m n).symm p = τZModPow m p.1 ≫ ofSimplex p.2 :=
  (rfl)

/-- On the image of `f : [m] ⟶ [n]` of `Λ_∞`, the factorisation in `Λ` is that of `f`, with the
rotation index reduced modulo `m + 1`. -/
@[simp]
lemma homEquiv_toCyclic_map (f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n) :
    homEquiv m n (ParacyclicCategory.toCyclic.map f) =
      ((rotationIndex f : ZMod (m + 1)), simplexPart f) :=
  factorization_toCyclic_map f

/-- **Every morphism of `Λ` is uniquely a cyclic automorphism followed by a morphism of `Δ`.** -/
lemma existsUnique_factorization (f : mk m ⟶ mk n) :
    ∃! p : ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌), τZModPow m p.1 ≫ ofSimplex p.2 = f := by
  refine ⟨homEquiv m n f, (homEquiv m n).symm_apply_apply f, fun p hp ↦ ?_⟩
  rw [← hp, ← homEquiv_symm_apply, Equiv.apply_symm_apply]

end CyclicCategory

end TauCeti
