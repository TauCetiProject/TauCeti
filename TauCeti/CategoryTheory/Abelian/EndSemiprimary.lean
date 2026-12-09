/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.CategoryTheory.Abelian.Fitting
import TauCeti.CategoryTheory.Abelian.HaradaSai
import TauCeti.CategoryTheory.ComposableArrows.Basic

/-!
# Endomorphism rings of objects of finite length are semiprimary

Let `X` be an object of finite length in an abelian category. Its endomorphism ring is
**semiprimary**: the Jacobson radical of `End X` is nilpotent and the quotient by it is a
semisimple ring (`TauCeti.isSemiprimaryRing_end_of_length_ne_top`). For modules this is the
statement that a module of finite length has a semiprimary endomorphism ring (Anderson–Fuller,
Corollary 29.3); semiprimary rings are left and right perfect, so it is the source of perfect
endomorphism rings in the theory of Bass's Theorem P.

The radical quotient is semisimple because `End X` is semiperfect
(`TauCeti.isSemiperfectRing_end_of_length_ne_top`). For the nilpotency, write `X ≅ ⨁ Pₖ` with
local `End Pₖ`, each of length at most `b` (Atiyah's theorem). A product of `2 ^ b - 1` elements of
the radical of `End X`, after inserting the decomposition of `𝟙 X` between its factors, is a sum of
composites of chains of `2 ^ b - 1` radical morphisms between the summands `Pₖ`. These are
non-isomorphisms between indecomposable objects of length at most `b`, so each composite vanishes
by the Harada–Sai lemma (`CategoryTheory.ComposableArrows.hom_eq_zero_of_length_le`). This gives
the explicit bound `TauCeti.jacobson_end_pow_eq_bot_of_length_le`: the `(2 ^ b - 1)`-th power of
the radical of `End X` vanishes when `X` has length at most `b`.

## Main results

* `TauCeti.jacobson_end_pow_eq_bot_of_iso_biproduct`: if `X ≅ ⨁ Pₖ` with local `End Pₖ` and each
  `Pₖ` of length at most `b`, then `(Ring.jacobson (End X)) ^ (2 ^ b - 1) = ⊥`.
* `TauCeti.jacobson_end_pow_eq_bot_of_length_le`: the same bound when `X` has length at most `b`.
* `TauCeti.isSemiprimaryRing_end_of_length_ne_top`: the endomorphism ring of an object of finite
  length is semiprimary.

## References

* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), §29, Corollary 29.3, p. 324, proved there through the Small–Fisher theorem 29.2 on nil
  one-sided ideals.
* M. Harada and Y. Sai, *On categories of indecomposable modules. I*, Osaka J. Math. 7 (1970),
  323–344.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Lemma VI.1.2 and Corollary VI.1.3, for the Harada–Sai bound on the
  radical.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The induction behind `TauCeti.jacobson_end_pow_eq_bot_of_iso_biproduct`. With `X ≅ ⨁ P` as
there, an element of the `j`-th power of the radical of `End X`, followed by any morphism into the
start of a chain of `m` non-isomorphisms between objects with local endomorphism rings and length
at most `b` and by the composite of that chain, vanishes whenever `j + m = 2 ^ b - 1`. -/
private theorem comp_comp_hom_eq_zero_of_mem_jacobson_pow {X : C} {r b : ℕ} (P : Fin r → C)
    (φ : X ≅ ⨁ P) (hP : ∀ k, IsLocalRing (End (P k))) (hlen : ∀ k, length (P k) ≤ b) :
    ∀ (j m : ℕ), j + m = 2 ^ b - 1 → ∀ y ∈ Ring.jacobson (End X) ^ j,
      ∀ (G : ComposableArrows C m), (∀ i, IsLocalRing (End (G.obj i))) →
        (∀ i, length (G.obj i) ≤ b) → (∀ (i : ℕ) (hi : i < m), ¬ IsIso (G.map' i (i + 1))) →
        ∀ c : X ⟶ G.left, y.asHom ≫ c ≫ G.hom = 0
  | 0, m, hm, y, _, G, hG, hGlen, hl, c => by
    have h := G.hom_eq_zero_of_length_le (fun i ↦ indecomposable_of_isLocalRing_end)
      hGlen hl (by omega)
    rw [h, comp_zero, comp_zero]
  | j + 1, m, hm, y, hy, G, hG, hGlen, hl, c => by
    -- `y` is a sum of products `x * y'` with `x` radical and `y'` in the `j`-th power.
    have hy' : y ∈ Ring.jacobson (End X) * Ring.jacobson (End X) ^ j := by
      obtain rfl | hj := eq_or_ne j 0
      · simpa [Submodule.pow_zero, Submodule.pow_one] using hy
      · rwa [← Submodule.pow_succ' _ hj]
    refine Submodule.mul_induction_on (C := fun y ↦ y.asHom ≫ c ≫ G.hom = 0) hy'
      (fun x hx y' hy' ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
    · -- Insert the decomposition of `𝟙 X` between `y'` and `x`, and prepend each component of
      -- `x` to the chain.
      have hsum : (x * y').asHom ≫ c ≫ G.hom = ∑ k, y'.asHom ≫ (φ.hom ≫ biproduct.π P k) ≫
          (G.precomp (biproduct.ι P k ≫ φ.inv ≫ x.asHom ≫ c)).hom := by
        have hk (k : Fin r) : (G.precomp (biproduct.ι P k ≫ φ.inv ≫ x.asHom ≫ c)).hom =
            (biproduct.ι P k ≫ φ.inv ≫ x.asHom ≫ c) ≫ G.hom :=
          G.precomp_map_zero_succ _ (Fin.last m)
        calc (x * y').asHom ≫ c ≫ G.hom =
            y'.asHom ≫ φ.hom ≫ (∑ k, biproduct.π P k ≫ biproduct.ι P k) ≫ φ.inv ≫ x.asHom ≫ c ≫
              G.hom := by
              simp only [End.mul_asHom, biproduct.total, Category.id_comp, Iso.hom_inv_id_assoc,
                Category.assoc]
          _ = _ := by simp only [hk, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [hsum]
      refine Finset.sum_eq_zero fun k _ ↦ comp_comp_hom_eq_zero_of_mem_jacobson_pow P φ hP hlen
        j (m + 1) (by omega) y' hy' (G.precomp (biproduct.ι P k ≫ φ.inv ≫ x.asHom ≫ c)) ?_ ?_ ?_
        (φ.hom ≫ biproduct.π P k)
      · rintro ⟨_ | i, hi⟩
        exacts [hP k, hG _]
      · rintro ⟨_ | i, hi⟩
        exacts [hlen k, hGlen _]
      · have := hP k
        have := hG 0
        rintro (_ | i) hi
        · -- The prepended link is a component of the radical endomorphism `x`.
          simp only [ComposableArrows.precomp_map'_zero_one]
          refine (mem_jacobsonRadical_iff_not_isIso (X := P k) (Y := G.left)).1 ?_
          exact comp_mem_jacobsonRadical_left _ (comp_mem_jacobsonRadical_left _
            (comp_mem_jacobsonRadical_right (mem_jacobsonRadical_self_iff_mem_jacobson.2 hx) c))
        · exact hl i (by omega)
    · simp only [End.add_asHom, Preadditive.add_comp, h₁, h₂, add_zero]

/-- **The radical of the endomorphism ring of a finite biproduct of local objects is
nilpotent.** If `X ≅ ⨁ Pₖ` in an abelian category, with each `End Pₖ` local and each `Pₖ` of length
at most `b`, then the `(2 ^ b - 1)`-th power of the Jacobson radical of `End X` vanishes. -/
theorem jacobson_end_pow_eq_bot_of_iso_biproduct {X : C} {r b : ℕ} (P : Fin r → C)
    (hP : ∀ k, IsLocalRing (End (P k))) (hlen : ∀ k, length (P k) ≤ b) (φ : X ≅ ⨁ P) :
    Ring.jacobson (End X) ^ (2 ^ b - 1) = ⊥ := by
  refine le_bot_iff.mp fun y hy ↦ (Ideal.mem_bot).mpr (End.ext ?_)
  rw [End.zero_asHom, ← cancel_mono φ.hom, zero_comp]
  refine biproduct.hom_ext _ _ fun k ↦ ?_
  rw [zero_comp, Category.assoc]
  have := comp_comp_hom_eq_zero_of_mem_jacobson_pow P φ hP hlen (2 ^ b - 1) 0 (add_zero _) y hy
    (ComposableArrows.mk₀ (P k)) (fun _ ↦ hP k) (fun _ ↦ hlen k)
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (φ.hom ≫ biproduct.π P k)
  exact (congrArg (y.asHom ≫ ·) (Category.comp_id _)).symm.trans this

/-- **The radical of the endomorphism ring of an object of length at most `b` is nilpotent of
index at most `2 ^ b - 1`**: in an abelian category, the `(2 ^ b - 1)`-th power of the Jacobson
radical of `End X` vanishes when `length X ≤ b`. -/
theorem jacobson_end_pow_eq_bot_of_length_le {X : C} {b : ℕ} (hX : length X ≤ b) :
    Ring.jacobson (End X) ^ (2 ^ b - 1) = ⊥ :=
  have ⟨_, P, hP, hPlen, ⟨φ⟩⟩ := exists_iso_biproduct_of_length_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top b) hX)
  jacobson_end_pow_eq_bot_of_iso_biproduct P hP (fun k ↦ (hPlen k).trans hX) φ

/-- **The endomorphism ring of an object of finite length is semiprimary**: its radical quotient
is semisimple, `End X` being semiperfect, and its radical is nilpotent by the Harada–Sai lemma. -/
theorem isSemiprimaryRing_end_of_length_ne_top {X : C} (hX : length X ≠ ⊤) :
    IsSemiprimaryRing (End X) := by
  have := isSemiperfectRing_end_of_length_ne_top hX
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hX
  exact ⟨inferInstance, ⟨2 ^ b - 1, jacobson_end_pow_eq_bot_of_length_le hb.ge⟩⟩

end TauCeti
