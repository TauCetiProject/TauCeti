/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round

/-!
# The pure subform of a Pfister form

Let `2` be invertible in the field `K`. The first weight of a Pfister form `φ` is `1`, so
`φ ≅ ⟨1⟩ ⊥ φ'`, where the pure subform `φ'` is the restriction of `φ` to the vectors whose
coordinate at that weight vanishes. If `φ'` takes the unit value `e`, then `-e` can be taken as the
first slot of `φ`.

Two changes of slots give this by induction on the fold. If `⟨⟨a₁, …, aₙ⟩⟩` represents the unit `y`,
then `⟨⟨b y, a₁, …, aₙ⟩⟩ ≅ ⟨⟨b, a₁, …, aₙ⟩⟩` for every unit `b`, because Pfister forms are round. If
`⟨x, z⟩` represents `e` for units `x`, `z`, `e`, then `⟨⟨-x, -z⟩⟩ ≅ ⟨⟨-e, -x z⟩⟩`.

## Main results

* `TauCeti.pfisterFormClass_cons_neg_cons_neg_of_mul_sq_add_mul_sq_eq`: the second change of slots.
* `TauCeti.exists_pfisterFormClass_eq_cons_neg_of_apply_eq`: **the pure subform lemma**.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Lemmas 6.4.14 and
  6.4.15 (pp. 118–119), with the convention `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here `⟨⟨a⟩⟩ = ⟨1, -a⟩`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter X, §1.
-/

public section

open QuadraticMap

namespace TauCeti

variable {K : Type*} [Field K] [Invertible (2 : K)] {n : ℕ}

/-- If the binary form `⟨x, z⟩` takes the unit value `e` at `(u, v)`, then
`⟨⟨-x, -z, c₁, …, cₙ⟩⟩ ≅ ⟨⟨-e, -x z, c₁, …, cₙ⟩⟩`. -/
theorem pfisterFormClass_cons_neg_cons_neg_of_mul_sq_add_mul_sq_eq {x z e : Kˣ} (u v : K)
    (h : (x : K) * u ^ 2 + z * v ^ 2 = e) (c : Fin n → Kˣ) :
    pfisterFormClass (Fin.cons (-x) (Fin.cons (-z) c : Fin (n + 1) → Kˣ)) =
      pfisterFormClass (Fin.cons (-e) (Fin.cons (-(x * z)) c : Fin (n + 1) → Kˣ)) := by
  simp only [pfisterFormClass_cons, neg_neg, ← mul_assoc]
  rw [RegularFormClass.one_add_mk_rankOne_mul_one_add_mk_rankOne u v h]

/-- **The pure subform lemma.** Let `φ = ⟨⟨a₀, …, aₙ⟩⟩` be a Pfister form over a field in which `2`
is invertible, and `v` a vector whose coordinate at the first weight `1` of `φ` vanishes. If
`φ v = e` is a unit, then `-e` can be taken as the first slot of `φ`: there are units `c₁, …, cₙ`
with `φ ≅ ⟨⟨-e, c₁, …, cₙ⟩⟩`. -/
theorem exists_pfisterFormClass_eq_cons_neg_of_apply_eq (a : Fin (n + 1) → Kˣ)
    {v : Fin (2 ^ (n + 1)) → K} (hv : v 0 = 0) {e : Kˣ}
    (he : presentedForm ⟨2 ^ (n + 1), pfisterForm a⟩ v = e) :
    ∃ c : Fin n → Kˣ, pfisterFormClass a = pfisterFormClass (Fin.cons (-e) c) := by
  -- Write `φ = ρ ⊥ -b ρ` and `e = x - b y` for values `x`, `y` of `ρ`. First the case `x = 0`.
  have key {m : ℕ} (b : Kˣ) (a : Fin m → Kˣ) {v₁ : Fin (2 ^ m) → K} {e : Kˣ}
      (h : -(b * presentedForm ⟨2 ^ m, pfisterForm a⟩ v₁) = (e : K)) :
      pfisterFormClass (Fin.cons b a) = pfisterFormClass (Fin.cons (-e) a) := by
    have hy0 : presentedForm ⟨2 ^ m, pfisterForm a⟩ v₁ ≠ 0 := fun h0 ↦
      e.ne_zero (by rw [← h, h0, mul_zero, neg_zero])
    have he : -e = b * Units.mk0 _ hy0 := Units.ext (by simp [← h])
    rw [he, b.pfisterFormClass_cons_mul_of_represents
      ((represents_iff _ _).mpr ⟨v₁, (Units.val_mk0 hy0).symm⟩)]
  have h00 (m : ℕ) : finProdFinTwoEquiv m (0, 0) = 0 := Fin.ext (by simp)
  induction n generalizing e with
  | zero =>
    cases a using Fin.consCases with
    | cons b a =>
      have : Subsingleton (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).subsingleton
      have h0 : (fun k ↦ v (finProdFinTwoEquiv 0 (k, 0))) = 0 := funext fun k ↦ by
        rw [Subsingleton.elim k 0, h00, hv, Pi.zero_apply]
      rw [Units.presentedForm_pfisterForm_cons_apply, h0, QuadraticMap.map_zero, zero_sub] at he
      exact ⟨a, key b a he⟩
  | succ n ih =>
    cases a using Fin.consCases with
    | cons b a =>
      rw [Units.presentedForm_pfisterForm_cons_apply] at he
      set v₀ : Fin (2 ^ (n + 1)) → K := fun k ↦ v (finProdFinTwoEquiv (n + 1) (k, 0))
      set v₁ : Fin (2 ^ (n + 1)) → K := fun k ↦ v (finProdFinTwoEquiv (n + 1) (k, 1))
      have h0 : v₀ 0 = 0 := (congrArg v (h00 _)).trans hv
      by_cases hx : presentedForm ⟨2 ^ (n + 1), pfisterForm a⟩ v₀ = 0
      · exact ⟨a, key b a (by rwa [hx, zero_sub] at he)⟩
      -- By induction `-x` is the first slot of `ρ`.
      obtain ⟨c, hc⟩ := ih a h0 (Units.val_mk0 hx).symm
      by_cases hy : presentedForm ⟨2 ^ (n + 1), pfisterForm a⟩ v₁ = 0
      · -- `e = x`: exchange the two slots.
        have hex : Units.mk0 _ hx = e := Units.ext (by simpa [hy] using he)
        exact ⟨Fin.cons b c, (pfisterFormClass_cons_congr hc).trans <| by
          simp only [hex, pfisterFormClass_cons, mul_left_comm]⟩
      · -- `e = x - b y`: replace `b` by `b y` and change the two slots together.
        have hsum : (-(b * Units.mk0 _ hy) : Kˣ) * (1 : K) ^ 2 + Units.mk0 _ hx * 1 ^ 2 = e := by
          simp only [Units.val_neg, Units.val_mul, Units.val_mk0]; linear_combination he
        refine ⟨Fin.cons (-(-(b * Units.mk0 _ hy) * Units.mk0 _ hx)) c, ?_⟩
        rw [← b.pfisterFormClass_cons_mul_of_represents
            ((represents_iff _ _).mpr ⟨v₁, (Units.val_mk0 hy).symm⟩),
          pfisterFormClass_cons_congr hc,
          ← pfisterFormClass_cons_neg_cons_neg_of_mul_sq_add_mul_sq_eq 1 1 hsum, neg_neg]

end TauCeti
