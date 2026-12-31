/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic

/-!
# Syzygies of left resolutions of comodules

A left resolution `⋯ → K₂ → K₁ → K₀ → V` of a finite projective comodule by finite projective
comodules is spliced from exact sequences `0 → Z₀ → K₀ → V → 0` and `0 → Zⱼ₊₁ → Kⱼ₊₁ → Zⱼ → 0`,
which split as sequences of modules. The syzygies `Zⱼ` are again finite projective comodules. If
only the terms `Kⱼ` for `j ≤ n` are projective, then this holds up to the stage `n`. The coalgebra
is not assumed to be flat, so the category of all comodules need not be abelian.

## Main results

* `TauCeti.FGComoduleCat.IsLeftResolution.exists_syzygies`: the syzygies of a left resolution.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- **Syzygies.** Let `K` be a left resolution of a finite projective comodule `V`, such that the
terms `K.X j` for `j ≤ n` are finite projective, where `n` can be `∞`. Then there are finite
projective comodules `Z j`, such that for `j ≤ n` the differential `K.X (j + 1) → K.X j` is the
composite of a surjection onto `Z j` and an injection, and the sequences `Z 0 → K.X 0 → V` and
`Z (j + 1) → K.X (j + 1) → Z j`, for `j + 1 ≤ n`, are linearly split exact. Nothing is claimed about
`Z j` for `j > n`. -/
theorem IsLeftResolution.exists_syzygies {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) {n : ℕ∞}
    (hK : ∀ j : ℕ, j ≤ n → isProjective R C (K.X j)) (hV : isProjective R C V) :
    ∃ (Z : ℕ → (isProjective.{u, v, w} R C).FullSubcategory) (i : ∀ j, (Z j).obj ⟶ K.X j)
      (p : ∀ j, K.X (j + 1) ⟶ (Z j).obj),
      (∀ j : ℕ, j ≤ n → Function.Injective (i j) ∧ Function.Surjective (p j) ∧
        p j ≫ i j = K.d (j + 1) j) ∧
      IsLinearlySplitExact (i 0) ε ∧
      ∀ j : ℕ, (j + 1 : ℕ) ≤ n → IsLinearlySplitExact (i (j + 1)) (p j) := by
  obtain ⟨hε, h₀, h₁⟩ := isLeftResolution_iff.mp h
  -- The augmented resolution `⋯ → K₁ → K₀ → V`, as a family which is constant in the first index.
  let X : ℕ → FGComoduleCat.{u, v, w} R C := fun | 0 => V | j + 1 => K.X j
  let d : ∀ j, X (j + 1) ⟶ X j := fun | 0 => ε | j + 1 => K.d (j + 1) j
  have hd : ∀ j, Function.Exact (d (j + 1)) (d j) := fun | 0 => h₀ | j + 1 => h₁ j
  have hZ (j : ℕ) : ∃ (Z : (isProjective.{u, v, w} R C).FullSubcategory) (i : Z.obj ⟶ K.X j)
      (p : K.X (j + 1) ⟶ Z.obj), j ≤ n → Function.Injective i ∧ Function.Exact i (d j) ∧
        p ≫ i = K.d (j + 1) j ∧ Function.Surjective p ∧
          ∀ ⦃L : FGComoduleCat.{u, v, w} R C⦄ (l : L ⟶ K.X (j + 1)), Function.Injective l →
            Function.Exact l (K.d (j + 1) j) → IsLinearlySplitExact l p := by
    by_cases hj : (j : ℕ∞) ≤ n
    · have hX : ∀ a b, 0 ≤ a → a + b = 0 + j + 1 → isProjective R C (X b) := fun
        | _, 0, _, _ => hV
        | _, b + 1, _, hb => hK b (le_trans (mod_cast (by lia : b ≤ j)) hj)
      obtain ⟨Z, i, hZ, hi, hex, hiC⟩ := exists_kernel_of_exact_diagonals (K := fun _ ↦ X)
        (fun _ ↦ d) j 0 (fun _ _ ↦ hε) (fun _ b _ _ ↦ hd b) hX
      obtain ⟨p, hp⟩ := exists_comp_eq_and_isLinearlySplitExact hZ hiC hex (hd j)
      exact ⟨⟨Z, hZ⟩, i, p, fun _ ↦ ⟨hi, hex, hp⟩⟩
    · exact ⟨⟨V, hV⟩, 0, 0, fun h ↦ absurd h hj⟩
  choose Z i p hZ using hZ
  refine ⟨Z, i, p, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · obtain ⟨hi, -, hpi, hp, -⟩ := hZ j hj
    exact ⟨hi, hp, hpi⟩
  · obtain ⟨hi, hex, -⟩ := hZ 0 zero_le
    exact .of_isProjective hV hi hex hε
  · obtain ⟨hi, hex, -⟩ := hZ (j + 1) hj
    exact (hZ j (le_trans (mod_cast j.le_succ) hj)).2.2.2.2 _ hi hex

end TauCeti.FGComoduleCat
