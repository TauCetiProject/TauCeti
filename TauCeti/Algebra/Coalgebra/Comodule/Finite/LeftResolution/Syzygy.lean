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
comodules is spliced from exact sequences `0 → Z₀ → K₀ → V → 0` and `0 → Zₙ₊₁ → Kₙ₊₁ → Zₙ → 0`,
which split as sequences of modules. The syzygies `Zₙ` are again finite projective comodules. The
coalgebra is not assumed to be flat, so the category of all comodules need not be abelian.

## Main results

* `TauCeti.FGComoduleCat.IsLeftResolution.exists_syzygies`: the syzygies of a left resolution.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- **Syzygies.** A left resolution of a finite projective comodule `V` by finite projective
comodules `K.X n` splits into linearly split exact sequences `Z 0 → K.X 0 → V` and
`Z (n + 1) → K.X (n + 1) → Z n`, where the `Z n` are finite projective comodules. The composite
`K.X (n + 1) → Z n → K.X n` is the differential of `K`. -/
theorem IsLeftResolution.exists_syzygies {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε)
    (hK : ∀ n, isProjective R C (K.X n)) (hV : isProjective R C V) :
    ∃ (Z : ℕ → FGComoduleCat.{u, v, w} R C) (i : ∀ n, Z n ⟶ K.X n) (p : ∀ n, K.X (n + 1) ⟶ Z n),
      (∀ n, isProjective R C (Z n)) ∧ (∀ n, p n ≫ i n = K.d (n + 1) n) ∧
        IsLinearlySplitExact (i 0) ε ∧ ∀ n, IsLinearlySplitExact (i (n + 1)) (p n) := by
  obtain ⟨hε, h₀, h₁⟩ := isLeftResolution_iff.mp h
  -- The augmented resolution `⋯ → K₁ → K₀ → V`, as a family which is constant in the first index.
  let X : ℕ → FGComoduleCat.{u, v, w} R C := fun | 0 => V | n + 1 => K.X n
  let d : ∀ n, X (n + 1) ⟶ X n := fun | 0 => ε | n + 1 => K.d (n + 1) n
  have hX : ∀ n, isProjective R C (X n) := fun | 0 => hV | n + 1 => hK n
  have hd : ∀ n, Function.Exact (d (n + 1)) (d n) := fun | 0 => h₀ | n + 1 => h₁ n
  choose Z i hZ hi hex hiC using fun n ↦ exists_kernel_of_exact_diagonals (K := fun _ ↦ X)
    (fun _ ↦ hX) (fun _ ↦ d) (fun _ ↦ hε) (fun _ ↦ hd) n 0
  choose p hpi hp using fun n ↦ exists_comp_eq_and_isLinearlySplitExact (hZ n) (hiC n) (hex n)
    (hd n) (hi (n + 1)) (hex (n + 1))
  exact ⟨Z, i, p, hZ, hpi, .of_isProjective hV (hi 0) (hex 0) hε, hp⟩

end TauCeti.FGComoduleCat
