/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Kernel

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

/-- A finite projective comodule `obj` through which the morphism `d` factors as a surjection `π`
followed by an injection `ι`. -/
private structure ImageData {X Y : FGComoduleCat.{u, v, w} R C} (d : X ⟶ Y) where
  obj : FGComoduleCat.{u, v, w} R C
  ι : obj ⟶ Y
  π : X ⟶ obj
  isProjective : isProjective R C obj
  injective : Function.Injective ι
  surjective : Function.Surjective π
  fac : π ≫ ι = d

/-- If the image of `d` is the kernel of a surjection `q` between finite projective comodules, then
`d` factors through this kernel. -/
private theorem exists_imageData {X Y W : FGComoduleCat.{u, v, w} R C} (hY : isProjective R C Y)
    (hW : isProjective R C W) {d : X ⟶ Y} {q : Y ⟶ W} (hq : Function.Surjective q)
    (hd : Function.Exact d q) : ∃ t : ImageData d, IsLinearlySplitExact t.ι q := by
  have := (isProjective_iff _).mp hY
  have := (isProjective_iff _).mp hW
  obtain ⟨N, i, hN, hi, hiq⟩ := exists_isProjective_exact_of_surjective q hq
  have hs := IsLinearlySplitExact.of_isProjective hW hi hiq hq
  obtain ⟨p, hp, hpi⟩ := exists_surjective_comp_eq_of_exact (hs.injective_rTensor C) hiq hd
  exact ⟨⟨N, i, p, hN, hi, hp, hpi⟩, hs⟩

/-- **Syzygies.** A left resolution of a finite projective comodule `V` by finite projective
comodules `K.X n` splits into linearly split exact sequences `Z 0 → K.X 0 → V` and
`Z (n + 1) → K.X (n + 1) → Z n`, where the `Z n` are finite projective comodules. -/
theorem IsLeftResolution.exists_syzygies {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε)
    (hK : ∀ n, isProjective R C (K.X n)) (hV : isProjective R C V) :
    ∃ (Z : ℕ → FGComoduleCat.{u, v, w} R C) (i : ∀ n, Z n ⟶ K.X n) (p : ∀ n, K.X (n + 1) ⟶ Z n),
      (∀ n, isProjective R C (Z n)) ∧ (∀ n, p n ≫ i n = K.d (n + 1) n) ∧
        IsLinearlySplitExact (i 0) ε ∧ ∀ n, IsLinearlySplitExact (i (n + 1)) (p n) := by
  obtain ⟨hε, h₀, h₁⟩ := isLeftResolution_iff.mp h
  obtain ⟨t₀, ht₀⟩ := exists_imageData (hK 0) hV hε h₀
  have step (n : ℕ) (t : ImageData (K.d (n + 1) n)) :
      ∃ t' : ImageData (K.d (n + 2) (n + 1)), IsLinearlySplitExact t'.ι t.π :=
    exists_imageData (hK _) t.isProjective t.surjective <|
      (exact_comp_iff_of_injective t.injective).mp (by simpa only [t.fac] using h₁ n)
  choose next hnext using step
  let t (n : ℕ) : ImageData (K.d (n + 1) n) := Nat.rec t₀ next n
  exact ⟨fun n ↦ (t n).obj, fun n ↦ (t n).ι, fun n ↦ (t n).π, fun n ↦ (t n).isProjective,
    fun n ↦ (t n).fac, ht₀, fun n ↦ hnext n (t n)⟩

end TauCeti.FGComoduleCat
