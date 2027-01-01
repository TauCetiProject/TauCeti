/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Resolution.Basic

/-!
# Finite resolutions along extensions

Let `E` be an exact category and `P` an extension-closed property of its objects. Suppose that
every deflation `X ↠ Q` onto an object of `P` is refined by a conflation `K ↪ Q' ↠ Q` with `K` and
`Q'` in `P`, that is, `Q' ↠ Q` factors through `X`. This file proves two of Quillen's three
inequalities for the `P`-dimension along a conflation `X' ↪ X ↠ X''`:

* `dim X ≤ max (dim X') (dim X'')`,
* `dim X'' ≤ max (dim X) (dim X' + 1)`.

So the objects with a finite `P`-resolution are closed under extensions.

The refinement hypothesis holds if `P` consists of relative projectives and contains a zero object,
as deflations onto relative projectives have sections, and if `P` is preresolving. The two cases are
`TauCeti.ExactStructure.exists_prop_conflation_comp_of_le_isProjective` and
`TauCeti.ExactStructure.IsPreresolving.exists_prop_conflation_comp`.

## Main results

* `TauCeti.ExactStructure.exists_finiteResolution_X₂_length_le_of_refinement` and
  `TauCeti.ExactStructure.exists_finiteResolution_X₃_length_le_succ_of_refinement`: the two
  inequalities.
* `TauCeti.ExactStructure.isExtensionClosed_admitsFiniteResolutionOfLengthLE_of_refinement` and
  `TauCeti.ExactStructure.isExtensionClosed_admitsFiniteResolution_of_refinement`: the objects of
  `P`-dimension at most `n`, and those with a finite `P`-resolution, are closed under extensions.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Corollary 1 of Theorem 3, pp. 109--111.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {P : ObjectProperty C}

/-- If the kernel of a conflation has `P`-dimension at most `n`, extensions of it by objects of
`P`-dimension at most `n` have `P`-dimension at most `n`, and the middle term has `P`-dimension at
most `n + 1`, then the quotient has `P`-dimension at most `n + 1`. -/
private theorem exists_finiteResolution_X₃_of_extension {n : ℕ}
    {S : ShortComplex C} (hS : E.Conflation S)
    (ext : ∀ {T : ShortComplex C}, E.Conflation T → T.X₃ = S.X₁ →
      (∃ r : E.FiniteResolution P T.X₁, r.length ≤ n) →
      ∃ r : E.FiniteResolution P T.X₂, r.length ≤ n)
    (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1 := by
  obtain ⟨r, hr⟩ := h₂
  cases r with
  | base h => exact ⟨.step h S.f S.g S.zero hS h₁.choose, by simpa using h₁.choose_spec⟩
  | step hQ i a hia hc r =>
    -- `X₂` is covered by an object `Q` of `P`, with kernel `K` of `P`-dimension at most `n`. The
    -- kernel of `Q ↠ X₂ ↠ X₃` is an extension of `X₁` by `K`.
    obtain ⟨L, c, α, β, hc', hβ, hL, hKL, -, -⟩ := E.exists_conflation_comp' hS hc
    obtain ⟨t, ht⟩ := ext hKL rfl ⟨r, by simpa using hr⟩
    exact ⟨.step hQ c (a ≫ S.g) hc' hL t, by simpa using ht⟩

variable (hP : E.IsExtensionClosed P)
  (href : ∀ {X Q : C} {p : X ⟶ Q}, E.IsDeflation p → P Q → ∃ (K Q' : C) (i : K ⟶ Q') (f : Q' ⟶ X)
    (w : i ≫ f ≫ p = 0), P K ∧ P Q' ∧ E.Conflation (ShortComplex.mk i (f ≫ p) w))

include hP href

/-- An extension of an object of `P` by an object of `P`-dimension at most `n` has `P`-dimension at
most `n`. -/
private theorem exists_finiteResolution_X₂_of_prop_X₃ (n : ℕ) {S : ShortComplex C}
    (hS : E.Conflation S) (h₃ : P S.X₃) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n := by
  induction n generalizing S with
  | zero =>
    obtain ⟨r, hr⟩ := h₁
    have hX₁ : P S.X₁ := by simpa using r.prop_syzygy hr
    exact ⟨.base (hP.prop_X₂ hS hX₁ h₃), by simp⟩
  | succ n ih =>
    -- Choose `f : Q ⟶ X₂` with `Q` in `P` such that `Q ⟶ X₂ ↠ X₃` is a deflation with kernel `L` in
    -- `P`. The pullback `W` of `X₂ ↠ X₃` along it is a split extension of `Q` by `X₁`, and maps
    -- onto `X₂` with kernel `L`.
    obtain ⟨L, Q, i, f, hi, hL, hQ, hc⟩ := href (E.isDeflation_g hS) h₃
    obtain ⟨W, a, b, j, j', hj, hj', sq, hW, hW'⟩ := E.exists_conflation_of_common_target hS hc
    let s := (E.isKernelCokernelPair _ hW).splittingOfSection (sq.lift f (𝟙 Q) (by simp)) (by simp)
    refine exists_finiteResolution_X₃_of_extension hW' (fun hT h ↦ ih hT (by rwa [h]))
      ⟨.base hL, by simp⟩ ?_
    obtain ⟨r, hr⟩ := h₁
    cases r with
    | base h => exact ⟨.base (hP.prop_X₂ (S := ShortComplex.mk j b hj) hW h hQ), by simp⟩
    | step hQ₁ i₁ p₁ h hc₁ r =>
      -- `W` is also an extension of `X₁` by `Q`, so the pullback of `W ↠ X₁` along the first step
      -- `Q₁ ↠ X₁` of the resolution is in `P`. It maps onto `W` with the same kernel as `Q₁ ↠ X₁`.
      have hs : E.Conflation (ShortComplex.mk s.s s.r s.s_r) := E.conflation_of_splitting
        { r := b, s := j, f_r := s.s_g, s_g := s.f_r, id := (add_comm _ _).trans s.id }
      obtain ⟨V, _, _, _, _, _, hk, -, hV, hV'⟩ := E.exists_conflation_of_common_target hs hc₁
      have hPV : P V := hP.prop_X₂ (S := ShortComplex.mk _ _ _) hV hQ hQ₁
      exact ⟨.step hPV _ _ hk hV' r, by simpa using hr⟩

/-- **Extensions do not raise the `P`-dimension.** Let `P` be extension closed, and let every
deflation onto an object of `P` be refined by a deflation from an object of `P` with kernel in `P`.
If the outer terms of a conflation have `P`-dimension at most `n`, then so does the middle term. -/
theorem exists_finiteResolution_X₂_length_le_of_refinement {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n := by
  induction n generalizing S with
  | zero =>
    obtain ⟨r, hr⟩ := h₃
    exact exists_finiteResolution_X₂_of_prop_X₃ hP href 0 hS (by simpa using r.prop_syzygy hr) h₁
  | succ n ih =>
    obtain ⟨r, hr⟩ := h₃
    cases r with
    | base h => exact exists_finiteResolution_X₂_of_prop_X₃ hP href (n + 1) hS h h₁
    | step hQ i p hip hc r =>
    -- The pullback `W` of `X₂ ↠ X₃` along `Q ↠ X₃`, with `Q` in `P`, is an extension of `Q` by
    -- `X₁`, and maps onto `X₂` with the same kernel as `Q ↠ X₃`.
    obtain ⟨W, a, b, j, j', hj, hj', -, hW, hW'⟩ := E.exists_conflation_of_common_target hS hc
    have hr : r.length ≤ n := by simpa using hr
    exact exists_finiteResolution_X₃_of_extension hW'
      (fun hT h h₁ ↦ ih hT h₁ (by rw [h]; exact ⟨r, hr⟩)) ⟨r, hr⟩
      (exists_finiteResolution_X₂_of_prop_X₃ hP href (n + 1) (S := ShortComplex.mk j b hj) hW hQ h₁)

/-- Let `P` be extension closed, and let every deflation onto an object of `P` be refined by a
deflation from an object of `P` with kernel in `P`. If the kernel of a conflation has `P`-dimension
at most `n` and the middle term has `P`-dimension at most `n + 1`, then the quotient has
`P`-dimension at most `n + 1`. -/
theorem exists_finiteResolution_X₃_length_le_succ_of_refinement {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1 :=
  exists_finiteResolution_X₃_of_extension hS
    (fun hT h h₁' ↦ exists_finiteResolution_X₂_length_le_of_refinement hP href hT h₁'
      (by rwa [h])) h₁ h₂

/-- The objects of `P`-dimension at most `n` are extension closed, if `P` is extension closed and
every deflation onto an object of `P` is refined by a deflation from an object of `P` with kernel in
`P`. -/
theorem isExtensionClosed_admitsFiniteResolutionOfLengthLE_of_refinement (n : ℕ) :
    E.IsExtensionClosed (E.admitsFiniteResolutionOfLengthLE P n) where
  prop_X₂ hS h₁ h₃ := by
    rw [admitsFiniteResolutionOfLengthLE_iff] at h₁ h₃ ⊢
    exact exists_finiteResolution_X₂_length_le_of_refinement hP href hS h₁ h₃

/-- **The objects of finite `P`-dimension are extension closed**, if `P` is extension closed and
every deflation onto an object of `P` is refined by a deflation from an object of `P` with kernel in
`P`. -/
theorem isExtensionClosed_admitsFiniteResolution_of_refinement :
    E.IsExtensionClosed (E.admitsFiniteResolution P) where
  prop_X₂ hS h₁ h₃ := by
    obtain ⟨r⟩ := (E.admitsFiniteResolution_iff P).1 h₁
    obtain ⟨t⟩ := (E.admitsFiniteResolution_iff P).1 h₃
    obtain ⟨u, -⟩ := exists_finiteResolution_X₂_length_le_of_refinement hP href hS
      ⟨r, le_max_left _ t.length⟩ ⟨t, le_max_right _ _⟩
    exact (E.admitsFiniteResolution_iff P).2 ⟨u⟩

end TauCeti.ExactStructure
