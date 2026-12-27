/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Holomorphic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Staircase
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly

/-!
# Fock vectors with holomorphic coefficients under the real Weil action

Let `E` be a CM field with a CM type `Φ`, and `s`, `s′` sign vectors on `n`, `n′`. The real Weil
action `ω_∞` of `G_∞(s) × G_∞(s′)` with weights `γ`, `γ′` (`TauCeti.realPairWeil`) acts on the Fock
space of the signs `(w, i, j) ↦ s′_i s_j`. For an order `o` of `n` and weights `u`, a Fock vector
`v` has **holomorphic coefficients of weight `u`** if for every bounded linear form `ℓ` the function
`x ↦ ℓ(ω_∞(x, 1) v)` is holomorphic of weight `u` on `G_∞(s)`, read in `∏_w U(s)` through `Φ`
(`TauCeti.DiscreteSeries.IsHolOfWeight`).

These vectors form a subspace, stable under the second group. If the second space is definite,
products over the places of highest polynomials lie in it.

## Main definitions

* `TauCeti.holomorphicVectors`: the subspace of Fock vectors with holomorphic coefficients.

## Main results

* `TauCeti.mem_holomorphicVectors_iff`: the defining property, for any weight of the second group.
* `TauCeti.realPairWeil_one_mk_mem_holomorphicVectors`: the subspace is stable under the second
  group.
* `TauCeti.apply_mem_holomorphicVectors_of_span_eq_top`: a linear map that intertwines an action
  of the second group takes values in it if the image of one cyclic vector lies in it.
* `TauCeti.polyVector_prod_mem_holomorphicVectors`: products of highest polynomials, for a definite
  second space.
* `TauCeti.polyVector_prod_variableMinor_pow_mem_holomorphicVectors`,
  `TauCeti.polyVector_prod_staircaseProd_mem_holomorphicVectors`: two such products, of powers of
  one minor in the columns of sign `1`, with an exponent for each place, and of staircase products.

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.

## Attribution

Adapted from `New.Rows.holomorphicData`, `New.Rows.prod_mem_holomorphicData` and
`New.Rows.mem_holomorphicData_of_highestVector` in
`src/Lib/Weil/DualPair/HolomorphicData.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
vectors form a set, and the intertwining map starts from a Weyl module and its highest vector; here
they form a subspace, and the map starts from any module with a cyclic vector.
`TauCeti.polyVector_prod_variableMinor_pow_mem_holomorphicVectors` and
`TauCeti.polyVector_prod_staircaseProd_mem_holomorphicVectors` are adapted from
`New.Rows.prod_variableMinor_mem_holomorphicData` and
`New.Rows.letterPoly_highestVector_mem_holomorphicData` in `src/Lib/SiegelWeil/Reproduction.lean`
of the same repository and commit. There the signs are `1 ⊕ -1` on `p ⊕ q`, respectively the
staircase has minors of one sign only; here the signs are any, and the staircase product
`TauCeti.staircaseProd` has minors of both signs.
-/

public section
noncomputable section

open NumberField Matrix

namespace TauCeti

open Fock DiscreteSeries

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) (s : n → ℤˣ) (s' : n' → ℤˣ) (γ' : InfinitePlace E → ℤ) (o : n → ℤ)
  (u : InfinitePlace E → n → ℤ)

/-- The subspace of **Fock vectors with holomorphic coefficients** of weight `u` for the order `o`:
the `v` such that `x ↦ ℓ(ω_∞(x, 1) v)` is holomorphic of weight `u` on `G_∞(s)`, read through `Φ`,
for every bounded linear form `ℓ`. The action is taken with weights `0`, `γ′`: the weight of the
second group plays no role (`TauCeti.mem_holomorphicVectors_iff`). -/
def holomorphicVectors :
    Submodule ℂ (FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))) where
  carrier := {v | ∀ ℓ : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ] ℂ,
    IsHolOfWeight s o u fun x ↦ ℓ (realPairWeil Φ s s' 0 γ' ((fockUnitaryEquiv Φ s).symm x, 1) v)}
  zero_mem' ℓ := by
    simp only [map_zero]
    exact isHolOfWeight_zero s o u
  add_mem' hv hw ℓ := by
    simpa [Pi.add_def] using (hv ℓ).add (hw ℓ)
  smul_mem' c v hv ℓ := by
    simpa using hv (c • ℓ)

variable {Φ s s' γ' o u}

/-- The defining property of `TauCeti.holomorphicVectors`, for any weight `γ` of the second
group. -/
theorem mem_holomorphicVectors_iff (γ : InfinitePlace E → ℤ)
    {v : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))} :
    v ∈ holomorphicVectors Φ s s' γ' o u ↔
      ∀ ℓ : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ] ℂ,
        IsHolOfWeight s o u fun x ↦
          ℓ (realPairWeil Φ s s' γ γ' ((fockUnitaryEquiv Φ s).symm x, 1) v) := by
  simp only [realPairWeil_mk_one_eq Φ s s' γ γ' 0]
  exact Iff.rfl

/-- The second group preserves the vectors with holomorphic coefficients, as it commutes with the
first. -/
theorem realPairWeil_one_mk_mem_holomorphicVectors
    {v : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : v ∈ holomorphicVectors Φ s s' γ' o u) (γ : InfinitePlace E → ℤ)
    (y : infiniteAdelicUnitaryGroup E s') :
    realPairWeil Φ s s' γ γ' (1, y) v ∈ holomorphicVectors Φ s s' γ' o u := by
  refine (mem_holomorphicVectors_iff γ).2 fun ℓ ↦ ?_
  -- The two groups commute, so `ω_∞(1, y)` can be moved to the form `ℓ`.
  have h (x : infiniteAdelicUnitaryGroup E s) :
      realPairWeil Φ s s' γ γ' (x, 1) (realPairWeil Φ s s' γ γ' (1, y) v) =
        realPairWeil Φ s s' γ γ' (1, y) (realPairWeil Φ s s' γ γ' (x, 1) v) := by
    simp only [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  simp only [h]
  exact (mem_holomorphicVectors_iff γ).1 hv (ℓ ∘L realPairWeil Φ s s' γ γ' (1, y))

/-- **Propagation from a cyclic vector.** Let `f` be a linear map to Fock vectors that intertwines
an action `ρ` of the second group with `ω_∞(1, ·)`, and let the translates of `m₀` span. If `f m₀`
has holomorphic coefficients, so has every `f m`. -/
theorem apply_mem_holomorphicVectors_of_span_eq_top {M : Type*} [AddCommGroup M] [Module ℂ M]
    {γ : InfinitePlace E → ℤ}
    (ρ : infiniteAdelicUnitaryGroup E s' → M → M)
    (f : M →ₗ[ℂ] FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)))
    (hf : ∀ y m, f (ρ y m) = realPairWeil Φ s s' γ γ' (1, y) (f m)) {m₀ : M}
    (hspan : Submodule.span ℂ (Set.range fun y ↦ ρ y m₀) = ⊤)
    (h₀ : f m₀ ∈ holomorphicVectors Φ s s' γ' o u) (m : M) :
    f m ∈ holomorphicVectors Φ s s' γ' o u := by
  suffices h : ⊤ ≤ (holomorphicVectors Φ s s' γ' o u).comap f from h trivial
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  simpa [hf] using realPairWeil_one_mk_mem_holomorphicVectors h₀ γ y

/-- **Products of highest polynomials**, for a definite second space. Let `o` be a positive-first
order of `n`. At each infinite place `w` let `P w` be `K`-highest of weight `ν w` for the columns,
in the order of some `m w` that is increasing in `o` on the columns of each sign, and killed by the
Laplacians of a negative and a positive column. Then the vector of the product of the `P w`, in
disjoint sets of variables, has holomorphic coefficients of weight `|n′| / 2 - γ′ w - ν w`. -/
theorem polyVector_prod_mem_holomorphicVectors (ho : IsPosFirstOrder s o)
    {m : InfinitePlace E → n → ℤ}
    (hm : ∀ w c d, s c = s d → o c < o d → m w c < m w d) {ν : InfinitePlace E → n → ℂ}
    (hu : ∀ w c, (u w c : ℂ) = Fintype.card n' / 2 - γ' w - ν w c)
    {P : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    (hP : ∀ w, IsKHighest (fockColHom ℂ (fun _ : n' ↦ true) fun c ↦ decide (s c = 1))
      (fun c ↦ decide (s c = 1)) (m w) (ν w) (P w))
    (hlow : ∀ w c d, s c = -1 → s d = 1 →
      fockColLower ℂ (fun _ : n' ↦ true) (fun c ↦ decide (s c = 1)) c d (P w) = 0) :
    polyVector (blockSign (InfinitePlace E) (pairSigns (1 : n' → ℤˣ) s))
        (∏ w, MvPolynomial.rename (fun i ↦ (w, i)) (P w)) ∈
      holomorphicVectors Φ s 1 γ' o u := by
  refine (mem_holomorphicVectors_iff 0).2 fun ℓ ↦ ?_
  have h (x : InfinitePlace E → unitaryGroup s) :
      realPairWeil Φ s (1 : n' → ℤˣ) 0 γ' ((fockUnitaryEquiv Φ s).symm x, 1) =
        piPairWeil (1 : n' → ℤˣ) s (InfinitePlace E) 0 (-γ') (1, x) := by
    rw [← map_one (fockUnitaryEquiv Φ (1 : n' → ℤˣ)).symm, realPairWeil_fockUnitaryEquiv_symm]
  simp only [h]
  exact isHolOfWeight_piPairWeil_right ho hm
    (fun w c ↦ by rw [hu, Pi.neg_apply]; push_cast; ring) hP hlow ℓ

open MvPolynomial in
/-- **Powers of a minor in the positive columns are holomorphic.** For a definite second space,
a positive-first order `o` and a minor of the matrix of variables on rows `i` and on columns `c`
running over the coordinates of sign `1`, the vector of the product over the places `w` of its
`d w`-th powers has holomorphic coefficients of weight `-d w - γ′ w` at `w` on the coordinates of
sign `1` and `|n′| - γ′ w` on the others. -/
theorem polyVector_prod_variableMinor_pow_mem_holomorphicVectors {l : Type*} [Fintype l]
    [DecidableEq l] (ho : IsPosFirstOrder s o) (i : l → n') {c : l → n}
    (hc : Set.range c = {k | s k = 1})
    (d : InfinitePlace E → ℕ) :
    polyVector (blockSign (InfinitePlace E) (pairSigns (1 : n' → ℤˣ) s))
        (∏ w, variableMinor w i c ^ d w) ∈
      holomorphicVectors Φ s 1 γ' o
        fun w k ↦ (if s k = 1 then -(d w : ℤ) else Fintype.card n') - γ' w := by
  have hcs (a : l) : s (c a) = 1 := by
    have : c a ∈ Set.range c := ⟨a, rfl⟩
    rwa [hc] at this
  have h_eq : (∏ w, variableMinor w i c ^ d w : MvPolynomial (InfinitePlace E × n' × n) ℂ) =
      ∏ w, rename (fun x ↦ (w, x)) (mvPolynomialMinor ℂ i c ^ d w) := by
    simp only [variableMinor_def, map_pow]
  rw [h_eq]
  refine polyVector_prod_mem_holomorphicVectors ho (m := fun _ ↦ o) (fun _ _ _ _ h ↦ h)
    (ν := fun w k ↦ if s k = 1 then (Fintype.card n' : ℂ) / 2 + d w else -(Fintype.card n' / 2))
    (fun w k ↦ ?_) (fun w ↦ ?_) fun w a b ha hb ↦ ?_
  · split_ifs <;> push_cast <;> ring
  · rw [isKHighest_fockColHom_iff, map_pow, rename_swap_mvPolynomialMinor]
    have h₁ := isKHighest_fockRowHom_one (K := ℂ) (fun k : n ↦ decide (s k = 1))
      (fun _ : n' ↦ true) o
    have hmin := isKHighest_fockRowHom_mvPolynomialMinor_of_isEvenPair h₁ (r := c) (c := i)
      (fun a b ↦ by simp [isEvenPair_iff, hcs a])
      (fun a b hab _ hb ↦ by
        obtain ⟨b, rfl⟩ := hb
        rw [hc]
        simpa [hcs b] using hab.symm)
    convert isKHighest_fockRowHom_pow h₁ hmin (d w) using 1
    funext k
    by_cases hk : s k = 1
    · have : k ∈ Set.range c := hc ▸ hk
      simp [hk, this]
    · have : k ∉ Set.range c := hc ▸ hk
      simp [hk, this, neg_div]
  · refine IsColTermwiseHarmonic.fockColLower_eq_zero _
      (isColTermwiseHarmonic_of_mem_supported (V := Set.range i ×ˢ Set.range c) ?_
        (Subalgebra.pow_mem _ (mvPolynomialMinor_mem_supported i c) (d w))) (by simp [ha, hb])
    rintro x _ _ ⟨-, ⟨a, rfl⟩⟩ ⟨-, ⟨b, rfl⟩⟩
    simp [hcs a, hcs b]

open MvPolynomial Finset in
/-- **Products of staircase products are holomorphic.** For a definite second space and a
positive-first order `o`, let the column keys `l w` increase along `o` within each sign, the row
keys `l' w` be injective, and the exponents `k w` satisfy the harmonicity condition of
`TauCeti.isColTermwiseHarmonic_staircaseProd`. Then the vector of the product over the places of
the staircase products has holomorphic coefficients of weight
`-γ′ - ∑_{o₊(c) < j < |n′|} k true j` on a column `c` of sign `1` and
`|n′| - γ′ + ∑_{o₋(c) < j < |n′|} k false j` on the others, where `o₊(c)` and `o₋(c)` count the
columns of the sign of `c` above and below `c` for `l w`. -/
theorem polyVector_prod_staircaseProd_mem_holomorphicVectors (ho : IsPosFirstOrder s o)
    {l' : InfinitePlace E → n' → ℤ} {l : InfinitePlace E → n → ℤ}
    (hl : ∀ w c d, s c = s d → o c < o d → l w c < l w d) (hl' : ∀ w, Function.Injective (l' w))
    {k : InfinitePlace E → Bool → ℕ → ℕ}
    (hk : ∀ w, ∀ i < Fintype.card n', ∀ j < Fintype.card n',
      Fintype.card n' < i + j → k w true i = 0 ∨ k w false j = 0) :
    polyVector (blockSign (InfinitePlace E) (pairSigns (1 : n' → ℤˣ) s))
        (∏ w, rename (fun x ↦ (w, x))
          (staircaseProd (fun c ↦ decide (s c = 1)) (l' w) (l w) ℂ (k w))) ∈
      holomorphicVectors Φ s 1 γ' o fun w c ↦ if s c = 1 then
          -γ' w - ∑ j ∈ Finset.Ioo #{d | s d = 1 ∧ l w c < l w d} (Fintype.card n'),
            (k w true j : ℤ)
        else Fintype.card n' - γ' w + ∑ j ∈ Finset.Ioo #{d | s d ≠ 1 ∧ l w d < l w c}
            (Fintype.card n'), (k w false j : ℤ) := by
  refine polyVector_prod_mem_holomorphicVectors ho hl (fun w c ↦ ?_)
    (fun w ↦ isKHighest_fockColHom_staircaseProd (hl' w) (k w)) fun w c d hc hd ↦ ?_
  · by_cases hc : s c = 1 <;> simp [hc] <;> ring
  · exact (isColTermwiseHarmonic_staircaseProd (hl' w) (hk w)).fockColLower_eq_zero _
      (by simp [hc, hd])

end TauCeti
