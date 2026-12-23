/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Holomorphic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair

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
  have h (x : InfinitePlace E → unitaryGroup s) (w : InfinitePlace E) :
      fockUnitaryAt Φ w s ((fockUnitaryEquiv Φ s).symm x) = x w := by
    rw [← fockUnitaryEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
  simp only [realPairWeil_apply, h, map_one]
  exact isHolOfWeight_piPairWeil_right ho hm
    (fun w c ↦ by rw [hu, Pi.neg_apply]; push_cast; ring) hP hlow ℓ

end TauCeti
