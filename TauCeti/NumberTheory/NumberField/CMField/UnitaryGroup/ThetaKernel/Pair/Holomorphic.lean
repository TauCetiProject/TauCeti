/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.RepresentationTheory.DiscreteSeries.DualPairHolomorphic

/-!
# Vectors with holomorphic coefficients and their theta kernels

Let `E` be a CM field with a CM type `Φ`, and `s`, `s′` sign vectors on `n`, `n′`. The real Weil
action `ω_∞` of `G_∞(s) × G_∞(s′)` with weights `γ`, `γ′` (`TauCeti.realPairWeil`) acts on the Fock
space of the signs `(w, i, j) ↦ s′_i s_j`. For an order `o` of `n` and weights `u`, a Fock vector
`v` has **holomorphic coefficients of weight `u`** if for every bounded linear form `ℓ` the function
`x ↦ ℓ(ω_∞(x, 1) v)` is holomorphic of weight `u` on `G_∞(s)`, read in `∏_w U(s)` through `Φ`
(`TauCeti.DiscreteSeries.IsHolOfWeight`).

These vectors form a subspace, stable under the second group. If the second space is definite,
products over the places of highest polynomials lie in it. A theta kernel whose datum has such a
Fock vector is holomorphic in the archimedean variable of the first group, at every adelic point.

## Main definitions

* `TauCeti.holomorphicVectors`: the subspace of Fock vectors with holomorphic coefficients.

## Main results

* `TauCeti.realPairWeil_mk_one_eq`: the action of the first group does not depend on the weight of
  the second.
* `TauCeti.realPairWeil_one_mem_holomorphicVectors`: the subspace is stable under the second group.
* `TauCeti.apply_mem_holomorphicVectors_of_span_eq_top`: a linear map that intertwines an action
  of the second group takes values in it if the image of one cyclic vector lies in it.
* `TauCeti.polyVector_prod_mem_holomorphicVectors`: products of highest polynomials, for a definite
  second space.
* `TauCeti.WeilData.isHolOfWeight_pairTheta_realIntegrated`: the theta kernel of `v ⊗ f`.

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.

## Attribution

Adapted from `New.Rows.holomorphicData`, `New.Rows.prod_mem_holomorphicData`,
`New.Rows.mem_holomorphicData_of_highestVector` and `New.Rows.isAdelicHol_pairTheta` in
`src/Lib/Weil/DualPair/HolomorphicData.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
vectors form a set, the intertwining map starts from a Weyl module and its highest vector, and the
theta functional is fixed by the space; here they form a subspace, the map starts from any module
with a cyclic vector, and the linear form `θ` is a parameter.
-/

public section
noncomputable section

open NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open Fock DiscreteSeries

section Vectors

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) (s : n → ℤˣ) (s' : n' → ℤˣ) (γ' : InfinitePlace E → ℤ) (o : n → ℤ)
  (u : InfinitePlace E → n → ℤ)

variable {Φ s s'} in
/-- The action of the first group alone does not depend on the weight of the second group. -/
theorem realPairWeil_mk_one_eq (γ δ γ' : InfinitePlace E → ℤ) (x : infiniteAdelicUnitaryGroup E s) :
    realPairWeil Φ s s' γ γ' (x, 1) = realPairWeil Φ s s' δ γ' (x, 1) := by
  simp [realPairWeil_apply, piPairWeil_def, piPairCharacter_apply, pairCharacter_apply]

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
  add_mem' {v w} hv hw ℓ := by
    have h := IsHolOfWeight.sum (T := Finset.univ) (fun _ : Bool ↦ (1 : ℂ))
      (f := fun i x ↦ ℓ (realPairWeil Φ s s' 0 γ' ((fockUnitaryEquiv Φ s).symm x, 1)
        (cond i v w))) fun i _ ↦ by cases i <;> [exact hw ℓ; exact hv ℓ]
    simpa only [Fintype.sum_bool, one_mul, Bool.cond_true, Bool.cond_false, map_add] using h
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
  simp only [realPairWeil_mk_one_eq γ 0]
  exact Iff.rfl

/-- The second group preserves the vectors with holomorphic coefficients, as it commutes with the
first. -/
theorem realPairWeil_one_mem_holomorphicVectors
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
  simpa [hf] using realPairWeil_one_mem_holomorphicVectors h₀ γ y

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

end Vectors

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {γ' : InfinitePlace E → ℤ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}

/-- **Theta kernels of vectors with holomorphic coefficients are holomorphic**: let `b` have
weight `γ′` on the norm-one ideles with trivial finite part, let `v` have holomorphic coefficients
of weight `u`, and let `f` be a datum. Then for all adelic points `g`, `k` the function
`x ↦ θ_{a,b}(v ⊗ f; g · (x, 1), k)` on `G_∞(s)`, read through `Φ`, is holomorphic of weight `u`. -/
theorem isHolOfWeight_pairTheta_realIntegrated
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
    {v : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : v ∈ holomorphicVectors Φ s s' γ' o u) (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (k : adelicUnitaryGroup E s') :
    IsHolOfWeight s o u fun x ↦ W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v f)
      (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm x), k) := by
  -- A real point acts on `v` alone, so the kernel is a fixed form at `ω_∞(x, 1) v`.
  have h (x : infiniteAdelicUnitaryGroup E s) :
      W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v f)
          (g * adelicUnitaryGroup.ofInfinite E s x, k) =
        (θ ∘L (W.pairWeilRep s s' a b h₄ h₇).toContRepresentation (g, k) ∘L
            (W.realIntegrated (pairSigns s' s)).flip f)
          (realPairWeil Φ s s' 0 γ' (x, 1) v) := by
    -- The character `a` is evaluated at `det 1`, so it can be replaced by the trivial one.
    have ha : W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofInfinite E s x, 1) =
        W.pairWeilRep s s' 1 b h₄ h₇ (adelicUnitaryGroup.ofInfinite E s x, 1) :=
      LinearMap.ext fun f ↦ by simp [pairWeilRep_apply, pairCharacter_apply]
    have hx := W.pairWeilRep_ofInfinite_realIntegrated 1 b h₄ h₇ (γ := 0) (by simp) hb x 1 v f
    rw [map_one, ← ha] at hx
    rw [show (g * adelicUnitaryGroup.ofInfinite E s x, k) =
      (g, k) * (adelicUnitaryGroup.ofInfinite E s x, 1) by simp, pairTheta_mul, hx,
      pairTheta_apply]
    simp
  simp only [h]
  exact (mem_holomorphicVectors_iff 0).1 hv _

end WeilData

end TauCeti
