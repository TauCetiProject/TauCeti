/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix

/-!
# The right parametrix of `1 - r A` as an operator, in the weakly parametric calculus

Let `p` be a symbol of order `d` with values in the endomorphisms of `V`, the symbol of an operator
`A`, which is parameter-elliptic on an open set `R` of reciprocal spectral parameters `r = 1 / λ`
(`TauCeti.Symbol.IsParameterElliptic`). The truncations `Bₙ = ∑_{j < N} qⱼ` of the formal right
parametrix of `1 - r p` (`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`) are
weakly parameter-dependent symbols of frequency order `0` whose first composition terms with
`1 - r p` add up to the identity plus `r σ(r)`, with `σ` of frequency order `d - N`
(`WeakParameterSymbol.exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add`).
This file turns that symbol identity into an identity of operators, whose remainder is `r` times
a family of operators of order `d - N` bounded uniformly in `r ∈ R`: the form of estimate needed to
compare the parametrix with the normalized resolvent `(1 - r A)⁻¹ = -λ (A - λ)⁻¹` along a contour
of spectral parameters.

Let `ψ` and `ψ₁` be smooth cutoffs in the position, `ψ₁` compactly supported and equal to `1` near
the support of `ψ`. Then there are symbols `τ(r)` of order `d - N`, `r ∈ R`, whose seminorms are
bounded uniformly in `r`, such that for every Schwartz function `u`, with `w = ψ₁ · Op(Bₙ(r)) u`,

`ψ · Op(1 - r p) w = ψ · u + r Op(ψ τ(r)) u`

(`WeakParameterSymbol.exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`).
If moreover `ψ` has compact support, then the operators `Op(ψ τ(r)) : H^s → H^{s + N - d}` are
bounded uniformly in `r ∈ R`, for every `s`
(`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`).
Since `r = 1 / λ`, the localized parametrix thus inverts `1 - r A` near the support of `ψ` up to
an error of size `O(‖λ‖⁻¹)` from `H^s` to `H^{s + N - d}`.

## The remainder

Unlike for the strongly parametric right parametrix of a differential operator
(`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_rightParametrix_eq_add`), `p` is a general
symbol, so the composition expansion of `p # (ψ₁ Bₙ(r))` does not stop: it is the sum of its first
`N` terms plus the remainder `R_N(p, ψ₁ Bₙ(r))` of order `d - N`
(`TauCeti.Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder`). The seminorms of that remainder are
controlled by finitely many seminorms of `p` and of `ψ₁ Bₙ(r)`
(`TauCeti.Symbol.exists_seminorm_sharpRemainder_le`), and those of `ψ₁ Bₙ(r)` are bounded
uniformly in `r`, since `ψ₁ Bₙ` is weakly parameter-dependent
(`TauCeti.WeakParameterSymbol.bddAbove_seminorm_toSymbol`). The constant `1` composes exactly, so
`(1 - r p) # (ψ₁ Bₙ(r))` is the sum of its first `N` composition terms plus `-r R_N(p, ψ₁ Bₙ(r))`.
Near the support of `ψ` the cutoff `ψ₁` is `1`, so it disappears from the composition terms, which
add up to `1 + r σ(r)`. Hence `τ(r) = σ(r) - R_N(p, ψ₁ Bₙ(r))`. It is a family of ordinary symbols
of order `d - N` with uniformly bounded seminorms; the remainder of the composition expansion is not
known to be holomorphic in `r`, so `τ` is not stated to be weakly parameter-dependent.

## Main results

* `WeakParameterSymbol.exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`:
  the operator identity, with uniformly bounded remainder symbols.
* `exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`:
  for compactly supported `ψ`, the remainder operators are bounded `H^s → H^{s + N - d}` uniformly
  in `r ∈ R`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

noncomputable section

open Finset Filter TopologicalSpace
open scoped ContDiff Topology SchwartzMap

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ}

section Parametrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d}

/-- The composition `(1 - r p) # b` with a compactly supported `b` is `b - r (p # b)`: the constant
symbol `1` composes exactly. -/
private theorem coefficient_sharp_of_coefficient_eq_one_sub_smul {r : ℂ} {μ μ' : ℝ}
    {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q)
    {b : Symbol n V V μ'} (hb : b.HasCompactSpatialSupport)
    (q : CoordinateSpace n × CoordinateSpace n) :
    (a.sharp b hb).coefficient q = b.coefficient q + (-r) • (p.sharp b hb).coefficient q := by
  set a' : Symbol n V V (max 0 d) :=
    Symbol.inclusion (le_max_left 0 d) (Symbol.const (ContinuousLinearMap.id ℂ V)) +
      (-r) • Symbol.inclusion (le_max_right 0 d) p
  have hcoef : a.coefficient = a'.coefficient := by
    funext q
    simp [a', ha, Symbol.coefficient_const, sub_eq_add_neg, ContinuousLinearMap.one_def]
  have hsharp : (a.sharp b hb).coefficient = (a'.sharp b hb).coefficient := by
    funext ⟨x, ξ⟩
    simp only [Symbol.coefficient_sharp, hcoef]
  rw [hsharp, Symbol.add_sharp, Symbol.smul_sharp, Symbol.inclusion_sharp, Symbol.inclusion_sharp,
    Symbol.coefficient_add, Symbol.coefficient_smul, Symbol.coefficient_inclusion,
    Symbol.coefficient_inclusion, Symbol.coefficient_const_id_sharp, Pi.add_apply, Pi.smul_apply]

/-- The composition `(1 - r p) # c(r)` of `1 - r p` with the value of a weakly
parameter-dependent symbol `c` with compact spatial support is `1 + r (S - R_N(p, c(r)))`, after
multiplication by a scalar `t`, as soon as its first `N ≥ 1` composition terms are `1 + r S`. -/
private theorem smul_coefficient_sharp_toSymbol_eq {μ μ' : ℝ}
    {c : WeakParameterSymbol n R V V d μ'} {r : ℂ} (hr : r ∈ R)
    (hc : (c.toSymbol hr).HasCompactSpatialSupport) {a : Symbol n V V μ}
    (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {N : ℕ} (hN : N ≠ 0) {t : ℂ}
    {q : CoordinateSpace n × CoordinateSpace n} {S : V →L[ℂ] V}
    (h : t • ∑ k ∈ range N, (a.sharpTerm (c.toSymbol hr) k).coefficient q =
      t • (ContinuousLinearMap.id ℂ V + r • S)) :
    t • (a.sharp (c.toSymbol hr) hc).coefficient q = t • (ContinuousLinearMap.id ℂ V +
      r • (S - (p.sharpRemainder (c.toSymbol hr) hc N).coefficient q)) := by
  have hsum := sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left c hr ha hN q
  simp only [← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol] at hsum
  rw [hsum] at h
  -- The expansion of `p # c(r)` after `N` terms.
  have hpc : (p.sharp (c.toSymbol hr) hc).coefficient q =
      ∑ k ∈ range N, (p.sharpTerm (c.toSymbol hr) k).coefficient q +
        (p.sharpRemainder (c.toSymbol hr) hc N).coefficient q := by
    rw [Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder hc N]
    simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Symbol.coefficient_inclusion,
      Pi.add_apply, Finset.sum_apply]
  rw [coefficient_sharp_of_coefficient_eq_one_sub_smul ha hc, hpc]
  calc _ = t • ((c.toSymbol hr).coefficient q -
          r • ∑ k ∈ range N, (p.sharpTerm (c.toSymbol hr) k).coefficient q) +
        t • ((-r) • (p.sharpRemainder (c.toSymbol hr) hc N).coefficient q) := by module
    _ = _ := by
      rw [h]
      module

variable (hp : p.IsParameterElliptic R) {N : ℕ} {ψ₁ : CoordinateSpace n → ℝ}
  (hψ₁ : ContDiff ℝ ∞ ψ₁)

/-- The truncated right parametrix cut off by `ψ₁` vanishes at the positions outside the support of
`ψ₁`. -/
private theorem coefficient_cutoff_rightNormalizedResolventParametrix_eq_zero {r : ℂ} (hr : r ∈ R)
    {x : CoordinateSpace n} (hx : x ∉ tsupport ψ₁) (ξ : CoordinateSpace n) :
    (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
      (hψ₁.smul contDiff_const))).comp (rightNormalizedResolventParametrix p hp N)).toSymbol
        hr).coefficient (x, ξ) = 0 := by
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The truncated right parametrix cut off by a compactly supported `ψ₁` has compact spatial
support. -/
private theorem hasCompactSpatialSupport_cutoff_rightNormalizedResolventParametrix
    (hψ₁c : HasCompactSupport ψ₁) {r : ℂ} (hr : r ∈ R) :
    (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
      (hψ₁.smul contDiff_const))).comp (rightNormalizedResolventParametrix p hp N)).toSymbol
        hr).HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport ψ₁, hψ₁c, fun _ hx ξ ↦
    coefficient_cutoff_rightNormalizedResolventParametrix_eq_zero hp hψ₁ hr hx ξ⟩

/-- The remainders `R_N(p, ψ₁ Bₙ(r))` of the composition expansion have seminorms bounded uniformly
in `r ∈ R`, since those of `ψ₁ Bₙ(r)` are. -/
private theorem exists_seminorm_sharpRemainder_cutoff_le (hψ₁c : HasCompactSupport ψ₁)
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C, ∀ r : R, Symbol.seminorm K α β (p.sharpRemainder
      (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
        (hψ₁.smul contDiff_const))).comp (rightNormalizedResolventParametrix p hp N)).toSymbol
          r.property)
      (hasCompactSpatialSupport_cutoff_rightNormalizedResolventParametrix hp hψ₁ hψ₁c r.property)
        N) ≤ C := by
  set L : Compacts (CoordinateSpace n) := ⟨tsupport ψ₁, hψ₁c⟩
  obtain ⟨s, t, C, hC0, hC⟩ := Symbol.exists_seminorm_sharpRemainder_le
    (U := V) (V := V) (W := V) (m' := d) (m := 0 + 0) L K N α β
  choose D hD using fun i : List (Fin n) × List (Fin n) ↦ bddAbove_def.1
    (((ofSymbol (R := R) (d := d) (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
      (hψ₁.smul contDiff_const))).comp
        (rightNormalizedResolventParametrix p hp N)).bddAbove_seminorm_toSymbol L i.1 i.2)
  refine ⟨C * (∑ i ∈ s, Symbol.seminorm K i.1 i.2 p) * ∑ i ∈ t, D i, fun r ↦ ?_⟩
  refine (hC p _ _ fun x hx ξ ↦
    coefficient_cutoff_rightNormalizedResolventParametrix_eq_zero hp hψ₁ r.property hx ξ).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hD i _ ⟨r, rfl⟩)
    (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))

/-- Near the support of `ψ` the cutoff `ψ₁` is `1`, so after multiplication by `ψ` it disappears
from the composition terms of a symbol `a` with `ψ₁ Bₙ(r)`. -/
private theorem smul_coefficient_sharpTerm_cutoff_rightNormalizedResolventParametrix
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) {r : ℂ} (hr : r ∈ R) {μ : ℝ}
    (a : Symbol n V V μ) (k : ℕ) (x ξ : CoordinateSpace n) :
    (ψ x : ℂ) • (a.sharpTerm (((ofSymbol (Symbol.ofSpatial
      (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
        (rightNormalizedResolventParametrix p hp N)).toSymbol hr) k).coefficient (x, ξ) =
      (ψ x : ℂ) • (a.sharpTerm ((rightNormalizedResolventParametrix p hp N).toSymbol hr)
        k).coefficient (x, ξ) := by
  have hQB : ∀ᶠ y in 𝓝ˢ (tsupport fun y ↦ (ψ y : ℂ)), ∀ ξ,
      (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
        (hψ₁.smul contDiff_const))).comp (rightNormalizedResolventParametrix p hp N)).toSymbol
          hr).coefficient (y, ξ) =
        ((rightNormalizedResolventParametrix p hp N).toSymbol hr).coefficient (y, ξ) := by
    have hts : tsupport (fun y ↦ (ψ y : ℂ)) = tsupport ψ := by
      simp [tsupport, Function.support]
    rw [hts]
    filter_upwards [hψψ₁] with y hy ξ
    simp [hy]
  -- `ψ a`, as the left factor of the composition terms.
  have hΨA (y ξ : CoordinateSpace n) :
      ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
        (hψ.smul contDiff_const)).comp a).coefficient (y, ξ) =
        (ψ y : ℂ) • a.coefficient (y, ξ) := by
    simp [ContinuousLinearMap.smul_comp, Complex.coe_smul]
  rw [← Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA
      (.of_forall fun _ _ ↦ rfl) k x ξ,
    Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA hQB k x ξ]

/-- **The right parametrix of `1 - r p` as an operator identity.** Let `p` be parameter-elliptic
on `R`, and `N ≥ 1`. Let `ψ`, `ψ₁` be smooth real functions of the position, `ψ₁` compactly
supported and equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order `d - N`,
`r ∈ R`, each of whose seminorms is bounded uniformly in `r`, such that for every `r ∈ R`, every
symbol `a` with coefficient `1 - r p` and every Schwartz function `u`, with
`w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ = ∑_{j < N} qⱼ` is the truncated right parametrix of `1 - r p`,

`ψ · Op(a) w = ψ · u + r Op(ψ τ(r)) u`.

If moreover `ψ` has compact support, the operators `Op(ψ τ(r))` are bounded
`H^s → H^{s + N - d}` uniformly in `r ∈ R`
(`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`). -/
theorem exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add
    (hN : N ≠ 0) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - N),
      (∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm K α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (rightNormalizedResolventParametrix p hp N)).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  have hQ (r : R) := hasCompactSpatialSupport_cutoff_rightNormalizedResolventParametrix (N := N)
    hp hψ₁ hψ₁c r.property
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add (hp := hp) hN hN
  have hord : d - ((min N N : ℕ) : ℝ) ≤ d - N := by simp
  have hord' : d + (0 + 0) - (N : ℝ) ≤ d - N := by simp
  -- The remainder: `σ(r)` minus the remainder of the expansion of `p # (ψ₁ Bₙ(r))` after `N` terms.
  refine ⟨fun r ↦ (inclusion hord le_rfl σ).toSymbol r.property -
    Symbol.inclusion hord' (p.sharpRemainder _ (hQ r) N), fun K α β ↦ ?_, ?_⟩
  · obtain ⟨C₁, hC₁⟩ := bddAbove_def.1 ((inclusion hord le_rfl σ).bddAbove_seminorm_toSymbol K α β)
    obtain ⟨C₂, hC₂⟩ := exists_seminorm_sharpRemainder_cutoff_le (N := N) hp hψ₁ hψ₁c K α β
    exact ⟨C₁ + C₂, fun r ↦ (map_sub_le_add _ _ _).trans (add_le_add (hC₁ _ ⟨r, rfl⟩)
      ((Symbol.seminorm_inclusion_le _ K α β _).trans (hC₂ r)))⟩
  · intro r μ a ha u w hw x
    -- The symbol identity `ψ (a # (ψ₁ Bₙ(r))) = ψ (1 + r τ(r))` at `x`.
    have hsharp (ξ : CoordinateSpace n) := smul_coefficient_sharp_toSymbol_eq r.property (hQ r) ha
      hN (t := ψ x) (q := (x, ξ)) (S := σ.coefficient (x, ξ) r) (by
        rw [Finset.smul_sum]
        simp_rw [smul_coefficient_sharpTerm_cutoff_rightNormalizedResolventParametrix hp hψ₁ hψ
          hψψ₁ r.property a _ x ξ]
        rw [← Finset.smul_sum, hσ r.property ha (x, ξ)])
    -- `w` is `Op(ψ₁ Bₙ(r)) u`, so the operator identity follows from the symbol identity.
    have hw' : w = ((hQ r).hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
        (Symbol.contDiff_quantizeSchwartzValue _ u) :=
      SchwartzMap.ext fun y ↦ by rw [hw, HasCompactSupport.toSchwartzMap_toFun]
    rw [hw', Symbol.smul_quantizeSchwartzValue_sharp_eq_add (hQ r) ((r : ℂ) •
        ((inclusion hord le_rfl σ).toSymbol r.property -
          Symbol.inclusion hord' (p.sharpRemainder _ (hQ r) N))) hψ u x
        fun ξ ↦ (hsharp ξ).trans (by
          simp only [Symbol.coefficient_smul, Symbol.coefficient_sub, coefficient_toSymbol,
            coefficient_inclusion, Symbol.coefficient_inclusion, Pi.smul_apply, Pi.sub_apply]),
      Symbol.comp_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left]

end Parametrix

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d}

/-- **The localized right parametrix of `1 - r A` with a uniformly bounded remainder.** Let `p` be
parameter-elliptic on `R`, and `N ≥ 1`. Let `ψ`, `ψ₁` be compactly supported smooth real functions
of the position, `ψ₁` equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order
`d - N`, `r ∈ R`, such that the operators `Op(ψ τ(r)) : H^s → H^{s + N - d}` are bounded uniformly
in `r ∈ R`, for every `s`, and such that for every `r ∈ R`, every symbol `a` with coefficient
`1 - r p` and every Schwartz function `u`, with `w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ` is the
truncated right parametrix of `1 - r p`,

`ψ · Op(a) w = ψ · u + r Op(ψ τ(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) {N : ℕ} (hN : N ≠ 0) {ψ ψ₁ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - N),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (rightNormalizedResolventParametrix p hp N)).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨τ, hτ, hid⟩ :=
    exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add hp hψ₁ hN hψ hψ₁c
      hψψ₁
  refine ⟨τ, fun s ↦ ?_, hid⟩
  set K : Compacts (CoordinateSpace n) := ⟨tsupport ψ, hψc⟩
  set Ψ := Symbol.ofSpatial (n := n) (fun x => ψ x • ContinuousLinearMap.id ℂ V)
    (hψ.smul contDiff_const)
  obtain ⟨t, C, hC0, hop⟩ := Symbol.exists_norm_quantizeSobolev_le_sum_seminorm
    (V := V) (W := V) (m := 0 + (d - N)) K s
  choose D hD using fun α : List (Fin n) ↦ Symbol.exists_seminorm_comp_le K (b := fun _ : R ↦ Ψ)
    (a := τ) (fun _ _ ↦ ⟨_, fun _ ↦ le_rfl⟩) (hτ K) α []
  refine ⟨C * ∑ α ∈ t, D α, fun r hc ↦ (hop _ hc fun x hx ξ ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hD α r) hC0)⟩
  simp [Ψ, image_eq_zero_of_notMem_tsupport hx]

end Sobolev

end WeakParameterSymbol

end TauCeti
