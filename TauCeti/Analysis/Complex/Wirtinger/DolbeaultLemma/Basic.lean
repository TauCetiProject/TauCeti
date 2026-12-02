/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma.Parameter
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# The Dolbeault lemma on open subsets of the plane

Let `Ω ⊆ ℂ` be open and let `f : ℂ → W` be `Cⁿ` on `Ω`, for `n ≥ 1`, with values in a complex
Banach space. Then the inhomogeneous Cauchy–Riemann equation `\bar∂ g = f` has a `Cⁿ` solution `g`
on all of `Ω`. Here `\bar∂ g` is the conjugate Wirtinger derivative
`TauCeti.conjWirtingerDeriv g z 1 = (∂ₓ g + i ∂ᵧ g) / 2`. No connectedness, boundedness or
topological condition on `Ω` is needed.

This follows by specializing the global parametric `bar∂` solver
(`TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_param`) to the parameter-free
case `P = Fin 0 → ℝ`.

In the language of Dolbeault cohomology, this says that `H^{0,1}(Ω) = 0` for every open `Ω ⊆ ℂ`:
the structure sheaf of holomorphic functions has no first cohomology on open subsets of the plane.

## Main results

* `IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq`: the Dolbeault lemma on an open set
  `Ω ⊆ ℂ`.
* `IsOpen.exists_contDiffOn_conjWirtingerDeriv_eq_wirtingerDeriv`: closed completion
  `\bar∂ g = ∂ f` on an open set `Ω ⊆ ℂ`.
* `TauCeti.contDiffOn_and_conjWirtingerDeriv_apply_one_eq_iff`: affine characterization of
  solutions to `\bar∂ u = f` on `Ω` modulo holomorphic functions.
* `TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eq`: every `Cⁿ` function on the plane is
  `\bar∂` of a `Cⁿ` function, without any support condition.
* `IsOpen.exists_contDiffOn_differentiableOn_sub`: smooth functions `g k` on open sets covering
  an open set `U ⊆ ℂ`, with holomorphic pairwise differences, are all `f` plus a holomorphic
  function for one smooth `f` on `U`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Theorem 1.4.4.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  Lemma 13.1 and Theorem 13.2 (Dolbeault's lemma on discs), and the proof of §14.7.
-/

public section

open Complex Set Topology
open scoped ENNReal

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ∞}

/-- **The Dolbeault lemma on an open subset of the plane.** Let `f` be `Cⁿ`, `n ≥ 1`, on an open
set `Ω ⊆ ℂ`. Then there is a function `g`, `Cⁿ` on `Ω`, with `\bar∂ g = f` on `Ω`. -/
theorem _root_.IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq {f : ℂ → W}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f Ω) :
    ∃ g : ℂ → W, ContDiffOn ℝ n g Ω ∧ ∀ z ∈ Ω, conjWirtingerDeriv g z 1 = f z := by
  let f' : (Fin 0 → ℝ) → ℂ → W := fun _ z ↦ f z
  have hf' : ContDiffOn ℝ n ↿f' ((univ : Set (Fin 0 → ℝ)) ×ˢ Ω) :=
    hf.comp contDiffOn_snd fun _ hp ↦ hp.2
  obtain ⟨u, hu_cd, hu_eq⟩ :=
    exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_param hn isOpen_univ hΩ hf'
  exact ⟨fun z ↦ u 0 z,
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨mem_univ _, hz⟩,
    fun z hz ↦ hu_eq 0 (mem_univ _) z hz⟩

/-- **Affine solution space of `\bar∂ u = f`.** Given a particular `Cⁿ` solution `u₀` of
`\bar∂ u₀ = f` on an open set `Ω ⊆ ℂ`, for `n ≥ 1`, another function `u` is a `Cⁿ` solution of
`\bar∂ u = f` on `Ω` if and only if `u - u₀` is holomorphic on `Ω`. -/
theorem contDiffOn_and_conjWirtingerDeriv_apply_one_eq_iff {u₀ u f : ℂ → W}
    {Ω : Set ℂ} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu₀ : ContDiffOn ℝ n u₀ Ω)
    (hsol : ∀ z ∈ Ω, conjWirtingerDeriv u₀ z 1 = f z) :
    (ContDiffOn ℝ n u Ω ∧ ∀ z ∈ Ω, conjWirtingerDeriv u z 1 = f z) ↔
      DifferentiableOn ℂ (u - u₀) Ω := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  constructor
  · rintro ⟨hu, huf⟩
    exact differentiableOn_sub_of_conjWirtingerDeriv_eq hΩ (hu.differentiableOn hn0)
      (hu₀.differentiableOn hn0) fun z hz ↦ by rw [huf z hz, hsol z hz]
  · intro hdiff
    have hcd : ContDiffOn ℝ n (u - u₀) Ω :=
      ((DifferentiableOn.contDiffOn hdiff hΩ).of_le le_top).restrict_scalars ℝ
    have hu_eq : u = u₀ + (u - u₀) := by ext z; simp
    refine ⟨hu_eq ▸ hu₀.add hcd, fun z hz ↦ ?_⟩
    have hd₀ : DifferentiableAt ℝ u₀ z :=
      (hu₀.contDiffAt (hΩ.mem_nhds hz)).differentiableAt hn0
    have hdh : DifferentiableAt ℂ (u - u₀) z := hdiff.differentiableAt (hΩ.mem_nhds hz)
    rw [hu_eq, conjWirtingerDeriv_add hd₀ (hdh.restrictScalars ℝ), add_apply, hsol z hz,
      hdh.conjWirtingerDeriv_eq_zero, zero_apply, add_zero]

/-- **Closed completion on an open subset of `ℂ`.** For every `Cⁿ` function `f : ℂ → W` on an
arbitrary open set `Ω ⊆ ℂ` with `1 ≤ m` and `m + 1 ≤ n`, there exists a `Cᵐ` function
`g : ℂ → W` on `Ω` solving `\bar∂ g = ∂ f` on `Ω`. When `W = ℂ`, this is the coefficient equation
for `g dz + f dbar z` to be closed. -/
theorem _root_.IsOpen.exists_contDiffOn_conjWirtingerDeriv_eq_wirtingerDeriv {m n : ℕ∞}
    {f : ℂ → W} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    (hf : ContDiffOn ℝ n f Ω) :
    ∃ g : ℂ → W, ContDiffOn ℝ m g Ω ∧
      ∀ z ∈ Ω, conjWirtingerDeriv g z 1 = wirtingerDeriv f z 1 :=
  hΩ.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq hm
    (hf.wirtingerDeriv_apply_of_isOpen hΩ (by exact_mod_cast hmn) 1)

/-- **The Dolbeault lemma on the plane.** Every `Cⁿ` function `f : ℂ → W`, `n ≥ 1`, is `\bar∂ g`
for a `Cⁿ` function `g`; no support condition on `f` is needed. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eq {f : ℂ → W} (hn : 1 ≤ n)
    (hf : ContDiff ℝ n f) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ z, conjWirtingerDeriv g z 1 = f z := by
  obtain ⟨g, hg, hgf⟩ :=
    isOpen_univ.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq hn hf.contDiffOn
  exact ⟨g, contDiffOn_univ.1 hg, fun z ↦ hgf z (mem_univ z)⟩

/-! ### Smooth data with holomorphic differences

Smooth functions `g k` on open sets `Ω k ⊆ ℂ` whose pairwise differences are holomorphic have
conjugate Wirtinger derivatives that agree on overlaps. On an open set `U` covered by the `Ω k`
these glue to one smooth function, and the Dolbeault lemma solves for it: some smooth `f` on `U`
has every `f - g k` holomorphic. -/

/-- **Smooth data with holomorphic differences glue on an open set.** Let `g k` be smooth on open
sets `Ω k` covering an open set `U ⊆ ℂ`, with `g k - g l` complex differentiable on `Ω k ∩ Ω l`.
Then some `f`, smooth on `U`, has `f - g k` complex differentiable on `U ∩ Ω k` for every `k`. -/
theorem _root_.IsOpen.exists_contDiffOn_differentiableOn_sub {U : Set ℂ} (hU : IsOpen U)
    {ι : Type*} {Ω : ι → Set ℂ} {g : ι → ℂ → W} (hΩ : ∀ k, IsOpen (Ω k))
    (hg : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (g k) (Ω k))
    (hgg : ∀ k l, DifferentiableOn ℂ (g k - g l) (Ω k ∩ Ω l))
    (hcov : U ⊆ ⋃ k, Ω k) :
    ∃ f : ℂ → W, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      ∀ k, DifferentiableOn ℂ (f - g k) (U ∩ Ω k) := by
  classical
  -- The real differentiability of `g k` at points of `Ω k`.
  have hgd (k : ι) {z : ℂ} (hz : z ∈ Ω k) : DifferentiableAt ℝ (g k) z :=
    ((hg k).contDiffAt ((hΩ k).mem_nhds hz)).differentiableAt (by simp)
  -- `\bar∂ (g k)` and `\bar∂ (g l)` agree on `Ω k ∩ Ω l`.
  have hagree (k l : ι) {z : ℂ} (hk : z ∈ Ω k) (hl : z ∈ Ω l) :
      conjWirtingerDeriv (g k) z 1 = conjWirtingerDeriv (g l) z 1 := by
    have hkl : DifferentiableAt ℂ (g k - g l) z :=
      (hgg k l).differentiableAt (((hΩ k).inter (hΩ l)).mem_nhds ⟨hk, hl⟩)
    have := congrArg (· 1) hkl.conjWirtingerDeriv_eq_zero
    simp only [conjWirtingerDeriv_sub (hgd k hk) (hgd l hl)] at this
    simpa [sub_eq_zero] using this
  -- The glued datum: `\bar∂` of any `g k` defined at the point.
  let θ : ℂ → W := fun z ↦
    if h : ∃ k, z ∈ Ω k then conjWirtingerDeriv (g h.choose) z 1 else 0
  have hθ (k : ι) {z : ℂ} (hz : z ∈ Ω k) : θ z = conjWirtingerDeriv (g k) z 1 := by
    have h : ∃ k, z ∈ Ω k := ⟨k, hz⟩
    simp only [θ, h, ↓reduceDIte]
    exact hagree _ _ h.choose_spec hz
  have hθs : ContDiffOn ℝ (⊤ : ℕ∞) θ U := by
    refine contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hz)
    refine ⟨Ω k, hΩ k, hk, ?_⟩
    refine (((hg k).conjWirtingerDeriv_apply_of_isOpen (hΩ k) (by simp) 1).mono
      inter_subset_right).congr ?_
    exact fun w hw ↦ hθ k hw.2
  obtain ⟨f, hf, hfθ⟩ :=
    hU.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq (n := ⊤) le_top hθs
  refine ⟨f, hf, fun k z hz ↦ ?_⟩
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (f - g k) z := hfd.sub (hgd k hz.2)
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hd).2 ?_)
    |>.differentiableWithinAt
  rw [conjWirtingerDeriv_sub hfd (hgd k hz.2), sub_apply, hfθ z hz.1,
    hθ k hz.2, sub_self]

end TauCeti
