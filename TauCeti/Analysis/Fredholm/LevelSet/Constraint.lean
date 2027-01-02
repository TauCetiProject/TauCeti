/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Parametric.Basic
import TauCeti.Analysis.Fredholm.Constraint

/-!
# Local parametric transversality with finitely many constraints

Let `f : E × Λ → F` be a parametrized equation between Banach spaces and let `γ : E → G` be a map to
a finite-dimensional space, imposing finitely many conditions on the variable `x : E` which do not
involve the parameter, such as incidence conditions at marked points. A solution `x` of the
constrained problem `f (x, l) = c`, `γ x = γ x₀` is regular when the constrained linearization
`h ↦ (∂ₓf (x, l) h, dγ(x) h)` is onto `F × G`.

This file proves that near a solution where the constrained universal linearization
`(h, k) ↦ (D h + T k, L h)` is onto, all constrained solutions are regular for every parameter
outside a nowhere dense set
(`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_prod`). It is the local
Sard--Smale theorem
`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl` for the equation
`(x, l) ↦ (f (x, l), γ x)`. The constrained operator `D.prod L` is Fredholm as `D` is, and its
index is `index D - dim G` (`ContinuousLinearMap.index_prod`), so the constraints lower the
smoothness that Smale's theorem requires.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.4 (transversality of evaluation maps) and Appendix A.3.
-/

public section

open Function Module Set
open scoped ContDiff Topology

namespace TauCeti

variable {E Λ F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Local parametric transversality with finitely many constraints.** Let `f (x₀, l₀) = c`, let
`f` be `Cⁿ` near `(x₀, l₀)` with derivative `D.coprod T` there, where `D` is Fredholm, and let
`γ : E → G` be `Cⁿ` near `x₀` with derivative `L` there, for a finite-dimensional `G`. Suppose that
the constrained universal linearization `(h, k) ↦ (D h + T k, L h)` is onto `F × G`, and that
`n > max (index D - dim G, 0)`. Then there are a neighbourhood `U` of `(x₀, l₀)` and a nowhere dense
set `N` of parameters such that for every `l ∉ N`, at every solution `(x, l) ∈ U` of
`f (x, l) = c` and `γ x = γ x₀` the constrained linearization `h ↦ (∂ₓf (x, l) h, dγ(x) h)` is onto
`F × G`. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_prod {f : E × Λ → F} {c : F}
    {γ : E → G} {n : ℕ} {z : E × Λ} {D : E →L[ℝ] F} {T : Λ →L[ℝ] F} {L : E →L[ℝ] G}
    (hz : f z = c) (hfn : ContDiffAt ℝ n f z) (hf : HasFDerivAt f (D.coprod T) z)
    (hγn : ContDiffAt ℝ n γ z.1) (hγ : HasFDerivAt γ L z.1) (hFred : D.IsFredholm)
    (htotal : (D.prod L).range ⊔ T.range.prod ⊥ = ⊤)
    (hn : (D.index - finrank ℝ G).toNat < n) :
    ∃ U ∈ 𝓝 z, ∃ N : Set Λ, IsNowhereDense N ∧ ∀ x l, (x, l) ∈ U → f (x, l) = c → γ x = γ z.1 →
      l ∉ N → Surjective
        (((fderiv ℝ f (x, l)).comp (ContinuousLinearMap.inl ℝ E Λ)).prod (fderiv ℝ γ x)) := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have := hFred.finite_ker
  have := hFred.finite_coker
  -- The constrained equation, whose derivative at `z` is `(D.prod L).coprod (T, 0)`.
  have hg : HasFDerivAt (fun y : E × Λ ↦ (f y, γ y.1))
      ((D.prod L).coprod (T.prod 0)) z := by
    refine (hf.prodMk (hγ.comp z hasFDerivAt_fst)).congr_fderiv ?_
    ext <;> simp
  have hTr : (T.prod (0 : Λ →L[ℝ] G)).range = T.range.prod ⊥ := by
    ext ⟨y, g⟩
    simp [Prod.ext_iff, eq_comm]
  obtain ⟨U, hU, N, hN, hreg⟩ := exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl
    (Prod.ext hz rfl : (f z, γ z.1) = (c, γ z.1)) (hfn.prodMk (hγn.comp z contDiffAt_fst)) hg
    (ContinuousLinearMap.isFredholm_prod_iff.2 hFred) (by rwa [hTr])
    (by rwa [ContinuousLinearMap.index_prod])
  -- Near `z` both maps are differentiable, so the derivative of the constrained equation in `x` is
  -- the constrained linearization.
  have hdf : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hfn.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt hn0
  have hdγ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ γ y.1 :=
    continuous_fst.continuousAt.eventually
      ((hγn.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt hn0)
  refine ⟨_, Filter.inter_mem hU (hdf.and hdγ), N, hN, fun x l ⟨hxU, hfx, hγx⟩ hxc hxγ hlN ↦ ?_⟩
  convert hreg x l hxU (Prod.ext hxc hxγ) hlN using 2
  rw [(hfx.hasFDerivAt.prodMk (hγx.hasFDerivAt.comp (x, l) hasFDerivAt_fst)).fderiv]
  ext <;> simp

end TauCeti
