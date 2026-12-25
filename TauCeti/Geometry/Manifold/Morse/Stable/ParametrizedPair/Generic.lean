/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent

/-!
# Generic one-parameter families are Morse–Smale

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted
pseudo-gradients `X₀` and `X₁`, and let `H : ℝ → M → M'` be a smooth family of maps, read on the
parameters `0 ≤ λ ≤ 1` as a homotopy from `H 0` to `H 1`. The homotopy need not be Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`), even when its two ends are
Morse–Smale maps. This file shows that it becomes Morse–Smale after an arbitrarily small
perturbation which does not move the ends.

**Generic members of a family of homotopies.** Let `Φ : (ℝ × M) × S → M'` be a `C^n` family of
homotopies, parametrized by a finite-dimensional manifold `S`, with `n ≥ dim M + 2`, and suppose
that for `0 < λ < 1` the derivative of `s ↦ Φ ((λ, x), s)` is onto. Then the homotopy `Φ (·, s)` is
Morse–Smale for all `s` outside a null set
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isParametrizedMorseSmaleMap`). For a critical
point `a` of `f₀`, the unstable manifold `W^u_{X₀}(a)` is the image of a smooth embedding `ι` of a
vector space `L`. The sigmoid function `σ` maps `ℝ` smoothly onto `(0, 1)`, so
`(r, u) ↦ (σ r, ι u)` is a smooth map from the vector space `ℝ × L` onto `(0, 1) × W^u_{X₀}(a)`, and
the parametric transversality theorem applies to `((r, u), s) ↦ Φ ((σ r, ι u), s)`
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_exists_not_transverse_stableSet`).

**Perturbing with fixed ends.** Let `V` be finitely many complete smooth vector fields on `M'` whose
ordered flows `ψ_t = TauCeti.orderedFlowOf V t`, `t ∈ ℝᵏ`, move every point in all directions for
`t` near zero. The homotopies

`(λ, y) ↦ ψ_{λ (1 - λ) t} (H λ y)`

have the ends `H 0` and `H 1` for every `t`, since `ψ_0` is the identity, and for `0 < λ < 1` they
move every point in all directions as `t` varies near zero. So they are Morse–Smale for times `t`
arbitrarily close to zero
(`TauCeti.IsAdaptedPseudoGradient.frequently_isParametrizedMorseSmaleMap_orderedFlowOf`). Such
fields exist on a compact manifold, so every smooth homotopy becomes Morse–Smale after composing it
with a smooth loop of diffeomorphisms of `M'` based at the identity
(`TauCeti.IsAdaptedPseudoGradient.exists_diffeomorph_isParametrizedMorseSmaleMap`).

Morse–Smale homotopies with Morse–Smale ends are the input of the digon homotopy between the
continuation maps along `H 0` and `H 1`, so the transversality assumption on the homotopy can be
dropped there.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isNullSet_setOf_not_isParametrizedMorseSmaleMap`: almost every member of a family of homotopies
  whose derivative in the parameter is onto for `0 < λ < 1` is Morse–Smale.
* `frequently_isParametrizedMorseSmaleMap_orderedFlowOf`: a homotopy becomes Morse–Smale after
  composing it with arbitrarily small ordered flows, damped at the two ends.
* `exists_diffeomorph_isParametrizedMorseSmaleMap`: a homotopy becomes Morse–Smale after composing
  it with a smooth family of diffeomorphisms which is the identity at the two ends.
* `exists_diffeomorph_isParametrizedMorseSmalePair`: a smooth family of diffeomorphisms whose ends
  give Morse–Smale pairs can be replaced by a Morse–Smale family of pairs with the same ends.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (a generic homotopy between two continuations is
  transverse).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
-/

public section

open Function Module Set Filter Metric
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

namespace IsAdaptedPseudoGradient

/-! ### Generic members of a family of homotopies -/

section Generic

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [MeasurableSpace ES] [BorelSpace ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] {n : ℕ∞} [IsManifold IS n S]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M'] [CompactSpace M'] [T2Space M'] in
/-- Let `ι : L → M` and `σ : ℝ → ℝ` be differentiable, and `Ψ : ℝ × M → M'` differentiable at
`(σ r, ι u)`. The derivative of `(r, u) ↦ Ψ (σ r, ι u)` takes its values in the image of
`ℝ × T (range ι)` under the derivative of `Ψ`. -/
private theorem range_mfderiv_comp_le {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {ι : L → M} {σ : ℝ → ℝ} {Ψ : ℝ × M → M'} {q : ℝ × L}
    (hσ : DifferentiableAt ℝ σ q.1) (hι : MDifferentiableAt 𝓘(ℝ, L) 𝓘(ℝ, E) ι q.2)
    (hΨ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') Ψ (σ q.1, ι q.2)) :
    ((mfderiv 𝓘(ℝ, ℝ × L) 𝓘(ℝ, E') (fun q : ℝ × L ↦ Ψ (σ q.1, ι q.2)) q).range :
        Submodule ℝ E') ≤
      ((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (range ι) (ι q.2)))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') Ψ (σ q.1, ι q.2)).toLinearMap := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ × L) 𝓘(ℝ) (fun q : ℝ × L ↦ σ q.1) q :=
    (hσ.comp q differentiableAt_fst).mdifferentiableAt
  have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ × L) 𝓘(ℝ, E) (fun q : ℝ × L ↦ ι q.2) q
      ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) ι q.2).comp (ContinuousLinearMap.snd ℝ ℝ L)) :=
    hι.hasMFDerivAt.comp q hasFDerivAt_snd.hasMFDerivAt
  have h := hΨ.hasMFDerivAt.comp q (h₁.hasMFDerivAt.prodMk h₂)
  rintro _ ⟨v, rfl⟩
  refine ⟨(mfderiv 𝓘(ℝ, ℝ × L) 𝓘(ℝ) (fun q : ℝ × L ↦ σ q.1) q v,
    mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) ι q.2 v.2), Submodule.mem_prod.2 ⟨Submodule.mem_top,
      hι.hasMFDerivAt.range_le_span_mtangentConeAt_range ⟨v.2, rfl⟩⟩, ?_⟩
  exact (DFunLike.congr_fun h.mfderiv v).symm

/-- **Almost every homotopy in a submersive family is Morse–Smale.** Let `f₀` and `f₁` be Morse
functions on compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `X₀` and
`X₁`, and let `Φ : (ℝ × M) × S → M'` be a `C^n` family of homotopies over a boundaryless
finite-dimensional manifold `S`, with `n ≥ dim M + 2`, such that for `0 < λ < 1` the derivative of
`s ↦ Φ ((λ, x), s)` is onto at every point. Then the parameters `s` for which the homotopy
`(λ, x) ↦ Φ ((λ, x), s)` is not Morse–Smale for `(X₀, X₁)` form a null set of `S`. -/
theorem isNullSet_setOf_not_isParametrizedMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {Φ : (ℝ × M) × S → M'} (hΦ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E') n Φ)
    (hn : finrank ℝ E + 2 ≤ n)
    (hsurj : ∀ l ∈ Ioo (0 : ℝ) 1, ∀ x s,
      Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ ((l, x), s)) s)) :
    IsNullSet IS {s | ¬ IsParametrizedMorseSmaleMap hX₀ hX₁ fun l x ↦ Φ ((l, x), s)} := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
    exact_mod_cast this
  -- A failure of the condition happens at a pair of critical points, of which there are finitely
  -- many.
  refine (IsNullSet.biUnion (s := fun p : M × M' ↦ {s | ∃ z ∈
      Ioo 0 1 ×ˢ hX₀.flow.unstableSet p.1 ∩ (fun z ↦ Φ (z, s)) ⁻¹' hX₁.flow.stableSet p.2,
        (((⊤ : Submodule ℝ ℝ).prod
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p.1) z.2))).map
              (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (fun z ↦ Φ (z, s)) z).toLinearMap :
                Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet p.2) (Φ (z, s))) ≠ ⊤})
    (hf₀.finite_setOf_mfderiv_eq_zero.prod hf₁.finite_setOf_mfderiv_eq_zero).countable
      fun p hp ↦ ?_).mono fun s hs ↦ ?_
  · -- `(0, 1) × W^u_{X₀}(a)` is the image of the smooth map `(r, u) ↦ (σ r, ι u)` of the vector
    -- space `ℝ × L`, where `σ` is the sigmoid function and `ι` parametrizes `W^u_{X₀}(a)`.
    obtain ⟨L, -, ι, hι, hr, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf₀ hp.1
    have hκ : ContMDiff 𝓘(ℝ, ℝ × L) (𝓘(ℝ).prod 𝓘(ℝ, E)) n
        fun q : ℝ × L ↦ (Real.sigmoid q.1, ι q.2) :=
      ((contDiff_sigmoid.of_le le_top).comp contDiff_fst).contMDiff.prodMk
        ((hι.contMDiff.of_le (by exact_mod_cast le_top)).comp contDiff_snd.contMDiff)
    have hdim : ((finrank ℝ (ℝ × L) - manifoldMorseIndex 𝓘(ℝ, E') f₁ p.2 + 1 : ℕ) : ℕ∞) ≤ n := by
      refine le_trans ?_ hn
      have := Submodule.finrank_le L
      rw [finrank_prod, finrank_self]
      exact_mod_cast (by omega :
        1 + finrank ℝ L - manifoldMorseIndex 𝓘(ℝ, E') f₁ p.2 + 1 ≤ finrank ℝ E + 2)
    refine (hX₁.isNullSet_setOf_exists_not_transverse_stableSet (N := ℝ × L) (M := ℝ × L)
      (ι := id) contMDiff_id (Φ := fun q ↦ Φ ((Real.sigmoid q.1.1, ι q.1.2), q.2))
      (hΦ.comp (hκ.prodMap contMDiff_id)) p.2 hdim fun u s _ ↦
        hsurj _ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩ _ s).mono ?_
    rintro s ⟨⟨l, y⟩, ⟨⟨hl, hy⟩, hyb⟩, hne⟩
    obtain ⟨r, rfl⟩ : l ∈ range Real.sigmoid := Real.range_sigmoid ▸ hl
    obtain ⟨u, rfl⟩ : y ∈ range ι := hr ▸ hy
    refine ⟨(r, u), ⟨mem_range_self _, hyb⟩, fun htop ↦ hne (eq_top_iff.2
      (htop.symm.le.trans (sup_le_sup_right ?_ _)))⟩
    have hle := range_mfderiv_comp_le (Ψ := fun z ↦ Φ (z, s)) (q := (r, u))
      differentiableAt_sigmoid (hι.contMDiff.mdifferentiable (by simp) u)
      ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable hn0 _)
    rw [hr] at hle
    exact LinearMap.map_le_range.trans hle
  · simp only [mem_ofPred_eq, isParametrizedMorseSmaleMap_iff, not_forall] at hs
    obtain ⟨a, b, z, hz, hne⟩ := hs
    exact mem_biUnion (x := (a, b))
      ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet hz.1.2, hX₁.mfderiv_eq_zero_of_mem_stableSet hz.2⟩
      ⟨z, hz, hne⟩

end Generic

/-! ### Perturbing a homotopy with fixed ends -/

/-- **A homotopy becomes Morse–Smale after a small perturbation with fixed ends, for given
fields.** Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
adapted pseudo-gradients `X₀` and `X₁`, let `H : ℝ → M → M'` be a smooth family of maps, and let
`V` be finitely many complete smooth vector fields on `M'` whose ordered flows
`t ↦ orderedFlowOf V t x` have onto derivatives for all times near `0` and all points `x`. Then for
times `t` arbitrarily close to `0` the homotopy `(λ, y) ↦ ψ_{λ (1 - λ) t} (H λ y)`, `ψ` the ordered
flow, is Morse–Smale. Its ends are `H 0` and `H 1`. -/
theorem frequently_isParametrizedMorseSmaleMap_orderedFlowOf (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {H : ℝ → M → M'} (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry H))
    {k : ℕ} {V : Fin k → (x : M') → TangentSpace 𝓘(ℝ, E') x}
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E').tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E') M'))
    (hc : ∀ i, IsCompleteVectorField (V i))
    (hsurj : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E') (fun t ↦ orderedFlowOf V t x) t)) :
    ∃ᶠ t in 𝓝 (0 : Fin k → ℝ), IsParametrizedMorseSmaleMap hX₀ hX₁
      fun l y ↦ orderedFlowOf V ((l * (1 - l)) • t) (H l y) := by
  refine frequently_iff.2 fun {U} hU ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hsurj)
  -- Reparametrize the times by a smooth map of `ℝᵏ` onto the ball `‖t‖ < ε` with onto derivative.
  obtain ⟨σ, hσ, hσr, hσs⟩ := exists_contDiff_range_eq_ball_surjective_fderiv (ι := Fin k) hε
  have hσmem (s : Fin k → ℝ) : σ s ∈ ball (0 : Fin k → ℝ) ε := hσr ▸ mem_range_self s
  have hψ := contMDiff_orderedFlowOf_uncurry (n := ⊤) le_top hV hc
  have hΦ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E') ((⊤ : ℕ∞) : ℕ∞ω)
      fun p : (ℝ × M) × (Fin k → ℝ) ↦
        orderedFlowOf V ((p.1.1 * (1 - p.1.1)) • σ p.2) (H p.1.1 p.1.2) := by
    refine hψ.comp (ContMDiff.prodMk ?_ (hH.comp contMDiff_fst))
    have hβ : ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) ↦ (q.1 * (1 - q.1)) • σ q.2 :=
      (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).smul
        ((hσ.of_le le_top).comp contDiff_snd)
    exact hβ.contMDiff.comp (contMDiff_fst.fst.prodMk_space contMDiff_snd)
  have hnull := hX₀.isNullSet_setOf_not_isParametrizedMorseSmaleMap hX₁ hf₀ hf₁ hΦ le_top
    fun l hl x s ↦ ?_
  · obtain ⟨s, hs⟩ := hnull.dense_compl.nonempty
    exact ⟨σ s, (hball (hσmem s)).1, not_not.1 hs⟩
  · -- For `0 < λ < 1` the times `λ (1 - λ) σ s` lie in the ball and move in all directions.
    have hl0 : 0 < l * (1 - l) := mul_pos hl.1 (sub_pos.2 hl.2)
    have hl1 : l * (1 - l) ≤ 1 := by nlinarith [hl.1, hl.2]
    have hmem : (l * (1 - l)) • σ s ∈ ball (0 : Fin k → ℝ) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hl0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl1).trans_lt (mem_ball_zero_iff.1 (hσmem s))
    have hσd : DifferentiableAt ℝ σ s := hσ.differentiable (by simp) s
    refine surjective_mfderiv_comp (g := fun t ↦ orderedFlowOf V t (H l x))
      ((hψ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _)
      (hσd.const_smul (l * (1 - l))).mdifferentiableAt ((hball hmem).2 _) ?_
    have hd := (hσd.hasFDerivAt.const_smul (l * (1 - l))).hasMFDerivAt.mfderiv
    intro w
    obtain ⟨v, hv⟩ := hσs s ((l * (1 - l))⁻¹ • w)
    refine ⟨v, (DFunLike.congr_fun hd v).trans ?_⟩
    exact (congrArg ((l * (1 - l)) • ·) hv).trans (smul_inv_smul₀ hl0.ne' w)

/-- **Every homotopy becomes Morse–Smale after a perturbation with fixed ends.** Let `f₀` and `f₁`
be Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients
`X₀` and `X₁`, and let `H : ℝ → M → M'` be a smooth family of maps. There is a smooth family of
diffeomorphisms `S λ` of `M'`, the identity for `λ = 0` and `λ = 1`, such that the homotopy
`(λ, y) ↦ S λ (H λ y)` is Morse–Smale for `(X₀, X₁)`. -/
theorem exists_diffeomorph_isParametrizedMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {H : ℝ → M → M'} (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry H)) :
    ∃ S : ℝ → M' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ M',
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E')) 𝓘(ℝ, E') ∞ (fun p : ℝ × M' ↦ S p.1 p.2) ∧
        S 0 = Diffeomorph.refl 𝓘(ℝ, E') M' ∞ ∧ S 1 = Diffeomorph.refl 𝓘(ℝ, E') M' ∞ ∧
          IsParametrizedMorseSmaleMap hX₀ hX₁ fun l y ↦ S l (H l y) := by
  obtain ⟨k, V, hV, hev⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E')) (M := M')
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  obtain ⟨t, ht⟩ :=
    (hX₀.frequently_isParametrizedMorseSmaleMap_orderedFlowOf hX₁ hf₀ hf₁ hH hV hc hev).exists
  refine ⟨fun l ↦ orderedFlowDiffeomorph (n := ⊤) le_top hV hc ((l * (1 - l)) • t), ?_,
    by simp, by simp, by simpa using ht⟩
  have hβ : ContDiff ℝ ∞ fun l : ℝ ↦ (l * (1 - l)) • t := by fun_prop
  exact ((contMDiff_orderedFlowOf_uncurry (n := ⊤) le_top hV hc).comp
    ((hβ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).congr fun p ↦ by simp

/-- **A smooth family of diffeomorphisms with Morse–Smale ends becomes a Morse–Smale family with
the same ends.** Let `X₀` and `Y` be pseudo-gradients adapted to Morse functions on compact
boundaryless manifolds `M` and `N`, and let `H λ` be a smooth family of diffeomorphisms from `M` to
`N` such that the pairs `(X₀, (H 0)^* Y)` and `(X₀, (H 1)^* Y)` are Morse–Smale. Then there is a
smooth family of diffeomorphisms `G λ` with `G 0 = H 0` and `G 1 = H 1` which is a Morse–Smale
family of pairs with transverse edges. -/
theorem exists_diffeomorph_isParametrizedMorseSmalePair {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hY : IsAdaptedPseudoGradient g Y} (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g)
    {H : ℝ → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N}
    (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M ↦ H p.1 p.2)
    (h0 : IsMorseSmalePair hX₀ (hY.mpullback (H 0)))
    (h1 : IsMorseSmalePair hX₀ (hY.mpullback (H 1))) :
    ∃ G : ℝ → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ G p.1 p.2) ∧
        G 0 = H 0 ∧ G 1 = H 1 ∧ IsParametrizedMorseSmalePair hX₀ hY (fun l ↦ G l) ∧
          HasTransverseEdges hX₀ hY fun l ↦ G l := by
  obtain ⟨S, hS, hS0, hS1, hSH⟩ :=
    hX₀.exists_diffeomorph_isParametrizedMorseSmaleMap hY hf₀ hg (H := fun l ↦ H l) hH
  have hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      fun p : ℝ × M ↦ (H p.1).trans (S p.1) p.2 := hS.comp (contMDiff_fst.prodMk hH)
  have hG0 : (H 0).trans (S 0) = H 0 := by rw [hS0]; exact Diffeomorph.ext fun _ ↦ rfl
  have hG1 : (H 1).trans (S 1) = H 1 := by rw [hS1]; exact Diffeomorph.ext fun _ ↦ rfl
  have hp0 : IsMorseSmalePair hX₀ (hY.mpullback ((H 0).trans (S 0))) := hG0.symm ▸ h0
  have hp1 : IsMorseSmalePair hX₀ (hY.mpullback ((H 1).trans (S 1))) := hG1.symm ▸ h1
  have hd (z : ℝ × M) : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (uncurry fun l ↦ ⇑((H l).trans (S l))) z := hG.mdifferentiable (by simp) z
  refine ⟨fun l ↦ (H l).trans (S l), hG, hG0, hG1, ?_, ?_⟩
  · exact IsParametrizedMorseSmaleMap.isParametrizedMorseSmalePair hSH
      ((isMorseSmaleMap_diffeomorph_iff hY ((H 0).trans (S 0))).2 hp0)
      ((isMorseSmaleMap_diffeomorph_iff hY ((H 1).trans (S 1))).2 hp1) fun z _ ↦ hd z
  · refine hasTransverseEdges_of_span_mtangentConeAt_sup_eq_top (fun z _ ↦ hd z)
      (fun z _ ↦ (((H z.1).trans (S z.1)).isInvertible_mfderiv (by simp)).surjective) ?_
    rintro l (rfl | rfl)
    · exact (isMorseSmalePair_mpullback_iff hY ((H 0).trans (S 0))).1 hp0
    · exact (isMorseSmalePair_mpullback_iff hY ((H 1).trans (S 1))).1 hp1

end IsAdaptedPseudoGradient

end TauCeti
