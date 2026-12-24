/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic

/-!
# Almost every map in a submersive family is Morse–Smale

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted
pseudo-gradients `X₀` and `X₁`, and let `Φ : M × S → M'` be a `C^n` family of maps parametrized by
a finite-dimensional boundaryless manifold `S`, with `n ≥ dim M + 1`. Suppose that the family
moves every point in all directions: for each `x`, the derivative of `s ↦ Φ (x, s)` is onto.
Then for all parameters `s` outside a null set of `S` (`TauCeti.IsNullSet`) the map `Φ (·, s)` is
Morse–Smale for `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap`):
it carries each unstable manifold `W^u_{X₀}(a)` transversally to each stable manifold
`W^s_{X₁}(b)`. In particular such parameters are dense.

For a family of diffeomorphisms `Ψ s : M → M'`, being Morse–Smale for `Ψ s` is the Morse–Smale
condition for the pair `(X₀, (Ψ s)^* X₁)` on `M`
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_diffeomorph_iff`), so for almost every `s` this
pair is a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmalePair_mpullback`). With
`M' = M`, `X₁ = X₀` and such a family with `Ψ s₀` the identity, the parameters `s` for which
`(X₀, (Ψ s)^* X₀)` is a Morse–Smale pair are dense (`TauCeti.IsNullSet.dense_compl`), so they
come arbitrarily close to `s₀`; this file does not construct such a family. These are the
transversality hypotheses of the spaces of continuation trajectories along a map and of the pair
maps between Morse complexes.

The proof is the parametric transversality theorem
(`ContMDiff.isNullSet_setOf_exists_not_transverse`). For critical points `a` of `f₀` and `b` of
`f₁`, the unstable manifold `W^u_{X₀}(a)` is the image of a smooth embedding `ι_a` of a vector
space of dimension `ind a`, and the stable manifold `W^s_{X₁}(b)` the image of a smooth embedding
`ι_b` of a vector space of dimension `dim M' - ind b`
(`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unstableSet`,
`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet`). The family
`(u, s) ↦ Φ (ι_a u, s)` is a submersion, since its derivative in `s` is onto, so it is transverse
to `ι_b`, and its slices are transverse to `ι_b` for almost every `s`; the needed regularity is
`ind a - ind b + 1 ≤ dim M + 1`. The derivative of a map is tangent to its range
(`HasMFDerivAt.range_le_span_mtangentConeAt_range`), so transversality of the slice
`Φ (·, s) ∘ ι_a` to `ι_b` gives the Morse–Smale condition at the points of
`W^u_{X₀}(a) ∩ Φ (·, s)⁻¹ W^s_{X₁}(b)`. There are finitely many pairs of critical points, and a
finite union of null sets is null.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isNullSet_setOf_exists_mem_sup_ne_top`: if the derivative in the parameter is onto over an open
  set of points, almost every map of the family satisfies the Morse–Smale condition at the points of
  that set.
* `isNullSet_setOf_not_isMorseSmaleMap`: for a family of maps whose derivative in the parameter is
  onto, almost every map of the family is Morse–Smale.
* `isNullSet_setOf_not_isMorseSmalePair_mpullback`: for such a family of diffeomorphisms `Ψ s`,
  the pair `(X₀, (Ψ s)^* X₁)` is Morse–Smale for almost every `s`.
* `isNullSet_setOf_not_isMorseSmaleMap_const`: almost every constant map is Morse–Smale, so for
  almost every point its inclusion is Morse–Smale.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 2, §3 (the
  transversality theorem, for a family of maps that is a submersion).
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [MeasurableSpace ES] [BorelSpace ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] {n : ℕ∞} [IsManifold IS n S]
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

namespace IsAdaptedPseudoGradient

/-- For critical points `a` of `f₀` and `b` of `f₁`, and an open set `O` over which the derivative
of `Φ` in the parameter is onto, the parameters `s` for which `Φ (·, s)` fails the Morse–Smale
condition at some point of `W^u_{X₀}(a) ∩ Φ (·, s)⁻¹ W^s_{X₁}(b)` in `O` form a null set. -/
private theorem isNullSet_setOf_exists_mem_sup_ne_top_of_mfderiv_eq_zero
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {Φ : M × S → M'}
    (hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E') n Φ) (hn : finrank ℝ E + 1 ≤ n)
    {O : Set M} (hO : IsOpen O)
    (hsurj : ∀ x ∈ O, ∀ s, Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ (x, s)) s)) {a : M} {b : M'}
    (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ a = 0) (hb : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ b = 0) :
    IsNullSet IS {s | ∃ y ∈ O,
      y ∈ hX₀.flow.unstableSet a ∩ (fun x ↦ Φ (x, s)) ⁻¹' hX₁.flow.stableSet b ∧
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, s)) y).toLinearMap : E →ₗ[ℝ] E') :
            Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ (y, s))) ≠ ⊤} := by
  obtain ⟨La, -, ιa, hιa, hra, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf₀ ha
  obtain ⟨Lb, -, ιb, hιb, hrb, -, -⟩ := hX₁.exists_isSmoothEmbedding_stableSet hb
  have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hn1 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by simp) hn).ne'
  have : IsManifold 𝓘(ℝ, E') n M' := IsManifold.of_le hle
  -- The family `F (u, s) = Φ (ι_a u, s)` on `U × S`, for the open set `U = ι_a⁻¹ O` of `La`.
  let U : TopologicalSpace.Opens La := ⟨ιa ⁻¹' O, hO.preimage hιa.contMDiff.continuous⟩
  have hj : ContMDiff 𝓘(ℝ, La) 𝓘(ℝ, E) ∞ fun u : U ↦ ιa u :=
    hιa.contMDiff.comp contMDiff_subtypeVal
  have hF : ContMDiff (𝓘(ℝ, La).prod IS) 𝓘(ℝ, E') n fun p : U × S ↦ Φ (ιa p.1, p.2) :=
    hΦ.comp ((hj.of_le hle).prodMap contMDiff_id)
  -- The derivative of `F (u, ·)` is that of `Φ (ι_a u, ·)`, which is onto, so `F` is a submersion.
  have hFsurj (p : U × S) : (mfderiv (𝓘(ℝ, La).prod IS) 𝓘(ℝ, E')
      (fun p : U × S ↦ Φ (ιa p.1, p.2)) p).range = ⊤ := by
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj (ιa p.1) p.1.property p.2 v
    have h := mfderiv_comp p.2 ((hF p).mdifferentiableAt hn1)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    simp only [Function.comp_def, id_eq, mfderiv_prod_right] at h
    exact h ▸ ⟨_, rfl⟩
  have hk : ((finrank ℝ La + finrank ℝ Lb - finrank ℝ E' + 1 : ℕ) : ℕ∞ω) ≤ n := by
    have h₁ := Submodule.finrank_le La
    have h₂ := Submodule.finrank_le Lb
    refine le_trans ?_ (show ((finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ n by exact_mod_cast hn)
    exact_mod_cast (by omega : finrank ℝ La + finrank ℝ Lb - finrank ℝ E' + 1 ≤ finrank ℝ E + 1)
  refine (hF.isNullSet_setOf_exists_not_transverse (hιb.contMDiff.of_le hle)
    hιb.isEmbedding hk fun p _ ↦ by rw [hFsurj, top_sup_eq]).mono ?_
  rintro s ⟨y, hyO, ⟨hya, hyb⟩, hne⟩
  obtain ⟨u, rfl⟩ : y ∈ range ιa := hra ▸ hya
  obtain ⟨z, hz⟩ : Φ (ιa u, s) ∈ range ιb := hrb ▸ hyb
  refine ⟨(⟨u, hyO⟩, z), hz.symm, fun htop ↦
    hne (eq_top_iff.2 (htop.symm.le.trans (sup_le_sup ?_ ?_)))⟩
  · -- The slice `Φ (·, s) ∘ ι_a` has derivative `dΦ (·, s) ∘ dι_a`, whose range lies in the image
    -- of the tangent space of `W^u_{X₀}(a)`.
    have hcomp := mfderiv_comp (⟨u, hyO⟩ : U)
      (((hΦ.comp (contMDiff_id.prodMk (contMDiff_const (c := s)))) (ιa u)).mdifferentiableAt hn1)
      ((hj ⟨u, hyO⟩).mdifferentiableAt (by simp))
    simp only [Function.comp_def, id_eq] at hcomp
    dsimp only
    rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    refine Submodule.map_mono ((((hj ⟨u, hyO⟩).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.range_le_span_mtangentConeAt_range).trans
        (Submodule.span_mono (mtangentConeAt_mono ?_ _)))
    exact range_subset_iff.2 fun v ↦ hra ▸ mem_range_self (v : La)
  · -- The range of `dι_b` lies in the tangent space of `W^s_{X₁}(b)`.
    rintro _ ⟨v, rfl⟩
    have h := ((hιb.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.range_le_span_mtangentConeAt_range ⟨v, rfl⟩
    rw [hrb, hz] at h
    exact h

/-- **Almost every map in a family submersive over an open set is Morse–Smale there.** Let `f₀` and
`f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted
pseudo-gradients `X₀` and `X₁`, and let `Φ : M × S → M'` be a `C^n` family of maps over a
boundaryless finite-dimensional manifold `S`, with `n ≥ dim M + 1`, whose derivative in the
parameter is onto at every point of an open set `O` of `M`. Then the parameters `s` for which
`Φ (·, s)` fails the Morse–Smale condition at some point of `O` form a null set of `S`. -/
theorem isNullSet_setOf_exists_mem_sup_ne_top (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {Φ : M × S → M'} (hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E') n Φ) (hn : finrank ℝ E + 1 ≤ n)
    {O : Set M} (hO : IsOpen O)
    (hsurj : ∀ x ∈ O, ∀ s, Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ (x, s)) s)) :
    IsNullSet IS {s | ∃ a b, ∃ y ∈ O,
      y ∈ hX₀.flow.unstableSet a ∩ (fun x ↦ Φ (x, s)) ⁻¹' hX₁.flow.stableSet b ∧
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, s)) y).toLinearMap : E →ₗ[ℝ] E') :
            Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ (y, s))) ≠ ⊤} := by
  -- A failure of the condition happens at a pair of critical points, of which there are finitely
  -- many.
  refine (IsNullSet.biUnion (hf₀.finite_setOf_mfderiv_eq_zero.prod
    hf₁.finite_setOf_mfderiv_eq_zero).countable fun p hp ↦
      isNullSet_setOf_exists_mem_sup_ne_top_of_mfderiv_eq_zero hX₀ hX₁ hf₀ hΦ hn hO hsurj
        hp.1 hp.2).mono ?_
  rintro s ⟨a, b, y, hyO, hy, hne⟩
  exact mem_biUnion (x := (a, b))
    ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1, hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2⟩
    ⟨y, hyO, hy, hne⟩

/-- **Almost every map in a submersive family is Morse–Smale.** Let `f₀` and `f₁` be Morse
functions on compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `X₀` and
`X₁`, and let `Φ : M × S → M'` be a `C^n` family of maps over a boundaryless finite-dimensional
manifold `S`, with `n ≥ dim M + 1`, whose derivative in the parameter is onto at every point. Then
the parameters `s` for which `Φ (·, s)` is not a Morse–Smale map for `(X₀, X₁)` form a null set
of `S`. -/
theorem isNullSet_setOf_not_isMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {Φ : M × S → M'} (hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E') n Φ) (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ (x, s)) s)) :
    IsNullSet IS {s | ¬ IsMorseSmaleMap hX₀ hX₁ fun x ↦ Φ (x, s)} := by
  refine (isNullSet_setOf_exists_mem_sup_ne_top hX₀ hX₁ hf₀ hf₁ hΦ hn isOpen_univ
    fun x _ ↦ hsurj x).mono fun s hs ↦ ?_
  simp only [mem_ofPred_eq, isMorseSmaleMap_iff, not_forall] at hs
  obtain ⟨a, b, y, hy, hne⟩ := hs
  exact ⟨a, b, y, mem_univ y, hy, hne⟩

/-- **Almost every diffeomorphism in a submersive family gives a Morse–Smale pair.** Let `f₀` and
`g` be Morse functions on compact boundaryless manifolds `M` and `N` modelled on `E`, with adapted
pseudo-gradients `X₀` and `Y`, and let `Ψ s : M → N` be a family of diffeomorphisms over a
boundaryless finite-dimensional manifold `S`, of class `C^n` jointly in `(x, s)` with
`n ≥ dim M + 1`, whose derivative in the parameter is onto at every point. Then the parameters `s`
for which `(X₀, (Ψ s)^* Y)` is not a Morse–Smale pair form a null set of `S`. -/
theorem isNullSet_setOf_not_isMorseSmalePair_mpullback {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hY : IsAdaptedPseudoGradient g Y) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g)
    {Ψ : S → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N}
    (hΨ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ p.2 p.1)
    (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ s x) s)) :
    IsNullSet IS {s | ¬ IsMorseSmalePair hX₀ (hY.mpullback (Ψ s))} := by
  refine (isNullSet_setOf_not_isMorseSmaleMap hX₀ hY hf₀ hg hΨ hn hsurj).mono fun s hs ↦ ?_
  rw [mem_ofPred_eq, ← isMorseSmaleMap_diffeomorph_iff] at hs
  exact hs

/-- **Almost every constant map is Morse–Smale.** Let `f₀` and `f₁` be Morse functions on compact
boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `X₀` and `X₁`. Then the points
`b` of `M'` for which the constant map `M → M'` at `b` is not a Morse–Smale map for `(X₀, X₁)` form
a null set of `M'`. For `M` a point this is the inclusion of the point `b`, so for almost every
basepoint its inclusion carries the Morse data of a direct and an Umkehr map. -/
theorem isNullSet_setOf_not_isMorseSmaleMap_const [MeasurableSpace E'] [BorelSpace E']
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) :
    IsNullSet 𝓘(ℝ, E') {b : M' | ¬ IsMorseSmaleMap hX₀ hX₁ fun _ : M ↦ b} :=
  -- The constant maps form the family `(x, b) ↦ b`, whose derivative in `b` is the identity.
  isNullSet_setOf_not_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁ (Φ := Prod.snd) (n := ⊤) contMDiff_snd
    le_top fun _ b ↦ by
      rw [← Function.id_def, mfderiv_id]
      exact surjective_id

end IsAdaptedPseudoGradient

end TauCeti
