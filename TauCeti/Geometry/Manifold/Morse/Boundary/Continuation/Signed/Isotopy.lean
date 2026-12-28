/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Digon
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Generic

/-!
# Isotopic continuations agree on Morse homology

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them, and orientation data `𝔬₀` and `𝔬₁`. A diffeomorphism
`Θ` of `M` for which `(X₀, Θ^* X₁)` is a Morse–Smale pair has an integral continuation morphism
`Θ_*` between the Morse complexes, with coefficients in any ring
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationHom`). This file shows that, up to chain
homotopy, `Θ_*` only depends on the smooth isotopy class of `Θ`.

**The argument.** Let `H λ` be a smooth family of diffeomorphisms of `M` such that the pairs
`(X₀, (H 0)^* X₁)` and `(X₀, (H 1)^* X₁)` are Morse–Smale. The pairs `(X₀, (H λ)^* X₁)` in between
need not be, and the family need not be transverse as a one-parameter family either. But there is a
smooth family of diffeomorphisms `S λ`, the identity for `λ = 0` and `λ = 1`, such that
`λ ↦ S λ ∘ H λ` is a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.exists_diffeomorph_isParametrizedMorseSmalePair`). It has the same
ends as `H`, and the signed count of its rigid parametrized intersections is a chain homotopy from
`(H 0)_*` to `(H 1)_*`
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.signedDigonHomotopy`).

**Continuation fields.** The transition diffeomorphisms of a smooth field on `M × ℝ` are time maps
of a time-dependent flow, so they are all isotopic to the identity, and hence to each other. So the
integral continuation morphisms along two transverse continuation fields `V` and `V'` from `X₀` to
`X₁`, possibly at different rates, are chain homotopic, and so are the mod-two continuation
morphisms of `V` and `V'`. No path of continuation fields between `V` and `V'` has to be given, and
no transversality is assumed beyond that of `V` and `V'` themselves. The map induced on Morse
homology therefore only depends on `(f₀, X₀)` and `(f₁, X₁)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `nonempty_homotopy_signedContinuationHom_of_contMDiff`: the continuation morphisms along the two
  ends of a smooth family of diffeomorphisms are chain homotopic.
* `homologyMap_signedContinuationHom_eq_of_contMDiff`: they induce the same map on Morse homology
  with coefficients in any ring.
* `nonempty_homotopy_signedContinuationHom_trans_final`: the continuation morphisms along `Θ` and
  along `Θ` followed by the final map of a diffeotopy are chain homotopic.
* `nonempty_homotopy_signedContinuationHom_final_id`: the continuation morphism of `(f, X)` along
  a diffeomorphism isotopic to the identity is chain homotopic to the identity.
* `nonempty_homotopy_signedContinuationHom_continuationTransition`: the continuation morphisms
  along transition diffeomorphisms of any two smooth fields are chain homotopic.

In the namespace `TauCeti.IsTransverseContinuation`:

* `eventually_nonempty_homotopy_signedContinuationHom`: the integral continuation morphisms of two
  transverse continuations are chain homotopic.
* `nonempty_homotopy_morseContinuationHom`, `homologyMap_morseContinuationHom_eq`: the mod-two
  continuation morphisms of two transverse continuations are chain homotopic, and induce the same
  map on mod-two Morse homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (the continuation map on homology does not depend on the
  generic path).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3, §3.4 (the homology of the Morse complex depends neither on the function nor on the
  pseudo-gradient).
-/

public section

open CategoryTheory Filter Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Θ₀ Θ₁ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-! ### Isotopic diffeomorphisms -/

section Isotopy

variable (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (R : Type*) [Ring R]

/-- **The continuation morphisms along the ends of a smooth family are chain homotopic.** Let `X₀`
and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless
manifold `M`, and `H λ` a smooth family of diffeomorphisms of `M` from `Θ₀ = H 0` to `Θ₁ = H 1`. If
the pairs `(X₀, Θ₀^* X₁)` and `(X₀, Θ₁^* X₁)` are Morse–Smale, then the integral continuation
morphisms along `Θ₀` and `Θ₁`, with coefficients in any ring, are chain homotopic. Nothing is
assumed on the diffeomorphisms `H λ` for `0 < λ < 1`. -/
theorem nonempty_homotopy_signedContinuationHom_of_contMDiff
    {H : ℝ → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M ↦ H p.1 p.2)
    (hH0 : H 0 = Θ₀) (hH1 : H 1 = Θ₁) (hΘ₀ : IsMorseSmalePair hX₀ (hX₁.mpullback Θ₀))
    (hΘ₁ : IsMorseSmalePair hX₀ (hX₁.mpullback Θ₁)) :
    Nonempty (Homotopy
      (signedContinuationHom h₀ h₁
        (hΘ₀.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R)))
      (signedContinuationHom h₀ h₁
        (hΘ₁.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R)))) := by
  subst hH0 hH1
  obtain ⟨G, hG, hG0, hG1, hpair, hedge⟩ :=
    exists_diffeomorph_isParametrizedMorseSmalePair hf₀ hf₁ hH hΘ₀ hΘ₁
  exact ⟨hpair.signedDigonHomotopy h₀ h₁ hf₀ hf₁ (Ψ := fun l ↦ (G l).symm) hG
    (Diffeomorph.contMDiff_symm_family hG (by simp)) (fun l ↦ (G l).symm_apply_apply)
    (fun l ↦ (G l).apply_symm_apply) hedge (by rw [hG0]) (by rw [hG1]) 𝔬₀ 𝔬₁⟩

/-- **The ends of a smooth family induce the same map on integral Morse homology.** Under the
hypotheses of `nonempty_homotopy_signedContinuationHom_of_contMDiff`, the integral continuation
morphisms along `Θ₀ = H 0` and `Θ₁ = H 1` induce the same map on Morse homology with coefficients in
`R`, in every degree. -/
theorem homologyMap_signedContinuationHom_eq_of_contMDiff {H : ℝ → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M ↦ H p.1 p.2)
    (hH0 : H 0 = Θ₀) (hH1 : H 1 = Θ₁) (hΘ₀ : IsMorseSmalePair hX₀ (hX₁.mpullback Θ₀))
    (hΘ₁ : IsMorseSmalePair hX₀ (hX₁.mpullback Θ₁)) (n : ℕ) :
    HomologicalComplex.homologyMap
        (signedContinuationHom h₀ h₁
          (hΘ₀.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R))) n =
      HomologicalComplex.homologyMap
        (signedContinuationHom h₀ h₁
          (hΘ₁.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R))) n :=
  let ⟨K⟩ := nonempty_homotopy_signedContinuationHom_of_contMDiff h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R hH hH0
    hH1 hΘ₀ hΘ₁
  K.homologyMap_eq n

/-- **Isotopic diffeomorphisms have chain homotopic continuation morphisms.** Let `X₀` and `X₁` be
Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless manifold `M`,
`Θ` a diffeomorphism of `M` and `Φ` a diffeotopy of `M` with final map `φ`. If the pairs
`(X₀, Θ^* X₁)` and `(X₀, (φ ∘ Θ)^* X₁)` are Morse–Smale, then the integral continuation morphisms
along `Θ` and `φ ∘ Θ`, with coefficients in any ring, are chain homotopic. -/
theorem nonempty_homotopy_signedContinuationHom_trans_final (Φ : Diffeotopy 𝓘(ℝ, E) ∞ M)
    (hΘ₀ : IsMorseSmalePair hX₀ (hX₁.mpullback Θ₀))
    (hΘ₁ : IsMorseSmalePair hX₀ (hX₁.mpullback (Θ₀.trans Φ.final))) :
    Nonempty (Homotopy
      (signedContinuationHom h₀ h₁
        (hΘ₀.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R)))
      (signedContinuationHom h₀ h₁
        (hΘ₁.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R)))) := by
  obtain ⟨ρ, c, hρ0, hρ1, -, hslice, hc, -⟩ := Φ.exists_reparam_timeSlice_eq_comp le_rfl
  have hc0 : Φ.timeSlice (c 0) = Diffeomorph.refl 𝓘(ℝ, E) M ∞ :=
    (hslice 0).symm.trans (Diffeotopy.timeSlice_zero _)
  have hc1 : Φ.timeSlice (c 1) = Φ.final := by
    refine (hslice 1).symm.trans (Diffeomorph.ext fun x ↦ ?_)
    rw [Diffeotopy.timeSlice_apply, Diffeotopy.reparam_apply_of_map_zero _ hρ0, hρ1,
      Diffeotopy.final_apply]
  refine nonempty_homotopy_signedContinuationHom_of_contMDiff h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R
    (H := fun l ↦ Θ₀.trans (Φ.timeSlice (c l))) ?_ ?_ ?_ hΘ₀ hΘ₁
  · exact (hc.comp (contMDiff_fst.prodMk (Θ₀.contMDiff.comp contMDiff_snd))).congr fun p ↦ by simp
  · rw [hc0, Diffeomorph.trans_refl]
  · rw [hc1]

end Isotopy

/-- **A diffeomorphism isotopic to the identity acts as the identity on Morse homology.** Let `X`
be a Morse–Smale pseudo-gradient adapted to a Morse function on a compact boundaryless manifold
`M`, and `φ` the final map of a diffeotopy of `M` such that the pair `(X, φ^* X)` is Morse–Smale.
Then the integral continuation morphism of the Morse complex of `X` along `φ`, with coefficients in
any ring, is chain homotopic to the identity. -/
theorem nonempty_homotopy_signedContinuationHom_final_id {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X) (R : Type*) [Ring R]
    (Φ : Diffeotopy 𝓘(ℝ, E) ∞ M) (hΦ : IsMorseSmalePair hX (hX.mpullback Φ.final)) :
    Nonempty (Homotopy
      (signedContinuationHom h h
        (hΦ.signedMorseBoundary_comp_signedContinuationMap h h hf hf 𝔬 𝔬 (R := R)))
      (𝟙 (h.signedMorseComplex 𝔬 hf R))) := by
  have hrefl : IsMorseSmalePair hX (hX.mpullback (Diffeomorph.refl 𝓘(ℝ, E) M ∞)) :=
    (isMorseSmaleMap_diffeomorph_iff hX _).1 (by
      rw [Diffeomorph.coe_refl]
      exact isMorseSmaleMap_id_iff.2 ((isMorseSmalePair_self_iff hX).2 h))
  have hid := h.signedContinuationHom_eq_id_of_coe_eq_flow hf 𝔬
    (Ψ := Diffeomorph.refl 𝓘(ℝ, E) M ∞) (t := 0)
    (funext fun x ↦ by rw [Diffeomorph.coe_refl, id, hX.flow.map_zero_apply])
    (hrefl.signedMorseBoundary_comp_signedContinuationMap h h hf hf 𝔬 𝔬 (R := R))
  obtain ⟨K⟩ := nonempty_homotopy_signedContinuationHom_trans_final h h hf hf 𝔬 𝔬 R Φ hrefl hΦ
  exact ⟨K.symm.trans (.ofEq hid)⟩

/-! ### Transition diffeomorphisms of continuation fields -/

/-- **The continuation morphisms along the transitions of two fields are chain homotopic.** Let `X₀`
and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless
manifold `M`, and `V` and `V'` smooth vector fields on `M × ℝ`, with rates `C` and `C'`. Let `Θ` be
the transition diffeomorphism of `V` from `a` to `b`, and `Θ'` that of `V'` from `a'` to `b'`. If
the pairs `(X₀, Θ^* X₁)` and `(X₀, Θ'^* X₁)` are Morse–Smale, then the integral continuation
morphisms along `Θ` and `Θ'`, with coefficients in any ring, are chain homotopic. -/
theorem nonempty_homotopy_signedContinuationHom_continuationTransition
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (R : Type*) [Ring R] {C C' : ℝ} {V V' : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
    {hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
      fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ))}
    {hVs' : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
      fun z ↦ (⟨z, V' z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ))} {a b a' b' : ℝ}
    (hΘ : IsMorseSmalePair hX₀ (hX₁.mpullback (continuationTransition C hVs a b)))
    (hΘ' : IsMorseSmalePair hX₀ (hX₁.mpullback (continuationTransition C' hVs' a' b'))) :
    Nonempty (Homotopy
      (signedContinuationHom h₀ h₁
        (hΘ.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R)))
      (signedContinuationHom h₀ h₁
        (hΘ'.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ (R := R)))) := by
  -- Both transition diffeomorphisms are joined to the identity by shrinking the time interval.
  refine nonempty_homotopy_signedContinuationHom_of_contMDiff h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R
    (H := fun l ↦ (continuationTransition C hVs a (a + (1 - l) * (b - a))).trans
      (continuationTransition C' hVs' a' (a' + l * (b' - a')))) ?_ ?_ ?_ hΘ hΘ'
  · have hτ : ContDiff ℝ ∞ fun l : ℝ ↦ a + (1 - l) * (b - a) := by fun_prop
    have hτ' : ContDiff ℝ ∞ fun l : ℝ ↦ a' + l * (b' - a') := by fun_prop
    simp only [Diffeomorph.coe_trans, comp_apply]
    exact (contMDiff_continuationTransition C' hVs').comp
      ((contMDiff_const.prodMk (hτ'.contMDiff.comp contMDiff_fst)).prodMk
        ((contMDiff_continuationTransition C hVs).comp
          ((contMDiff_const.prodMk (hτ.contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)))
  · exact Diffeomorph.ext fun x ↦ by simp
  · exact Diffeomorph.ext fun x ↦ by simp

end IsAdaptedPseudoGradient

/-! ### Independence of the continuation field -/

namespace IsTransverseContinuation

variable {C C' : ℝ} {V V' : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (hT : IsTransverseContinuation C V hX₀ hX₁) (hT' : IsTransverseContinuation C' V' hX₀ hX₁)
  (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
  (hVs' : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun z ↦ (⟨z, V' z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁)

include hT hT' in
/-- **The integral continuation morphism does not depend on the transverse field, up to chain
homotopy.** Let `V` and `V'` be smooth fields on `M × ℝ` whose continuations, at the rates `C` and
`C'`, are transverse between the Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to Morse
functions. For all sufficiently negative `a` and sufficiently positive `b`, the integral
continuation morphisms along the transition diffeomorphisms of `V` and of `V'` from `a` to `b`,
with coefficients in any ring, are chain homotopic. -/
theorem eventually_nonempty_homotopy_signedContinuationHom (𝔬₀ : MorseOrientation f₀ X₀)
    (𝔬₁ : MorseOrientation f₁ X₁) (R : Type*) [Ring R] :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      ∀ (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
            hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R =
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R ∘ₗ
            hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
        (hcomm' : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
            hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C' hVs' a b) hf₁ R =
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C' hVs' a b) hf₁ R ∘ₗ
            hX₀.signedMorseBoundary 𝔬₀ hf₀ R),
        Nonempty (Homotopy (IsAdaptedPseudoGradient.signedContinuationHom h₀ h₁ hcomm)
          (IsAdaptedPseudoGradient.signedContinuationHom h₀ h₁ hcomm')) := by
  filter_upwards [(isTransverseContinuation_iff_eventually_isMorseSmalePair hVs).1 hT,
    (isTransverseContinuation_iff_eventually_isMorseSmalePair hVs').1 hT'] with a ha ha'
  filter_upwards [ha, ha'] with b hb hb' _ _
  exact IsAdaptedPseudoGradient.nonempty_homotopy_signedContinuationHom_continuationTransition
    h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R hb hb'

variable (hV : IsContinuationField X₀ X₁ C V) (hV' : IsContinuationField X₀ X₁ C' V')
  (hC : 0 < C) (hC' : 0 < C')

/-- **The mod-two continuation morphism does not depend on the transverse continuation field, up to
chain homotopy.** Let `V` and `V'` be transverse smooth continuation fields, at rates `C > 0` and
`C' > 0`, between the Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to Morse functions on a
compact boundaryless manifold. Then the mod-two continuation morphisms along `V` and `V'` are
chain homotopic: they are the reductions modulo two of integral ones. -/
theorem nonempty_homotopy_morseContinuationHom :
    Nonempty (Homotopy
      (morseContinuationHom h₀ hf₀ h₁ hf₁
        (hT.morseBoundary_comp_morseContinuationMap hV hC hVs h₀ h₁ hf₀ hf₁))
      (morseContinuationHom h₀ hf₀ h₁ hf₁
        (hT'.morseBoundary_comp_morseContinuationMap hV' hC' hVs' h₀ h₁ hf₀ hf₁))) := by
  obtain ⟨𝔬₀⟩ := hX₀.nonempty_morseOrientation
  obtain ⟨𝔬₁⟩ := hX₁.nonempty_morseOrientation
  obtain ⟨a, ha⟩ := ((hT.eventually_nonempty_homotopy_signedContinuationHom hT' hVs hVs' h₀ h₁ hf₀
    hf₁ 𝔬₀ 𝔬₁ ℤ).and
      (((hT.eventually_signedMorseBoundary_comp_signedContinuationMap hVs h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ ℤ).and
        (hT'.eventually_signedMorseBoundary_comp_signedContinuationMap hVs' h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁
          ℤ)).and
      ((hT.eventually_signedContinuationHom_zmod_two hV hC hVs h₀ h₁ hf₀ hf₁ (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
        (hT.morseBoundary_comp_morseContinuationMap hV hC hVs h₀ h₁ hf₀ hf₁)).and
          (hT'.eventually_signedContinuationHom_zmod_two hV' hC' hVs' h₀ h₁ hf₀ hf₁ (𝔬₀ := 𝔬₀)
            (𝔬₁ := 𝔬₁)
            (hT'.morseBoundary_comp_morseContinuationMap hV' hC' hVs' h₀ h₁ hf₀ hf₁))))).exists
  obtain ⟨b, hK, ⟨hc, hc'⟩, hr, hr'⟩ :=
    (ha.1.and ((ha.2.1.1.and ha.2.1.2).and (ha.2.2.1.and ha.2.2.2))).exists
  obtain ⟨K⟩ := hK hc hc'
  -- Reduce the integral homotopy modulo two and transport it along the reductions of the complexes.
  let i₀ := h₀.signedMorseComplexBaseChangeIsoMorseComplex 𝔬₀ hf₀
  let i₁ := h₁.signedMorseComplexBaseChangeIsoMorseComplex 𝔬₁ hf₁
  exact ⟨((Homotopy.ofEq (i₀.inv_comp_eq.2 (hr hc)).symm).trans
    ((((ModuleCat.extendScalars (algebraMap ℤ (ZMod 2))).mapHomotopy K).compRight i₁.hom).compLeft
      i₀.inv)).trans (.ofEq (i₀.inv_comp_eq.2 (hr' hc')))⟩

/-- **The continuation map on mod-two Morse homology does not depend on the transverse continuation
field.** Two transverse smooth continuation fields `V` and `V'`, at rates `C > 0` and `C' > 0`,
between the Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to Morse functions on a compact
boundaryless manifold, induce the same map from the mod-two Morse homology of `(f₀, X₀)` to that of
`(f₁, X₁)`, in every degree. -/
theorem homologyMap_morseContinuationHom_eq (n : ℕ) :
    HomologicalComplex.homologyMap (morseContinuationHom h₀ hf₀ h₁ hf₁
        (hT.morseBoundary_comp_morseContinuationMap hV hC hVs h₀ h₁ hf₀ hf₁)) n =
      HomologicalComplex.homologyMap (morseContinuationHom h₀ hf₀ h₁ hf₁
        (hT'.morseBoundary_comp_morseContinuationMap hV' hC' hVs' h₀ h₁ hf₀ hf₁)) n :=
  let ⟨K⟩ := hT.nonempty_homotopy_morseContinuationHom hT' hVs hVs' h₀ h₁ hf₀ hf₁ hV hV' hC hC'
  K.homologyMap_eq n

end IsTransverseContinuation

end TauCeti
