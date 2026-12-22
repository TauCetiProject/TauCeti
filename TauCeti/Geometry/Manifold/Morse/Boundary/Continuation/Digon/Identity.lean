/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Digon.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair

/-!
# Homotopic continuations induce the same map on mod-two Morse homology

Let `V λ` be a family of continuation fields on `M × ℝ` at rate `C > 0` from a Morse–Smale
pseudo-gradient `X₀` adapted to a Morse function `f₀` to a Morse–Smale pseudo-gradient `X₁`
adapted to a Morse function `f₁`, on a compact boundaryless manifold `M`
(`TauCeti.IsContinuationFamily`), jointly smooth in the parameter and the point. Suppose that the
family is transverse (`TauCeti.IsTransverseContinuationFamily`), and that so are its two edges, the
continuations along `V 0` and `V 1` (`TauCeti.IsTransverseContinuation`). This file proves the
digon identity `∂₁ ∘ K + K ∘ ∂₀ = F⁰ + F¹` for the mod-two digon homotopy
`K = TauCeti.morseDegreeOneMap f₀ hf₁ (morseDigonSlice V)` and the continuation maps `F⁰` and `F¹`
along `V 0` and `V 1`
(`TauCeti.IsTransverseContinuationFamily.morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add`).
So `TauCeti.morseDigonHomotopy` is a chain homotopy between the two continuation morphisms, and
they induce the same map on mod-two Morse homology
(`TauCeti.IsTransverseContinuationFamily.homologyMap_morseContinuationHom_eq`).

The proof puts together two results. For all sufficiently negative `a` and sufficiently positive
`b`, with `Φ λ = φ^λ_{a, b}` the transition maps of the slab, of inverses `Ψ λ = φ^λ_{b, a}`:

* the digon identity holds exactly when, between critical points of equal index, the
  configurations of the parametrized intersections `W^u_{X₀}(p) ∩ (Φ λ)⁻¹ (W^s_{X₁}(q))`,
  `λ ∈ [0, 1]`, broken at the source and at the target, together with the points of these
  intersections on the edges `λ = 0` and `λ = 1`, are evenly many in total
  (`eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff`, in the namespace
  `TauCeti.IsContinuationFamily`);
* for a Morse–Smale family `Φ` of smooth maps with smooth inverses and transverse edges, these four
  kinds of ends are the endpoints of the compactified one-dimensional parametrized intersection,
  hence evenly many (`even_ncard_ends_parametrizedPairSlice`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`).

The family `Φ` is Morse–Smale by the transversality of the family of continuations, and its
edges are transverse by that of the two edge continuations: each `Φ λ` is a diffeomorphism, whose
derivative carries the tangent spaces of `(Φ λ)⁻¹ (W^s_{X₁}(q))` into those of `W^s_{X₁}(q)`
(`TauCeti.IsAdaptedPseudoGradient.hasTransverseEdges_of_span_mtangentConeAt_sup_eq_top`).
Transversality of the edges is also what makes `F⁰` and `F¹` chain maps
(`TauCeti.IsTransverseContinuation.morseBoundary_comp_morseContinuationMap`).

## Main results

In the namespace `TauCeti.IsTransverseContinuationFamily`:

* `morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add`: the digon identity for a transverse
  smooth family of continuation fields with transverse edges.
* `homologyMap_morseContinuationHom_eq`: the continuations along its two edges induce the same map
  on mod-two Morse homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2, Lemma 4.2 (homotopic continuations give chain homotopic
  continuation maps, by counting the ends of the one-dimensional moduli spaces of the family).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open CategoryTheory Filter Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsTransverseContinuationFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ}
  {V : ℝ → (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (htr : IsTransverseContinuationFamily C V hX₀ hX₁) (hV : IsContinuationFamily X₀ X₁ C V)
  (hC : 0 < C)
  (hVs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ))) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun w : ℝ × (M × ℝ) ↦ (⟨w.2, V w.1 w.2⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
  (hT₀ : IsTransverseContinuation C (V 0) hX₀ hX₁) (hT₁ : IsTransverseContinuation C (V 1) hX₀ hX₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
include htr hV hC hVs hT₀ hT₁ h₀ h₁ hf₀ hf₁

/-- **The digon identity.** For a transverse family of continuation fields at rate `C > 0`, jointly
smooth in the parameter and the point, between Morse–Smale pseudo-gradients adapted to Morse
functions on a compact boundaryless manifold, whose edge continuations along `V 0` and `V 1` are
transverse, the mod-two digon homotopy `K` satisfies `∂₁ ∘ K + K ∘ ∂₀ = F⁰ + F¹`, for the
continuation maps `F⁰` and `F¹` along `V 0` and `V 1`. So `TauCeti.morseDigonHomotopy` applies. -/
theorem morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add :
    h₁.morseBoundary hf₁ ∘ₗ morseDegreeOneMap f₀ hf₁ (morseDigonSlice V) +
        morseDegreeOneMap f₀ hf₁ (morseDigonSlice V) ∘ₗ h₀.morseBoundary hf₀ =
      morseContinuationMap f₀ hf₁ (V 0) + morseContinuationMap f₀ hf₁ (V 1) := by
  -- The rigid digon trajectories are finitely many.
  have hfin (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (hind : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
      (morseDigonSlice V p q).Finite :=
    hV.finite_morseDigonSlice_of_contMDiff hC h₀ hf₀ h₁ hf₁ (hVs.of_le (by simp)) htr hind.ge
  obtain ⟨a, ha⟩ := ((hV.eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff
    hC (fun l _ ↦ (hVs.apply_param l).of_le (by simp)) h₀ hf₀ h₁ hf₁ hfin).and
      ((isTransverseContinuationFamily_iff.1 htr).and ((isTransverseContinuation_iff.1 hT₀).and
        (isTransverseContinuation_iff.1 hT₁)))).exists
  obtain ⟨b, hiff, htrb, hT₀b, hT₁b⟩ := (ha.1.and (ha.2.1.and (ha.2.2.1.and ha.2.2.2))).exists
  refine hiff.2 fun p q hind ↦ ?_
  -- The transition maps `Φ λ` from `a` to `b` are the diffeomorphisms `D λ`, with inverses the
  -- transition maps `Ψ λ` from `b` to `a`, and both families are jointly smooth.
  set Φ : ℝ → M → M := fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b
  set Ψ : ℝ → M → M := fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) b a
  let D (l : ℝ) := continuationTransition C (hVs.apply_param l) a b
  have hDΦ (l : ℝ) : ⇑(D l) = Φ l := coe_continuationTransition _ a b
  have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry Φ) :=
    contMDiff_uncurry_timeDependentFlowOf_continuationSpaceField (n := ⊤) le_top hVs a b
  have hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) :=
    contMDiff_uncurry_timeDependentFlowOf_continuationSpaceField (n := ⊤) le_top hVs b a
  have hΨΦ (l : ℝ) (y : M) : Ψ l (Φ l y) = y := by
    simpa [D] using (D l).symm_apply_apply y
  have hΦΨ (l : ℝ) (w : M) : Φ l (Ψ l w) = w := by
    simpa [D] using (D l).apply_symm_apply w
  -- The edges are transverse, since the edge continuations are.
  have hedge : hX₀.HasTransverseEdges hX₁ Φ := by
    refine IsAdaptedPseudoGradient.hasTransverseEdges_of_span_mtangentConeAt_sup_eq_top
      (fun _ _ ↦ hΦ.mdifferentiableAt (by simp)) (fun z _ ↦ ?_) ?_
    · obtain ⟨e, he⟩ := (D z.1).isInvertible_mfderiv (x := z.2) (by simp)
      rw [hDΦ] at he
      rw [← he]
      exact e.surjective
    · rintro l (rfl | rfl)
      exacts [hT₀b, hT₁b]
  have hslice : morseDigonTransitionSlice C V hX₀ hX₁ a b = hX₀.parametrizedPairSlice hX₁ Φ :=
    funext₂ fun _ _ ↦ morseDigonTransitionSlice_eq_parametrizedPairSlice
  rw [hslice]
  exact htrb.even_ncard_ends_parametrizedPairSlice h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge p q hind

/-- **Homotopic continuations induce the same map on mod-two Morse homology.** For a transverse
family of continuation fields at rate `C > 0`, jointly smooth in the parameter and the point,
between Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless
manifold, whose edge continuations along `V 0` and `V 1` are transverse, the continuation morphisms
along `V 0` and `V 1` induce the same map on mod-two Morse homology in every degree: the digon
homotopy is a chain homotopy between them. -/
theorem homologyMap_morseContinuationHom_eq (n : ℕ) :
    HomologicalComplex.homologyMap (morseContinuationHom h₀ hf₀ h₁ hf₁
        (hT₀.morseBoundary_comp_morseContinuationMap
          (hV.isContinuationField (left_mem_Icc.2 zero_le_one)) hC (hVs.apply_param 0) h₀ h₁
          hf₀ hf₁)) n =
      HomologicalComplex.homologyMap (morseContinuationHom h₀ hf₀ h₁ hf₁
        (hT₁.morseBoundary_comp_morseContinuationMap
          (hV.isContinuationField (right_mem_Icc.2 zero_le_one)) hC (hVs.apply_param 1) h₀ h₁
          hf₀ hf₁)) n :=
  (morseDigonHomotopy h₀ hf₀ h₁ hf₁ _
    (htr.morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add hV hC hVs hT₀ hT₁ h₀ h₁ hf₀
      hf₁)).homologyMap_eq n

end IsTransverseContinuationFamily

end TauCeti
