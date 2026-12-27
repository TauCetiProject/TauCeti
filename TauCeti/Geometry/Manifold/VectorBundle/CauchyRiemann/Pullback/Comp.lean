/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Topology.VectorBundle.FiberCast
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Pullback

/-!
# Functoriality of the pullback of Cauchy–Riemann operators

Let `D` be a real Cauchy–Riemann operator on `V → N`, and let `φ : M → N` and `a : L → M` be smooth
pseudoholomorphic maps. The fibre of the pullback of `V` along `φ ∘ a` at `x` is `V (φ (a x))`, so a
section `σ` of `φ*V` gives the section `σ ∘ a` of `(φ ∘ a)*V`, and

`((φ ∘ a)*D) (σ ∘ a) = ((φ*D) σ) ∘ da`

(`TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_comp_apply`). For sections `σ`
pulled back from `V` this is the defining property of the pullback operators; the statement is
about all sections of `φ*V`.

If `a : M → M` satisfies `φ ∘ a = φ`, for instance if `a` is a deck transformation of a branched
cover `φ`, the operator `φ*D` therefore commutes with `a`. In this form the fibres of `φ*V` over
`a x` and `x` are identified by the equality `φ (a x) = φ x`
(`TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_fiberCast_apply`).

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_comp_apply`: functoriality.
* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_fiberCast_apply`:
  functoriality for a map with the same values as the composite.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E E' E'' H H' H'' L M N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace L] [ChartedSpace H'' L]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, TopologicalSpace (V y)]
  [FiberBundle F V] [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, ContinuousSMul ℂ (V y)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {i : SmoothAlmostComplexStructure K L} {j : SmoothAlmostComplexStructure I M}
  {j' : SmoothAlmostComplexStructure J N} {φ : C^∞⟮I, M; J, N⟯} {a : C^∞⟮K, L; I, M⟯}
  {D : (Π y : N, V y) → Π y : N, TangentSpace J y →L[ℝ] V y}

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

/-- **The pullback of real Cauchy–Riemann operators is functorial**:
`((φ ∘ a)*D) (σ ∘ a) = ((φ*D) σ) ∘ da` at `x`, for pseudoholomorphic maps `φ` and `a` and every
section `σ` of `φ*V` differentiable at `a x`. -/
theorem cauchyRiemannOperatorPullback_comp_apply (hD : IsRealCauchyRiemannOperator F j' D)
    (hφ : IsPseudoholomorphic j j' φ) (ha : IsPseudoholomorphic i j a)
    {σ : Π x, ((φ : M → N) *ᵖ V) x} {x : L}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) z (σ z)) (a x))
    (v : TangentSpace K x) :
    cauchyRiemannOperatorPullback F i (φ.comp a) D (fun y ↦ σ (a y)) x v =
      cauchyRiemannOperatorPullback F j φ D σ (a x) (mfderiv K I a x v) := by
  let b := finBasis ℝ F
  let e := trivializationAt F V (φ (a x))
  have hx : a x ∈ (e.pullback φ).baseSet := mem_baseSet_trivializationAt F ((φ : M → N) *ᵖ V) (a x)
  have hφa : IsPseudoholomorphic i j' (φ.comp a) := hφ.comp ha
  -- Expand `σ` near `a x` in the frame pulled back from the preferred frame of `V`.
  let c (k : Fin (finrank ℝ F)) (y : M) : ℝ :=
    (e.pullback φ).localFrameCoeff (V := (φ : M → N) *ᵖ V) I b k y (σ y)
  have hc (k) (_ : k ∈ Finset.univ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (c k) (a x) :=
    mdifferentiableAt_localFrameCoeff b hx hσ k
  have hs (k) (_ : k ∈ Finset.univ) : MDifferentiableAt J (J.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (e.localFrame b k y)) (φ (a x)) :=
    (contMDiffAt_localFrame_of_mem 1 e b k
      (mem_baseSet_trivializationAt F V (φ (a x)))).mdifferentiableAt one_ne_zero
  have hexp : ∀ᶠ y in 𝓝 (a x), σ y = ∑ k, c k y • sectionPullback φ (e.localFrame b k) y := by
    filter_upwards [(e.pullback φ).eventually_eq_localFrame_sum_coeff_smul (I := I) b hx (s := σ)]
      with y hy
    refine hy.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [← e.localFrame_pullback_eq_sectionPullback]
  have hexp' : ∀ᶠ y in 𝓝 x, (σ (a y) : ((φ.comp a : L → N) *ᵖ V) y) =
      ∑ k, (c k ∘ a) y • sectionPullback (φ.comp a) (e.localFrame b k) y :=
    (a.contMDiff.continuous.continuousAt.eventually hexp).mono fun y hy ↦ by
      -- The fibres of `(φ ∘ a)*V` at `y` and of `φ*V` at `a y` are both `V (φ (a y))`.
      exact hy.trans (Finset.sum_congr rfl fun k _ ↦ congrArg (fun w : V (φ (a y)) ↦ c k (a y) • w)
        ((sectionPullback_apply φ _ (a y)).trans (sectionPullback_apply (φ.comp a) _ y).symm))
  have hL := hD.cauchyRiemannOperatorPullback_eq_sum hφa Finset.univ (g := fun k ↦ c k ∘ a)
    (s := fun k ↦ e.localFrame b k) (σ := fun y ↦ σ (a y))
    (fun k hk ↦ (hc k hk).comp x (a.contMDiff.mdifferentiableAt (by simp))) hs hexp'
  have hR := hD.cauchyRiemannOperatorPullback_eq_sum hφ Finset.univ hc hs hexp
  have hR' := congrArg (fun T ↦ T (mfderiv K I a x v)) hR
  rw [sum_apply] at hR'
  -- Compare the summands, in the fibre `V (φ (a x))`.
  refine (congrArg (fun T ↦ T v) hL).trans ((sum_apply Finset.univ _ v).trans
    (Eq.trans (b := (∑ k, (c k (a x) • formPullback I J φ (D (e.localFrame b k)) (a x) +
      j.dbarSMulRight (V := (φ : M → N) *ᵖ V) (c k) (sectionPullback φ (e.localFrame b k)) (a x))
        (mfderiv K I a x v) : V (φ (a x)))) ?_ hR'.symm))
  refine Finset.sum_congr (M := V (φ (a x))) rfl fun k hk ↦ ?_
  have h₁ : formPullback K J (φ.comp a) (D (e.localFrame b k)) x v =
      formPullback I J φ (D (e.localFrame b k)) (a x) (mfderiv K I a x v) := by
    refine (formPullback_apply _ x v).trans
      (Eq.trans ?_ (formPullback_apply (D (e.localFrame b k)) (a x) _).symm)
    exact congrArg (D (e.localFrame b k) (φ (a x))) (congrArg (fun T ↦ T v)
      (mfderiv_comp x (φ.contMDiff.mdifferentiableAt (by simp))
        (a.contMDiff.mdifferentiableAt (by simp))))
  have h₂ := congrArg (fun T ↦ T v) (formPullback_dbarSMulRight (V := (φ : M → N) *ᵖ V)
    (ha.isPseudoholomorphicAt x) (c k) (sectionPullback φ (e.localFrame b k)) (hc k hk))
  have hsec : sectionPullback (φ.comp a) (e.localFrame b k) =
      fun y ↦ (sectionPullback φ (e.localFrame b k) (a y) : ((φ.comp a : L → N) *ᵖ V) y) :=
    funext fun y ↦
      (sectionPullback_apply (φ.comp a) _ y).trans (sectionPullback_apply φ _ (a y)).symm
  exact congrArg₂ (fun s t : V (φ (a x)) ↦ s + t)
    (congrArg (fun w : V (φ (a x)) ↦ c k (a x) • w) h₁)
    ((congrArg (fun t : Π y, ((φ.comp a : L → N) *ᵖ V) y ↦
      i.dbarSMulRight (c k ∘ a) t x v) hsec).trans (h₂.symm.trans (formPullback_apply _ x v)))

/-- **Functoriality of the pullback, for a map with the values of the composite.** If
`φ (a x) = φ' x` for all `x`, then the pullback operators along `φ'` and `φ` correspond under `a`,
after identifying the fibres of `V` over the equal points `φ (a x)` and `φ' x`. For `L = M` and
`φ' = φ`, this says that `φ*D` commutes with a pseudoholomorphic self-map `a` of `M` with
`φ ∘ a = φ`, such as a deck transformation of a branched cover. -/
theorem cauchyRiemannOperatorPullback_fiberCast_apply {φ' : C^∞⟮K, L; J, N⟯}
    (hD : IsRealCauchyRiemannOperator F j' D) (hφ : IsPseudoholomorphic j j' φ)
    (ha : IsPseudoholomorphic i j a) (h : ∀ x, φ (a x) = φ' x)
    {σ : Π x, ((φ : M → N) *ᵖ V) x} {x : L}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) z (σ z)) (a x))
    (v : TangentSpace K x) :
    cauchyRiemannOperatorPullback F i φ' D
        (fun y ↦ (fiberCast (R := ℂ) (E := V) (h y) (σ (a y)) : ((φ' : L → N) *ᵖ V) y)) x v =
      fiberCast (R := ℂ) (E := V) (h x)
        (cauchyRiemannOperatorPullback F j φ D σ (a x) (mfderiv K I a x v)) := by
  obtain rfl : φ' = φ.comp a := ContMDiffMap.ext fun x ↦ (h x).symm
  have hid (y : L) (w : V (φ (a y))) : fiberCast (R := ℂ) (E := V) (h y) w = w :=
    -- `(φ.comp a) y` is `φ (a y)` by definition, so the transport is along a reflexive equality.
    (fiberCast_apply (R := ℂ) (E := V) (h y) w).trans rfl
  exact (congrArg (fun s : Π y, ((φ.comp a : L → N) *ᵖ V) y ↦
    cauchyRiemannOperatorPullback F i (φ.comp a) D s x v) (funext fun y ↦ hid y (σ (a y)))).trans
      ((hD.cauchyRiemannOperatorPullback_comp_apply hφ ha hσ v).trans (hid x _).symm)

end IsRealCauchyRiemannOperator

end TauCeti
