/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Ordered compositions of flows

Let `v₀, …, v_(k-1)` be vector fields on a manifold `M`, with flows `ψ^(v i)`. For times
`s = (s₀, …, s_(k-1))` the **ordered flow**

`orderedFlowOf v s = ψ^(v 0)_(s 0) ∘ ψ^(v 1)_(s 1) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))`

(`TauCeti.orderedFlowOf`) runs the last field first. When every field is complete and `C^n`,
`1 ≤ n`, it is jointly `C^n` in the times and the point
(`TauCeti.contMDiff_orderedFlowOf_uncurry`), and all times zero give the identity
(`TauCeti.orderedFlowOf_zero`). Running the fields in the reverse order for the negated times,
`ψ^(v (k-1))_(-s (k-1)) ∘ ⋯ ∘ ψ^(v 0)_(-s 0)`, inverts the ordered flow
(`TauCeti.orderedFlowOf_rev_neg_orderedFlowOf`, `TauCeti.orderedFlowOf_orderedFlowOf_rev_neg`), so
the ordered flows of complete smooth fields are diffeomorphisms
(`TauCeti.orderedFlowDiffeomorph`) depending smoothly on the times, with inverses depending
smoothly on the times as well. An ordered flow of `C¹` fields fixes every
point at which all the fields vanish (`TauCeti.orderedFlowOf_eq_self_of_forall_eq_zero`), so
ordered flows of fields vanishing outside a set `L` are the identity outside `L`.

At the times zero, the derivative of `s ↦ orderedFlowOf v s x` sends `τ` to `∑ i, τ i • v i x`
(`TauCeti.mfderiv_orderedFlowOf_zero_apply`): each flow moves `x` along its own field, and the
others are the identity there. So, for complete `C¹` fields, the ordered flows move `x` in every
direction when the values `v i x` span the tangent space at `x`
(`TauCeti.surjective_mfderiv_orderedFlowOf_zero`).

## Main definitions

* `TauCeti.orderedFlowOf`: the ordered composite of the flows of finitely many fields.
* `TauCeti.orderedFlowDiffeomorph`: for complete `C^n` fields, the ordered flow as a `C^n`
  diffeomorphism.

## Main results

* `TauCeti.orderedFlowOf_zero`: all times zero give the identity.
* `TauCeti.contMDiff_orderedFlowOf_uncurry`: joint smoothness in the times and the point.
* `TauCeti.orderedFlowOf_rev_neg_orderedFlowOf`, `TauCeti.orderedFlowOf_orderedFlowOf_rev_neg`:
  the reversed ordered flow for the negated times is the inverse of the ordered flow.
* `TauCeti.orderedFlowOf_eq_self_of_forall_eq_zero`: ordered flows fix the common zeros of the
  fields.
* `TauCeti.apply_orderedFlowOf_of_mfderiv_apply_eq_zero`: ordered flows preserve the common first
  integrals of the fields.
* `TauCeti.mfderiv_orderedFlowOf_zero_apply`: the derivative in the times at the times zero.
* `TauCeti.surjective_mfderiv_orderedFlowOf_zero`: it is onto where the fields span.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the proof of Theorem 10.2.5).
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Section 3.1.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **ordered flow** of finitely many vector fields `v 0, …, v (k - 1)` for the times
`s 0, …, s (k - 1)`: the composite `ψ^(v 0)_(s 0) ∘ ψ^(v 1)_(s 1) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))` of
their maximal flows, in which the last field runs first. -/
def orderedFlowOf : {k : ℕ} → (Fin k → (x : M) → TangentSpace I x) → (Fin k → ℝ) → M → M
  | 0, _, _ => id
  | _ + 1, v, s => flowOf (v 0) (s 0) ∘ orderedFlowOf (fun i ↦ v i.succ) (fun i ↦ s i.succ)

/-- The ordered flow of no fields is the identity. -/
@[simp]
theorem orderedFlowOf_of_fin_zero (v : Fin 0 → (x : M) → TangentSpace I x) (s : Fin 0 → ℝ) :
    orderedFlowOf v s = id :=
  (rfl)

/-- The ordered flow of `k + 1` fields runs the last `k` fields first, in order, and then the
first field. -/
theorem orderedFlowOf_succ {k : ℕ} (v : Fin (k + 1) → (x : M) → TangentSpace I x)
    (s : Fin (k + 1) → ℝ) :
    orderedFlowOf v s =
      flowOf (v 0) (s 0) ∘ orderedFlowOf (fun i ↦ v i.succ) (fun i ↦ s i.succ) :=
  (rfl)

/-- The ordered flow of `k + 1` fields runs the last field first, and then the first `k` fields,
in order. -/
theorem orderedFlowOf_eq_comp_flowOf_last {k : ℕ} (v : Fin (k + 1) → (x : M) → TangentSpace I x)
    (s : Fin (k + 1) → ℝ) :
    orderedFlowOf v s = orderedFlowOf (fun i ↦ v i.castSucc) (fun i ↦ s i.castSucc) ∘
      flowOf (v (Fin.last k)) (s (Fin.last k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orderedFlowOf_succ, ih (fun i ↦ v i.succ) (fun i ↦ s i.succ),
      orderedFlowOf_succ (fun i ↦ v i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc, Function.comp_assoc]

/-- The ordered flow for all times zero is the identity. -/
@[simp]
theorem orderedFlowOf_zero {k : ℕ} (v : Fin k → (x : M) → TangentSpace I x) :
    orderedFlowOf v (fun _ ↦ 0) = id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [orderedFlowOf_succ]
    exact (congrArg (flowOf (v 0) 0) (congrFun (ih fun i ↦ v i.succ) x)).trans (flowOf_zero _ _)

/-- **Ordered flows are jointly smooth.** For complete `C^n` vector fields, `1 ≤ n`, the ordered
flow `(s, x) ↦ ψ^(v 0)_(s 0) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1)) x` is jointly `C^n` in the times and the
point. -/
theorem contMDiff_orderedFlowOf_uncurry [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I 1 M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {k : ℕ}
    {v : Fin k → (x : M) → TangentSpace I x}
    (hv : ∀ i, CMDiff n (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I) I n fun p : (Fin k → ℝ) × M ↦ orderedFlowOf v p.1 p.2 := by
  induction k with
  | zero => exact contMDiff_snd
  | succ k ih =>
    have h₀ : ContMDiff (𝓘(ℝ, Fin (k + 1) → ℝ).prod I) 𝓘(ℝ) n
        fun p : (Fin (k + 1) → ℝ) × M ↦ p.1 0 :=
      (contDiff_apply ℝ (fun _ ↦ ℝ) 0).contMDiff.comp contMDiff_fst
    have htail : ContMDiff (𝓘(ℝ, Fin (k + 1) → ℝ).prod I) 𝓘(ℝ, Fin k → ℝ) n
        fun p : (Fin (k + 1) → ℝ) × M ↦ fun i : Fin k ↦ p.1 i.succ :=
      (contDiff_pi.2 fun i : Fin k ↦ contDiff_apply ℝ (fun _ ↦ ℝ) i.succ).contMDiff.comp
        contMDiff_fst
    have h := (contMDiff_globalFlow_uncurry (hc 0) hn (hv 0)).comp
      (h₀.prodMk ((ih (v := fun i ↦ v i.succ) (fun i ↦ hv i.succ) fun i ↦ hc i.succ).comp
        (htail.prodMk contMDiff_snd)))
    refine h.congr fun p ↦ ?_
    rw [orderedFlowOf_succ, Function.comp_apply,
      flowOf_eq_globalFlow ((hv 0).of_le (by exact_mod_cast hn)) (hc 0)]
    rfl

section Inverse

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {k : ℕ}
  {v : Fin k → (x : M) → TangentSpace I x}

/-- **The reversed ordered flow undoes the ordered flow.** For complete `C¹` vector fields, running
the fields in the reverse order for the negated times,
`ψ^(v (k-1))_(-s (k-1)) ∘ ⋯ ∘ ψ^(v 0)_(-s 0)`, undoes the ordered flow
`ψ^(v 0)_(s 0) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))`. -/
theorem orderedFlowOf_rev_neg_orderedFlowOf
    (hv : ∀ i, CMDiff 1 (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) (s : Fin k → ℝ) (x : M) :
    orderedFlowOf (fun i ↦ v i.rev) (fun i ↦ -s i.rev) (orderedFlowOf v s x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [orderedFlowOf_eq_comp_flowOf_last (fun i ↦ v i.rev), orderedFlowOf_succ v]
    simp only [Function.comp_apply, Fin.rev_last, Fin.rev_castSucc]
    rw [flowOf_neg_flowOf (hv 0) ((hc 0).mem_flowDomain _ _)]
    exact ih (fun i ↦ hv i.succ) (fun i ↦ hc i.succ) (fun i ↦ s i.succ) _

/-- **The ordered flow undoes the reversed ordered flow.** For complete `C¹` vector fields, the
ordered flow `ψ^(v 0)_(s 0) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))` undoes the reversed ordered flow
`ψ^(v (k-1))_(-s (k-1)) ∘ ⋯ ∘ ψ^(v 0)_(-s 0)`. -/
theorem orderedFlowOf_orderedFlowOf_rev_neg
    (hv : ∀ i, CMDiff 1 (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) (s : Fin k → ℝ) (x : M) :
    orderedFlowOf v s (orderedFlowOf (fun i ↦ v i.rev) (fun i ↦ -s i.rev) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [orderedFlowOf_eq_comp_flowOf_last (fun i ↦ v i.rev), orderedFlowOf_succ v]
    simp only [Function.comp_apply, Fin.rev_last, Fin.rev_castSucc]
    rw [ih (fun i ↦ hv i.succ) (fun i ↦ hc i.succ) (fun i ↦ s i.succ)]
    exact flowOf_flowOf_neg (hv 0) (hc 0) (s 0) _

/-- **Ordered flows fix common zeros.** For `C¹` vector fields, the ordered flow
`ψ^(v 0)_(s 0) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))` fixes every point at which all the fields vanish. -/
theorem orderedFlowOf_eq_self_of_forall_eq_zero
    (hv : ∀ i, CMDiff 1 (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M))) {x : M}
    (hx : ∀ i, v i x = 0) (s : Fin k → ℝ) : orderedFlowOf v s x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orderedFlowOf_succ, Function.comp_apply,
      ih (fun i ↦ hv i.succ) (fun i ↦ hx i.succ) (fun i ↦ s i.succ)]
    exact flowOf_eq_of_isMIntegralCurve (hv 0) (isMIntegralCurve_const (hx 0)) (s 0)

/-- **Ordered flows preserve common first integrals.** If the derivative of a map `g` vanishes on
each of the complete `C¹` vector fields, the ordered flow
`ψ^(v 0)_(s 0) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))` preserves `g`. -/
theorem apply_orderedFlowOf_of_mfderiv_apply_eq_zero [CompleteSpace E] {F H' N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {g : M → N}
    (hv : ∀ i, CMDiff 1 (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) (hg : MDifferentiable I J g)
    (hvg : ∀ i x, mfderiv I J g x (v i x) = 0) (s : Fin k → ℝ) (x : M) :
    g (orderedFlowOf v s x) = g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- The first flow moves `y` along an integral curve, which `g` maps to one of the zero field.
    have h (y : M) : g (globalFlow (v 0) (hv 0) (hc 0) (s 0) y) = g y := by
      have hγ := ((isMIntegralCurve_globalFlow (hv 0) (hc 0) y).isMIntegralCurveOn
        Set.univ).map_of_mfderiv_eq (f := g) (W := 0) (fun _ _ ↦ hg _) (fun _ _ ↦ hvg 0 _)
      simpa using hγ.apply_eq_of_eq_zero isPreconnected_univ (Set.mem_univ 0)
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).contMDiffAt rfl (Set.mem_univ (s 0))
    rw [orderedFlowOf_succ, Function.comp_apply, flowOf_eq_globalFlow (hv 0) (hc 0), h]
    exact ih (fun i ↦ hv i.succ) (fun i ↦ hc i.succ) (fun i ↦ hvg i.succ) _

end Inverse

section Diffeomorph

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞}
  [IsManifold I n M] {k : ℕ} {v : Fin k → (x : M) → TangentSpace I x}

/-- The ordered flow `ψ^(v 0)_(s 0) ∘ ⋯ ∘ ψ^(v (k-1))_(s (k-1))` of complete `C^n` vector fields,
`1 ≤ n`, as a `C^n` diffeomorphism. Its inverse is the reversed ordered flow for the negated times
(`TauCeti.orderedFlowDiffeomorph_symm_apply`). -/
def orderedFlowDiffeomorph (hn : 1 ≤ n)
    (hv : ∀ i, CMDiff n (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) (s : Fin k → ℝ) : M ≃ₘ^n⟮I, I⟯ M where
  toFun := orderedFlowOf v s
  invFun := orderedFlowOf (fun i ↦ v i.rev) fun i ↦ -s i.rev
  left_inv := orderedFlowOf_rev_neg_orderedFlowOf (fun i ↦ (hv i).of_le (by exact_mod_cast hn)) hc s
  right_inv :=
    orderedFlowOf_orderedFlowOf_rev_neg (fun i ↦ (hv i).of_le (by exact_mod_cast hn)) hc s
  contMDiff_toFun :=
    (contMDiff_orderedFlowOf_uncurry hn hv hc).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_orderedFlowOf_uncurry hn (fun i ↦ hv i.rev)
    fun i ↦ hc i.rev).comp (contMDiff_const.prodMk contMDiff_id)

variable (hn : 1 ≤ n) (hv : ∀ i, CMDiff n (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
  (hc : ∀ i, IsCompleteVectorField (v i))

/-- The diffeomorphism `TauCeti.orderedFlowDiffeomorph` is the ordered flow. -/
@[simp]
theorem orderedFlowDiffeomorph_apply (s : Fin k → ℝ) (x : M) :
    orderedFlowDiffeomorph hn hv hc s x = orderedFlowOf v s x :=
  (rfl)

/-- The inverse of the ordered flow is the reversed ordered flow for the negated times. -/
@[simp]
theorem orderedFlowDiffeomorph_symm_apply (s : Fin k → ℝ) (x : M) :
    (orderedFlowDiffeomorph hn hv hc s).symm x =
      orderedFlowOf (fun i ↦ v i.rev) (fun i ↦ -s i.rev) x :=
  (rfl)

/-- The ordered flow for all times zero is the identity diffeomorphism. -/
@[simp]
theorem orderedFlowDiffeomorph_zero : orderedFlowDiffeomorph hn hv hc 0 = Diffeomorph.refl I M n :=
  Diffeomorph.ext fun x ↦ congrFun (orderedFlowOf_zero v) x

end Diffeomorph

section Derivative

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {k : ℕ}
  {v : Fin k → (x : M) → TangentSpace I x}

/-- **The derivative of the ordered flow in the times.** For complete `C¹` fields, the derivative
of `t ↦ orderedFlowOf v t x` at the times zero sends `τ` to `∑ i, τ i • v i x`. -/
theorem mfderiv_orderedFlowOf_zero_apply
    (hv : ∀ i, CMDiff 1 (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) (x : M) (τ : Fin k → ℝ) :
    -- The tangent spaces at `orderedFlowOf v 0 x` and at `x` are both the model space `E`.
    @Eq E (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf v t x) 0 τ) (∑ i, τ i • v i x) := by
  induction k with
  | zero =>
    rw [show (fun t ↦ orderedFlowOf v t x) = fun _ ↦ x from
      funext fun t ↦ congrFun (orderedFlowOf_of_fin_zero v t) x, mfderiv_const]
    exact (Finset.sum_of_isEmpty _).symm
  | succ k ih =>
    -- Split off the first flow: `t ↦ φ^(v 0)_(t 0) (G (t 1, …, t k))`.
    let G : (Fin k → ℝ) → M := fun s ↦ orderedFlowOf (fun i ↦ v i.succ) s x
    have hG : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) I 1 G 0 :=
      ((contMDiff_orderedFlowOf_uncurry le_rfl (fun i ↦ hv i.succ) fun i ↦ hc i.succ).comp
        (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
    let p₀ : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p₁ : (Fin (k + 1) → ℝ) →L[ℝ] Fin k → ℝ :=
      ContinuousLinearMap.pi fun i : Fin k ↦ ContinuousLinearMap.proj i.succ
    have hF : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, Fin k → ℝ)) I
        (fun q : ℝ × (Fin k → ℝ) ↦ flowOf (v 0) q.1 (G q.2)) (0, 0) :=
      (contMDiffAt_flowOf_comp le_rfl (hv 0) contMDiffAt_fst (hG.comp (0, 0) contMDiffAt_snd)
        ((hc 0).mem_flowDomain _ _)).mdifferentiableAt one_ne_zero
    have hq : (p₀ 0, p₁ 0) = ((0 : ℝ), (0 : Fin k → ℝ)) := by simp
    rw [← hq] at hF
    have key :=
      (hF.hasMFDerivAt.comp 0 (p₀.hasMFDerivAt.prodMk p₁.hasMFDerivAt)).congr_of_eventuallyEq_abuse
        (f₁ := fun t ↦ orderedFlowOf v t x)
        (Filter.Eventually.of_forall fun t ↦ by simp [orderedFlowOf_succ, G, p₀, p₁])
    rw [key.mfderiv]
    -- Move the base point `(p₀ 0, p₁ 0)` of the derivative to `(0, 0)`; the tangent spaces at both
    -- are `ℝ × (Fin k → ℝ)`, so the point is generalized rather than rewritten.
    generalize (p₀ 0, p₁ 0) = q at hq ⊢
    subst hq
    refine (mfderiv_flowOf_comp_apply (hv 0) (hG.mdifferentiableAt one_ne_zero)
      ((hc 0).mem_flowDomain _ _) ((p₀.prod p₁) τ)).trans ?_
    simp only [p₀, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply]
    have hG0 : G 0 = x := congrFun (orderedFlowOf_zero _) x
    have hV0 : (v 0 (flowOf (v 0) 0 (G 0)) : E) = v 0 x := by rw [flowOf_zero, hG0]
    refine (congrArg₂ (fun a b : E ↦ a + b) (congrArg (fun w : E ↦ τ 0 • w) hV0)
      ((mfderiv_flowOf_zero_apply_eq_self (v 0) (G 0) _).trans
        (ih (fun i ↦ hv i.succ) (fun i ↦ hc i.succ) _))).trans ?_
    simp only [p₁, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    exact (Fin.sum_univ_succ fun i ↦ (τ i • v i x : E)).symm

/-- **The ordered flow moves a point in every spanned direction.** For complete `C¹` fields whose
values at `x` span its tangent space, the derivative of `t ↦ orderedFlowOf v t x` at the times zero
is onto. -/
theorem surjective_mfderiv_orderedFlowOf_zero
    (hv : ∀ i, CMDiff 1 (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) {x : M}
    (hspan : Submodule.span ℝ (Set.range fun i ↦ v i x) = ⊤) :
    Function.Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf v t x) 0) := by
  intro w
  -- The tangent spaces at `orderedFlowOf v 0 x` and at `x` are both the model space `E`.
  let w' : TangentSpace I x := (w : E)
  have hw : w' ∈ Submodule.span ℝ (Set.range fun i ↦ v i x) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hcw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  exact ⟨c, (mfderiv_orderedFlowOf_zero_apply hv hc x c).trans hcw⟩


end Derivative

end TauCeti
