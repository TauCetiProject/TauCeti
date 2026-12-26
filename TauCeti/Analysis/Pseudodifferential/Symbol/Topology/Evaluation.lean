/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# Derivatives of substitutions into symbols depend continuously on the symbol

Let `θ` be a smooth map from a normed space `E` to `ℝⁿ × ℝⁿ` and `c` a smooth real function on `E`.
For a symbol `a` of order `m`, every iterated directional derivative of `q ↦ c(q) a(θ(q))` at a
point is a finite combination of mixed derivatives of `a` at one point, so it depends continuously
on `a` in the topology of the symbols
(`TauCeti.Symbol.continuous_iteratedFDerivAlong_smul_comp`). Such expressions are the terms of the
asymptotic expansions of the symbol calculus whose symbol is evaluated at transformed positions and
frequencies, for instance those of a change of coordinates.

The proof is by induction on the number of derivatives. By the chain rule, a derivative of
`c · (a ∘ θ)` is a sum of expressions of the same form, for `a` and for its first derivatives
`∂_{x_k} a` and `∂_{ξ_k} a`, which depend continuously on `a`.
-/

public section

open scoped ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : E → ℝ} {θ : E → CoordinateSpace n × CoordinateSpace n}

/-- The chain rule for `q ↦ c(q) a(θ(q))`, in a direction `v`: with `Dθ(q) v = (y, η)`, the
derivative is `(D_v c) a(θ) + ∑ₖ c yₖ (∂_{x_k} a)(θ) + ∑ₖ c ηₖ (∂_{ξ_k} a)(θ)`. -/
private theorem fderiv_smul_comp (hc : ContDiff ℝ ∞ c) (hθ : ContDiff ℝ ∞ θ) (a : Symbol n V W m)
    (v : E) : (fun q ↦ fderiv ℝ (fun q ↦ c q • a.coefficient (θ q)) q v) =
      (fun q ↦ fderiv ℝ c q v • a.coefficient (θ q)) +
        ((∑ k, fun q ↦ (c q * (fderiv ℝ θ q v).1 k) • (spatialDeriv k a).coefficient (θ q)) +
          ∑ k, fun q ↦ (c q * (fderiv ℝ θ q v).2 k) • (frequencyDeriv k a).coefficient (θ q)) := by
  funext q
  have hθq := (hθ.differentiable (by simp) q).hasFDerivAt
  have ha := (a.contDiff_coefficient.differentiable (by simp) (θ q)).hasFDerivAt.comp q hθq
  have h := (hc.differentiable (by simp) q).hasFDerivAt.smul ha
  rw [show (fun q ↦ c q • a.coefficient (θ q)) = c • (a.coefficient ∘ θ) from rfl, h.fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Pi.add_apply, Finset.sum_apply]
  rw [← Prod.mk.eta (p := fderiv ℝ θ q v), fderiv_coefficient_apply, add_comm, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]

/-- **Derivatives of substitutions are continuous in the symbol.** For a smooth map `θ` into
`ℝⁿ × ℝⁿ` and a smooth function `c`, every iterated directional derivative of `q ↦ c(q) a(θ(q))` at
a point is a continuous function of the symbol `a` of order `m`. -/
theorem continuous_iteratedFDerivAlong_smul_comp (hc : ContDiff ℝ ∞ c) (hθ : ContDiff ℝ ∞ θ)
    (l : List E) (q : E) : Continuous fun a : Symbol n V W m ↦
      iteratedFDerivAlong ℝ l (fun q ↦ c q • a.coefficient (θ q)) q := by
  induction l using List.reverseRecOn generalizing m c with
  | nil => simpa [Pi.smul_def] using (continuous_coefficient_apply (θ q)).const_smul (c q)
  | append_singleton l v ih =>
    have hsm {m' : ℝ} (b : Symbol n V W m') {d : E → ℝ} (hd : ContDiff ℝ ∞ d) :
        ContDiff ℝ ∞ fun q ↦ d q • b.coefficient (θ q) :=
      hd.smul (b.contDiff_coefficient.comp hθ)
    -- The weights of the terms of the chain rule are smooth.
    have hv : ContDiff ℝ ∞ fun q ↦ fderiv ℝ θ q v :=
      (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd₀ : ContDiff ℝ ∞ fun q ↦ fderiv ℝ c q v :=
      (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd₁ (k : Fin n) : ContDiff ℝ ∞ fun q ↦ c q * (fderiv ℝ θ q v).1 k :=
      hc.mul ((EuclideanSpace.proj k : CoordinateSpace n →L[ℝ] ℝ).contDiff.comp hv.fst)
    have hd₂ (k : Fin n) : ContDiff ℝ ∞ fun q ↦ c q * (fderiv ℝ θ q v).2 k :=
      hc.mul ((EuclideanSpace.proj k : CoordinateSpace n →L[ℝ] ℝ).contDiff.comp hv.snd)
    have hs₁ (a : Symbol n V W m) : ContDiff ℝ ∞ (∑ k, fun q ↦ (c q * (fderiv ℝ θ q v).1 k) •
        (spatialDeriv k a).coefficient (θ q)) := by
      simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦ hsm (spatialDeriv k a) (hd₁ k)
    have hs₂ (a : Symbol n V W m) : ContDiff ℝ ∞ (∑ k, fun q ↦ (c q * (fderiv ℝ θ q v).2 k) •
        (frequencyDeriv k a).coefficient (θ q)) := by
      simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦ hsm (frequencyDeriv k a) (hd₂ k)
    simp only [iteratedFDerivAlong_append_singleton, fderiv_smul_comp hc hθ]
    have key (a : Symbol n V W m) := (iteratedFDerivAlong_add (g := _ + _) (hsm a hd₀)
      ((hs₁ a).add (hs₂ a)) l (by simp)).trans <| congrArg _ <|
        (iteratedFDerivAlong_add (hs₁ a) (hs₂ a) l (by simp)).trans <| congrArg₂ _
          (iteratedFDerivAlong_sum _ (fun k _ ↦ hsm (spatialDeriv k a) (hd₁ k)) l (by simp))
          (iteratedFDerivAlong_sum _ (fun k _ ↦ hsm (frequencyDeriv k a) (hd₂ k)) l (by simp))
    simp only [key, Pi.add_apply, Finset.sum_apply]
    exact (ih hd₀).add ((continuous_finsetSum _ fun k _ ↦
      (ih (hd₁ k)).comp (continuous_spatialDeriv k)).add (continuous_finsetSum _ fun k _ ↦
        (ih (hd₂ k)).comp (continuous_frequencyDeriv k)))

end Symbol

end TauCeti
