/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Order.Filter.IsBounded
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Joint derivative bounds from partial derivatives

On a product, the two partial derivatives control the full derivative, also after further joint
differentiation. For a spatial derivative of order `j`, its spatial partial is the next spatial
derivative up to isometric currying. Hence one can bound one more joint derivative using only the
current joint order of the time derivative and of the next spatial derivative.

For a family, `Filter.isBoundedUnder_iteratedFDeriv_of_timeDeriv` propagates spatial bounds to
joint bounds. The evolution equation enters through bounds for
the time derivatives of spatial jets, for example from a smooth function of a finite spatial jet.

## References

* John Morgan and Gang Tian, *Ricci Flow and the Poincaré Conjecture*,
  Clay Mathematics Monographs 3.
* https://github.com/frenzymath/PoincareConjecture
* https://github.com/frenzymath/lean-eval-submissions
-/

public section

namespace TauCeti

open Filter
open scoped ContDiff Topology

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The full derivative of order `m + 1` on a product is bounded by the sum of the norms of
the joint derivatives of order `m` of the two first partial derivatives. -/
theorem _root_.ContDiffAt.norm_iteratedFDeriv_succ_le_partials {f : P × E → F} {p : P × E}
    {m : ℕ} (hf : ContDiffAt 𝕜 (m + 1) f p) :
    ‖iteratedFDeriv 𝕜 (m + 1) f p‖ ≤
      ‖iteratedFDeriv 𝕜 m (fun z : P × E ↦ fderiv 𝕜 (fun t ↦ f (t, z.2)) z.1) p‖ +
      ‖iteratedFDeriv 𝕜 m (fun z : P × E ↦ fderiv 𝕜 (fun x ↦ f (z.1, x)) z.2) p‖ := by
  let L : (P × E →L[𝕜] F) →L[𝕜] (P →L[𝕜] F) :=
    ContinuousLinearMap.precomp F (ContinuousLinearMap.inl 𝕜 P E)
  let R : (P × E →L[𝕜] F) →L[𝕜] (E →L[𝕜] F) :=
    ContinuousLinearMap.precomp F (ContinuousLinearMap.inr 𝕜 P E)
  have hdiff : ∀ᶠ z in 𝓝 p, DifferentiableAt 𝕜 f z :=
    (hf.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
  have hL : (fun z : P × E ↦ fderiv 𝕜 (fun t ↦ f (t, z.2)) z.1) =ᶠ[𝓝 p] L ∘ fderiv 𝕜 f :=
    hdiff.mono fun _ h ↦ fderiv_slice_left h
  have hR : (fun z : P × E ↦ fderiv 𝕜 (fun x ↦ f (z.1, x)) z.2) =ᶠ[𝓝 p] R ∘ fderiv 𝕜 f :=
    hdiff.mono fun _ h ↦ fderiv_slice_right h
  rw [← norm_iteratedFDeriv_fderiv, (hL.iteratedFDeriv 𝕜 m).self_of_nhds,
    (hR.iteratedFDeriv 𝕜 m).self_of_nhds, L.iteratedFDeriv_comp_left hf.fderiv_right_succ le_rfl,
    R.iteratedFDeriv_comp_left hf.fderiv_right_succ le_rfl]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [add_mul]
  let A := iteratedFDeriv 𝕜 m (fderiv 𝕜 f) p
  have h := ContinuousLinearMap.opNorm_coprod_le (L (A v)) (R (A v))
  have hsplit : (L (A v)).coprod (R (A v)) = A v := (A v).coprod_comp_inl_inr
  rw [hsplit] at h
  exact h.trans (add_le_add ((L.compContinuousMultilinearMap A).le_opNorm v)
    ((R.compContinuousMultilinearMap A).le_opNorm v))

/-- One more joint derivative of the `j`-th spatial jet costs the current joint derivatives of
its time derivative and the next spatial jet, with coefficient one for each. -/
theorem _root_.ContDiffAt.norm_iteratedFDeriv_succ_iteratedFDeriv_snd_le
    {f : 𝕜 → E → F} {p : 𝕜 × E} {m j : ℕ}
    (hf : ContDiffAt 𝕜 (m + 1 + j : ℕ) (Function.uncurry f) p) :
    ‖iteratedFDeriv 𝕜 (m + 1) (fun z : 𝕜 × E ↦ iteratedFDeriv 𝕜 j (f z.1) z.2) p‖ ≤
      ‖iteratedFDeriv 𝕜 m (fun z : 𝕜 × E ↦
        deriv (fun t ↦ iteratedFDeriv 𝕜 j (f t) z.2) z.1) p‖ +
      ‖iteratedFDeriv 𝕜 m (fun z : 𝕜 × E ↦ iteratedFDeriv 𝕜 (j + 1) (f z.1) z.2) p‖ := by
  have hs : ContDiffAt 𝕜 (m + 1) (fun z : 𝕜 × E ↦ iteratedFDeriv 𝕜 j (f z.1) z.2) p :=
    hf.iteratedFDeriv_snd (by push_cast; exact le_rfl)
  exact hs.norm_iteratedFDeriv_succ_le_partials.trans_eq (congrArg₂ (· + ·)
    (norm_iteratedFDeriv_fderiv_fst (fun z : 𝕜 × E ↦ iteratedFDeriv 𝕜 j (f z.1) z.2) p m)
    (norm_iteratedFDeriv_fderiv_iteratedFDeriv_snd (𝕜 := 𝕜) f p m j))

/-- **Joint bounds from spatial bounds and an evolution equation.** Suppose that spatial jets of
every order are eventually bounded. Assume that bounds through joint order `m` for these jets
give bounds at order `m` for their time derivatives. Then all joint derivatives of all spatial
jets are eventually bounded. The family and evaluation point may both vary along the filter, and
the bound and eventual threshold may depend on the two orders. Regularity of each finite order
is required only eventually, with a threshold that may depend on that order. -/
theorem _root_.Filter.isBoundedUnder_iteratedFDeriv_of_timeDeriv {ι : Type*} (l : Filter ι)
    {f : ι → 𝕜 → E → F} {z : ι → 𝕜 × E}
    (hf : ∀ n : ℕ, ∀ᶠ i in l, ContDiffAt 𝕜 n (Function.uncurry (f i)) (z i))
    (hspace : ∀ j, IsBoundedUnder (· ≤ ·) l fun i ↦
      ‖iteratedFDeriv 𝕜 j (f i (z i).1) (z i).2‖)
    (htime : ∀ m : ℕ, (∀ k ≤ m, ∀ j, IsBoundedUnder (· ≤ ·) l fun i ↦
      ‖iteratedFDeriv 𝕜 k (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 j (f i p.1) p.2) (z i)‖) →
      ∀ j, IsBoundedUnder (· ≤ ·) l fun i ↦ ‖iteratedFDeriv 𝕜 m (fun p : 𝕜 × E ↦
        deriv (fun t ↦ iteratedFDeriv 𝕜 j (f i t) p.2) p.1) (z i)‖) :
    ∀ m j, IsBoundedUnder (· ≤ ·) l fun i ↦
      ‖iteratedFDeriv 𝕜 m (fun p : 𝕜 × E ↦ iteratedFDeriv 𝕜 j (f i p.1) p.2) (z i)‖ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j
    cases m with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hspace j
    | succ m =>
      have ht := htime m (fun k hk ↦ ih k (Nat.lt_succ_of_le hk)) j
      refine (isBoundedUnder_le_add ht (ih m (Nat.lt_succ_self m) (j + 1))).mono_le ?_
      filter_upwards [hf (m + 1 + j)] with i hi
      exact hi.norm_iteratedFDeriv_succ_iteratedFDeriv_snd_le (m := m) (j := j)

end TauCeti
