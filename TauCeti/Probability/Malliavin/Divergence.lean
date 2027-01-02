/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L2Space.ToL2
public import TauCeti.Probability.Malliavin.Derivative.Basic
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.Probability.Malliavin.Derivative.Core

/-!
# The divergence operator

Let `W` be an isonormal Gaussian process on a real Hilbert space `H`, with Malliavin
derivative `D` on the Sobolev space `𝔻^{1,2}`. `TauCeti.IsDivergence` expresses the adjoint
relation for `D`. A vector `G ∈ L²(P)` is a divergence of `u ∈ L²(P; H)` if

`E[F G] = E⟪DF, u⟫` for every `F ∈ 𝔻^{1,2}`.

The **divergence** `δ`, or Skorokhod integral, chooses a divergence of `u` on its domain and
is zero elsewhere. The domain consists of those `u` for which a divergence exists, equivalently
those satisfying `|E⟪DF, u⟫| ≤ c ‖F‖₂` on `𝔻^{1,2}` for some `c`. Two divergences of `u` differ
by a vector orthogonal to the functionals of `W`. When `gaussianL2 W P = ⊤`, the domain of `D`
is dense in `L²(P)`, so each `u` in the domain of `δ` has a unique divergence.
Every divergence has mean zero, and `W h` is a divergence of the constant `h`.

## Main definitions

* `TauCeti.IsDivergence W P u G`: `G` is a divergence of `u`.
* `TauCeti.divergenceDom W P`: the domain of the divergence, a subspace of `Lp H 2 P`.
* `TauCeti.divergence W P u`: the divergence `δ u`, and `0` outside the domain.

## Main results

* `TauCeti.isDivergence_iff`: the duality formula that defines `TauCeti.IsDivergence`.
* `TauCeti.IsIsonormal.mem_divergenceDom_iff_exists_abs_inner_le`: the domain is described by the
  bound `|E⟪DF, u⟫| ≤ c ‖F‖₂`, without the generation hypothesis.
* `TauCeti.IsDivergence.sub_mem_orthogonal`: two divergences of `u` differ by a vector orthogonal
  to the functionals of `W`.
* `TauCeti.IsIsonormal.mem_divergenceDom_iff`: the description of the domain, and the uniqueness of
  the divergence when `gaussianL2 W P = ⊤`; `TauCeti.IsIsonormal.divergence_add` and
  `TauCeti.IsIsonormal.divergence_const_smul` then give linearity of `δ` on its domain.
* `TauCeti.IsIsonormal.integral_divergence`: `E δ(u) = 0`.
* `TauCeti.IsIsonormal.isDivergence_const` gives `W h` as a divergence of the constant `h`.
  When `gaussianL2 W P = ⊤`, `TauCeti.IsIsonormal.divergence_const` gives `δ(h) = W h`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Definition 1.3.1 and (1.41)–(1.42), pp. 36–37.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Definitions 2.5.1–2.5.2, p. 33, and Remark 2.5.3, p. 34.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}
  {u v : Lp H 2 P} {G G' : Lp ℝ 2 P}

/-! ### Divergences of an element of `L²(P; H)` -/

/-- `G` is a **divergence** of `u ∈ L²(P; H)`: `E[F G] = E⟪DF, u⟫` for every `F ∈ 𝔻^{1,2}`. -/
def IsDivergence (W : H → Ω → ℝ) (P : Measure Ω) (u : Lp H 2 P) (G : Lp ℝ 2 P) : Prop :=
  ∀ F ∈ sobolev12 W P, ⟪F, G⟫ = ⟪malliavinDeriv W P F, u⟫

/-- `G` is a divergence of `u` exactly when `E[F G] = E⟪DF, u⟫`, written with the inner products of
`L²(P)` and `L²(P; H)`, for every `F ∈ 𝔻^{1,2}`. The body of `TauCeti.IsDivergence` is not exposed,
so this is how other modules prove the relation and use it. -/
theorem isDivergence_iff :
    IsDivergence W P u G ↔ ∀ F ∈ sobolev12 W P, ⟪F, G⟫ = ⟪malliavinDeriv W P F, u⟫ :=
  Iff.rfl

/-- To prove the divergence identity, it suffices to test it on smooth cylinder functionals. -/
theorem isDivergence_of_forall_mem_smoothGraph
    (h : ∀ x ∈ smoothGraph W P, ⟪x.1, G⟫ = ⟪x.2, u⟫) : IsDivergence W P u G := by
  have heq : Set.EqOn (fun x ↦ ⟪x.1, G⟫) (fun x ↦ ⟪x.2, u⟫) (smoothGraph W P) :=
    fun x hx ↦ h x hx
  intro F hF
  apply heq.closure (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
    (x := (F, malliavinDeriv W P F))
  rw [← coe_malliavinGraph]
  exact mk_malliavinDeriv_mem_malliavinGraph hF

/-- To prove the divergence identity, it suffices to test it on the pairs `(F, DF)` of compactly
supported smooth cylinder functionals with directions in a dense set `K`. -/
theorem IsIsonormal.isDivergence_of_forall_hasCompactSupport (hW : IsIsonormal W P) {K : Set H}
    (hK : Dense K)
    (h : ∀ (x : Lp ℝ 2 P × Lp H 2 P) (n : ℕ) (k : Fin n → H)
      (f : EuclideanSpace ℝ (Fin n) → ℝ), (∀ i, k i ∈ K) → ContDiff ℝ (⊤ : ℕ∞) f →
        HasCompactSupport f → x.1 =ᵐ[P] (fun ω ↦ f (wVec W k ω)) →
          x.2 =ᵐ[P] cylinderGrad W k f → ⟪x.1, G⟫ = ⟪x.2, u⟫) :
    IsDivergence W P u G := by
  refine isDivergence_iff.2 fun F hF ↦ ?_
  have hmem := mk_malliavinDeriv_mem_malliavinGraph hF
  rw [← SetLike.mem_coe, hW.coe_malliavinGraph_eq_closure_of_dense hK] at hmem
  refine Set.EqOn.closure (f := fun x : Lp ℝ 2 P × Lp H 2 P ↦ ⟪x.1, G⟫) (g := fun x ↦ ⟪x.2, u⟫)
    ?_ (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const) hmem
  rintro x ⟨n, k, f, hk, hf, hfc, h₁, h₂⟩
  exact h x n k f hk hf hfc h₁ h₂

namespace IsDivergence

/-- `0` is a divergence of `0`. -/
@[simp] protected theorem zero : IsDivergence W P 0 0 := fun F _ ↦ by simp

/-- Divergences add. -/
protected theorem add (hu : IsDivergence W P u G) (hv : IsDivergence W P v G') :
    IsDivergence W P (u + v) (G + G') := fun F hF ↦ by
  rw [inner_add_right, inner_add_right, hu F hF, hv F hF]

/-- Negating a divergence gives a divergence of the negated input. -/
protected theorem neg (hu : IsDivergence W P u G) : IsDivergence W P (-u) (-G) :=
  fun F hF ↦ by rw [inner_neg_right, inner_neg_right, hu F hF]

/-- A difference of divergences is a divergence of the difference. -/
protected theorem sub (hu : IsDivergence W P u G) (hv : IsDivergence W P v G') :
    IsDivergence W P (u - v) (G - G') := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- A finite sum of divergences is a divergence of the sum. -/
protected theorem sum {ι : Type*} (s : Finset ι) {u : ι → Lp H 2 P} {G : ι → Lp ℝ 2 P}
    (hu : ∀ i ∈ s, IsDivergence W P (u i) (G i)) :
    IsDivergence W P (∑ i ∈ s, u i) (∑ i ∈ s, G i) := fun F hF ↦ by
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hu i hi F hF

/-- A scalar multiple of a divergence of `u` is a divergence of the multiple of `u`. -/
protected theorem smul (c : ℝ) (hu : IsDivergence W P u G) :
    IsDivergence W P (c • u) (c • G) := fun F hF ↦ by
  rw [inner_smul_right, inner_smul_right, hu F hF]

/-- Two divergences of `u` differ by a vector orthogonal to the square-integrable functionals
of `W`. -/
theorem sub_mem_orthogonal (hW : IsIsonormal W P) (hG : IsDivergence W P u G)
    (hG' : IsDivergence W P u G') : G - G' ∈ (gaussianL2 W P)ᗮ := by
  rw [← hW.topologicalClosure_sobolev12, Submodule.orthogonal_closure]
  exact Submodule.sub_mem_orthogonal_of_inner_right fun F ↦
    (hG F F.property).trans (hG' F F.property).symm

/-- Given a divergence `G` of `u`, the other divergences are exactly the translates of `G` by
vectors orthogonal to the square-integrable functionals of `W`. -/
theorem iff_sub_mem_orthogonal (hW : IsIsonormal W P) (hG : IsDivergence W P u G) :
    IsDivergence W P u G' ↔ G' - G ∈ (gaussianL2 W P)ᗮ := by
  refine ⟨fun hG' ↦ hG'.sub_mem_orthogonal hW hG, fun h F hF ↦ ?_⟩
  have heq := (Submodule.mem_orthogonal _ _).mp h F (hW.sobolev12_le_gaussianL2 hF)
  rwa [inner_sub_right, sub_eq_zero, hG F hF] at heq

/-- If every element of `L²(P)` is a functional of `W`, divergences are unique. -/
theorem unique (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤) (hG : IsDivergence W P u G)
    (hG' : IsDivergence W P u G') : G = G' := by
  have h := hG.sub_mem_orthogonal hW hG'
  rwa [hgen, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h

/-- A divergence has mean zero. -/
theorem integral_eq_zero [CompleteSpace H] (hW : IsIsonormal W P) (hG : IsDivergence W P u G) :
    ∫ ω, G ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have h1 : toL2 P (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun _ ↦ 1 := (memLp_const 1).coeFn_toL2
  have h := hG _ (mem_sobolev12_of_ae_eq_const h1)
  rwa [hW.malliavinDeriv_of_ae_eq_const h1, inner_zero_left, toL2_const, L2.inner_const_one] at h

end IsDivergence

/-! ### The domain and the divergence -/

/-- The **domain of the divergence**: the `u ∈ L²(P; H)` that have a divergence. -/
def divergenceDom (W : H → Ω → ℝ) (P : Measure Ω) : Submodule ℝ (Lp H 2 P) where
  carrier := {u | ∃ G, IsDivergence W P u G}
  zero_mem' := ⟨0, .zero⟩
  add_mem' := fun ⟨_, hG⟩ ⟨_, hG'⟩ ↦ ⟨_, hG.add hG'⟩
  smul_mem' := fun c _ ⟨_, hG⟩ ↦ ⟨_, hG.smul c⟩

/-- `u` is in the domain of the divergence exactly when it has a divergence. -/
theorem mem_divergenceDom_iff_exists : u ∈ divergenceDom W P ↔ ∃ G, IsDivergence W P u G :=
  Iff.rfl

/-- An element with a divergence is in the domain. -/
theorem IsDivergence.mem_divergenceDom (hG : IsDivergence W P u G) : u ∈ divergenceDom W P :=
  mem_divergenceDom_iff_exists.2 ⟨G, hG⟩

open Classical in
/-- The **divergence**, or Skorokhod integral, `δ u`: a divergence of `u`, and `0` outside the
domain. It is the only divergence of `u` if `W` is isonormal and every element of `L²(P)` is a
functional of `W`
(`TauCeti.IsDivergence.unique`), and an unspecified one otherwise. -/
noncomputable def divergence (W : H → Ω → ℝ) (P : Measure Ω) (u : Lp H 2 P) : Lp ℝ 2 P :=
  if h : ∃ G, IsDivergence W P u G then h.choose else 0

/-- On the domain, `δ u` is a divergence of `u`. -/
theorem isDivergence_divergence (hu : u ∈ divergenceDom W P) :
    IsDivergence W P u (divergence W P u) := by
  have h := mem_divergenceDom_iff_exists.1 hu
  rw [divergence, dite_eq_left h]
  exact h.choose_spec

/-- Outside the domain the divergence is `0`. -/
theorem divergence_of_notMem (hu : u ∉ divergenceDom W P) : divergence W P u = 0 := by
  rw [divergence, dite_eq_right (mt mem_divergenceDom_iff_exists.2 hu)]

namespace IsIsonormal

/-- **The domain of the divergence**: `u` has a divergence exactly when `|E⟪DF, u⟫| ≤ c ‖F‖₂` on
`𝔻^{1,2}` for some `c`. -/
theorem mem_divergenceDom_iff_exists_abs_inner_le [CompleteSpace H] (hW : IsIsonormal W P) :
    u ∈ divergenceDom W P ↔
      ∃ c, ∀ F ∈ sobolev12 W P, |⟪malliavinDeriv W P F, u⟫| ≤ c * ‖F‖ := by
  refine ⟨fun hu ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨G, hG⟩ := mem_divergenceDom_iff_exists.1 hu
    refine ⟨‖G‖, fun F hF ↦ ?_⟩
    rw [← hG F hF, mul_comm]
    exact abs_real_inner_le_norm F G
  · -- Mathlib’s `LinearPMap.mem_adjoint_domain_iff_exists` gives a witness to the adjoint
    -- relation even when the domain of `D` is not dense.
    let D : Lp ℝ 2 P →ₗ.[ℝ] Lp H 2 P := (malliavinGraph W P).toLinearPMap
    have hmem (F : D.domain) : ((F : Lp ℝ 2 P), D F) ∈ malliavinGraph W P :=
      Submodule.mem_graph_toLinearPMap
        (fun x hx hx0 ↦ hW.malliavinGraph_closable (by rwa [← hx0])) F
    have hD (F : D.domain) : D F = malliavinDeriv W P F :=
      (hW.malliavinDeriv_eq_of_mem_malliavinGraph (hmem F)).symm
    have hcont : Continuous ((innerₛₗ ℝ u).comp D.toFun) :=
      AddMonoidHomClass.continuous_of_bound _ c fun F ↦ by
        rw [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, hD, innerₛₗ_apply_apply, real_inner_comm,
          Real.norm_eq_abs]
        exact hc F (mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨_, hmem F⟩)
    obtain ⟨G, hG⟩ := (D.mem_adjoint_domain_iff_exists u).1 ((D.mem_adjoint_domain_iff u).2 hcont)
    refine IsDivergence.mem_divergenceDom (G := G) fun F hF ↦ ?_
    have hFD : F ∈ D.domain := by
      rw [Submodule.toLinearPMap_domain]
      exact Submodule.mem_map_of_mem (mk_malliavinDeriv_mem_malliavinGraph hF)
    rw [real_inner_comm, real_inner_comm u, hG ⟨F, hFD⟩, hD]

/-- If every element of `L²(P)` is a functional of `W`, then `δ u` is the only divergence
of `u`. -/
theorem divergence_eq_of_isDivergence (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤)
    (hG : IsDivergence W P u G) : divergence W P u = G :=
  (isDivergence_divergence hG.mem_divergenceDom).unique hW hgen hG

/-- If every element of `L²(P)` is a functional of `W`, the divergence of zero is zero. -/
@[simp] theorem divergence_zero (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤) :
    divergence W P 0 = 0 :=
  hW.divergence_eq_of_isDivergence hgen .zero

/-- **Domain and uniqueness of the divergence.** If every element of `L²(P)` is a functional of
`W`, then `u` is in the domain of `δ` exactly when `|E⟪DF, u⟫| ≤ c ‖F‖₂` on `𝔻^{1,2}` for some `c`,
and then `δ u` is the unique divergence of `u`. -/
theorem mem_divergenceDom_iff [CompleteSpace H] (hW : IsIsonormal W P)
    (hgen : gaussianL2 W P = ⊤) (u : Lp H 2 P) :
    (u ∈ divergenceDom W P ↔
      ∃ c, ∀ F ∈ sobolev12 W P, |⟪malliavinDeriv W P F, u⟫| ≤ c * ‖F‖) ∧
    (u ∈ divergenceDom W P → ∀ G, IsDivergence W P u G ↔ G = divergence W P u) :=
  ⟨hW.mem_divergenceDom_iff_exists_abs_inner_le, fun hu _ ↦
    ⟨fun hG ↦ (hW.divergence_eq_of_isDivergence hgen hG).symm,
      fun hG ↦ hG ▸ isDivergence_divergence hu⟩⟩

/-- **The divergence has mean zero**, `E δ(u) = 0`, whether or not `W` generates the σ-algebra. For
`u` outside the domain this holds because `δ u = 0`. -/
@[simp] theorem integral_divergence [CompleteSpace H] (hW : IsIsonormal W P) (u : Lp H 2 P) :
    ∫ ω, divergence W P u ω ∂P = 0 := by
  by_cases hu : u ∈ divergenceDom W P
  · exact (isDivergence_divergence hu).integral_eq_zero hW
  · rw [divergence_of_notMem hu, Lp.integral_coeFn_zero]

/-! ### Linearity -/

/-- The divergence is additive on its domain, if every element of `L²(P)` is a functional
of `W`. -/
theorem divergence_add (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤)
    (hu : u ∈ divergenceDom W P) (hv : v ∈ divergenceDom W P) :
    divergence W P (u + v) = divergence W P u + divergence W P v :=
  hW.divergence_eq_of_isDivergence hgen
    ((isDivergence_divergence hu).add (isDivergence_divergence hv))

/-- The divergence commutes with multiplication by real numbers, if every element of `L²(P)` is a
functional of `W`. -/
@[simp] theorem divergence_const_smul (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤) (c : ℝ)
    (u : Lp H 2 P) : divergence W P (c • u) = c • divergence W P u := by
  by_cases hu : u ∈ divergenceDom W P
  · exact hW.divergence_eq_of_isDivergence hgen ((isDivergence_divergence hu).smul c)
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul]
    exact hW.divergence_zero hgen
  · rw [divergence_of_notMem hu, smul_zero,
      divergence_of_notMem (mt ((Submodule.smul_mem_iff _ hc).1) hu)]

/-- If every element of `L²(P)` is a functional of `W`, the divergence commutes with negation,
including outside its domain. -/
@[simp] theorem divergence_neg (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤) (u : Lp H 2 P) :
    divergence W P (-u) = -divergence W P u := by
  simpa only [neg_one_smul] using hW.divergence_const_smul hgen (-1) u

/-- If every element of `L²(P)` is a functional of `W`, the divergence commutes with subtraction
on its domain. -/
theorem divergence_sub (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤)
    (hu : u ∈ divergenceDom W P) (hv : v ∈ divergenceDom W P) :
    divergence W P (u - v) = divergence W P u - divergence W P v :=
  hW.divergence_eq_of_isDivergence hgen
    ((isDivergence_divergence hu).sub (isDivergence_divergence hv))

/-- If every element of `L²(P)` is a functional of `W`, the divergence commutes with finite sums
of elements of its domain. -/
theorem divergence_sum (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤) {ι : Type*}
    (s : Finset ι) {u : ι → Lp H 2 P} (hu : ∀ i ∈ s, u i ∈ divergenceDom W P) :
    divergence W P (∑ i ∈ s, u i) = ∑ i ∈ s, divergence W P (u i) :=
  hW.divergence_eq_of_isDivergence hgen
    (IsDivergence.sum s fun i hi ↦ isDivergence_divergence (hu i hi))

/-! ### Constants -/

/-- **The divergence of a constant**: `W h` is a divergence of the constant `h`. -/
theorem isDivergence_const (hW : IsIsonormal W P) (h : H) :
    IsDivergence W P (toL2 P fun _ ↦ h) (toL2 P (W h)) := fun F hF ↦ by
  have := hW.isProbabilityMeasure
  calc ⟪F, toL2 P (W h)⟫ = ∫ ω, F ω * W h ω ∂P := by
        rw [(hW.memLp_two h).toL2_eq_toLp, L2.inner_toLp]
        simp only [Real.inner_apply]
    _ = ∫ ω, ⟪malliavinDeriv W P F ω, h⟫ ∂P := (hW.integral_inner_malliavinDeriv hF h).symm
    _ = ⟪malliavinDeriv W P F, toL2 P fun _ ↦ h⟫ :=
        by rw [(memLp_const h).toL2_eq_toLp, L2.inner_toLp]

/-- If every element of `L²(P)` is a functional of `W`, the divergence of the constant `h`
is `W h`. -/
theorem divergence_const (hW : IsIsonormal W P) (hgen : gaussianL2 W P = ⊤) (h : H) :
    divergence W P (toL2 P fun _ ↦ h) = toL2 P (W h) :=
  hW.divergence_eq_of_isDivergence hgen (hW.isDivergence_const h)

end IsIsonormal

end TauCeti
