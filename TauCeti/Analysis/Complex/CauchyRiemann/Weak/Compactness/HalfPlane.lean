/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.ReImTopology
public import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.Boundary
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.BoundaryEstimates
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Analysis.Sobolev.Local.Compactness.ContDiff.HalfDisc
import TauCeti.Analysis.Sobolev.Local.HalfPlane
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
import TauCeti.Analysis.Sobolev.Local.Wkp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness for the nonlinear Cauchy–Riemann equation up to a totally real boundary

Let `Ω ⊆ ℂ` be open, write `z = s + i t` and `H = Ω ∩ {0 ≤ t}`, and let `V` be a
finite-dimensional real inner product space with an isometric involution `R`, whose fixed space
`Fix R` is the space of boundary values (for `V = ℂⁿ`, coordinatewise conjugation and
`Fix R = ℝⁿ`). This file proves the planar boundary case of McDuff–Salamon, Theorem B.4.2 with
Remark B.4.3, for domain-dependent structures and inhomogeneous terms.

Let `p > 2`, possibly `p = ∞`, and let `u n` be weak solutions on `H` of
`∂ₛu + J n (z, u) ∂ₜu = η n (z, u)` with `J n (z, u n z)² = -1` almost everywhere, the boundary
condition `u n s ∈ Fix R` for real `s ∈ Ω`, and `J n (s, u n s)` anticommuting with `R` there.
Suppose that the images under the `u n` of every compact `K ⊆ H` lie in one compact set, and that
on the upper half `W⁺ = W ∩ {0 < t}` of every open `W` with compact closure in `Ω` their weak
derivatives are bounded in `Lᵖ(W⁺)`.

* *Uniform estimates.* If `p < ∞` and the derivatives of orders at most `ℓ` of the data are
  bounded on compact sets uniformly in `n`, then the `u n` are bounded in `W^{ℓ+1,p}` on the
  closed upper part `U ∩ {0 ≤ t}` of every `U` with compact closure in `Ω`
  (`TauCeti.exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane`).
* *Compactness.* If `ℓ ≥ 1` and the data converge in `C^ℓ` on compact sets to `J₀` and `η₀`, a
  subsequence of the `u n` converges in `C^ℓ` on compact subsets of `H`, including compact sets
  meeting the real axis, to a map `v` of class `C^ℓ` on `H` that solves the limiting equation on
  `H` and satisfies the boundary condition `v s ∈ Fix R`
  (`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane`).
  Derivatives on `H` are the derivatives within `H`, which determine the maps at the points of
  the real axis because `H` is a set of unique differentiability.

The fixed space of `R` is closed, which is why the boundary condition survives the limit. In
adapted coordinates along a totally real submanifold this is the closedness of the submanifold
that McDuff–Salamon's theorem requires: for the open boundary arc `(0, 1) ⊆ ℝ` the constants
`1 / (m + 2)` converge to `0`, which leaves it
(`TauCeti.HolomorphicCompactness.not_mapsTo_zero_ofReal_image_Ioo`).

## The argument

For the estimates, the domain may be replaced by a conjugation-invariant open set with the same
closed upper part (`TauCeti.exists_isOpen_mapsTo_conj_inter_setOf_im_nonneg_eq`), since every
hypothesis only sees `H`. For `U` with compact closure in such an `Ω`, choose a
conjugation-invariant open `Ω₁` with `closure U ⊆ Ω₁` and compact closure in `Ω`. The image and
gradient bounds bound the `u n` in `W^{1,p}(Ω₁ ∩ {0 ≤ t})`, the graphs of the `u n` over
`Ω₁ ∩ {0 ≤ t}` lie in one compact set, on which the data are bounded in `C^ℓ` uniformly in `n`,
and the estimates for families up to the real axis
(`TauCeti.exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane`) bound the `u n` in
`W^{ℓ+1,p}(U ∩ {0 ≤ t})`.

For compactness, the estimates are applied at a finite exponent `2 < q ≤ p`, where `C^ℓ`
convergence bounds the data in `C^ℓ` on compact sets. Rellich's theorem up to the real axis with
classical derivatives, in its vector-valued form in the namespace `Module.Basis`,
`exists_subseq_memWkpLoc_inter_setOf_im_nonneg_tendstoLocallyUniformlyOn_iteratedFDeriv`,
then gives the subsequence and the limit. Each `u n` is `C^ℓ` on `H` by the boundary bootstrap
(`TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn_halfPlane`) and Morrey's embedding up to the axis.
On the interior `Ω ∩ {0 < t}` the limit solves the limiting equation by the interior compactness
theorem `TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn`, applied to the
subsequence, whose limit agrees with `v` there; with the `C¹` regularity of `v` up to the axis
this is the weak equation on `H`.

## Main results

* `TauCeti.isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn`: a `C¹` map solving the
  equation classically off the real axis is a weak solution up to it.
* `TauCeti.exists_forall_hasWeakFDerivOn_upperHalf_eLpNorm_le_of_norm_fderivWithin_le`: bounds on
  the derivatives up to the real axis bound the weak derivatives in `Lᵖ` on upper halves.
* `TauCeti.exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane`: uniform `W^{ℓ+1,p}` estimates
  up to a totally real boundary for sequences of solutions with `C^ℓ`-bounded data.
* `TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane`:
  compactness up to a totally real boundary for data converging in `C^ℓ`, `ℓ ≥ 1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem 4.1.1 and Appendix B.4 (Theorem B.4.2 and Remark B.4.3).
-/

public section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### Classical solutions up to the real axis -/

section Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Classical solutions up to the real axis are weak solutions.** A map `u` of class `C¹` on
`Ω ∩ {0 ≤ im}`, for an open `Ω`, that solves `∂ₛu + J(z, u) ∂ₜu = η(z, u)` at every point of
the upper half `Ω ∩ {0 < im}` is a weak solution on `Ω ∩ {0 ≤ im}` for every exponent. No
regularity of `J` or `η` is needed. -/
theorem isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn
    {p : ℝ≥0∞} {Ω : Opens ℂ} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
    (hu : ContDiffOn ℝ 1 u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (h : ∀ z ∈ Ω.upperHalf, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z)) :
    IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J η u := by
  refine isWeakCauchyRiemannOn_iff_continuousOn_memWkpLoc_interior.2
    ⟨hu.continuousOn, hu.memWkpLoc_inter_setOf_im_nonneg Ω.isOpen, ?_⟩
  rw [interior_inter_setOf_im_nonneg Ω.isOpen, ← Opens.coe_upperHalf]
  exact isWeakCauchyRiemannOn_of_contDiffOn (hu.mono (Opens.coe_upperHalf_subset Ω)) h

/-- **Gradient bounds up to the real axis bound the weak derivatives in `Lᵖ`.** If the maps `u n`
are `C¹` on `Ω ∩ {0 ≤ im}`, for an open `Ω`, and their derivatives within `{0 ≤ im}` are bounded
on each compact subset of `Ω ∩ {0 ≤ im}` uniformly in `n`, then on the upper half `W⁺` of each
open `W` with compact closure in `Ω` the `u n` have weak derivatives bounded in `Lᵖ(W⁺)`
uniformly in `n`, namely their classical derivatives. This is the derivative hypothesis of the
compactness theorems below. -/
theorem exists_forall_hasWeakFDerivOn_upperHalf_eLpNorm_le_of_norm_fderivWithin_le
    {κ : Type*} {p : ℝ≥0∞} {Ω : Opens ℂ} {u : κ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hb : ∀ C, IsCompact C → C ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} →
      ∃ M, ∀ n, ∀ y ∈ C, ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ M)
    (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
      eLpNorm D p (volume.restrict W.upperHalf) ≤ c := by
  obtain ⟨M, hM⟩ := hb (closure (W : Set ℂ) ∩ {z | 0 ≤ z.im})
    (hWc.inter_right (Complex.isClosed_setOfPred_le_im 0)) (inter_subset_inter_left _ hWΩ)
  have hW : (W.upperHalf : Set ℂ) ⊆ closure (W : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    (Opens.coe_upperHalf_subset W).trans (inter_subset_inter_left _ subset_closure)
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_of_ae_norm_le (μ := volume) (F := ℂ →L[ℝ] V) (p := p)
    ((measure_mono (hW.trans inter_subset_left)).trans_lt hWc.measure_lt_top).ne M
  have huW (n : κ) : ContDiffOn ℝ 1 (u n) W.upperHalf :=
    (hu n).mono (hW.trans (inter_subset_inter_left _ hWΩ))
  refine ⟨c, fun n => ⟨fderiv ℝ (u n), (huW n).hasWeakFDerivOn_fderiv, hc _
    (((huW n).continuousOn_fderiv_of_isOpen W.upperHalf.isOpen le_rfl).aestronglyMeasurable
      W.upperHalf.isOpen.measurableSet)
    ((ae_restrict_mem W.upperHalf.isOpen.measurableSet).mono fun z hz => ?_)⟩⟩
  -- Off the real axis the derivative within the half-plane is the derivative.
  rw [← fderivWithin_of_mem_nhds (setOfPred_le_im_mem_nhds (Opens.mem_upperHalf.1 hz).2)]
  exact hM n z (hW hz)

end Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Uniform estimates -/

omit [FiniteDimensional ℝ V] in
/-- The base of the uniform estimates up to the real axis: images of compact subsets of
`Ω ∩ {0 ≤ im}` in one compact set and bounds for the weak derivatives in `Lᵖ` on upper halves
give bounds in `W^{1,p}(W ∩ {0 ≤ im})` for every `W` with compact closure in `Ω`. -/
private theorem exists_eLpNormWkp_one_le_halfPlane {κ : Type*} {p : ℝ≥0∞} {Ω : Opens ℂ}
    {u : κ → ℂ → V}
    (hu : ∀ n, ContinuousOn (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
        eLpNorm D p (volume.restrict W.upperHalf) ≤ c)
    {W : Opens ℂ} (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ M : ℝ≥0, ∀ n, eLpNormWkp p ((W : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 (u n) ≤ M := by
  set S := (W : Set ℂ) ∩ {z | 0 ≤ z.im}
  have hSU : S ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter_left _ (subset_closure.trans hWΩ)
  have hSfin : volume S ≠ ∞ :=
    ((measure_mono (inter_subset_left.trans subset_closure)).trans_lt hWc.measure_lt_top).ne
  -- The values are bounded on `S`.
  obtain ⟨K', hK', hK'u⟩ := hK (closure (W : Set ℂ) ∩ {z | 0 ≤ z.im})
    (inter_subset_inter_left _ hWΩ) (hWc.inter_right (Complex.isClosed_setOfPred_le_im 0))
  obtain ⟨r, hr⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨c₀, hc₀⟩ := exists_eLpNorm_le_of_ae_norm_le (F := V) (p := p) hSfin r
  obtain ⟨c, hc⟩ := hd W hWc hWΩ
  refine ⟨c₀ + c, fun n => ?_⟩
  obtain ⟨D, hD, hDc⟩ := hc n
  have hD' : HasWeakFDerivOn volume (Opens.interior S) (u n) D := by
    rwa [Opens.interior_inter_setOf_im_nonneg_eq_upperHalf]
  -- The closed upper part and the upper half differ by a null set.
  have hDS : eLpNorm D p (volume.restrict S) = eLpNorm D p (volume.restrict W.upperHalf) := by
    rw [Measure.restrict_congr_set (inter_setOf_im_nonneg_ae_eq_interior W),
      Opens.interior_inter_setOf_im_nonneg_eq_upperHalf]
  refine (eLpNormWkp_succ_le (k := 0) hD').trans ?_
  rw [eLpNormWkp_zero, hDS, ENNReal.coe_add]
  exact add_le_add (hc₀ _
    (((hu n).mono hSU).aestronglyMeasurable W.isOpen.measurableSet_inter_setOf_im_nonneg)
    ((ae_restrict_mem W.isOpen.measurableSet_inter_setOf_im_nonneg).mono
      fun z hz => hr _ (hK'u n ⟨subset_closure hz.1, hz.2⟩))) hDc

/-- The uniform estimates up to the real axis on a conjugation-invariant domain, from bounds in
`W^{1,q}` on the closed upper parts of relatively compact open subsets of `Ω`. -/
private theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane_of_mapsTo {κ : Type*}
    {q : ℝ≥0} (hq : 2 < q) {ℓ : ℕ} {Ω : Opens ℂ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R) {J : κ → ℂ → V → V →L[ℝ] V} {η : κ → ℂ → V → V}
    {u : κ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (h1 : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ M : ℝ≥0, ∀ n, eLpNormWkp q ((W : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 (u n) ≤ M)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ M : ℝ≥0, ∀ n, eLpNormWkp q (U ∩ {z | 0 ≤ z.im}) (ℓ + 1) (u n) ≤ M := by
  obtain ⟨Ω₁, hΩ₁, hUΩ₁, hΩ₁Ω, hΩ₁c⟩ :=
    exists_mapsTo_conj_between_and_isCompact_closure hUc hΩ hUΩ
  have hΩ₁le : (Ω₁ : Set ℂ) ⊆ Ω := subset_closure.trans hΩ₁Ω
  have hH₁ : (Ω₁ : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter_left _ hΩ₁le
  obtain ⟨M₀, hM₀⟩ := h1 Ω₁ hΩ₁c hΩ₁Ω
  -- The graphs over `Ω₁ ∩ {0 ≤ im}` lie in one compact set, where the data are bounded.
  obtain ⟨K', hK', hK'u⟩ := hK (closure (Ω₁ : Set ℂ) ∩ {z | 0 ≤ z.im})
    (inter_subset_inter_left _ hΩ₁Ω) (hΩ₁c.inter_right (Complex.isClosed_setOfPred_le_im 0))
  have hg (n : κ) (z : ℂ) (hz : z ∈ (Ω₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) :
      (z, u n z) ∈ closure (Ω₁ : Set ℂ) ×ˢ K' :=
    ⟨subset_closure hz.1, hK'u n ⟨subset_closure hz.1, hz.2⟩⟩
  obtain ⟨BJ, hBJ'⟩ := hBJ _ (hΩ₁c.prod hK')
  obtain ⟨Bη, hBη'⟩ := hBη _ (hΩ₁c.prod hK')
  obtain ⟨M, hM⟩ := exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane hq ℓ hΩ₁ R hR
    (max BJ Bη).toNNReal M₀ hUc hUΩ₁
  refine ⟨M, fun n => hM (J n) (η n) (u n) univ isOpen_univ (hJ n).contDiffOn (hη n).contDiffOn
    (fun _ _ => mem_univ _) (fun z hz i hi => ?_) (fun z hz i hi => ?_)
    (ae_restrict_of_ae_restrict_of_subset hH₁ (hJ2 n)) ((hu n).mono hH₁)
    (fun s hs => huR n s (hΩ₁le hs)) (fun s hs => hJR n s (hΩ₁le hs)) (hM₀ n)⟩
  · exact (hBJ' n i hi _ (hg n z hz)).trans
      ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  · exact (hBη' n i hi _ (hg n z hz)).trans
      ((le_max_right _ _).trans (Real.le_coe_toNNReal _))

/-- **Uniform estimates up to a totally real boundary** (McDuff–Salamon, Theorem B.4.2 and
Remark B.4.3, planar boundary case). Let `2 < p < ∞` and `ℓ : ℕ`, and let `R` be an isometric
involution of `V`. Let `J n` and `η n` be of class `C^ℓ` jointly in `(z, x)`, with derivatives of
orders at most `ℓ` bounded on each compact set uniformly in `n`, and let `u n` be weak solutions on
`H = Ω ∩ {0 ≤ im}` of `∂ₛu + J n (z, u) ∂ₜu = η n (z, u)` with `J n (z, u n z)² = -1` almost
everywhere, such that for real `s ∈ Ω` the value `u n s` is fixed by `R` and `J n (s, u n s)`
anticommutes with `R`. Suppose that the images under the `u n` of each compact `K ⊆ H` lie in one
compact set and that, on the upper half `W⁺` of each open `W` with compact closure in `Ω`, their
weak derivatives are bounded in `Lᵖ(W⁺)`. Then on the closed upper part `U ∩ {0 ≤ im}` of every
`U` with compact closure in `Ω` the `u n` are bounded in `W^{ℓ+1,p}`. -/
theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane {κ : Type*} {p : ℝ≥0∞}
    (hp : 2 < p) (hp' : p ≠ ⊤) {ℓ : ℕ} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    {J : κ → ℂ → V → V →L[ℝ] V} {η : κ → ℂ → V → V} {u : κ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
        eLpNorm D p (volume.restrict W.upperHalf) ≤ c)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ M : ℝ≥0, ∀ n, eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (ℓ + 1) (u n) ≤ M := by
  lift p to ℝ≥0 using hp'
  -- Replace `Ω` by a conjugation-invariant open set `Ω'` with the same closed upper part.
  obtain ⟨Ω', hΩ'o, hΩ'c, hH⟩ := exists_isOpen_mapsTo_conj_inter_setOf_im_nonneg_eq Ω.isOpen
  set Ω₁ : Opens ℂ := ⟨Ω', hΩ'o⟩
  have hH' : (Ω₁ : Set ℂ) ∩ {z | 0 ≤ z.im} = (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} := hH
  have hreal (s : ℝ) : (s : ℂ) ∈ Ω₁ → (s : ℂ) ∈ Ω := fun hs => by
    simpa using (Set.ext_iff.1 hH s).1 ⟨hs, by simp⟩
  -- The gradient bounds transfer to `Ω₁`, since they only see closed upper parts.
  have hd₁ (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ)))
      (hWΩ : closure (W : Set ℂ) ⊆ Ω₁) : ∃ c : ℝ≥0, ∀ n, ∃ D,
        HasWeakFDerivOn volume W.upperHalf (u n) D ∧
          eLpNorm D p (volume.restrict W.upperHalf) ≤ c := by
    obtain ⟨W₂, hWW₂, hW₂Ω, hW₂c⟩ := exists_inter_setOf_im_nonneg_subset_and_isCompact_closure
      (hH'.trans_subset inter_subset_left) hWc hWΩ
    have hsub : W.upperHalf ≤ W₂.upperHalf := fun z hz =>
      Opens.mem_upperHalf.2 ⟨hWW₂ (Opens.coe_upperHalf_subset W hz), (Opens.mem_upperHalf.1 hz).2⟩
    obtain ⟨c, hc⟩ := hd W₂ hW₂c hW₂Ω
    refine ⟨c, fun n => ?_⟩
    obtain ⟨D, hD, hDc⟩ := hc n
    exact ⟨D, hD.mono hsub,
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hDc⟩
  have hK₁ : ∀ K ⊆ (Ω₁ : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K' := by
    rwa [hH']
  have hu₁ (n : κ) : ContinuousOn (u n) ((Ω₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    rw [hH']
    exact (hu n).continuousOn
  obtain ⟨U₂, hUU₂, hU₂Ω, hU₂c⟩ := exists_inter_setOf_im_nonneg_subset_and_isCompact_closure
    (hH'.symm.trans_subset inter_subset_left) hUc hUΩ
  obtain ⟨M, hM⟩ := exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane_of_mapsTo
    (by exact_mod_cast hp) (Ω := Ω₁) hΩ'c hR hJ hη hBJ hBη (by rwa [hH'])
    (fun n => by rw [hH']; exact hu n) (fun n s hs => huR n s (hreal s hs))
    (fun n s hs => hJR n s (hreal s hs)) hK₁
    (fun W hWc hWΩ => exists_eLpNormWkp_one_le_halfPlane hu₁ hK₁ hd₁ hWc hWΩ) hU₂c hU₂Ω
  exact ⟨M, fun n => (eLpNormWkp_mono_set (V := U ∩ {z | 0 ≤ z.im})
    (U := (U₂ : Set ℂ) ∩ {z | 0 ≤ z.im}) fun z hz => ⟨hUU₂ hz, hz.2⟩).trans (hM n)⟩

/-! ### Compactness -/

/-- A weak solution up to a totally real boundary for finite `p > 2` and data of class `C^ℓ`
agrees on `Ω ∩ {0 ≤ im}` with a map of class `C^ℓ` on an open neighbourhood of `Ω ∩ {0 ≤ im}`. -/
private theorem exists_contDiffOn_eqOn_of_isWeakCauchyRiemannOn_halfPlane {p : ℝ≥0∞} (hp : 2 < p)
    (hp' : p ≠ ⊤) {ℓ : ℕ} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
    (hJ : ContDiff ℝ ℓ (fun x : ℂ × V => J x.1 x.2))
    (hη : ContDiff ℝ ℓ (fun x : ℂ × V => η x.1 x.2))
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z (u z) * J z (u z) = -1)
    (hu : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J η u)
    (huR : ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u s) = u s)
    (hJR : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s (u s) v) = -J s (u s) (R v)) :
    ∃ W : Opens ℂ, (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ W ∧ ∃ g : ℂ → V, ContDiffOn ℝ ℓ g W ∧
      EqOn u g ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨W, hHW, -, g, hg, hug⟩ := (memWkpLoc_of_isWeakCauchyRiemannOn_halfPlane (ℓ := ℓ) hp hp'
    isOpen_univ hJ.contDiffOn hη.contDiffOn (fun _ _ => mem_univ _) hJ2 hR huR hJR
    hu).exists_contDiffOn_ae_eq_inter_setOf_im_nonneg hp
  exact ⟨W, hHW, g, hg, Measure.eqOn_of_ae_eq hug hu.continuousOn (hg.continuousOn.mono hHW)
    (subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen)⟩

/-- **Passage to the limit in the equation up to the real axis.** If solutions `u n` with the
hypotheses of interior compactness on `Ω ∩ {0 < im}` converge pointwise on `Ω ∩ {0 ≤ im}` to a
map `v` of class `C^ℓ` there, `ℓ ≥ 1`, then `v` solves the limiting equation on `Ω ∩ {0 ≤ im}`.
On the interior this is the interior compactness theorem, whose limit along a further subsequence
agrees with `v`. -/
private theorem isWeakCauchyRiemannOn_halfPlane_of_tendsto {p : ℝ≥0∞} (hp : 2 < p) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {Ω : Opens ℂ} {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V}
    {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V} {v : ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
        eLpNorm D p (volume.restrict W.upperHalf) ≤ c)
    (hv : ContDiffOn ℝ ℓ v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hval : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, Tendsto (fun n => u n z) atTop (𝓝 (v z))) :
    IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J₀ η₀ v := by
  have hHΩ : (Ω.upperHalf : Set ℂ) ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    Opens.coe_upperHalf_subset Ω
  have hdi (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ)))
      (hWΩ : closure (W : Set ℂ) ⊆ Ω.upperHalf) : ∃ c : ℝ≥0, ∀ n, ∃ D,
        HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c := by
    -- An open set with compact closure in the upper half is its own upper half.
    have hW : W.upperHalf = W := Opens.ext <| (Opens.coe_upperHalf W).trans <|
      inter_eq_left.2 fun z hz => (Opens.mem_upperHalf.1 (hWΩ (subset_closure hz))).2
    obtain ⟨c, hc⟩ := hd W hWc (hWΩ.trans fun z hz => (Opens.mem_upperHalf.1 hz).1)
    exact ⟨c, fun n => by simpa only [hW] using hc n⟩
  obtain ⟨ψ, w, hψ, -, hw, hwconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn (Ω := Ω.upperHalf) hp hℓ hJ
      hη hJt hηt (fun n => ae_restrict_of_ae_restrict_of_subset hHΩ (hJ2 n))
      (fun n => (hu n).mono hHΩ) (fun K hKΩ hKc => hK K (hKΩ.trans hHΩ) hKc) hdi
  have hwv : EqOn w v Ω.upperHalf := fun z hz => tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1
      (hwconv 0 (Nat.zero_le ℓ))).tendsto_at hz)
    ((hval z (hHΩ hz)).comp hψ.tendsto_atTop)
  refine isWeakCauchyRiemannOn_iff_continuousOn_memWkpLoc_interior.2
    ⟨hv.continuousOn, (hv.of_le (by exact_mod_cast hℓ)).memWkpLoc_inter_setOf_im_nonneg
      Ω.isOpen, ?_⟩
  rw [interior_inter_setOf_im_nonneg Ω.isOpen, ← Opens.coe_upperHalf]
  exact hw.congr hwv

/-- **Compactness for the nonlinear Cauchy–Riemann equation up to a totally real boundary**
(McDuff–Salamon, Theorem B.4.2 and Remark B.4.3, planar boundary case). Let `p > 2`, possibly
`p = ∞`, and `ℓ ≥ 1`, and let `R` be an isometric involution of `V`. Let `J n` and `η n` be of
class `C^ℓ` jointly in `(z, x)`, converging to `J₀` and `η₀` in `C^ℓ` on compact subsets of
`ℂ × V`: their derivatives of orders at most `ℓ` converge locally uniformly. Let `u n` be weak
solutions on `H = Ω ∩ {0 ≤ im}` of `∂ₛu + J n (z, u) ∂ₜu = η n (z, u)` with
`J n (z, u n z)² = -1` almost everywhere, such that for real `s ∈ Ω` the value `u n s` is fixed
by `R` and `J n (s, u n s)` anticommutes with `R`. Suppose that the images under the `u n` of
each compact `K ⊆ H` lie in one compact set and that, on the upper half `W⁺` of each open `W` with
compact closure in `Ω`, their weak derivatives are bounded in `Lᵖ(W⁺)`. Then a subsequence
`u (φ n)` converges in `C^ℓ` on compact subsets of `H`, including compact sets meeting the real
axis, to a map `v` of class `C^ℓ` on `H` that solves the limiting equation
`∂ₛv + J₀ (z, v) ∂ₜv = η₀ (z, v)` on `H` and whose values `v s` at real `s ∈ Ω` are fixed by
`R`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane
    {p : ℝ≥0∞} (hp : 2 < p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ω : Opens ℂ}
    {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R) {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V}
    {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
        eLpNorm D p (volume.restrict W.upperHalf) ≤ c) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧
      ContDiffOn ℝ ℓ v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
      IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J₀ η₀ v ∧
      (∀ s : ℝ, (s : ℂ) ∈ Ω → R (v s) = v s) ∧
      ∀ i ≤ ℓ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ i (u (φ n)) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
        (iteratedFDerivWithin ℝ i v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) atTop
        ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  set H := (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}
  -- Pass to a finite exponent `2 < q ≤ p` for the estimates.
  obtain ⟨q, hq2, hqp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  have hqp : (q : ℝ≥0∞) ≤ p := hqp.le
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨one_le_two.trans hq2.le⟩
  have huq (n : ℕ) := (hu n).mono_exponent hqp
  -- Uniform `W^{ℓ+1,q}` bounds up to the real axis, read in the coordinates of a basis.
  have b := Module.finBasis ℝ V
  obtain ⟨φ, hφ, v, -, ⟨V', hHV', -, hvV'⟩, hconv⟩ :=
    b.exists_subseq_memWkpLoc_inter_setOf_im_nonneg_tendstoLocallyUniformlyOn_iteratedFDeriv
      (k := ℓ) hq2 fun W hWc hWΩ i =>
        (exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane hq2 ENNReal.coe_ne_top hR hJ hη
          (fun _ => exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly hJ hJt)
          (fun _ => exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly hη hηt) hJ2
          huq huR hJR hK (fun W hWc hWΩ => (hd W hWc hWΩ).elim fun _ =>
            exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le hqp <| measure_ne_top_of_subset
              ((Opens.coe_upperHalf_subset W).trans (inter_subset_left.trans subset_closure))
              hWc.measure_lt_top.ne) hWc hWΩ).elim
          fun _ hM => b.exists_forall_wkp_repr_le i fun n =>
            (eLpNormWkp_mono_set (Opens.coe_upperHalf_subset W)).trans (hM n)
  -- Each `u n` agrees on `H` with a map of class `C^ℓ` on an open neighbourhood of `H`.
  choose W hHW g hg hug using fun n => exists_contDiffOn_eqOn_of_isWeakCauchyRiemannOn_halfPlane
    hq2 ENNReal.coe_ne_top hR (hJ n) (hη n) (hJ2 n) (huq n) (huR n) (hJR n)
  have hconv' (i : ℕ) (hi : i ≤ ℓ) := hconv g (fun n => ⟨W n, (W n).isOpen, hHW n, hg n⟩)
    (fun n => ae_restrict_of_forall_mem Ω.isOpen.measurableSet_inter_setOf_im_nonneg (hug n)) i hi
  have hval (z : ℂ) (hz : z ∈ H) : Tendsto (fun n => u (φ n) z) atTop (𝓝 (v z)) :=
    ((tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1 (hconv' 0 (Nat.zero_le ℓ))).tendsto_at
      hz).congr fun n => (hug (φ n) hz).symm
  have hvH : ContDiffOn ℝ ℓ v H := hvV'.mono hHV'
  -- On `H`, derivatives within `H` are those of `C^ℓ` maps agreeing with the given one on `H`.
  have hwithin {f h : ℂ → V} {O : Set ℂ} (hO : IsOpen O) (hHO : H ⊆ O) (hh : ContDiffOn ℝ ℓ h O)
      (hfh : EqOn f h H) {i : ℕ} (hi : i ≤ ℓ) :
      EqOn (iteratedFDerivWithin ℝ i f H) (iteratedFDeriv ℝ i h) H := fun z hz => by
    rw [iteratedFDerivWithin_congr hfh hz]
    exact iteratedFDerivWithin_eq_iteratedFDeriv Ω.isOpen.uniqueDiffOn_inter_setOf_im_nonneg
      ((hh.of_le (by exact_mod_cast hi)).contDiffAt (hO.mem_nhds (hHO hz))) hz
  refine ⟨φ, v, hφ, hvH, isWeakCauchyRiemannOn_halfPlane_of_tendsto hp hℓ (fun n => hJ (φ n))
    (fun n => hη (φ n)) (fun i hi => (hJt i hi).comp_tendsto hφ.tendsto_atTop)
    (fun i hi => (hηt i hi).comp_tendsto hφ.tendsto_atTop) (fun n => hJ2 (φ n))
    (fun n => hu (φ n)) (fun K hKH hKc => (hK K hKH hKc).imp fun _ h => ⟨h.1, fun n => h.2 (φ n)⟩)
    (fun W hWc hWΩ => (hd W hWc hWΩ).imp fun _ hc n => hc (φ n)) hvH hval,
    fun s hs => ?_, fun i hi => ?_⟩
  · -- The fixed space of `R` is closed, so the boundary condition passes to the limit.
    have hsH : (s : ℂ) ∈ H := ⟨hs, by simp⟩
    exact tendsto_nhds_unique (((R.continuous.tendsto _).comp (hval s hsH)).congr
      fun n => huR (φ n) s hs) (hval s hsH)
  · exact ((hconv' i hi).congr fun n =>
      (hwithin (W (φ n)).isOpen (hHW (φ n)) (hg (φ n)) (hug (φ n)) hi).symm).congr_right
      (hwithin V'.isOpen hHV' hvV' (fun _ _ => rfl) hi).symm

end TauCeti
