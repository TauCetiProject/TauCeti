/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Reduction
public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport
public import TauCeti.Analysis.Fredholm.Parametric
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Sign
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Orientations of determinant lines across a regular crossing

Let `T : ℝ → E →L[ℝ] F` be a path of operators between real Banach spaces, Fredholm at `t₀` and
differentiable there with derivative `T'`. The **crossing map** of the path at `t₀` is

`Γ : ker T(t₀) → F ⧸ range T(t₀)`,  `v ↦ [T' v]`,

the map `ContinuousLinearMap.parameterToCoker` induced by the restriction of `T'` to
`ker T(t₀)`.

The crossing is *regular* when `Γ` is bijective. Then `T(t)` is bijective for every `t ≠ t₀` near
`t₀` (`TauCeti.eventually_bijective_of_bijective_parameterToCoker`), so near `t₀` the determinant
lines of the path carry, away from `t₀`, the orientations given by bijectivity
(`LinearMap.detLineEquivOfBijective`). This file shows that a continuous orientation of the
determinant lines (`TauCeti.IsDetLineCoherentOn`) changes its sign relative to these by
`(-1) ^ k` across `t₀`, where `k = dim ker T(t₀)`
(`TauCeti.IsDetLineCoherentOn.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow`).
Over an interval `[a, b]` around `t₀` on which `T(t)` is bijective for `t ≠ t₀`, the sign of `v b`
is `(-1) ^ k` times that of `v a`
(`TauCeti.IsDetLineCoherentOn.sign_detLineEquivOfBijective_eq_neg_one_pow_mul`). Equivalently,
orientation transport (`TauCeti.detLineOrientationTransport`) from `a` to `b` carries the
orientation given by bijectivity at `a` to `(-1) ^ k` times the orientation given by bijectivity
at `b` (`TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`), so it multiplies
the determinant sign of every orientation by `(-1) ^ k`
(`TauCeti.detLineSign_detLineOrientationTransport_eq_neg_one_pow_mul`), and such
intervals exist around every regular crossing
(`TauCeti.exists_detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`).

So along a path of Fredholm operators the determinant sign of the bijective members, read through
a continuous orientation, is constant on intervals of bijectivity
(`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijective_symm_one`) and changes by
`(-1) ^ k` at each regular crossing with a kernel of dimension `k`. In Taubes's count of
pseudoholomorphic curves, the determinant signs of the normal operators of a curve, and of their
twists by the real flat lines of a torus, are signs of this kind: along a path of almost complex
structures they change only where the operator degenerates, and by `(-1) ^ k` where it crosses
regularly.

For `k = 1` this is the change of sign of the trivial zero at a pitchfork point
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_pitchfork_of_isDetLineCoherentOn`), whose
linearizations cross regularly with a kernel of dimension one.

**The reduction.** Let `K = ker T(t₀)`, let `r : E → K` be a continuous projection onto `K`, and
let `σ = T'|_K : K → F`. Since `Γ` is bijective, `σ (K)` is a complement of the range of `T(t₀)`,
and the map `C(t) (e, w) = (T(t) e + σ w, r e)` is invertible at `t = t₀`: a kernel chart of
`T(t₀)`. For `t` near `t₀` it stays invertible, and `A(t) v = -w`, for the solution of
`C(t) (e, w) = (0, v)`, is a finite-dimensional reduction of `T(t)`: every solution of
`T(t) e + σ w = 0` has `A(t) (r e) + w = 0`. At `t₀` the solution of `C(t₀) (e, w) = (0, v)` is
`(v, 0)`, so `A(t₀) = 0`; differentiating `C(t)⁻¹` gives `A'(t₀) v = w₁`, where
`C(t₀) (e₁, w₁) = (T' v, 0)`, whose solution is `(0, v)`. So `A'(t₀)` is the identity of `K`, and
`det A(t)` has the sign of `(t - t₀) ^ k` (`TauCeti.eventually_sign_det_eq_of_hasDerivAt`, the
finite-dimensional model). The reading of an orientation in the chart is the sign of `det A(t)` up
to a fixed sign (`TauCeti.IsDetLineCoherentOn.exists_eventually_sign_detLineEquivOfBijective_eq`).

## Main results

* `TauCeti.eventually_bijective_of_bijective_parameterToCoker`: near a regular crossing, the members
  of the path other than `T(t₀)` are bijective.
* `TauCeti.IsDetLineCoherentOn.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow`: across
  a regular crossing, a continuous orientation changes its sign relative to the bijectivity
  orientations by `(-1) ^ dim ker T(t₀)`.
* `TauCeti.IsDetLineCoherentOn.sign_detLineEquivOfBijective_eq_neg_one_pow_mul`: the same over an
  interval around `t₀` of bijective operators other than `T(t₀)`.
* `TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`: orientation transport
  across a regular crossing carries the bijectivity orientation to `(-1) ^ dim ker T(t₀)` times
  the bijectivity orientation.
* `TauCeti.detLineSign_detLineOrientationTransport_eq_neg_one_pow_mul`: so orientation
  transport across a regular crossing multiplies the determinant sign of every orientation by
  `(-1) ^ dim ker T(t₀)`.
* `TauCeti.exists_detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`: the local form,
  for all `a < t₀ < b` close to `t₀`.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33, §4 (regular crossings).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

open Filter Set Topology Module ContinuousLinearMap

namespace TauCeti

/-! ### The reduction at a regular crossing -/

section Crossing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ → E →L[ℝ] F} {T' : E →L[ℝ] F} {t₀ : ℝ}

/-- **The reduction at a regular crossing.** Let `T(t₀)` be Fredholm with kernel `K`, let `T` have
derivative `T'` at `t₀`, and let the crossing map of `T'` at `T(t₀)` be bijective. Then there are a
projection `r : E → K` and a family `A(t)` of endomorphisms of `K` such that `σ = T'|_K` and `r`
give a kernel chart of `T(t)` for `t` near `t₀`, every solution of `T(t) e + σ w = 0` has
`A(t) (r e) + w = 0`, `A(t₀) = 0`, and `A` has derivative the identity at `t₀`. -/
private theorem exists_reduction_of_bijective_parameterToCoker (hF : IsFredholm (T t₀))
    (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL))) :
    ∃ (r : E →L[ℝ] LinearMap.ker (T t₀ : E →ₗ[ℝ] F))
      (A : ℝ → LinearMap.ker (T t₀ : E →ₗ[ℝ] F) →L[ℝ] LinearMap.ker (T t₀ : E →ₗ[ℝ] F)),
      (((T t₀).coprod (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL)).prod
        (r ∘L fst ℝ E _)).IsInvertible ∧ A t₀ = 0 ∧
      HasDerivAt A (ContinuousLinearMap.id ℝ _) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, (((T t).coprod (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL)).prod
        (r ∘L fst ℝ E _)).IsInvertible ∧
        ∀ e w, T t e + (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL) w = 0 →
          A t (r e) + w = 0 := by
  set K := LinearMap.ker (T t₀ : E →ₗ[ℝ] F)
  have : FiniteDimensional ℝ K := hF.finite_ker
  obtain ⟨r, hr⟩ := hF.closedComplemented_ker
  set σ : K →L[ℝ] F := T' ∘L K.subtypeL
  -- The chart `C(t) (e, w) = (T(t) e + σ w, r e)`, invertible at `t₀`.
  set C : ℝ → E × K →L[ℝ] F × K := fun t ↦ ((T t).coprod σ).prod (r ∘L fst ℝ E K)
  have h₀ : (C t₀).IsInvertible := isInvertible_prod_coprod_of_bijective_parameterToCoker hΓ hr
  have hX₀C (x : E × K) : (C t₀).inverse (C t₀ x) = x := h₀.inverse_apply_self x
  -- `C(t₀)⁻¹ (0, v) = (v, 0)` and `C(t₀)⁻¹ (T' v, 0) = (0, v)` for `v ∈ K`.
  have hX₀v (v : K) : (C t₀).inverse (0, v) = ((v : E), 0) := by
    rw [← hX₀C ((v : E), 0)]
    congr 1
    simp [C, σ, hr]
  have hX₀T' (v : K) : (C t₀).inverse (T' v, 0) = (0, v) := by
    rw [← hX₀C (0, v)]
    congr 1
    simp [C, σ]
  have hC : HasDerivAt C (inl ℝ F K ∘L (T' ∘L fst ℝ E K)) t₀ := hT.clm_prod_coprod_const σ _
  -- The reduction `A(t) v = -w` for the solution of `C(t) (e, w) = (0, v)`.
  set A : ℝ → K →L[ℝ] K := fun t ↦ -(snd ℝ E K ∘L ((C t).inverse ∘L inr ℝ F K))
  refine ⟨r, A, h₀, ?_, ?_, ?_⟩
  · ext v
    simp [A, hX₀v]
  · have h := (((hasDerivAt_const t₀ (snd ℝ E K)).clm_comp
      ((hC.clm_inverse_of_completeSpace h₀).clm_comp (hasDerivAt_const t₀ (inr ℝ F K)))).neg)
    convert h using 1
    ext v
    simp [hX₀v, hX₀T']
  · -- Near `t₀`, `C(t)` stays invertible and `C(t)⁻¹ (0, r e) = (e, w)` for every solution.
    filter_upwards [hC.continuousAt.eventually h₀.eventually_nhds] with t ht
    refine ⟨ht, fun e w hew ↦ ?_⟩
    have hCe : C t (e, w) = (0, r e) := by simp [C, hew]
    have hsol : (C t).inverse (0, r e) = (e, w) := by rw [← hCe, ht.inverse_apply_self]
    simp [A, hsol]

/-! ### Regular crossings -/

/-- **Bijectivity near a regular crossing.** Let `T(t₀)` be Fredholm, let `T` have derivative `T'`
at `t₀`, and let the crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be bijective. Then
`T(t)` is bijective for every `t ≠ t₀` near `t₀`. -/
theorem eventually_bijective_of_bijective_parameterToCoker (hF : IsFredholm (T t₀))
    (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL))) :
    ∀ᶠ t in 𝓝[≠] t₀, Function.Bijective (T t) := by
  obtain ⟨r, A, -, hA₀, hA, hev⟩ := exists_reduction_of_bijective_parameterToCoker hF hT hΓ
  have : FiniteDimensional ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) := hF.finite_ker
  filter_upwards [eventually_sign_det_eq_of_hasDerivAt hA hA₀ (by simp),
    nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t hdet ⟨hC, hK⟩ hne
  refine bijective_of_bijective_reduction hC hK ?_
  -- `det A(t)` has the sign of `(t - t₀) ^ k`, which is not zero.
  have hd : LinearMap.det (A t : LinearMap.ker (T t₀ : E →ₗ[ℝ] F) →ₗ[ℝ]
      LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) ≠ 0 := by
    intro h0
    rw [h0, sign_zero, ContinuousLinearMap.coe_id, LinearMap.det_id, sign_one, mul_one] at hdet
    exact pow_ne_zero _ (sign_ne_zero.2 (sub_ne_zero.2 hne)) hdet.symm
  exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hd.isUnit)

/-- **Continuous orientations across a regular crossing.** Let `T(t₀)` be Fredholm, let `T` have
derivative `T'` at `t₀`, and let the crossing map of `T'` at `T(t₀)` be bijective. Let `v` be a
continuous orientation of the determinant lines of `T` over a neighbourhood `s` of `t₀`. Then
there is a sign `ε ≠ 0` such that, for every `t ≠ t₀` near `t₀`, `T(t)` is bijective and `v t`
reads with the sign `ε · sign (t - t₀) ^ k` in the trivialization of its determinant line given by
bijectivity (`LinearMap.detLineEquivOfBijective`), where `k = dim ker T(t₀)`. So the sign of `v`
relative to the orientations given by bijectivity changes by `(-1) ^ k` across `t₀`. -/
theorem IsDetLineCoherentOn.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow
    {v : ∀ t, (T t : E →ₗ[ℝ] F).detLine} {s : Set ℝ} (hv : IsDetLineCoherentOn T v s)
    (hs : s ∈ 𝓝 t₀) (hF : IsFredholm (T t₀)) (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL))) :
    ∃ ε : SignType, ε ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] t₀, ∃ hb : Function.Bijective (T t),
      SignType.sign ((T t : E →ₗ[ℝ] F).detLineEquivOfBijective hb (v t)) =
        ε * SignType.sign (t - t₀) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) := by
  obtain ⟨r, A, h₀, hA₀, hA, hev⟩ := exists_reduction_of_bijective_parameterToCoker hF hT hΓ
  have : FiniteDimensional ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) := hF.finite_ker
  -- In the chart of the reduction, `v` reads with a fixed sign times the sign of `det A(t)`.
  obtain ⟨ε, hε, hsign⟩ := hv.exists_eventually_sign_detLineEquivOfBijective_eq
    (mem_of_mem_nhds hs) hT.continuousAt.continuousWithinAt h₀
  rw [nhdsWithin_eq_nhds.2 hs] at hsign
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_bijective_of_bijective_parameterToCoker hF hT hΓ,
    eventually_sign_det_eq_of_hasDerivAt hA hA₀ (by simp), nhdsWithin_le_nhds hev,
    nhdsWithin_le_nhds hsign] with t hb hdet ⟨_, hK⟩ ht
  refine ⟨hb, ?_⟩
  rw [ht hb (A t) hK, hdet]
  simp

/-- **The sign of a continuous orientation across a regular crossing.** Let `T(t₀)` be Fredholm,
let `T` have derivative `T'` at `t₀`, and let the crossing map of `T'` at `T(t₀)` be bijective. Let
`a < t₀ < b`, let `T` be continuous on `[a, b]` and bijective on `[a, b]` except at `t₀`, and let
`v` be a continuous orientation of the determinant lines of `T` over `[a, b]`. Then the sign with
which `v b` reads in the trivialization given by bijectivity is `(-1) ^ k` times that of `v a`,
where `k = dim ker T(t₀)`. -/
theorem IsDetLineCoherentOn.sign_detLineEquivOfBijective_eq_neg_one_pow_mul {a b : ℝ}
    {v : ∀ t, (T t : E →ₗ[ℝ] F).detLine} (hv : IsDetLineCoherentOn T v (Icc a b))
    (hat : a < t₀) (htb : t₀ < b) (hTc : ContinuousOn T (Icc a b))
    (hbij : ∀ t ∈ Icc a b, t ≠ t₀ → Function.Bijective (T t)) (hF : IsFredholm (T t₀))
    (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL))) :
    SignType.sign ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective
        (hbij b (right_mem_Icc.2 (hat.trans htb).le) htb.ne') (v b)) =
      (-1) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) *
        SignType.sign ((T a : E →ₗ[ℝ] F).detLineEquivOfBijective
          (hbij a (left_mem_Icc.2 (hat.trans htb).le) hat.ne) (v a)) := by
  -- Near `t₀`, `v` reads with the sign `ε · sign (t - t₀) ^ k`; choose `a' ∈ (a, t₀)` and
  -- `b' ∈ (t₀, b)` there.
  obtain ⟨ε, -, hε⟩ :=
    hv.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow (Icc_mem_nhds hat htb) hF hT hΓ
  obtain ⟨a', ⟨_, ha'⟩, ha'I⟩ := ((hε.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).and
    (Ioo_mem_nhdsLT hat)).exists
  obtain ⟨b', ⟨_, hb'⟩, hb'I⟩ := ((hε.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).and
    (Ioo_mem_nhdsGT htb)).exists
  -- `T` is bijective on `[a, a']` and on `[b', b]`, so the sign of `v` is constant there.
  have hIa : uIcc a a' ⊆ Icc a b :=
    (uIcc_of_le ha'I.1.le).subset.trans (Icc_subset_Icc le_rfl (ha'I.2.trans htb).le)
  have hIb : uIcc b' b ⊆ Icc a b :=
    (uIcc_of_le hb'I.2.le).subset.trans (Icc_subset_Icc (hat.trans hb'I.1).le le_rfl)
  have hsa := sign_detLineEquivOfBijective_eq_of_forall_bijective (hTc.mono hIa) (hv.mono hIa)
    (fun u hu ↦ hbij u (hIa hu) (((uIcc_of_le ha'I.1.le).subset hu).2.trans_lt ha'I.2).ne)
  have hsb := sign_detLineEquivOfBijective_eq_of_forall_bijective (hTc.mono hIb) (hv.mono hIb)
    (fun u hu ↦ hbij u (hIb hu) (hb'I.1.trans_le ((uIcc_of_le hb'I.2.le).subset hu).1).ne')
  -- So `v a` reads with the sign `ε (-1) ^ k` and `v b` with the sign `ε`.
  have h₁ := hsa.trans ha'
  rw [sign_neg (sub_neg.2 ha'I.2)] at h₁
  have h₂ := hsb.symm.trans hb'
  rw [sign_pos (sub_pos.2 hb'I.1), one_pow, mul_one] at h₂
  rw [h₂, h₁, mul_left_comm, ← mul_pow]
  simp

/-- **Orientation transport across a regular crossing.** Let `T(t₀)` be Fredholm, let `T` have
derivative `T'` at `t₀`, and let the crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be
bijective. Let `a < t₀ < b`, and let `T` be continuous and Fredholm on `[a, b]` and bijective on
`[a, b]` except at `t₀`. Then orientation transport from `a` to `b` carries the orientation of the
determinant line of `T(a)` given by bijectivity to `(-1) ^ k` times the orientation of the
determinant line of `T(b)` given by bijectivity, where `k = dim ker T(t₀)`. -/
theorem detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul {a b : ℝ} (hat : a < t₀)
    (htb : t₀ < b) (hTab : ContinuousOn T (uIcc a b)) (hFab : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hbij : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective (T t)) (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL))) :
    detLineOrientationTransport a b hTab hFab
        (rayOfNeZero ℝ (((T a : E →ₗ[ℝ] F).detLineEquivOfBijective
          (hbij a left_mem_uIcc hat.ne)).symm 1) (by simp)) =
      ((-1 : ℝˣ) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F))) •
        rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijective
          (hbij b right_mem_uIcc htb.ne')).symm 1) (by simp) := by
  have hab : uIcc a b = Icc a b := uIcc_of_le (hat.trans htb).le
  have hF := hFab t₀ (Icc_subset_uIcc ⟨hat.le, htb.le⟩)
  set k := finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F))
  set ga := ((T a : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij a left_mem_uIcc hat.ne)).symm 1
  set gb := ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij b right_mem_uIcc htb.ne')).symm 1
  have hga : ga ≠ 0 := by simp [ga]
  have hgb : gb ≠ 0 := by simp [gb]
  -- The coherent family `v` through `ga` ends at `c_b • gb` with `sign c_b = (-1) ^ k`.
  obtain ⟨v, hva, hv⟩ := exists_isDetLineCoherentOn_Icc (hab ▸ hTab) (hab ▸ hFab)
    (left_mem_Icc.2 (hat.trans htb).le) hga
  have hs := hv.sign_detLineEquivOfBijective_eq_neg_one_pow_mul hat htb (hab ▸ hTab)
    (hab ▸ hbij) hF hT hΓ
  rw [hva] at hs
  simp only [ga, LinearEquiv.apply_symm_apply, sign_one, mul_one] at hs
  have hvb := (LinearEquiv.apply_smul_symm_one
    ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij b right_mem_uIcc htb.ne')) (v b)).symm
  have hv' : IsDetLineCoherentOn T v (uIcc a b) := by rwa [hab]
  have hva' : v a = (1 : ℝ) • ga := by rw [hva, one_smul]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow] at hs ⊢
    rw [one_smul]
    refine detLineOrientationTransport_rayOfNeZero_of_mul_pos hTab hFab hv' hva' hvb hga hgb ?_
    rwa [one_mul, ← sign_eq_one_iff]
  · rw [hk.neg_one_pow] at hs ⊢
    rw [smul_rayOfNeZero]
    simp only [Units.smul_def, Units.val_neg, Units.val_one]
    refine detLineOrientationTransport_rayOfNeZero_of_mul_neg hTab hFab hv' hva' hvb hga hgb ?_
    rwa [one_mul, ← sign_eq_neg_one_iff]

/-- **Determinant signs across a regular crossing.** Let `T(t₀)` be Fredholm, let `T` have
derivative `T'` at `t₀`, and let the crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be
bijective. Let `a < t₀ < b`, and let `T` be continuous and Fredholm on `[a, b]` and bijective on
`[a, b]` except at `t₀`. Then orientation transport from `a` to `b` multiplies the determinant sign
(`Module.Ray.detLineSign`) of every orientation of the determinant line of `T(a)` by `(-1) ^ k`,
where `k = dim ker T(t₀)`. -/
theorem detLineSign_detLineOrientationTransport_eq_neg_one_pow_mul {a b : ℝ}
    (hat : a < t₀) (htb : t₀ < b) (hTab : ContinuousOn T (uIcc a b))
    (hFab : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hbij : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective (T t)) (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL)))
    (o : Module.Ray ℝ (T a : E →ₗ[ℝ] F).detLine) :
    (detLineOrientationTransport a b hTab hFab o).detLineSign =
      (-1) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) * o.detLineSign := by
  have ha := hbij a left_mem_uIcc hat.ne
  have hb := hbij b right_mem_uIcc htb.ne'
  have htr := detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul hat htb hTab hFab hbij hT
    hΓ
  -- The orientation given by bijectivity at `b`, scaled by `(-1) ^ k`, has sign `(-1) ^ k`.
  have hsb : (((-1 : ℝˣ) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F))) •
      rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijective hb).symm 1)
        (by simp)).detLineSign = (-1) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) := by
    rw [smul_rayOfNeZero, Module.Ray.detLineSign_rayOfNeZero hb, Units.smul_def,
      LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    simp [sign_pow]
  -- At the bijective `T(a)` the orientation `o` is that of bijectivity or its opposite.
  rcases hs : o.detLineSign with _ | _ | _
  · exact absurd ha ((Module.Ray.detLineSign_eq_zero_iff o).1 hs)
  · rw [(Module.Ray.detLineSign_eq_neg_one_iff ha o).1 hs, detLineOrientationTransport_neg, htr,
      Module.Ray.detLineSign_neg, hsb, SignType.neg_eq_neg_one, mul_neg_one]
  · rw [(Module.Ray.detLineSign_eq_one_iff ha o).1 hs, htr, hsb, SignType.pos_eq_one, mul_one]

/-- **Orientation transport across a regular crossing, locally.** Let `T(t₀)` be Fredholm, let `T`
have derivative `T'` at `t₀` and be continuous near `t₀`, and let the crossing map
`ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be bijective. Then for `a < t₀ < b` close to `t₀` the
path is continuous and Fredholm on `[a, b]`, `T(a)` and `T(b)` are bijective, and orientation
transport from `a` to `b` carries the orientation of the determinant line of `T(a)` given by
bijectivity to `(-1) ^ k` times the orientation of the determinant line of `T(b)` given by
bijectivity, where `k = dim ker T(t₀)`. -/
theorem exists_detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul
    (hF : IsFredholm (T t₀)) (hT : HasDerivAt T T' t₀) (hc : ∀ᶠ t in 𝓝 t₀, ContinuousAt T t)
    (hΓ : Function.Bijective
      (parameterToCoker (T t₀) (T' ∘L (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)).subtypeL))) :
    ∃ δ > 0, ∀ a ∈ Ioo (t₀ - δ) t₀, ∀ b ∈ Ioo t₀ (t₀ + δ),
      ∃ (hTab : ContinuousOn T (uIcc a b)) (hFab : ∀ t ∈ uIcc a b, IsFredholm (T t))
        (ha : Function.Bijective (T a)) (hb : Function.Bijective (T b)),
        detLineOrientationTransport a b hTab hFab
            (rayOfNeZero ℝ (((T a : E →ₗ[ℝ] F).detLineEquivOfBijective ha).symm 1) (by simp)) =
          ((-1 : ℝˣ) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F))) •
            rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijective hb).symm 1) (by simp) := by
  -- Near `t₀` the path is continuous and Fredholm, and bijective away from `t₀`.
  have hFev : ∀ᶠ t in 𝓝 t₀, IsFredholm (T t) :=
    hT.continuousAt.eventually (hF.eventually_isFredholm_and_index_eq.mono fun _ h ↦ h.1)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (hc.and hFev)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_bijective_of_bijective_parameterToCoker hF hT hΓ))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha b hb ↦ ?_⟩
  have hab : uIcc a b = Icc a b := uIcc_of_le (ha.2.trans hb.1).le
  have hdist (u : ℝ) (hu : u ∈ uIcc a b) : dist u t₀ < min δ₁ δ₂ := by
    rw [hab] at hu
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, hb.2, hu.1, hu.2]
  have hcont (u) (hu : u ∈ uIcc a b) := h₁ ((hdist u hu).trans_le (min_le_left _ _))
  have hbij (u) (hu : u ∈ uIcc a b) (hne : u ≠ t₀) : Function.Bijective (T u) :=
    h₂ ((hdist u hu).trans_le (min_le_right _ _)) hne
  have hTab : ContinuousOn T (uIcc a b) := fun u hu ↦ (hcont u hu).1.continuousWithinAt
  exact ⟨hTab, fun u hu ↦ (hcont u hu).2, hbij a left_mem_uIcc ha.2.ne,
    hbij b right_mem_uIcc hb.1.ne', detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul
      ha.2 hb.1 hTab (fun u hu ↦ (hcont u hu).2) hbij hT hΓ⟩

end Crossing

end TauCeti
