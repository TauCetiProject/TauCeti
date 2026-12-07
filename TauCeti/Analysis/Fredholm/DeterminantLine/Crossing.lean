/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Reduction
public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Sign
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Orientations of determinant lines across a regular crossing

Let `T : ℝ → E →L[ℝ] F` be a path of operators between real Banach spaces, Fredholm at `t₀` and
differentiable there with derivative `T'`. The **crossing map** of the path at `t₀`
(`LinearMap.crossingMap`) is

`Γ : ker T(t₀) → F ⧸ range T(t₀)`,  `v ↦ [T' v]`.

The crossing is *regular* when `Γ` is bijective. Then `T(t)` is bijective for every `t ≠ t₀` near
`t₀` (`TauCeti.eventually_bijective_of_bijective_crossingMap`), so near `t₀` the determinant lines
of the path carry, away from `t₀`, the orientations given by bijectivity
(`LinearMap.detLineEquivOfBijective`). This file shows that a continuous orientation of the
determinant lines (`TauCeti.IsDetLineCoherentOn`) changes its sign relative to these by
`(-1) ^ k` across `t₀`, where `k = dim ker T(t₀)`
(`TauCeti.IsDetLineCoherentOn.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow`).
Over an interval `[a, b]` around `t₀` on which `T(t)` is bijective for `t ≠ t₀`, the sign of `v b`
is `(-1) ^ k` times that of `v a`
(`TauCeti.IsDetLineCoherentOn.sign_detLineEquivOfBijective_eq_neg_one_pow_mul`). Equivalently,
orientation transport (`TauCeti.detLineOrientationTransport`) from `a` to `b` carries the
orientation given by bijectivity at `a` to `(-1) ^ k` times the orientation given by bijectivity
at `b` (`TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`), and such intervals
exist around every regular crossing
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

## Main definitions

* `LinearMap.crossingMap f g`: the map `ker f → N ⧸ range f`, `v ↦ [g v]`.

## Main results

* `TauCeti.eventually_bijective_of_bijective_crossingMap`: near a regular crossing, the members
  of the path other than `T(t₀)` are bijective.
* `TauCeti.IsDetLineCoherentOn.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow`: across
  a regular crossing, a continuous orientation changes its sign relative to the bijectivity
  orientations by `(-1) ^ dim ker T(t₀)`.
* `TauCeti.IsDetLineCoherentOn.sign_detLineEquivOfBijective_eq_neg_one_pow_mul`: the same over an
  interval around `t₀` of bijective operators other than `T(t₀)`.
* `TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`: orientation transport
  across a regular crossing carries the bijectivity orientation to `(-1) ^ dim ker T(t₀)` times
  the bijectivity orientation.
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

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The **crossing map** of `g` at `f`: the map `ker f → N ⧸ range f`, `v ↦ [g v]`. For a path
of operators `T(t)` with derivative `T'` at `t₀`, the crossing map of `T'` at `T(t₀)` measures how
the path leaves the degenerate operator `T(t₀)`; the crossing is regular when it is bijective. -/
def crossingMap (f g : M →ₗ[R] N) : ker f →ₗ[R] N ⧸ range f :=
  (range f).mkQ ∘ₗ g ∘ₗ (ker f).subtype

@[simp]
theorem crossingMap_apply (f g : M →ₗ[R] N) (v : ker f) :
    crossingMap f g v = Submodule.Quotient.mk (g v) := by
  simp [crossingMap]

end LinearMap

namespace TauCeti

/-! ### The reduction at a regular crossing -/

section Crossing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ → E →L[ℝ] F} {T' : E →L[ℝ] F} {t₀ : ℝ}

/-- At a regular crossing, the stabilizer `σ = T'|_K` on `K = ker T(t₀)` and a projection
`r : E → K` give a kernel chart of `T(t₀)`. -/
private theorem isInvertible_prod_coprod_of_bijective_crossingMap {T₀ : E →L[ℝ] F}
    (hΓ : Function.Bijective (LinearMap.crossingMap (T₀ : E →ₗ[ℝ] F) T'))
    {r : E →L[ℝ] LinearMap.ker (T₀ : E →ₗ[ℝ] F)}
    (hr : ∀ k : LinearMap.ker (T₀ : E →ₗ[ℝ] F), r k = k) :
    ((T₀.coprod (T' ∘L (LinearMap.ker (T₀ : E →ₗ[ℝ] F)).subtypeL)).prod
      (r ∘L fst ℝ E _)).IsInvertible := by
  refine isInvertible_iff_bijective.2 ⟨(injective_iff_map_eq_zero _).2 fun ⟨e, w⟩ h ↦ ?_,
    fun ⟨f, v⟩ ↦ ?_⟩
  · simp only [ContinuousLinearMap.prod_apply, coprod_apply, comp_apply, coe_fst',
      Submodule.coe_subtypeL, Submodule.coe_subtype, Prod.mk_eq_zero] at h
    -- `[T' w] = [-T₀ e] = 0`, so `w = 0`; then `e ∈ ker T₀` and `e = r e = 0`.
    have hw : w = 0 := hΓ.1 (by
      rw [LinearMap.crossingMap_apply, map_zero, Submodule.Quotient.mk_eq_zero]
      exact ⟨-e, by simpa using neg_eq_of_add_eq_zero_right h.1⟩)
    subst hw
    have he : e ∈ LinearMap.ker (T₀ : E →ₗ[ℝ] F) := by simpa using h.1
    have : (⟨e, he⟩ : LinearMap.ker (T₀ : E →ₗ[ℝ] F)) = 0 := by
      rw [← hr ⟨e, he⟩]
      exact h.2
    simpa using congrArg Subtype.val this
  · -- Choose `w` with `[T' w] = [f]`, then `e₀` with `T₀ e₀ = f - T' w`, and correct `e₀` along
    -- the kernel so that `r e = v`.
    obtain ⟨w, hw⟩ := hΓ.2 (Submodule.Quotient.mk f)
    obtain ⟨e₀, he₀⟩ := (Submodule.Quotient.eq _).1 hw.symm
    refine ⟨(e₀ + ((v - r e₀ : LinearMap.ker (T₀ : E →ₗ[ℝ] F)) : E), w), Prod.ext ?_ ?_⟩
    · simp only [coe_coe, LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply] at he₀
      simp [he₀]
    · simp [hr]

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Bijectivity from a bijective reduction.** If `σ` and `r` give a kernel chart of `T`, and an
endomorphism `A` of `V` with `A (r e) + w = 0` for every solution of `T e + σ w = 0` is bijective,
then `T` is bijective. -/
private theorem bijective_of_bijective_reduction {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T₀ : E →L[ℝ] F} {σ : V →L[ℝ] F} {r : E →L[ℝ] V}
    (h : ((T₀.coprod σ).prod (r ∘L fst ℝ E V)).IsInvertible) {A : V →L[ℝ] V}
    (hK : ∀ e w, T₀ e + σ w = 0 → A (r e) + w = 0) (hA : Function.Bijective A) :
    Function.Bijective T₀ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun e he ↦ ?_, fun f ↦ ?_⟩
  · -- `A (r e) = 0`, so `r e = 0`, and the chart sends `(e, 0)` to `0`.
    have hre : r e = 0 := hA.1 (by simpa using hK e 0 (by simp [he]))
    have := h.bijective.1 (a₁ := (e, 0)) (a₂ := 0) (by simp [he, hre])
    exact congrArg Prod.fst this
  · -- Solve `T e + σ w = f` with `r e = 0`, then cancel `σ w` by a solution of
    -- `T e₁ + σ w₁ = 0` with `r e₁ = A⁻¹ w`, for which `w₁ = -w`.
    obtain ⟨⟨e, w⟩, hew⟩ := h.bijective.2 (f, 0)
    obtain ⟨v, rfl⟩ := hA.2 w
    obtain ⟨⟨e₁, w₁⟩, hew₁⟩ := h.bijective.2 (0, v)
    simp only [ContinuousLinearMap.prod_apply, coprod_apply, comp_apply, coe_fst',
      Prod.mk.injEq] at hew hew₁
    have hw₁ : w₁ = -A v := by
      have := hK e₁ w₁ hew₁.1
      rw [hew₁.2] at this
      exact eq_neg_of_add_eq_zero_right this
    refine ⟨e + e₁, ?_⟩
    rw [map_add, ← hew.1, ← sub_eq_zero]
    have h₁ := hew₁.1
    rw [hw₁, map_neg] at h₁
    rw [← h₁]
    abel

omit [CompleteSpace E] [CompleteSpace F] in
/-- The bordered operators `(e, w) ↦ (T(t) e + σ w, q (e, w))` of a kernel chart along a path `T`
with derivative `T'` at `t₀` have there the derivative `(e, w) ↦ (T' e, 0)`. -/
private theorem hasDerivAt_prod_coprod {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hT : HasDerivAt T T' t₀) (σ : V →L[ℝ] F)
    (q : E × V →L[ℝ] G) :
    HasDerivAt (fun t ↦ ((T t).coprod σ).prod q) (inl ℝ F G ∘L (T' ∘L fst ℝ E V)) t₀ := by
  -- `S ↦ inl ∘ S ∘ fst` is a continuous linear map of operators, and the bordered operator is
  -- its value at `T(t)` plus a constant `D`.
  set Φ : (E →L[ℝ] F) →L[ℝ] (E × V →L[ℝ] F × G) :=
    ((compL ℝ (E × V) E (F × G)).flip (fst ℝ E V)).comp (compL ℝ E F (F × G) (inl ℝ F G))
  have hΦ (S : E →L[ℝ] F) : Φ S = inl ℝ F G ∘L (S ∘L fst ℝ E V) := by
    ext x <;> simp [Φ]
  set D : E × V →L[ℝ] F × G := ((0 : E →L[ℝ] F).coprod σ).prod q
  have hC : (fun t ↦ ((T t).coprod σ).prod q) = fun t ↦ Φ (T t) + D := by
    funext t
    ext x <;> simp [hΦ, D]
  rw [hC, ← hΦ]
  exact (Φ.hasFDerivAt.comp_hasDerivAt t₀ hT).add_const D

/-- **The reduction at a regular crossing.** Let `T(t₀)` be Fredholm with kernel `K`, let `T` have
derivative `T'` at `t₀`, and let the crossing map of `T'` at `T(t₀)` be bijective. Then there are a
projection `r : E → K` and a family `A(t)` of endomorphisms of `K` such that `σ = T'|_K` and `r`
give a kernel chart of `T(t)` for `t` near `t₀`, every solution of `T(t) e + σ w = 0` has
`A(t) (r e) + w = 0`, `A(t₀) = 0`, and `A` has derivative the identity at `t₀`. -/
private theorem exists_reduction_of_bijective_crossingMap (hF : IsFredholm (T t₀))
    (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective (LinearMap.crossingMap (T t₀ : E →ₗ[ℝ] F) T')) :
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
  have h₀ : (C t₀).IsInvertible := isInvertible_prod_coprod_of_bijective_crossingMap hΓ hr
  have hX₀C (x : E × K) : (C t₀).inverse (C t₀ x) = x := by
    obtain ⟨e₀, he₀⟩ := h₀
    rw [← he₀, inverse_equiv]
    exact e₀.symm_apply_apply x
  -- `C(t₀)⁻¹ (0, v) = (v, 0)` and `C(t₀)⁻¹ (T' v, 0) = (0, v)` for `v ∈ K`.
  have hX₀v (v : K) : (C t₀).inverse (0, v) = ((v : E), 0) := by
    rw [← hX₀C ((v : E), 0)]
    congr 1
    simp [C, σ, hr]
  have hX₀T' (v : K) : (C t₀).inverse (T' v, 0) = (0, v) := by
    rw [← hX₀C (0, v)]
    congr 1
    simp [C, σ]
  have hC : HasDerivAt C (inl ℝ F K ∘L (T' ∘L fst ℝ E K)) t₀ := hasDerivAt_prod_coprod hT σ _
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
    have hsol : (C t).inverse (0, r e) = (e, w) := by
      obtain ⟨e₁, he₁⟩ := ht
      rw [← hCe, ← he₁, inverse_equiv]
      exact e₁.symm_apply_apply _
    simp [A, hsol]

/-! ### Regular crossings -/

/-- **Bijectivity near a regular crossing.** Let `T(t₀)` be Fredholm, let `T` have derivative `T'`
at `t₀`, and let the crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be bijective. Then
`T(t)` is bijective for every `t ≠ t₀` near `t₀`. -/
theorem eventually_bijective_of_bijective_crossingMap (hF : IsFredholm (T t₀))
    (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective (LinearMap.crossingMap (T t₀ : E →ₗ[ℝ] F) T')) :
    ∀ᶠ t in 𝓝[≠] t₀, Function.Bijective (T t) := by
  obtain ⟨r, A, -, hA₀, hA, hev⟩ := exists_reduction_of_bijective_crossingMap hF hT hΓ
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
    (hΓ : Function.Bijective (LinearMap.crossingMap (T t₀ : E →ₗ[ℝ] F) T')) :
    ∃ ε : SignType, ε ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] t₀, ∃ hb : Function.Bijective (T t),
      SignType.sign ((T t : E →ₗ[ℝ] F).detLineEquivOfBijective hb (v t)) =
        ε * SignType.sign (t - t₀) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) := by
  obtain ⟨r, A, h₀, hA₀, hA, hev⟩ := exists_reduction_of_bijective_crossingMap hF hT hΓ
  have : FiniteDimensional ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) := hF.finite_ker
  -- In the chart of the reduction, `v` reads with a fixed sign times the sign of `det A(t)`.
  obtain ⟨ε, hε, hsign⟩ := hv.exists_eventually_sign_detLineEquivOfBijective_eq
    (mem_of_mem_nhds hs) hT.continuousAt.continuousWithinAt h₀
  rw [nhdsWithin_eq_nhds.2 hs] at hsign
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_bijective_of_bijective_crossingMap hF hT hΓ,
    eventually_sign_det_eq_of_hasDerivAt hA hA₀ (by simp), nhdsWithin_le_nhds hev,
    nhdsWithin_le_nhds hsign] with t hb hdet ⟨_, hK⟩ ht
  refine ⟨hb, ?_⟩
  rw [ht hb (A t) hK, hdet]
  simp

/-- On an interval of bijective operators, a continuous orientation keeps its sign relative to the
orientations given by bijectivity. -/
private theorem sign_detLineEquivOfBijective_eq_of_forall_bijective
    {v : ∀ t, (T t : E →ₗ[ℝ] F).detLine} {a b : ℝ} (hab : a ≤ b)
    (hT : ContinuousOn T (Icc a b)) (hv : IsDetLineCoherentOn T v (Icc a b))
    (hbij : ∀ t ∈ Icc a b, Function.Bijective (T t)) :
    SignType.sign ((T a : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij a (left_mem_Icc.2 hab))
        (v a)) =
      SignType.sign ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij b (right_mem_Icc.2 hab))
        (v b)) := by
  classical
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  -- The orientations `w` given by bijectivity are coherent, and `v a` is `c_a • w a`.
  set w : ∀ t, (T t : E →ₗ[ℝ] F).detLine := fun t ↦ if ht : Function.Bijective (T t) then
    ((T t : E →ₗ[ℝ] F).detLineEquivOfBijective ht).symm 1 else 0
  have hw : IsDetLineCoherentOn T w (Icc a b) :=
    isDetLineCoherentOn_of_isInvertible (fun t ht ↦ isInvertible_iff_bijective.2 (hbij t ht))
      fun t ht ↦ by simp [w, hbij t ht]
  set ca := (T a : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij a ha) (v a)
  set cb := (T b : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij b hb) (v b)
  have hca : ca ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (hv.ne_zero ha)
  have hcb : cb ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (hv.ne_zero hb)
  have hva : v a = ca • w a := by
    simp only [w, hbij a ha, dite_true, ← map_smul, smul_eq_mul, mul_one, ca,
      LinearEquiv.symm_apply_apply]
  -- By uniqueness, `v b` lies on the ray of `c_a • w b`, so `c_b` and `c_a` have the same sign.
  have hray := hv.sameRay hT isPreconnected_Icc (hw.smul hca) ha hb (by rw [hva])
  have hray' := hray.map ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective (hbij b hb)).toLinearMap
  simp only [LinearEquiv.coe_toLinearMap, map_smul, w, hbij b hb, dite_true,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] at hray'
  obtain ⟨r₁, r₂, hr₁, hr₂, h⟩ := hray'.exists_pos hcb hca
  have := congrArg SignType.sign h
  simp only [smul_eq_mul, sign_mul, sign_pos hr₁, sign_pos hr₂, one_mul] at this
  exact this.symm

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
    (hΓ : Function.Bijective (LinearMap.crossingMap (T t₀ : E →ₗ[ℝ] F) T'))
    (ha : Function.Bijective (T a)) (hb : Function.Bijective (T b)) :
    SignType.sign ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective hb (v b)) =
      (-1) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F)) *
        SignType.sign ((T a : E →ₗ[ℝ] F).detLineEquivOfBijective ha (v a)) := by
  -- Near `t₀`, `v` reads with the sign `ε · sign (t - t₀) ^ k`; choose `a' ∈ (a, t₀)` and
  -- `b' ∈ (t₀, b)` there.
  obtain ⟨ε, -, hε⟩ :=
    hv.exists_eventually_sign_detLineEquivOfBijective_eq_mul_pow (Icc_mem_nhds hat htb) hF hT hΓ
  obtain ⟨a', ⟨_, ha'⟩, ha'I⟩ := ((hε.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).and
    (Ioo_mem_nhdsLT hat)).exists
  obtain ⟨b', ⟨_, hb'⟩, hb'I⟩ := ((hε.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).and
    (Ioo_mem_nhdsGT htb)).exists
  -- `T` is bijective on `[a, a']` and on `[b', b]`, so the sign of `v` is constant there.
  have hsa := sign_detLineEquivOfBijective_eq_of_forall_bijective ha'I.1.le
    (hTc.mono (Icc_subset_Icc le_rfl (ha'I.2.trans htb).le))
    (hv.mono (Icc_subset_Icc le_rfl (ha'I.2.trans htb).le))
    (fun u hu ↦ hbij u ⟨hu.1, hu.2.trans (ha'I.2.trans htb).le⟩ (hu.2.trans_lt ha'I.2).ne)
  have hsb := sign_detLineEquivOfBijective_eq_of_forall_bijective hb'I.2.le
    (hTc.mono (Icc_subset_Icc (hat.trans hb'I.1).le le_rfl))
    (hv.mono (Icc_subset_Icc (hat.trans hb'I.1).le le_rfl))
    (fun u hu ↦ hbij u ⟨(hat.trans hb'I.1).le.trans hu.1, hu.2⟩ (hb'I.1.trans_le hu.1).ne')
  -- So `v a` reads with the sign `ε (-1) ^ k` and `v b` with the sign `ε`.
  have h₁ := hsa.trans ha'
  rw [sign_neg (sub_neg.2 ha'I.2)] at h₁
  have h₂ := hsb.symm.trans hb'
  rw [sign_pos (sub_pos.2 hb'I.1), one_pow, mul_one] at h₂
  rw [h₂, h₁, mul_left_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Orientation transport across a regular crossing.** Let `T(t₀)` be Fredholm, let `T` have
derivative `T'` at `t₀`, and let the crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be
bijective. Let `a < t₀ < b`, and let `T` be continuous and Fredholm on `[a, b]` and bijective on
`[a, b]` except at `t₀`. Then orientation transport from `a` to `b` carries the orientation of the
determinant line of `T(a)` given by bijectivity to `(-1) ^ k` times the orientation of the
determinant line of `T(b)` given by bijectivity, where `k = dim ker T(t₀)`. -/
theorem detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul {a b : ℝ} (hat : a < t₀)
    (htb : t₀ < b) (hTab : ContinuousOn T (uIcc a b)) (hFab : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hbij : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective (T t)) (hF : IsFredholm (T t₀))
    (hT : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective (LinearMap.crossingMap (T t₀ : E →ₗ[ℝ] F) T'))
    (ha : Function.Bijective (T a)) (hb : Function.Bijective (T b)) :
    detLineOrientationTransport a b hTab hFab
        (rayOfNeZero ℝ (((T a : E →ₗ[ℝ] F).detLineEquivOfBijective ha).symm 1) (by simp)) =
      ((-1 : ℝˣ) ^ finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F))) •
        rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijective hb).symm 1) (by simp) := by
  have hab : uIcc a b = Icc a b := uIcc_of_le (hat.trans htb).le
  set k := finrank ℝ (LinearMap.ker (T t₀ : E →ₗ[ℝ] F))
  set ga := ((T a : E →ₗ[ℝ] F).detLineEquivOfBijective ha).symm 1
  set gb := ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective hb).symm 1
  have hga : ga ≠ 0 := by simp [ga]
  have hgb : gb ≠ 0 := by simp [gb]
  -- The coherent family `v` through `ga` ends at `c_b • gb` with `sign c_b = (-1) ^ k`.
  obtain ⟨v, hva, hv⟩ := exists_isDetLineCoherentOn_Icc (hab ▸ hTab) (hab ▸ hFab)
    (left_mem_Icc.2 (hat.trans htb).le) hga
  have hs := hv.sign_detLineEquivOfBijective_eq_neg_one_pow_mul hat htb (hab ▸ hTab)
    (hab ▸ hbij) hF hT hΓ ha hb
  rw [hva] at hs
  simp only [ga, LinearEquiv.apply_symm_apply, sign_one, mul_one] at hs
  have hvb : v b = ((T b : E →ₗ[ℝ] F).detLineEquivOfBijective hb (v b)) • gb := by
    simp only [gb, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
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

/-- **Orientation transport across a regular crossing, locally.** Let `T(t₀)` be Fredholm, let `T`
have derivative `T'` at `t₀` and be continuous near `t₀`, and let the crossing map
`ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [T' v]`, be bijective. Then for `a < t₀ < b` close to `t₀` the
path is continuous and Fredholm on `[a, b]`, `T(a)` and `T(b)` are bijective, and orientation
transport from `a` to `b` carries the orientation of the determinant line of `T(a)` given by
bijectivity to `(-1) ^ k` times the orientation of the determinant line of `T(b)` given by
bijectivity, where `k = dim ker T(t₀)`. -/
theorem exists_detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul
    (hF : IsFredholm (T t₀)) (hT : HasDerivAt T T' t₀) (hc : ∀ᶠ t in 𝓝 t₀, ContinuousAt T t)
    (hΓ : Function.Bijective (LinearMap.crossingMap (T t₀ : E →ₗ[ℝ] F) T')) :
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
    (eventually_nhdsWithin_iff.1 (eventually_bijective_of_bijective_crossingMap hF hT hΓ))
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
  have hba := hbij a left_mem_uIcc ha.2.ne
  have hbb := hbij b right_mem_uIcc hb.1.ne'
  exact ⟨hTab, fun u hu ↦ (hcont u hu).2, hba, hbb,
    detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul ha.2 hb.1 hTab
      (fun u hu ↦ (hcont u hu).2) hbij hF hT hΓ hba hbb⟩

end Crossing

end TauCeti
