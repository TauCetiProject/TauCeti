/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Convergence
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic

/-!
# The Galerkin method in an eigenbasis

Let `ι : V →L[ℝ] H` define a Gelfand triple `V ↪ H ↪ V*`, with `V` a real Hilbert space and `ι`
injective, and let `B` be a bounded, coercive, symmetric bilinear form on `V`. Suppose `H` has a
Hilbert basis `e` of images `e i = ι (φ i)` of variational eigenvectors of `B`,

`B (φ i) v = κ i ⟪ι (φ i), ι v⟫` for every `v : V`,

as for the Dirichlet eigenfunctions of an elliptic operator in `H¹₀(Ω) ↪ L²(Ω)`. The classical
**Galerkin method** for the linear parabolic equation `u' + A(t) u = f`, `u(a) = u₀`, looks for
approximations in the spans `V_K = span {φ i | i ∈ K}` of finitely many eigenvectors, starting
from the truncated expansion `∑_{i ∈ K} ⟪e i, u₀⟫ e i` of the initial value.

This file proves that the method converges for any sequence of finite index sets `K m` that
eventually contains every finite set, such as the first `m` indices of an enumeration: the
Galerkin approximations `u_m` tend to the weak solution `u` in `L²(a, b; V)`, and their
continuous `H`-valued representatives tend to that of `u` uniformly on `[a, b]`. The operator
`A(t)` need not be related to `B`: it is only assumed to satisfy Gårding's inequality, to be
bounded, and to be weakly measurable in time.

The input to the abstract convergence theorem
`TauCeti.HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin` is
the convergence of the projections `v ↦ ∑_{i ∈ K m} ⟪e i, ι v⟫ φ i` to the identity of `V`. It
holds because the eigenvector expansion of every `v : V` converges in `V`
(`IsCoercive.hasSum_inner_smul`): the eigenvectors, rescaled by `κ i ^ (-1/2)`, are orthonormal
for the energy `B`, so the projection in `H` onto their span is also the projection in the
energy space. The uniform convergence on `[a, b]` uses that the partial sums of the expansion in
`e` converge to the identity of `H` uniformly on the compact set of values of the solution
(`ContinuousLinearMap.tendstoUniformlyOn_of_tendsto_pointwise_of_norm_le`), since
they have norm at most `1` by Bessel's inequality (`Orthonormal.norm_sum_rankOne_le_one`).

## Main declarations

* Convergence of the Galerkin method in an eigenbasis:
  `HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.2, Theorems 1–3, where the
  Galerkin approximations are built on the Dirichlet eigenfunctions of the Laplacian.
-/

public section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace TauCeti

variable {V H s : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {e : HilbertBasis s ℝ H}
  {φ : s → V}

/-- The coordinates `h ↦ ∑_{i ∈ K} ⟪e i, h⟫ φ i` of the truncated expansion, as a map into the span
of the vectors `φ i`, `i ∈ K`. -/
private noncomputable def galerkinCoord (e : HilbertBasis s ℝ H) (φ : s → V) (K : Finset s) :
    H →L[ℝ] Submodule.span ℝ (φ '' K) :=
  ∑ i : K, (innerSL ℝ (e i)).smulRight
    (⟨φ i, Submodule.subset_span (mem_image_of_mem φ i.property)⟩ : Submodule.span ℝ (φ '' K))

private theorem coe_galerkinCoord_apply (K : Finset s) (h : H) :
    (galerkinCoord e φ K h : V) = ∑ i ∈ K, ⟪e i, h⟫_ℝ • φ i := by
  simp only [galerkinCoord, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Submodule.coe_sum,
    Submodule.coe_smul]
  exact Finset.sum_coe_sort K fun i ↦ ⟪e i, h⟫_ℝ • φ i

/-- The truncated expansion `h ↦ ∑_{i ∈ K} ⟪e i, h⟫ e i` in the Hilbert basis. -/
private noncomputable def truncation (e : HilbertBasis s ℝ H) (K : Finset s) : H →L[ℝ] H :=
  ∑ i ∈ K, InnerProductSpace.rankOne ℝ (e i) (e i)

private theorem truncation_apply (K : Finset s) (h : H) :
    truncation e K h = ∑ i ∈ K, ⟪e i, h⟫_ℝ • e i := by
  simp [truncation]

/-- The truncated expansion is the identity against the span of the basis vectors it keeps. -/
private theorem inner_truncation_apply_of_mem_span (hιφ : ∀ i, ι (φ i) = e i) (K : Finset s)
    (h : H) {x : V} (hx : x ∈ Submodule.span ℝ (φ '' K)) :
    ⟪truncation e K h, ι x⟫_ℝ = ⟪h, ι x⟫_ℝ := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [hιφ, truncation_apply, e.orthonormal.inner_left_sum _ (Finset.mem_coe.1 hi),
      conj_trivial, real_inner_comm]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, inner_add_right, hy, hz]
  | smul c y _ hy => simp only [map_smul, inner_smul_right, hy]

variable {K : ℕ → Finset s}

/-- Along index sets tending to `atTop`, the truncated expansions converge to the identity. -/
private theorem tendsto_truncation_apply (hK : Tendsto K atTop atTop) (h : H) :
    Tendsto (fun m ↦ truncation e (K m) h) atTop (𝓝 h) := by
  simp only [truncation_apply, ← e.repr_apply_apply]
  exact (e.hasSum_repr h).comp hK

variable [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} {κ : s → ℝ} {A : ℝ → V →L[ℝ] StrongDual ℝ V}
  {a b α β Λ : ℝ} {u : ℝ → V} {u' f : ℝ → StrongDual ℝ V} {w : ℝ → H}

/-- **Convergence of the Galerkin method in an eigenbasis.** Let `ι : V →L[ℝ] H` be injective, let
`B` be a coercive symmetric form on `V`, and let `e i = ι (φ i)` be a Hilbert basis of `H` made of
eigenvectors, `B (φ i) v = κ i ⟪ι (φ i), ι v⟫`. Let `K m` be finite index sets tending to
`atTop`, so that every finite set of indices is eventually contained in `K m`.

Let `A(t)` satisfy Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v`, with `α > 0` and `β ≥ 0`,
and `‖A(t)‖ ≤ Λ` for almost every `t ∈ (a, b)`, with `t ↦ A(t) v w` measurable, and let
`u ∈ L²(a, b; V)` be a weak solution of `u' + A(t) u = f` with continuous representative `w` of
`ι ∘ u` on `[a, b]`. Let `u_m ∈ L²(a, b; V_m)` be Galerkin approximations in
`V_m = span {φ i | i ∈ K m}`: `u_m' + A(t) u_m = f` tested against `V_m`, with continuous
representatives `w_m` of `ι ∘ u_m` starting from the truncated expansion
`w_m(a) = ∑_{i ∈ K m} ⟪e i, w(a)⟫ e i` of the initial value. Then `u_m → u` in `L²(a, b; V)`
and `w_m → w` uniformly on `[a, b]`. -/
theorem
    HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis
    (hB : IsCoercive B) (hsymm : ∀ v w, B v w = B w v) (hι : Function.Injective ι)
    (hιφ : ∀ i, ι (φ i) = e i) (heig : ∀ i v, B (φ i) v = κ i * ⟪ι (φ i), ι v⟫_ℝ)
    (hK : Tendsto K atTop atTop)
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hAm : ∀ v w, AEStronglyMeasurable (fun t ↦ A t v w) (volume.restrict (Ioo a b)))
    (hΛ : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = f t)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {uW : ∀ m, ℝ → Submodule.span ℝ (φ '' K m)}
    {uW' : ∀ m, ℝ → StrongDual ℝ (Submodule.span ℝ (φ '' K m))} {wW : ℕ → ℝ → H}
    (hW : ∀ m, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (ι ∘L (Submodule.span ℝ (φ '' K m)).subtypeL).gelfandDual (ι (uW m t))) (uW' m) 1)
    (huW : ∀ m, MemLp (uW m) 2 (volume.restrict (Ioo a b)))
    (huW' : ∀ m, MemLp (uW' m) 2 (volume.restrict (Ioo a b)))
    (heqW : ∀ m, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ k, uW' m t k + A t (uW m t) k = f t k)
    (hwW : ∀ m, ContinuousOn (wW m) (Icc a b))
    (haeW : ∀ m, (fun t ↦ ι (uW m t)) =ᵐ[volume.restrict (Ioo a b)] wW m)
    (h₀ : ∀ m, wW m a = ∑ i ∈ K m, ⟪e i, w a⟫_ℝ • e i) :
    Tendsto (fun m ↦ ∫ t in Ioo a b, ‖u t - uW m t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn wW w atTop (Icc a b) := by
  have hfin (m : ℕ) : FiniteDimensional ℝ (Submodule.span ℝ (φ '' K m)) :=
    FiniteDimensional.span_of_finite ℝ ((K m).finite_toSet.image φ)
  -- The projections `v ↦ ∑_{i ∈ K m} ⟪e i, ι v⟫ φ i` converge to the identity of `V`.
  have hP (v : V) : Tendsto (fun m ↦ (galerkinCoord e φ (K m) (ι v) : V)) atTop (𝓝 v) := by
    simp only [coe_galerkinCoord_apply]
    exact (hB.hasSum_inner_smul hsymm hι hιφ heig v).comp hK
  obtain ⟨hL2, hunif⟩ :=
    h.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin
      (S := fun m ↦ (Submodule.span ℝ (φ '' K m)).subtypeₗᵢ)
      (P := fun m ↦ galerkinCoord e φ (K m) ∘L ι) (Q := fun m ↦ truncation e (K m))
      (fun m v ↦ by simp [coe_galerkinCoord_apply, truncation_apply, hιφ])
      (fun m h k ↦ inner_truncation_apply_of_mem_span hιφ (K m) h k.property) hP hu hu' hα hβ hA hAm
      hΛ heq hw hae hW huW huW' heqW hwW haeW (by simp [h₀, truncation_apply])
  refine ⟨hL2, ?_⟩
  -- `w_m = Q_m w - (Q_m w - w_m)`, and `Q_m → id` uniformly on the compact set `w([a, b])`.
  have hQ : TendstoUniformlyOn (fun m t ↦ truncation e (K m) (w t)) w atTop (Icc a b) :=
    ((ContinuousLinearMap.tendstoUniformlyOn_of_tendsto_pointwise_of_norm_le
      (T₀ := ContinuousLinearMap.id ℝ H) (tendsto_truncation_apply hK)
      (fun m ↦ e.orthonormal.norm_sum_rankOne_le_one e.orthonormal (K m))
      (isCompact_Icc.image_of_continuousOn hw)).comp w).mono (subset_preimage_image w _)
  convert hQ.sub hunif using 1 <;> ext <;> simp

end TauCeti
