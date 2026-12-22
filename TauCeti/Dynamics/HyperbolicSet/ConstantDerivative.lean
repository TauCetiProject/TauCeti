/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.LinearAlgebra.Charpoly.SpectralSubspace
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Analysis.Normed.Module.RotationIterate
import TauCeti.Analysis.Normed.Operator.SpectralSubspace
import TauCeti.Dynamics.HyperbolicSet.Uniqueness

/-!
# Hyperbolicity of a diffeomorphism with constant derivative

Mathlib identifies every tangent space `T_xM` of a manifold modelled on `E` with `E`, through the
preferred chart at `x`. Suppose that over a nonempty compact set `Λ` with `f(Λ) = Λ` these
identifications are continuous, so that `(x, v) ↦ v ∈ T_xM` is a continuous map from `Λ × E` to
the tangent bundle, and that in them the derivative of a `C¹` diffeomorphism `f` is the same linear
map `A` at every point of `Λ`. Then, for every continuous Riemannian metric, `Λ` is a hyperbolic set
of `f` exactly when no complex characteristic root of `A` has modulus `1`
(`TauCeti.isHyperbolicSet_iff_of_mfderiv_eq`), and every hyperbolic splitting over `Λ` consists at
every point of the real subspaces belonging to the characteristic roots of modulus `< 1` and of
modulus `> 1` (`TauCeti.IsHyperbolicSet.stable_eq_spectralSubspace`,
`TauCeti.IsHyperbolicSet.unstable_eq_spectralSubspace`).

The first instance is a single fixed point `p`, where `A = Df_p`: this is the eigenvalue criterion
for a hyperbolic fixed point (`TauCeti.isHyperbolicSet_singleton_iff`). The second is a linear
automorphism of a torus, in `TauCeti.Dynamics.HyperbolicSet.Toral`.

For sufficiency, the powers of `A` and `A⁻¹` decay geometrically on the two subspaces in a norm of
`E`, and compactness of `Λ` compares the norms of the metric with that norm, uniformly in the base
point. For necessity, a characteristic root of modulus `1` gives a nonzero vector whose orbits under
`A` and `A⁻¹` are both bounded, which a hyperbolic splitting excludes.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function Set Module Polynomial
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- If `Df_x = A` at every point of a set mapped into itself by `f`, then `D(fⁿ)_x = Aⁿ`. -/
private theorem mfderiv_iterate_eq_pow {A : E →L[ℝ] E} (hf : MapsTo f Λ Λ)
    (hA : ∀ x ∈ Λ, mfderiv I I f x = A) (n : ℕ) :
    ∀ x ∈ Λ, HasMFDerivAt I I (⇑f)^[n] x (A ^ n) := by
  induction n with
  | zero => exact fun x _ ↦ hasMFDerivAt_id x
  | succ n ih =>
    intro x hx
    have h := (f.mdifferentiable one_ne_zero x).hasMFDerivAt
    rw [hA x hx] at h
    have hc := (ih (f x) (hf hx)).comp x h
    rw [← iterate_succ] at hc
    rw [pow_succ]
    exact hc

/-- If `Df_x = A` at every point of a nonempty set with `f(Λ) = Λ`, then `A` has an inverse `B`, and
`D(f⁻¹)_x = B` at every point of the set. -/
private theorem exists_mfderiv_symm_eq [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hne : Λ.Nonempty) (hf' : MapsTo f.symm Λ Λ) (hA : ∀ x ∈ Λ, mfderiv I I f x = A) :
    ∃ B : E →L[ℝ] E, A.toLinearMap * B.toLinearMap = 1 ∧ ∀ x ∈ Λ, mfderiv I I f.symm x = B := by
  -- `D(f⁻¹)` inverts `A` at every point `f x`.
  have hinv (x : M) (hx : x ∈ Λ) (D : E →L[ℝ] E) (hD : mfderiv I I f.symm (f x) = D) :
      D.toLinearMap * A.toLinearMap = 1 := by
    have h := (f.mdifferentiable one_ne_zero x).hasMFDerivAt
    rw [hA x hx] at h
    have h' := (f.symm.mdifferentiable one_ne_zero (f x)).hasMFDerivAt
    rw [hD] at h'
    have hc := (h'.comp x h).mfderiv
    rw [show ⇑f.symm ∘ ⇑f = id from funext f.symm_apply_apply, mfderiv_id] at hc
    exact congrArg ContinuousLinearMap.toLinearMap hc.symm
  have key (y : M) (hy : y ∈ Λ) (D : E →L[ℝ] E) (hD : mfderiv I I f.symm y = D) :
      D.toLinearMap * A.toLinearMap = 1 :=
    hinv (f.symm y) (hf' hy) D (by
      have : ∀ z, z = y → mfderiv I I f.symm z = D := by rintro z rfl; exact hD
      exact this _ (f.apply_symm_apply y))
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E, mfderiv I I f.symm x₀ = B := ⟨_, rfl⟩
  have hAB := mul_eq_one_comm.1 (key x₀ hx₀ B hB)
  refine ⟨B, hAB, fun x hx ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] E, mfderiv I I f.symm x = D := ⟨_, rfl⟩
  rw [hD, ContinuousLinearMap.coe_injective (left_inv_eq_right_inv (key x hx D hD) hAB)]

variable [RiemannianBundle (TangentSpace I : M → Type _)]

/-- The norm of the metric at `x`, as a function of vectors of `E = T_xM`. -/
private def metricNorm (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [RiemannianBundle (TangentSpace I : M → Type _)] (x : M)
    (v : TangentSpace I x) : ℝ :=
  ‖v‖

/-- If the identifications `T_xM = E` are continuous over a compact set, then a continuous metric
and the norm of `E` are uniformly equivalent on it. -/
private theorem exists_norm_tangentSpace_le [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] (hΛ : IsCompact Λ)
    (hcont : ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) (Λ ×ˢ univ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Λ, ∀ v : E,
      metricNorm I x v ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * metricNorm I x v := by
  let φ : M × E → ℝ := fun q ↦ metricNorm I q.1 q.2
  have hφ : ContinuousOn φ (Λ ×ˢ univ) := by
    have h := (hcont.inner_bundle (F := E) (E := (TangentSpace I : M → Type _)) hcont).sqrt
    refine h.congr fun q _ ↦ ?_
    exact ((congrArg Real.sqrt (real_inner_self_eq_norm_sq (F := TangentSpace I q.1) q.2)).trans
      (Real.sqrt_sq (norm_nonneg _))).symm
  have hS : IsCompact (Λ ×ˢ Metric.sphere (0 : E) 1) := hΛ.prod (isCompact_sphere _ _)
  have hφS : ContinuousOn φ (Λ ×ˢ Metric.sphere (0 : E) 1) :=
    hφ.mono (prod_mono_right (subset_univ _))
  have hpos : ∀ q ∈ Λ ×ˢ Metric.sphere (0 : E) 1, φ q ≠ 0 := by
    rintro ⟨x, v⟩ ⟨-, hv⟩ h
    have hv0 : v = 0 := (norm_eq_zero (E := TangentSpace I x)).1 h
    simp [hv0] at hv
  obtain ⟨K₁, hK₁⟩ := hS.bddAbove_image hφS
  obtain ⟨K₂, hK₂⟩ := hS.bddAbove_image (hφS.inv₀ hpos)
  refine ⟨max 1 (max K₁ K₂), lt_max_of_lt_left one_pos, fun x hx v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : metricNorm I x (0 : E) = 0 := norm_zero (E := TangentSpace I x)
    rw [h0, norm_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ((x, ‖v‖⁻¹ • v) : M × E) ∈ Λ ×ˢ Metric.sphere (0 : E) 1 :=
    ⟨hx, by simp [norm_smul, hv'.ne']⟩
  have hscale : φ (x, ‖v‖⁻¹ • v) = ‖v‖⁻¹ * metricNorm I x v := by
    have h : metricNorm I x (‖v‖⁻¹ • v : E) = ‖‖v‖⁻¹‖ * metricNorm I x v :=
      norm_smul (β := TangentSpace I x) ‖v‖⁻¹ v
    rwa [norm_inv, norm_norm] at h
  have hu := hK₁ (mem_image_of_mem φ hmem)
  have hl := hK₂ (mem_image_of_mem (fun q ↦ (φ q)⁻¹) hmem)
  have hw : 0 < metricNorm I x v := 
    norm_pos_iff.2 (show (show TangentSpace I x from v) ≠ 0 from hv)
  rw [hscale] at hu
  simp only [hscale, mul_inv, inv_inv] at hl
  constructor
  · rw [inv_mul_le_iff₀ hv', mul_comm] at hu
    exact hu.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · rw [mul_inv_le_iff₀ hw] at hl
    exact hl.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

variable [FiniteDimensional ℝ E]

/-- **The splitting of a constant hyperbolic derivative.** Let `Λ` be a nonempty compact set with
`f(Λ) = Λ` over which the identifications `T_xM = E` are continuous and `Df_x = A`. If no complex
characteristic root of `A` has modulus `1`, then, for every continuous metric, the subspaces of `A`
belonging to the roots of modulus `< 1` and `> 1` form a hyperbolic splitting of `f` over `Λ`. -/
theorem exists_hyperbolicSplitting_of_mfderiv_eq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] {A : E →L[ℝ] E}
    (hΛ : IsCompact Λ) (hne : Λ.Nonempty) (himage : ⇑f '' Λ = Λ)
    (hcont : ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) (Λ ×ˢ univ))
    (hA : ∀ x ∈ Λ, mfderiv I I f x = A)
    (hroots : ∀ z ∈ A.toLinearMap.charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    ∃ S : HyperbolicSplitting I f Λ,
      (∀ x, S.stable x = A.toLinearMap.spectralSubspace {z | ‖z‖ < 1}) ∧
        ∀ x, S.unstable x = A.toLinearMap.spectralSubspace {z | 1 < ‖z‖} := by
  have hf : MapsTo f Λ Λ := mapsTo_iff_image_subset.2 himage.subset
  have hf' : MapsTo f.symm Λ Λ := (f.image_eq_preimage_symm Λ ▸ himage).ge
  obtain ⟨B, hAB, hB⟩ := exists_mfderiv_symm_eq hne hf' hA
  obtain ⟨C, r, hC, hr0, hr1, hs, hu⟩ :=
    LinearMap.exists_norm_pow_apply_le_mul_pow_of_mem_spectralSubspace hAB
  obtain ⟨K, hK, hKv⟩ := exists_norm_tangentSpace_le hΛ hcont
  -- An estimate for the norm of `E` gives one for the metric, with constant `K C K`.
  have key {h : M ≃ₘ^1⟮I, I⟯ M} (hh : MapsTo h Λ Λ) {L : E →L[ℝ] E}
      (hL : ∀ x ∈ Λ, mfderiv I I h x = L) {P : Submodule ℝ E}
      (hP : ∀ (k : ℕ), ∀ v ∈ P, ‖(L.toLinearMap ^ k) v‖ ≤ C * r ^ k * ‖v‖)
      (x : M) (hx : x ∈ Λ) (n : ℕ) (v : E) (hv : v ∈ P) :
      ‖mfderiv I I (⇑h)^[n] x v‖ ≤ K * C * K * r ^ n * metricNorm I x v := by
    rw [(mfderiv_iterate_eq_pow hh hL n x hx).mfderiv]
    change metricNorm I ((⇑h)^[n] x) ((L ^ n) v) ≤ _
    have h₁ := (hKv _ (hh.iterate n hx) ((L ^ n) v)).1
    have h₂ := hP n v hv
    rw [← ContinuousLinearMap.toLinearMap_pow] at h₂
    calc _ ≤ K * ‖(L ^ n) v‖ := h₁
      _ ≤ K * (C * r ^ n * (K * metricNorm I x v)) := by
        gcongr
        exact h₂.trans (by gcongr; exact (hKv x hx v).2)
      _ = _ := by ring
  refine ⟨{
    C := K * C * K
    rate := r
    stable := fun _ ↦ A.toLinearMap.spectralSubspace {z | ‖z‖ < 1}
    unstable := fun _ ↦ A.toLinearMap.spectralSubspace {z | 1 < ‖z‖}
    mapsTo := hf
    C_pos := by positivity
    rate_pos := hr0
    rate_lt_one := hr1
    isCompl := fun _ ↦ A.toLinearMap.isCompl_spectralSubspace_norm_lt_one hroots
    map_stable := fun x ↦ by
      rw [hA x x.property]
      exact LinearMap.map_spectralSubspace_eq hAB _
    map_unstable := fun x ↦ by
      rw [hA x x.property]
      exact LinearMap.map_spectralSubspace_eq hAB _
    norm_stable_le := fun x n v hv ↦ key hf hA hs x x.property n v hv
    norm_unstable_le := fun x n v hv ↦ key hf' hB hu x x.property n v hv },
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **A constant derivative over a hyperbolic set has no characteristic root of modulus `1`.**
Such a root would give a nonzero vector with bounded two-sided derivative orbit. -/
theorem IsHyperbolicSet.norm_ne_one_of_mfderiv_eq [IsManifold I 1 M] (h : IsHyperbolicSet I f Λ)
    {A : E →L[ℝ] E} (hne : Λ.Nonempty)
    (hcont : ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) (Λ ×ˢ univ))
    (hA : ∀ x ∈ Λ, mfderiv I I f x = A) {z : ℂ} (hz : z ∈ A.toLinearMap.charpoly.aroots ℂ) :
    ‖z‖ ≠ 1 := by
  intro hz1
  have := h.isContinuousRiemannianBundle
  have hf : MapsTo f Λ Λ := mapsTo_iff_image_subset.2 h.image_eq.subset
  obtain ⟨B, hAB, hB⟩ := exists_mfderiv_symm_eq hne h.mapsTo_symm hA
  have hBA (w : E) : B (A w) = w := LinearMap.congr_fun (mul_eq_one_comm.1 hAB) w
  obtain ⟨u, v, huv, hu, hv⟩ :=
    A.toLinearMap.exists_apply_eq_re_smul_sub_im_smul_of_mem_aroots hz
  -- `A` rotates `u` and `v` by the argument `θ` of `z`, so `B = A⁻¹` rotates them by `-θ`.
  obtain ⟨θ, hre, him⟩ : ∃ θ : ℝ, z.re = Real.cos θ ∧ z.im = Real.sin θ := by
    refine ⟨z.arg, ?_, ?_⟩
    · rw [← Complex.norm_mul_cos_arg z, hz1, one_mul]
    · rw [← Complex.norm_mul_sin_arg z, hz1, one_mul]
  rw [hre, him] at hu hv
  have hu' : B u = Real.cos (-θ) • u - Real.sin (-θ) • v := by
    rw [← hBA (Real.cos (-θ) • u - Real.sin (-θ) • v)]
    congr 1
    rw [Real.cos_neg, Real.sin_neg, map_sub, map_smul, map_smul]
    rw [show A u = _ from hu, show A v = _ from hv]
    linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ).symm • u
  have hv' : B v = Real.sin (-θ) • u + Real.cos (-θ) • v := by
    rw [← hBA (Real.sin (-θ) • u + Real.cos (-θ) • v)]
    congr 1
    rw [Real.cos_neg, Real.sin_neg, map_add, map_smul, map_smul]
    rw [show A u = _ from hu, show A v = _ from hv]
    linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ).symm • v
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K, hK, hKv⟩ := exists_norm_tangentSpace_le h.isCompact hcont
  have hfwd := norm_iterate_le_of_apply_eq_rotation A hu hv
  have hbwd := norm_iterate_le_of_apply_eq_rotation B hu' hv'
  -- Bounds for the norm of `E` along both orbits are bounds for the metric.
  have hzero (w : E) (hw : ∀ n, ‖(⇑A)^[n] w‖ ≤ ‖u‖ + ‖v‖) (hw' : ∀ n, ‖(⇑B)^[n] w‖ ≤ ‖u‖ + ‖v‖) :
      w = 0 := by
    have hbound {g : M ≃ₘ^1⟮I, I⟯ M} (hg : MapsTo g Λ Λ) {L : E →L[ℝ] E}
        (hL : ∀ x ∈ Λ, mfderiv I I g x = L) (hw : ∀ n, ‖(⇑L)^[n] w‖ ≤ ‖u‖ + ‖v‖) (n : ℕ) :
        ‖mfderiv I I (⇑g)^[n] x w‖ ≤ K * (‖u‖ + ‖v‖) := by
      rw [(mfderiv_iterate_eq_pow hg hL n x hx).mfderiv]
      change metricNorm I ((⇑g)^[n] x) ((L ^ n) w) ≤ _
      refine ((hKv _ (hg.iterate n hx) ((L ^ n) w)).1).trans ?_
      gcongr
      rw [FunLike.coe_pow_eq_iterate]
      exact hw n
    exact h.eq_zero_of_forall_norm_mfderiv_iterate_le hx (v := w) (hbound hf hA hw)
      (hbound h.mapsTo_symm hB hw')
  rcases huv with h0 | h0
  · exact h0 (hzero u (fun n ↦ (hfwd n).1) fun n ↦ (hbwd n).1)
  · exact h0 (hzero v (fun n ↦ (hfwd n).2) fun n ↦ (hbwd n).2)

/-- **Hyperbolicity of a constant derivative.** Let `Λ` be a nonempty compact set with `f(Λ) = Λ`
over which the identifications `T_xM = E` are continuous and `Df_x = A`. For a continuous metric,
`Λ` is a hyperbolic set of `f` exactly when no complex characteristic root of `A` has modulus
`1`. -/
theorem isHyperbolicSet_iff_of_mfderiv_eq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] {A : E →L[ℝ] E}
    (hΛ : IsCompact Λ) (hne : Λ.Nonempty) (himage : ⇑f '' Λ = Λ)
    (hcont : ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) (Λ ×ˢ univ))
    (hA : ∀ x ∈ Λ, mfderiv I I f x = A) :
    IsHyperbolicSet I f Λ ↔ ∀ z ∈ A.toLinearMap.charpoly.aroots ℂ, ‖z‖ ≠ 1 :=
  ⟨fun h _ hz ↦ h.norm_ne_one_of_mfderiv_eq hne hcont hA hz, fun h ↦
    .mk hΛ himage (exists_hyperbolicSplitting_of_mfderiv_eq hΛ hne himage hcont hA h).choose⟩

namespace IsHyperbolicSet

variable [IsManifold I 1 M] (h : IsHyperbolicSet I f Λ) (S : HyperbolicSplitting I f Λ)
  {A : E →L[ℝ] E}
  (hcont : ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) (Λ ×ˢ univ))
  (hA : ∀ x ∈ Λ, mfderiv I I f x = A) (x : Λ)

include h hcont hA

/-- Over a hyperbolic set with constant derivative `A`, the stable subspace of every splitting is
the real subspace of the characteristic roots of `A` of modulus `< 1`. -/
theorem stable_eq_spectralSubspace :
    S.stable x = A.toLinearMap.spectralSubspace {z | ‖z‖ < 1} := by
  have := h.isContinuousRiemannianBundle
  have hne : Λ.Nonempty := ⟨x, x.property⟩
  obtain ⟨T, hT, -⟩ := exists_hyperbolicSplitting_of_mfderiv_eq h.isCompact hne h.image_eq hcont hA
    fun _ hz ↦ h.norm_ne_one_of_mfderiv_eq hne hcont hA hz
  rw [S.stable_eq T, hT]

/-- Over a hyperbolic set with constant derivative `A`, the unstable subspace of every splitting is
the real subspace of the characteristic roots of `A` of modulus `> 1`. -/
theorem unstable_eq_spectralSubspace :
    S.unstable x = A.toLinearMap.spectralSubspace {z | 1 < ‖z‖} := by
  have := h.isContinuousRiemannianBundle
  have hne : Λ.Nonempty := ⟨x, x.property⟩
  obtain ⟨T, -, hT⟩ := exists_hyperbolicSplitting_of_mfderiv_eq h.isCompact hne h.image_eq hcont hA
    fun _ hz ↦ h.norm_ne_one_of_mfderiv_eq hne hcont hA hz
  rw [S.unstable_eq T h.mapsTo_symm, hT]

end IsHyperbolicSet

/-! ### Fixed points -/

section FixedPoint

variable [IsManifold I 1 M] {p : M}

omit [RiemannianBundle (TangentSpace I : M → Type _)] [FiniteDimensional ℝ E]
  [IsManifold I 1 M] in
private theorem toLinearMap_mfderiv_eq_fixedPointDerivative (hp : f p = p) :
    (show E →L[ℝ] E from mfderiv I I f p).toLinearMap = fixedPointDerivative I f ⟨p, hp⟩ :=
  LinearMap.ext fun v ↦ (fixedPointDerivative_apply ⟨p, hp⟩ v).symm

omit [RiemannianBundle (TangentSpace I : M → Type _)] [FiniteDimensional ℝ E] in
private theorem continuousOn_mk_singleton (p : M) :
    ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) ({p} ×ˢ univ) := by
  have h : Continuous fun q : M × E ↦ (⟨p, q.2⟩ : TangentBundle I M) :=
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p).comp continuous_snd
  refine h.continuousOn.congr ?_
  rintro ⟨x, v⟩ ⟨rfl, -⟩
  rfl

/-- **The eigenvalue criterion for a hyperbolic fixed point.** For a continuous metric, a fixed
point `p` of a `C¹` diffeomorphism `f` is a hyperbolic set `{p}` exactly when no complex
characteristic root of `Df_p`, that is, no complex eigenvalue, has modulus `1`. -/
theorem isHyperbolicSet_singleton_iff
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] (hp : f p = p) :
    IsHyperbolicSet I f {p} ↔
      ∀ z ∈ (fixedPointDerivative I f ⟨p, hp⟩).charpoly.aroots ℂ, ‖z‖ ≠ 1 := by
  rw [← toLinearMap_mfderiv_eq_fixedPointDerivative hp]
  exact isHyperbolicSet_iff_of_mfderiv_eq isCompact_singleton (singleton_nonempty p)
    (by rw [image_singleton, hp]) (continuousOn_mk_singleton p) (by rintro x rfl; rfl)

/-- The stable subspace of a hyperbolic fixed point `p` is the real subspace of the eigenvalues of
`Df_p` of modulus `< 1`: the vectors in the sum of their generalised eigenspaces. -/
theorem IsHyperbolicSet.stable_singleton_eq (h : IsHyperbolicSet I f {p}) (hp : f p = p)
    (S : HyperbolicSplitting I f {p}) :
    S.stable ⟨p, rfl⟩ = (fixedPointDerivative I f ⟨p, hp⟩).spectralSubspace {z | ‖z‖ < 1} := by
  rw [← toLinearMap_mfderiv_eq_fixedPointDerivative hp]
  exact h.stable_eq_spectralSubspace S (continuousOn_mk_singleton p) (by rintro x rfl; rfl) ⟨p, rfl⟩

/-- The unstable subspace of a hyperbolic fixed point `p` is the real subspace of the eigenvalues of
`Df_p` of modulus `> 1`: the vectors in the sum of their generalised eigenspaces. -/
theorem IsHyperbolicSet.unstable_singleton_eq (h : IsHyperbolicSet I f {p}) (hp : f p = p)
    (S : HyperbolicSplitting I f {p}) :
    S.unstable ⟨p, rfl⟩ = (fixedPointDerivative I f ⟨p, hp⟩).spectralSubspace {z | 1 < ‖z‖} := by
  rw [← toLinearMap_mfderiv_eq_fixedPointDerivative hp]
  exact h.unstable_eq_spectralSubspace S (continuousOn_mk_singleton p) (by rintro x rfl; rfl)
    ⟨p, rfl⟩

end FixedPoint

end TauCeti
