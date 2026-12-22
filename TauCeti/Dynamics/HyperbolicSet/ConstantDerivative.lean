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
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound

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

variable [RiemannianBundle (TangentSpace I : M → Type _)]

/-- If `h` maps `Λ` into itself with `Dh_x = L` at every point of `Λ`, and on `Λ` the metric is at
most `K` times the norm of `E`, then `‖D(hⁿ)_x v‖ ≤ K ‖Lⁿ v‖` for `x ∈ Λ`. -/
private theorem norm_mfderiv_iterate_le {h : M ≃ₘ^1⟮I, I⟯ M} (hh : MapsTo h Λ Λ)
    {L : E →L[ℝ] E} (hL : ∀ x ∈ Λ, mfderiv I I h x = L) {K : ℝ}
    (hK : ∀ x ∈ Λ, ∀ v : E, ‖(show TangentSpace I x from v)‖ ≤ K * ‖v‖) {x : M} (hx : x ∈ Λ)
    (n : ℕ) (v : E) : ‖mfderiv I I (⇑h)^[n] x v‖ ≤ K * ‖(L ^ n) v‖ := by
  have hL' (y : M) (hy : y ∈ Λ) : HasMFDerivAt I I h y L := by
    rw [← hL y hy]
    exact (h.mdifferentiable one_ne_zero y).hasMFDerivAt
  rw [(HasMFDerivAt.iterate_of_mapsTo hh hL' hx n).mfderiv]
  -- `(L ^ n) v` is a tangent vector at `hⁿ x`, normed by the metric there.
  exact hK _ (hh.iterate n hx) ((L ^ n) v)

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
  obtain ⟨B, hAB, hB⟩ := f.exists_mfderiv_symm_eq one_ne_zero hne hf' hA
  obtain ⟨C, r, hC, hr0, hr1, hs, hu⟩ :=
    LinearMap.exists_norm_pow_apply_le_mul_pow_of_mem_spectralSubspace hAB
  obtain ⟨K, hK, hKv⟩ := hΛ.exists_norm_tangentSpace_le hcont
  -- An estimate for the norm of `E` gives one for the metric, with constant `K C K`.
  have key {h : M ≃ₘ^1⟮I, I⟯ M} (hh : MapsTo h Λ Λ) {L : E →L[ℝ] E}
      (hL : ∀ x ∈ Λ, mfderiv I I h x = L) {P : Submodule ℝ E}
      (hP : ∀ (k : ℕ), ∀ v ∈ P, ‖(L.toLinearMap ^ k) v‖ ≤ C * r ^ k * ‖v‖)
      (x : M) (hx : x ∈ Λ) (n : ℕ) (v : E) (hv : v ∈ P) :
      ‖mfderiv I I (⇑h)^[n] x v‖ ≤ K * C * K * r ^ n * ‖(show TangentSpace I x from v)‖ := by
    have h₂ := hP n v hv
    rw [← ContinuousLinearMap.toLinearMap_pow] at h₂
    calc _ ≤ K * ‖(L ^ n) v‖ :=
          norm_mfderiv_iterate_le hh hL (fun y hy w ↦ (hKv y hy w).1) hx n v
      _ ≤ K * (C * r ^ n * (K * ‖(show TangentSpace I x from v)‖)) := by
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
  obtain ⟨B, hAB, hB⟩ := f.exists_mfderiv_symm_eq one_ne_zero hne h.mapsTo_symm hA
  have hBA : LeftInverse B A.toLinearMap := LinearMap.congr_fun (mul_eq_one_comm.1 hAB)
  obtain ⟨u, v, huv, hu, hv⟩ :=
    A.toLinearMap.exists_apply_eq_re_smul_sub_im_smul_of_mem_aroots hz
  -- `A` rotates `u` and `v` by the argument `θ` of `z`, so `B = A⁻¹` rotates them by `-θ`.
  obtain ⟨θ, hre, him⟩ : ∃ θ : ℝ, z.re = Real.cos θ ∧ z.im = Real.sin θ := by
    refine ⟨z.arg, ?_, ?_⟩
    · rw [← Complex.norm_mul_cos_arg z, hz1, one_mul]
    · rw [← Complex.norm_mul_sin_arg z, hz1, one_mul]
  rw [hre, him] at hu hv
  obtain ⟨hu', hv'⟩ := apply_eq_rotation_neg_of_leftInverse A.toLinearMap hBA hu hv
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K, hK, hKv⟩ := h.isCompact.exists_norm_tangentSpace_le hcont
  have hfwd := norm_iterate_le_of_apply_eq_rotation A.toLinearMap hu hv
  have hbwd := norm_iterate_le_of_apply_eq_rotation B hu' hv'
  -- Bounds for the norm of `E` along both orbits are bounds for the metric.
  have hzero (w : E) (hw : ∀ n, ‖(⇑A)^[n] w‖ ≤ ‖u‖ + ‖v‖) (hw' : ∀ n, ‖(⇑B)^[n] w‖ ≤ ‖u‖ + ‖v‖) :
      w = 0 := by
    have hbound {g : M ≃ₘ^1⟮I, I⟯ M} (hg : MapsTo g Λ Λ) {L : E →L[ℝ] E}
        (hL : ∀ x ∈ Λ, mfderiv I I g x = L) (hw : ∀ n, ‖(⇑L)^[n] w‖ ≤ ‖u‖ + ‖v‖) (n : ℕ) :
        ‖mfderiv I I (⇑g)^[n] x w‖ ≤ K * (‖u‖ + ‖v‖) := by
      refine (norm_mfderiv_iterate_le hg hL (fun y hy w ↦ (hKv y hy w).1) hx n w).trans ?_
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

/-- **The eigenvalue criterion for a hyperbolic fixed point.** For a continuous metric, a fixed
point `p` of a `C¹` diffeomorphism `f` is a hyperbolic set `{p}` exactly when no complex
characteristic root of `Df_p`, that is, no complex eigenvalue, has modulus `1`. -/
theorem isHyperbolicSet_singleton_iff
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] (hp : f p = p) :
    IsHyperbolicSet I f {p} ↔
      ∀ z ∈ (fixedPointDerivative I f ⟨p, hp⟩).charpoly.aroots ℂ, ‖z‖ ≠ 1 := by
  rw [← toLinearMap_mfderiv_eq_fixedPointDerivative hp]
  exact isHyperbolicSet_iff_of_mfderiv_eq isCompact_singleton (singleton_nonempty p)
    (by rw [image_singleton, hp])
    (((FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p).comp
      continuous_snd).continuousOn.congr fun q hq ↦ by rw [mem_singleton_iff.1 hq.1]; rfl)
    (by rintro x rfl; rfl)

/-- The stable subspace of a hyperbolic fixed point `p` is the real subspace of the eigenvalues of
`Df_p` of modulus `< 1`: the vectors in the sum of their generalised eigenspaces. -/
theorem IsHyperbolicSet.stable_singleton_eq (h : IsHyperbolicSet I f {p}) (hp : f p = p)
    (S : HyperbolicSplitting I f {p}) :
    S.stable ⟨p, rfl⟩ = (fixedPointDerivative I f ⟨p, hp⟩).spectralSubspace {z | ‖z‖ < 1} := by
  rw [← toLinearMap_mfderiv_eq_fixedPointDerivative hp]
  exact h.stable_eq_spectralSubspace S
    (((FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p).comp
      continuous_snd).continuousOn.congr fun q hq ↦ by rw [mem_singleton_iff.1 hq.1]; rfl)
    (by rintro x rfl; rfl) ⟨p, rfl⟩

/-- The unstable subspace of a hyperbolic fixed point `p` is the real subspace of the eigenvalues of
`Df_p` of modulus `> 1`: the vectors in the sum of their generalised eigenspaces. -/
theorem IsHyperbolicSet.unstable_singleton_eq (h : IsHyperbolicSet I f {p}) (hp : f p = p)
    (S : HyperbolicSplitting I f {p}) :
    S.unstable ⟨p, rfl⟩ = (fixedPointDerivative I f ⟨p, hp⟩).spectralSubspace {z | 1 < ‖z‖} := by
  rw [← toLinearMap_mfderiv_eq_fixedPointDerivative hp]
  exact h.unstable_eq_spectralSubspace S
    (((FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p).comp
      continuous_snd).continuousOn.congr fun q hq ↦ by rw [mem_singleton_iff.1 hq.1]; rfl)
    (by rintro x rfl; rfl) ⟨p, rfl⟩

end FixedPoint

end TauCeti
