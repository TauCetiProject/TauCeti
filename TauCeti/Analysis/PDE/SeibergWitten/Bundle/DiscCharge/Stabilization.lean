/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.DiscFamily
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Euclidean
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# Stabilization of the disc charges of Hermitian lines

Let `(V, J, ∇ₖ)` be a family of Hermitian lines on one bundle `V` over a manifold `M`, along a
filter `l`, with smooth sections `αₖ` and cutoff currents `Θₖ = d(χ(|αₖ|²) τₖ) - fₖ`
(`CovariantDerivative.cutoffCurrent`). The *charge* of a smooth disc `σ : ℂ → M` is the pairing
`∫ ψ(z) Θₖ(σ z)(∂ₛσ, ∂ₜσ) dz` of `Θₖ` with `σ`, against a cutoff `ψ` equal to `1` on the closed
disc of radius `r` and supported in the disc of radius `b`. When `σ` maps the annulus
`r ≤ ‖z‖ ≤ b` into the vacuum region, where `αₖ` does not vanish and `χ(|αₖ|²) = 1`, it is the
framed charge `2π deg dₖ` of the disc, where `dₖ` is the loop of coordinates of `αₖ / |αₖ|` in a
unit frame along the circle of radius `r`. This file shows that these integers are eventually
constant when the cutoff currents converge as currents.

* **The disc charge in plane coordinates.** The disc charge along a smooth map
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`), read through the
  identification `ℂ ≃ ℝ²` of `Complex.orthonormalBasisOneI`, is the plane pairing above
  (`CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`). The coordinates of
  `α / |α|` in an orthonormal frame `(e, J e)` lie on the unit circle, so every disc with a unit
  frame along it has a charge in `2π ℤ` (`CovariantDerivative.IsHermitianLine.`
  `exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq`).
* **Stabilization.** Suppose that a fixed open neighbourhood `O` of the image of the annulus lies
  eventually in every vacuum region, that a unit section `e` of `V` is given on a neighbourhood of
  the image of the closed disc, and that the readings of `Θₖ` in the preferred charts converge as
  distributions. Then the charges of `σ` are eventually `2π n` for one integer `n`
  (`CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`).

The proof moves `σ` by the flows `φ^X_t` of finitely many compactly supported vector fields
spanning the tangent spaces along it
(`TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`).
For small times `t` the moved discs `φ^X_t ∘ σ` keep the image of the annulus in `O` and the closed
disc where `e` is a unit frame, so their charges lie in `2π ℤ`. The charges depend continuously on
`t`, hence they are constant on a ball of times. A pairing common to the discs of such a family is
a pairing of `Θₖ` with fixed test functions, so it converges, and being quantized, it stabilizes.

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`: the plane pairing of a disc is
  `2π` times its boundary winding number.
* `CovariantDerivative.IsHermitianLine.exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq`:
  the plane pairing of a disc with a unit frame lies in `2π ℤ`.
* `CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`: stabilization of the
  charges along a family of Hermitian lines whose cutoff currents converge.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The pullback of a two-form along `u ∘ R.symm`, for the identification
`R : ℂ ≃ ℝ²` of `Complex.orthonormalBasisOneI`, evaluated on the standard basis of `ℝ²`, is the
form evaluated on the derivatives of `u` along `1` and `i`. -/
private theorem mpullback_comp_repr_symm_apply_single (Θ : RoughForm I M ℝ 2) {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (x : EuclideanSpace ℝ (Fin 2)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (u ∘ Complex.orthonormalBasisOneI.repr.symm) Θ x
        (fun i ↦ EuclideanSpace.single i 1) =
      Θ (u (Complex.orthonormalBasisOneI.repr.symm x))
        ![mfderiv 𝓘(ℝ, ℂ) I u (Complex.orthonormalBasisOneI.repr.symm x) (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) I u (Complex.orthonormalBasisOneI.repr.symm x) Complex.I] := by
  set R : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hR
  have hdf (v : EuclideanSpace ℝ (Fin 2)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (u ∘ R.symm) x v =
        mfderiv 𝓘(ℝ, ℂ) I u (R.symm x) (R.symm v) := by
    have h := ((hu (R.symm x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      R.symm.toContinuousLinearEquiv.hasMFDerivAt
    exact congrArg (· v) h.mfderiv
  have hvec : (fun i : Fin 2 ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (u ∘ R.symm) x (EuclideanSpace.single i 1)) =
        ![mfderiv 𝓘(ℝ, ℂ) I u (R.symm x) (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u (R.symm x) Complex.I] := by
    funext i
    fin_cases i <;> simp [hdf, hR, OrthonormalBasis.repr_symm_single]
  exact (mpullback_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (u ∘ R.symm) Θ x
    fun i ↦ EuclideanSpace.single i 1).trans (congrArg (fun v ↦ Θ (u (R.symm x)) v) hvec)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The plane pairing `∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz` of a continuous two-form with a smooth disc is
the oriented integral over `ℝ²` of `ψ` times the pullback of `Θ`, both read through the
identification `R : ℂ ≃ ℝ²` of `Complex.orthonormalBasisOneI`. -/
private theorem integral_mul_apply_mfderiv_eq_integralTopForm {Θ : RoughForm I M ℝ 2}
    (hΘ : IsSmoothForm I 0 Θ) {u : ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {ψ : ℂ → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, ψ z * Θ (u z) ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] =
      integralTopForm (Manifold.Orientation.euclideanSpace 2) fun y ↦
        (ψ ∘ Complex.orthonormalBasisOneI.repr.symm) y • mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I
          (u ∘ Complex.orthonormalBasisOneI.repr.symm) Θ y := by
  set R : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hsupp : tsupport (ψ ∘ R.symm) = R '' tsupport ψ :=
    Homeomorph.tsupport_comp_symm R.toHomeomorph ψ
  have hpull : IsSmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (u ∘ R.symm) Θ) :=
    hΘ.mpullback ((hu.comp R.symm.contDiff.contMDiff).of_le (by simp))
  have hint : IntegrableTopForm (fun y ↦ (ψ ∘ R.symm) y •
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (u ∘ R.symm) Θ y) :=
    (hpull.fun_smul_of_continuous (hψ.comp R.symm.continuous)).integrableTopForm
      ((hsupp ▸ hψc.image R.continuous).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_left _ _))
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [integralTopForm_euclideanSpace_eq_integral hint, ← integral_comp R.symm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- A scalar multiple of an alternating map is evaluated pointwise, by definition.
  exact congrArg (ψ (R.symm x) * ·) (mpullback_comp_repr_symm_apply_single Θ hu x).symm

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The derivative of a map on `X × ℂ` along the second factor is the derivative of its slice. -/
private theorem mfderiv_apply_zero_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℂ → M} {t : X} {z : ℂ} (hG : MDifferentiableAt 𝓘(ℝ, X × ℂ) I G (t, z)) (v : ℂ) :
    mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, v) = mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ G (t, z)) z v := by
  have h := hG.hasMFDerivAt.comp z (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_right t z))
  exact (congrArg (· v) h.mfderiv).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The plane pairings of a continuous two-form with the slices `G (t, ·)` of a `C¹` family of discs
depend continuously on `t`. -/
private theorem continuous_integral_mul_apply_mfderiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {Θ : RoughForm I M ℝ 2} (hΘ : IsSmoothForm I 0 Θ)
    {G : X × ℂ → M} (hG : ContMDiff 𝓘(ℝ, X × ℂ) I 1 G) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    Continuous fun t ↦ ∫ z : ℂ, ψ z * Θ (G (t, z))
      ![mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, Complex.I)] := by
  have hg : Continuous (uncurry fun (t : X) (z : ℂ) ↦ ψ z * Θ (G (t, z))
      ![mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, Complex.I)]) :=
    (hψ.comp continuous_snd).mul (continuousOn_univ.1
      (hΘ.continuousOn_apply_mfderiv isOpen_univ hG.contMDiffOn (0, 1) (0, Complex.I)))
  refine (continuous_parametric_integral_of_continuous (μ := volume) hg
    hψc.isCompact).congr fun t ↦ ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- A real function, continuous on a preconnected set and with values there in `a ℤ` for some
`a ≠ 0`, is constant on that set. -/
private theorem eq_of_isPreconnected_of_forall_exists_int_eq_mul {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) {a : ℝ} (ha : a ≠ 0)
    (hint : ∀ t ∈ S, ∃ n : ℤ, f t = a * n) {t s : X} (ht : t ∈ S) (hs : s ∈ S) : f t = f s := by
  have h := hS.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (hf.div_const a) (fun x hx ↦ ?_) ht hs
  · exact (div_left_inj₀ ha).1 h
  · obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    dsimp only
    rw [hn, mul_div_cancel_left₀ _ ha]

/-- If a continuous map on `X × Y` sends `{x₀} × K` into an open set, for a compact set `K`, then
it sends `{x} × K` into that set for every `x` near `x₀`. -/
private theorem eventually_forall_mem_of_continuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {G : X × Y → Z} (hG : Continuous G) {K : Set Y}
    (hK : IsCompact K) {U : Set Z} (hU : IsOpen U) {x₀ : X} (h : ∀ y ∈ K, G (x₀, y) ∈ U) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, G (x, y) ∈ U :=
  hK.eventually_forall_of_forall_eventually fun y hy ↦
    hG.continuousAt.preimage_mem_nhds (hU.mem_nhds (h y hy))

section Disc

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- **The disc charge in plane coordinates.** Let `u : ℂ → M` be a smooth disc in the base of a
Hermitian line, `ψ` a `C¹` cutoff on `ℂ` equal to `1` on `closedBall 0 r` and supported in
`ball 0 b`, and `α` a smooth section, with `χ` a smooth cutoff vanishing near `0`, such that on the
image of the annulus `r ≤ ‖z‖ ≤ b` the section `α` does not vanish and `χ(|α|²) = 1`. Let `e` be a
smooth section of `V` along `u`, of length one near `closedBall 0 b`. Then the cutoff current `Θ`
satisfies

`∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz = 2π deg d`,

where `d` is the loop of coordinates `⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` of `α ∘ u / |α ∘ u|` in the
frame `(e, J e)` along the circle of radius `r`. -/
theorem integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree
    (hL : cov.IsHermitianLine J) {u : ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {r b : ℝ}
    (hr : 0 < r) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (u z) ≠ 0 ∧ χ (‖α (u z)‖ ^ 2) = 1)
    {e : Π z : ℂ, V (u z)}
    (he : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F (E := V) (u z) (e z)))
    {W : Set ℂ} (hW : IsOpen W) (hbW : closedBall 0 b ⊆ W) (he₁ : ∀ z ∈ W, ‖e z‖ = 1)
    (d : C(Circle, Circle))
    (hd : ∀ ζ : Circle, (d ζ : ℂ) =
      inner ℝ (e (r * ζ)) (‖α (u (r * ζ))‖⁻¹ • α (u (r * ζ))) +
        inner ℝ (J (u (r * ζ)) (e (r * ζ))) (‖α (u (r * ζ))‖⁻¹ • α (u (r * ζ))) * Complex.I) :
    ∫ z, ψ z * cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] =
      2 * π * Circle.degree d.toBasedLoop := by
  -- Read the disc on `ℝ²` through `R`, where the disc charge along a map applies with `g = id`.
  set R : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hR
  have hRs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ R.symm :=
    R.symm.contDiff.contMDiff
  let f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); I, M⟯ :=
    ⟨u ∘ R.symm, hu.comp hRs⟩
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖R.symm x‖ = ‖x‖ := R.symm.norm_map x
  have hψc : HasCompactSupport ψ := (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_tsupport ψ) (hψb.trans ball_subset_closedBall)
  have hsupp : tsupport (ψ ∘ R.symm) = R '' tsupport ψ :=
    Homeomorph.tsupport_comp_symm R.toHomeomorph ψ
  have key := hL.integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree
    (Manifold.Orientation.euclideanSpace 2) f (U := ⊤) (g := id)
    isOpen_univ.isOpenEmbedding_subtypeVal
    (fun x _ ↦ Manifold.Orientation.isOrientationPreservingAt_id _ x) hr
    (subset_univ _) (fun x _ ↦ contMDiffAt_id) (ψ := ψ ∘ R.symm)
    (hψ.comp R.symm.contDiff).contMDiff (fun x hx ↦ hψr _ (by simpa [hnorm] using hx))
    (by
      rw [hsupp]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨R z, by simpa using hψb hz, rfl⟩)
    hα hχ hχ₀ (fun x hx hxr ↦ hαr _ (by simpa [hnorm] using hx) (by simpa [hnorm] using hxr))
    (e := fun y ↦ e (R.symm y)) (he.comp hRs) (hW.preimage R.symm.continuous)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact hbW (by simpa [hnorm] using hy))
    (fun y hy ↦ he₁ _ hy) d
    (by
      intro ζ y hy
      have hy' : R.symm y = r * ζ := by
        subst hy
        simp [hR]
      have h := hd ζ
      rw [← hy'] at h
      -- `f y` is `u (R.symm y)` by definition.
      exact h)
  -- `f` is `u ∘ R.symm` by definition.
  exact (integral_mul_apply_mfderiv_eq_integralTopForm
    ((hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).of_le (by simp)) hu hψ.continuous hψc).trans key

/-- **The disc charge is quantized.** Under the hypotheses of
`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`
on `u`, `ψ`, `α`, `χ` and the unit section `e` along `u`, the plane pairing
`∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz` of the cutoff current with the disc is `2π n` for an integer `n`. -/
theorem exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq
    (hL : cov.IsHermitianLine J) {u : ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {r b : ℝ}
    (hr : 0 < r) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (u z) ≠ 0 ∧ χ (‖α (u z)‖ ^ 2) = 1)
    {e : Π z : ℂ, V (u z)}
    (he : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F (E := V) (u z) (e z)))
    {W : Set ℂ} (hW : IsOpen W) (hbW : closedBall 0 b ⊆ W) (he₁ : ∀ z ∈ W, ‖e z‖ = 1) :
    ∃ n : ℤ, ∫ z, ψ z * cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] = 2 * π * n := by
  -- The circle of radius `r` lies in the annulus: `ψ = 1` at `r`, so `r < b`.
  have hrb : r < b := by
    have hψ₁ : ψ (r : ℂ) = 1 := hψr _ (by simp [abs_of_pos hr])
    have hr' : (r : ℂ) ∈ tsupport ψ := subset_tsupport _ (by simp [hψ₁])
    simpa [abs_of_pos hr] using hψb hr'
  -- The coordinates of `α / |α|` in the frame `(e, J e)`.
  set w : ℂ → ℂ := fun z ↦ inner ℝ (e z) (‖α (u z)‖⁻¹ • α (u z)) +
    inner ℝ (J (u z) (e z)) (‖α (u z)‖⁻¹ • α (u z)) * Complex.I with hw
  have hmem (z : ℂ) (hz : ‖z‖ = r) : z ∈ closedBall (0 : ℂ) b ∧ r ≤ ‖z‖ :=
    ⟨by simpa [hz] using hrb.le, hz.ge⟩
  have hwn (z : ℂ) (hz : ‖z‖ = r) : ‖w z‖ = 1 := by
    have hα0 := (hαr z (hmem z hz).1 (hmem z hz).2).1
    have h := hL.inner_sq_add_inner_apply_sq_eq_norm_sq (he₁ z (hbW (hmem z hz).1))
      (‖α (u z)‖⁻¹ • α (u z))
    have h₁ : ‖‖α (u z)‖⁻¹ • α (u z)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hα0
    rw [h₁] at h
    rw [hw, Complex.norm_add_mul_I, h, one_pow, Real.sqrt_one]
  have hwc (z : ℂ) (hz : ‖z‖ = r) : ContinuousAt w z := by
    have hα0 := (hαr z (hmem z hz).1 (hmem z hz).2).1
    have hunit : ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, F)) ∞
        (fun z ↦ TotalSpace.mk' F (E := V) (u z) (‖α (u z)‖⁻¹ • α (u z))) z :=
      (TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hα hα0).comp z (hu z)
    have hJe : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, F)) ∞
        (fun z ↦ TotalSpace.mk' F (E := V) (u z) (J (u z) (e z))) :=
      (hL.contMDiff.comp hu).clm_bundle_apply he
    have h₀ := ((he z).inner_bundle hunit).continuousAt
    have h₁ := ((hJe z).inner_bundle hunit).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp h₀).add
      ((Complex.continuous_ofReal.continuousAt.comp h₁).mul continuousAt_const)
  have hrζ (ζ : Circle) : ‖(r : ℂ) * ζ‖ = r := by simp [abs_of_pos hr]
  let d : C(Circle, Circle) :=
    ⟨fun ζ ↦ ⟨w (r * ζ), mem_sphere_zero_iff_norm.2 (hwn _ (hrζ ζ))⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun ζ ↦
        ContinuousAt.comp (g := w) (f := fun ζ : Circle ↦ (r : ℂ) * ζ) (hwc _ (hrζ ζ))
          (continuous_const.mul continuous_subtypeVal).continuousAt) _⟩
  exact ⟨_, integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree hL hu hr hψ hψr hψb hα
    hχ hχ₀ hαr he hW hbW he₁ d fun _ ↦ rfl⟩

end Disc

/-- **Stabilization of the disc charges of Hermitian lines.** Let `(V, J, ∇ₖ)` be Hermitian lines
on one bundle over a finite-dimensional boundaryless manifold `M`, along a filter `l`, with smooth
sections `αₖ` and a smooth cutoff `χ` vanishing near `0`, and suppose that the readings of the
cutoff currents `Θₖ` in the preferred charts converge as distributions. Let `σ : ℂ → M` be a smooth
disc and `ψ` a smooth cutoff on `ℂ`, equal to `1` on `closedBall 0 r` and supported in
`ball 0 b`. Suppose that an open set `O` containing the image of the annulus `r ≤ ‖z‖ ≤ b` lies
eventually in the vacuum region, where `αₖ` does not vanish and `χ(|αₖ|²) = 1`, and that a smooth
section `e` of `V` has length one on an open set `W` containing `σ (closedBall 0 b)`. Then the
charges `∫ ψ(z) Θₖ(σ z)(∂ₛσ, ∂ₜσ) dz` are eventually `2π n` for one integer `n`. -/
theorem exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq
    [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I F V} [∀ k, ContMDiffCovariantDerivative (cov k) ∞]
    (hL : ∀ k, (cov k).IsHermitianLine J) {α : ι → Π x : M, V x}
    (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E, ∃ L, Tendsto
        (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l (𝓝 L))
    {σ : ℂ → M} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {r b : ℝ} (hr : 0 < r) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b) {O : Set M} (hO : IsOpen O)
    (hσO : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → σ z ∈ O)
    (hvac : ∀ᶠ k in l, ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hσW : σ '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1) :
    ∃ n : ℤ, ∀ᶠ k in l, ∫ z, ψ z * (cov k).cutoffCurrent J χ (α k) (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  set Θ : ι → RoughForm I M ℝ 2 := fun k ↦ (cov k).cutoffCurrent J χ (α k)
  have hΘ (k : ι) : IsSmoothForm I 0 (Θ k) :=
    ((hL k).isSmoothForm_cutoffCurrent (hα k) hχ hχ₀).of_le (by simp)
  have hψc : HasCompactSupport ψ := (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_tsupport ψ) (hψb.trans ball_subset_closedBall)
  -- Move `σ` by the flows of fields spanning the tangent spaces along it.
  obtain ⟨d, X, C, hC, hX, hXC, hstab⟩ :=
    exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf hσ hψ hψc
  set G : (Fin d → ℝ) × ℂ → M := fun p ↦ orderedFlowOf X p.1 (σ p.2)
  have hG : ContMDiff 𝓘(ℝ, (Fin d → ℝ) × ℂ) I ∞ G := contMDiff_orderedFlowOf_comp hσ hC hX hXC
  have hslice (t : Fin d → ℝ) : ContMDiff 𝓘(ℝ, ℂ) I ∞ (fun z ↦ G (t, z)) :=
    hG.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hG0 (z : ℂ) : G (0, z) = σ z := congrFun (orderedFlowOf_zero X) (σ z)
  -- For small times the moved discs keep the annulus in `O` and the closed disc in `W`.
  have hnear : ∀ᶠ t in 𝓝 (0 : Fin d → ℝ), (∀ z ∈ closedBall (0 : ℂ) b ∩ {z | r ≤ ‖z‖},
      G (t, z) ∈ O) ∧ ∀ z ∈ closedBall (0 : ℂ) b, G (t, z) ∈ W := by
    refine (eventually_forall_mem_of_continuous hG.continuous
      ((isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const continuous_norm)) hO
      fun z hz ↦ ?_).and
      (eventually_forall_mem_of_continuous hG.continuous (isCompact_closedBall 0 b) hW
        fun z hz ↦ ?_)
    · exact (hG0 z).symm ▸ hσO z hz.1 hz.2
    · exact (hG0 z).symm ▸ hσW (mem_image_of_mem σ hz)
  obtain ⟨ε, hε, hεnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  -- The pairings of the moved discs.
  set P : ι → (Fin d → ℝ) → ℝ := fun k t ↦ ∫ z : ℂ, ψ z * Θ k (G (t, z))
    ![mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I G (t, z) (0, 1),
      mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I G (t, z) (0, Complex.I)] with hP
  -- They are the pairings of the slices of the family.
  have hPslice (k : ι) (t : Fin d → ℝ) (u : ℂ → M) (hu : (fun z ↦ G (t, z)) = u) :
      P k t = ∫ z : ℂ, ψ z * Θ k (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] := by
    subst hu
    simp only [hP, mfderiv_apply_zero_prod ((hG _).mdifferentiableAt (by simp))]
  -- They are quantized for small times,
  have hPint (k : ι) (hk : ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) (t : Fin d → ℝ)
      (ht : t ∈ ball (0 : Fin d → ℝ) ε) : ∃ n : ℤ, P k t = 2 * π * n := by
    obtain ⟨htO, htW⟩ := hεnear t ht
    rw [hPslice k t _ rfl]
    exact exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq (hL k) (hslice t) hr
      (hψ.of_le (by simp)) hψr hψb (hα k) hχ hχ₀ (fun z hz hzr ↦ hk _ (htO z ⟨hz, hzr⟩))
      (e := fun z ↦ e (G (t, z))) (he.comp (hslice t)) (hW.preimage (hslice t).continuous)
      (fun z hz ↦ htW z hz) fun z hz ↦ he₁ _ hz
  -- and continuous in the time, hence constant on the ball of times.
  have hPconst (k : ι) (hk : ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) :
      ∀ t ∈ ball (0 : Fin d → ℝ) ε, P k t = P k 0 := fun t ht ↦
    eq_of_isPreconnected_of_forall_exists_int_eq_mul (convex_ball _ ε).isPreconnected
      (continuous_integral_mul_apply_mfderiv (hΘ k) (hG.of_le (by simp)) hψ.continuous
        hψc).continuousOn (by positivity) (hPint k hk) ht (mem_ball_self hε)
  obtain ⟨n, hn⟩ := hstab (ball_mem_nhds 0 hε) (ν := ν) hΘ hlim (c := fun k ↦ P k 0)
    (hvac.mono fun k hk t ht ↦ hPconst k hk t ht)
    (hvac.mono fun k hk ↦ hPint k hk 0 (mem_ball_self hε))
  refine ⟨n, hn.mono fun k hk ↦ ?_⟩
  rw [← hk, hPslice k 0 σ (funext hG0)]

end CovariantDerivative.IsHermitianLine
