/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.StabilizerFirst
public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport

/-!
# The kernel direction of a Fredholm operator stabilized by one parameter

Let `D : E → F` be a Fredholm operator of index zero and `P : ℝ → F` a direction such that
`D.coprod P : E × ℝ → F`, `(e, τ) ↦ D e + τ P 1`, is onto. Its kernel is then a line: the tangent
line of the zero set of a one-parameter family of equations `f (e, t) = 0` with partial derivatives
`D` and `P`. An orientation of the determinant line of `D` orients this line, by

`det D ≃ det ℝ ⊗ det D ≃ det (ker (D.coprod P)) ≃ ker (D.coprod P)`,

where the middle isomorphism puts the parameter first
(`ContinuousLinearMap.detLineStabilizerFirstEquiv`). This file defines the composite
(`ContinuousLinearMap.detLineEquivKerCoprod`) and proves the two facts which make it useful for
counting zeros with signs.

* **Sign.** The parameter component of the kernel vector given by `x ∈ det D` is zero if `D` is not
  bijective. If `D` is bijective it is the scalar which `x` represents
  (`LinearMap.detLineEquivOfBijective`). So the kernel line, oriented by an orientation `o` of
  `det D`, projects to the parameter line with sign the determinant sign of `o`
  (`Module.Ray.detLineSign`).
* **Continuity.** If `D` and `P` depend continuously on a point `x` and `v x ∈ det (D x)` is a
  coherent family, then the kernel vectors given by `v x` have continuous directions: a bounded
  functional which is nonzero on the vector at `x₀` keeps its sign on the vectors at nearby points.
  This holds also where `D x` degenerates, so the orientation passes through the turning points of
  the zero set over the parameter line.

## Main definitions

* `ContinuousLinearMap.detLineEquivKerCoprod`: the isomorphism `det D ≃ ker (D.coprod P)`.

## Main results

* `ContinuousLinearMap.snd_detLineEquivKerCoprod`: the parameter component, for bijective `D`.
* `ContinuousLinearMap.snd_detLineEquivKerCoprod_eq_zero_iff`: for `x ≠ 0` it vanishes exactly
  where `D` is not bijective.
* `ContinuousLinearMap.sign_snd_detLineEquivKerCoprod`: its sign is the determinant sign.
* `TauCeti.IsDetLineCoherentOn.eventually_mul_detLineEquivKerCoprod_pos`: coherent families give
  kernel vectors with continuous directions.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles) and Section 3.1
  (orientation of the moduli spaces of a homotopy).
* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, Section 5.4 (orientations of moduli spaces through determinant lines).
-/

public section

open Filter Set Topology Module TensorProduct

namespace ContinuousLinearMap

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E →L[ℝ] F} {P : ℝ →L[ℝ] F}

attribute [local instance] finiteDimensional_ker_coprod

/-- **The kernel direction given by the determinant line.** If `D.coprod P : E × ℝ → F` is onto
with one-dimensional kernel, this is the isomorphism of the determinant line of `D` with that kernel
which sends `x` to the image of `1 ⊗ x` under the stabilizer-first isomorphism
`det ℝ ⊗ det D ≃ det (ker (D.coprod P))`, the determinant line of a line being the line itself. -/
noncomputable def detLineEquivKerCoprod [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1) :
    (D : E →ₗ[ℝ] F).detLine ≃ₗ[ℝ] (D.coprod P).ker :=
  (TensorProduct.lid ℝ _).symm ≪≫ₗ
    (TauCeti.detLineEquivOfFinrankEqOne (finrank_self ℝ)).rTensor _ ≪≫ₗ
      detLineStabilizerFirstEquiv D P h ≪≫ₗ (TauCeti.detLineEquivOfFinrankEqOne h1).symm

/-- The defining property of `ContinuousLinearMap.detLineEquivKerCoprod`, read in the determinant
line of the kernel. -/
theorem detLineEquivOfFinrankEqOne_detLineEquivKerCoprod [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1)
    (x : (D : E →ₗ[ℝ] F).detLine) :
    TauCeti.detLineEquivOfFinrankEqOne h1 (detLineEquivKerCoprod h h1 x) =
      detLineStabilizerFirstEquiv D P h
        (TauCeti.detLineEquivOfFinrankEqOne (finrank_self ℝ) 1 ⊗ₜ x) := by
  simp [detLineEquivKerCoprod]

/-- **The parameter component of the kernel direction.** If `D` is bijective, the kernel vector
given by `x ∈ det D` is `c • (-D⁻¹ P 1, 1)`, where `c` is the scalar represented by `x`. Its
parameter component is `c`. -/
theorem snd_detLineEquivKerCoprod [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1)
    (hD : Function.Bijective D) (x : (D : E →ₗ[ℝ] F).detLine) :
    (detLineEquivKerCoprod h h1 x : E × ℝ).2 =
      LinearMap.detLineEquivOfBijective (f := (D : E →ₗ[ℝ] F)) hD x := by
  have h0 : finrank ℝ D.ker = 0 := LinearMap.finrank_ker_eq_zero_of_injective hD.1
  -- a generator of the determinant line and the kernel vector with parameter component `1`
  obtain ⟨w, hw⟩ := parameterProj_surjective_of_surjective D P hD.2 1
  let u : Fin 0 → D.ker := Fin.elim0
  set x₀ := (LinearMap.detLineEquivOfBijective (f := (D : E →ₗ[ℝ] F)) hD).symm 1 with hx₀
  set y := LinearMap.detLineEquivOfSurjective (f := (D : E →ₗ[ℝ] F)) hD.2 x₀ with hy₀
  have hx₀y : x₀ = (LinearMap.detLineEquivOfSurjective (f := (D : E →ₗ[ℝ] F)) hD.2).symm y := by
    rw [hy₀, LinearEquiv.symm_apply_apply]
  have hx₀1 : LinearMap.detLineEquivOfBijective (f := (D : E →ₗ[ℝ] F)) hD x₀ = 1 :=
    LinearEquiv.apply_symm_apply _ _
  have hy : (y : ExteriorAlgebra ℝ D.ker) = ExteriorAlgebra.ιMulti ℝ 0 u := by
    rw [hy₀, hx₀, LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul,
      LinearMap.detLineEquivOfSurjective_tmul_ιMulti hD.2 _ _ 0]
    have hempty (n : ℕ) (hn : n = 0) (a : Fin n → D.ker) : ExteriorAlgebra.ιMulti ℝ n a = 1 := by
      subst hn
      simp
    simp [hempty _ h0]
  have hwx : detLineEquivKerCoprod h h1 x₀ = w := by
    apply (TauCeti.detLineEquivOfFinrankEqOne h1).injective
    rw [detLineEquivOfFinrankEqOne_detLineEquivKerCoprod]
    refine Subtype.ext ?_
    rw [hx₀y, coe_detLineStabilizerFirstEquiv_tmul_detLineEquivOfSurjective_symm hD.2 h h0
      (finrank_self ℝ) u (fun _ ↦ w) hy
      ((TauCeti.coe_detLineEquivOfFinrankEqOne _ _).trans (by congr; ext; simp [hw])),
      TauCeti.coe_detLineEquivOfFinrankEqOne]
    congr 1
    funext i
    exact Fin.append_left (fun _ : Fin 1 ↦ w) (kerCoprodHom D P ∘ u) i
  have hx : x = LinearMap.detLineEquivOfBijective (f := (D : E →ₗ[ℝ] F)) hD x • x₀ :=
    (LinearMap.detLineEquivOfBijective (f := (D : E →ₗ[ℝ] F)) hD).injective (by
      rw [map_smul, hx₀1, smul_eq_mul, mul_one])
  rw [parameterProj_apply] at hw
  rw [hx, map_smul, hwx, map_smul, hx₀1]
  simp [hw]

/-- If stabilizing `D` by one direction makes it onto with one-dimensional kernel, then the kernel
and the cokernel of `D` have the same dimension. -/
private theorem finrank_ker_eq_finrank_coker [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1) :
    finrank ℝ D.ker = finrank ℝ (F ⧸ D.range) := by
  have h₁ := finrank_ker_add_finrank_range_parameterProj D P
  have h₂ := (parameterProj D P).range.finrank_quotient_add_finrank
  rw [finrank_quotient_range_parameterProj D P h, finrank_self] at h₂
  omega

/-- The parameter component of a nonzero kernel direction vanishes exactly if `D` is not
bijective. -/
theorem snd_detLineEquivKerCoprod_eq_zero_iff [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1)
    {x : (D : E →ₗ[ℝ] F).detLine} (hx : x ≠ 0) :
    (detLineEquivKerCoprod h h1 x : E × ℝ).2 = 0 ↔ ¬ Function.Bijective D := by
  refine ⟨fun h0 hD ↦ hx ?_, fun hD ↦ by_contra fun hne ↦ hD ?_⟩
  · rwa [snd_detLineEquivKerCoprod h h1 hD, LinearEquiv.map_eq_zero_iff] at h0
  -- If the parameter component is nonzero, `D` is onto, and injective by the dimension count.
  have hsurj : Function.Surjective D := (parameterProj_surjective_iff D P h).1 fun t ↦
    ⟨(t / (detLineEquivKerCoprod h h1 x : E × ℝ).2) • detLineEquivKerCoprod h h1 x, by
      rw [map_smul, parameterProj_apply, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
  have hker := (finrank_ker_eq_finrank_coker h h1).trans
    (LinearMap.finrank_quotient_range_eq_zero_of_surjective (f := (D : E →ₗ[ℝ] F)) hsurj)
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker), hsurj⟩

/-- **The sign of the parameter component is the determinant sign.** The kernel direction given by a
nonzero `x ∈ det D` points to increasing or decreasing parameters according to the determinant sign
of the orientation of `x`, and is tangent to `E` where `D` is not bijective. -/
theorem sign_snd_detLineEquivKerCoprod [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1)
    {x : (D : E →ₗ[ℝ] F).detLine} (hx : x ≠ 0) :
    SignType.sign (detLineEquivKerCoprod h h1 x : E × ℝ).2 =
      (rayOfNeZero ℝ x hx).detLineSign := by
  by_cases hD : Function.Bijective D
  · rw [snd_detLineEquivKerCoprod h h1 hD]
    exact (Module.Ray.detLineSign_rayOfNeZero (f := (D : E →ₗ[ℝ] F)) hD hx).symm
  · rw [(snd_detLineEquivKerCoprod_eq_zero_iff h h1 hx).2 hD, sign_zero]
    exact (Module.Ray.detLineSign_of_not_bijective (f := (D : E →ₗ[ℝ] F)) hD _).symm

/-- The contraction of `det ℝ ⊗ (det ℝ)^*` with the generator `1` of `det ℝ`, read in `ℝ`. -/
private noncomputable def readKernel :
    TauCeti.detLine ℝ ℝ ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ ℝ) →ₗ[ℝ] ℝ :=
  (TauCeti.detLineEquivOfFinrankEqOne (finrank_self ℝ)).symm.toLinearMap ∘ₗ
    (TensorProduct.rid ℝ _).toLinearMap ∘ₗ
      (Dual.eval ℝ _ (TauCeti.detLineEquivOfFinrankEqOne (finrank_self ℝ) 1)).lTensor _

/-- The kernel chart of `D` given by the stabilizer `P` and a functional `l` reads `x ∈ det D` as
the value of `l` on the kernel direction of `x`. -/
private theorem readKernel_detLineChartEquiv [FiniteDimensional ℝ D.ker]
    (h : Function.Surjective (D.coprod P)) (h1 : finrank ℝ (D.coprod P).ker = 1)
    {l : E × ℝ →L[ℝ] ℝ} (hl : ((D.coprod P).prod l).IsInvertible)
    (x : (D : E →ₗ[ℝ] F).detLine) :
    readKernel (detLineChartEquiv D P l hl x) = l (detLineEquivKerCoprod h h1 x) := by
  obtain ⟨z, rfl⟩ := (detLineStabilizationEquiv D P h).surjective x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, Submodule.coe_add]
  | tmul k φ =>
    obtain ⟨ξ, rfl⟩ := (TauCeti.detLineEquivOfFinrankEqOne h1).surjective k
    have hξ : detLineEquivKerCoprod h h1 (detLineStabilizationEquiv D P h
        (TauCeti.detLineEquivOfFinrankEqOne h1 ξ ⊗ₜ φ)) =
          φ (TauCeti.detLineEquivOfFinrankEqOne (finrank_self ℝ) 1) • ξ := by
      apply (TauCeti.detLineEquivOfFinrankEqOne h1).injective
      rw [detLineEquivOfFinrankEqOne_detLineEquivKerCoprod, detLineStabilizerFirstEquiv_tmul,
        finrank_ker_eq_finrank_coker h h1, ((Even.add_self _).mul_left _).neg_one_pow, one_smul,
        map_smul]
    rw [hξ, detLineChartEquiv_detLineStabilizationEquiv, LinearEquiv.rTensor_tmul,
      TauCeti.detLineCongr_detLineEquivOfFinrankEqOne h1 (finrank_self ℝ)]
    simp [readKernel]

end Linear

section Continuity

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace X]
  {D : X → E →L[ℝ] F} {P : X → ℝ →L[ℝ] F} {v : ∀ x, (D x : E →ₗ[ℝ] F).detLine}
  {s : Set X} {x₀ : X}

/-- **Coherent orientations give continuous kernel directions.** Let `D x` and `P x` be continuous
at `x₀` within `s`, let every `(D x).coprod (P x)` be onto with one-dimensional kernel, and let
`v x` be a coherent family of elements of the determinant lines of `D x`. If a bounded functional
`l` does not vanish on the kernel direction of `v x₀`, then on the kernel directions of `v x`, for
`x ∈ s` near `x₀`, it has the same sign as there. The operators `D x` may degenerate at `x₀` and
nearby. -/
theorem _root_.TauCeti.IsDetLineCoherentOn.eventually_mul_detLineEquivKerCoprod_pos
    [∀ x, FiniteDimensional ℝ (D x).ker] (hv : TauCeti.IsDetLineCoherentOn D v s)
    (hx₀ : x₀ ∈ s)
    (hD : ContinuousWithinAt D s x₀) (hP : ContinuousWithinAt P s x₀)
    (hsurj : ∀ x, Function.Surjective ((D x).coprod (P x)))
    (h1 : ∀ x, finrank ℝ ((D x).coprod (P x)).ker = 1) {l : E × ℝ →L[ℝ] ℝ}
    (hl : l (detLineEquivKerCoprod (hsurj x₀) (h1 x₀) (v x₀)) ≠ 0) :
    ∀ᶠ x in 𝓝[s] x₀, 0 < l (detLineEquivKerCoprod (hsurj x₀) (h1 x₀) (v x₀)) *
      l (detLineEquivKerCoprod (hsurj x) (h1 x) (v x)) := by
  have h₀ : (((D x₀).coprod (P x₀)).prod l).IsInvertible :=
    isInvertible_prod_of_finrank_ker_eq_one (hsurj x₀) (h1 x₀) hl
  filter_upwards [(TauCeti.isDetLineCoherentOn_iff.1 hv x₀ hx₀).eventually_sameRay hD h₀,
    self_mem_nhdsWithin,
    eventually_detLineChartEquiv_eq_smul (q := fun _ ↦ l) hD hP continuousWithinAt_const h₀]
    with x ⟨h, hx⟩ hxs ⟨h', h'', c, hc, hcx⟩
  have hray := (hx.map readKernel).pos_smul_left hc
  rw [← map_smul, ← hcx, readKernel_detLineChartEquiv (hsurj x) (h1 x),
    readKernel_detLineChartEquiv (hsurj x₀) (h1 x₀)] at hray
  have hne : l (detLineEquivKerCoprod (hsurj x) (h1 x) (v x)) ≠ 0 := fun h0 ↦ by
    have hz := h'.bijective.injective ((Prod.ext (by simp) (by simpa using h0) :
      ((D x).coprod (P x)).prod l (detLineEquivKerCoprod (hsurj x) (h1 x) (v x)) = 0).trans
        (map_zero _).symm)
    exact hv.ne_zero hxs ((LinearEquiv.map_eq_zero_iff _).1 (Subtype.ext hz))
  obtain ⟨a, b, ha, hb, hab⟩ := hray.exists_pos hne hl
  simp only [smul_eq_mul] at hab
  have h2 : a * (l (detLineEquivKerCoprod (hsurj x₀) (h1 x₀) (v x₀)) *
      l (detLineEquivKerCoprod (hsurj x) (h1 x) (v x))) =
      b * (l (detLineEquivKerCoprod (hsurj x₀) (h1 x₀) (v x₀)) *
        l (detLineEquivKerCoprod (hsurj x₀) (h1 x₀) (v x₀))) := by
    linear_combination (l (detLineEquivKerCoprod (hsurj x₀) (h1 x₀) (v x₀)) : ℝ) * hab
  exact pos_of_mul_pos_right (h2 ▸ mul_pos hb (mul_self_pos.2 hl)) ha.le

end Continuity
end ContinuousLinearMap
