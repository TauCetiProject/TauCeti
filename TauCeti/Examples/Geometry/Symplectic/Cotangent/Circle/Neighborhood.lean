/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Polar

/-!
# Examples: the Lagrangian neighbourhood of the unit circle in the plane

The unit circle is a compact Lagrangian submanifold of the plane `ℂ = ℝ²` with its area form
`dx ∧ dy = Im ⟪·, ·⟫_ℂ` (`TauCeti.imInnerSymplecticForm`), so by Weinstein's Lagrangian
neighbourhood theorem
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`)
a neighbourhood of it is symplectomorphic to a neighbourhood of the zero section of the cotangent
bundle of the circle `S¹ = Fin 1 → ℝ / 2πℤ`, with its canonical form `dθ ∧ dI`. This file writes
such a symplectomorphism down, in the shape of that theorem, and shows that the naive chart agreeing
with it along the circle is not one. Unqualified names below are in
`TauCeti.Examples.CotangentCircleNeighborhood`.

Both charts are the covector fields `Φ_h : q ↦ h(‖q‖) dθ` over the polar angle of `q`
(`TauCeti.CotangentBundle.polarCovector`), which in polar coordinates are `(r, θ) ↦ (θ, I = h(r))`
and pull `dθ ∧ dI` back to `-(h'(r) / r) dx ∧ dy`.

* **The chart `I = (1 - r²) / 2` is a symplectomorphism.** It restricts to a diffeomorphism from
  the punctured plane onto the half-cylinder `{I < 1 / 2}` of `T*S¹`, which pulls `dθ ∧ dI` back to
  `dx ∧ dy` and sends each point `e^{iθ}` of the unit circle to the zero covector at `θ`
  (`exists_diffeomorph_opens_cotangent_unitCircle`): in polar coordinates,
  `dθ ∧ dI = dθ ∧ (-r dr) = r dr ∧ dθ = dx ∧ dy`.
* **The chart `I = 1 - r` is not.** It also sends the unit circle to the zero section, but it pulls
  `dθ ∧ dI` back to `(1 / r) dx ∧ dy`
  (`TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_polarCovector_one_sub`), so it is
  symplectic at no point off the circle (`exists_eval₂_mfderiv_polarCovector_one_sub_ne`). A chart
  sending the Lagrangian circle to the zero section need not be symplectic: the forms must also be
  matched off the submanifold, which is the work done by the Moser argument in Weinstein's theorem.

## Main results

* `exists_diffeomorph_opens_cotangent_unitCircle`: the chart `I = (1 - r²) / 2` is a
  symplectomorphism from the punctured plane onto `{I < 1 / 2}`, sending the unit circle to the
  zero section.
* `exists_eval₂_mfderiv_polarCovector_one_sub_ne`: the chart `I = 1 - r` is symplectic at no point
  off the unit circle.

## References

* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in
  Mathematics 6 (1971), 329–346.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorems 8.4 and 9.3.
-/

public section

noncomputable section

open Bundle Real TopologicalSpace TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCircleNeighborhood

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- In the orthonormal basis `(1, i)` of `ℂ`, the determinant is the area form
`Im ⟪·, ·⟫_ℂ`. -/
private theorem det_orthonormalBasisOneI (u v : ℂ) :
    Complex.orthonormalBasisOneI.toBasis.det ![u, v] = imInnerSymplecticForm ℂ u v := by
  rw [Complex.toBasis_orthonormalBasisOneI, Module.Basis.det_apply, Matrix.det_fin_two,
    imInnerSymplecticForm_apply]
  simp [Module.Basis.toMatrix_apply]
  ring

/-- **The Lagrangian neighbourhood of the unit circle.** The punctured plane `ℂ ∖ {0}`, with the
area form `dx ∧ dy`, is symplectomorphic to the half-cylinder `{I < 1 / 2}` of the cotangent bundle
of `S¹ = Fin 1 → ℝ / 2πℤ`, with its canonical form `dθ ∧ dI`, by the chart
`(r, θ) ↦ (θ, I = (1 - r²) / 2)` (`TauCeti.CotangentBundle.polarCovector`). It sends each point
`e^{iθ}` of the unit circle to the zero covector at `θ`. -/
theorem exists_diffeomorph_opens_cotangent_unitCircle :
    ∃ (U : Opens ℂ)
      (W : Opens (CotangentBundle (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        (Fin 1 → AddCircle (2 * π))))
      (φ : U ≃ₘ⟮𝓘(ℝ, ℂ), (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)⟯ W),
      (U : Set ℂ) = {0}ᶜ ∧ (W : Set _) = {z | torusActions (2 * π) z (0 : Fin 1) < 1 / 2} ∧
      (∀ x : U, (φ x : CotangentBundle _ _) =
        polarCovector Complex.orthonormalBasisOneI (fun r ↦ (1 - r ^ 2) / 2) x) ∧
      (∀ θ : Fin 1 → AddCircle (2 * π), ∃ h : (AddCircle.toCircle (θ 0) : ℂ) ∈ U,
        (φ ⟨_, h⟩ : CotangentBundle _ _) =
          zeroSection ((Fin 1 → ℝ) →L[ℝ] ℝ)
            (fun y : Fin 1 → AddCircle (2 * π) ↦
              TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) y →L[ℝ] ℝ) θ) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : W → CotangentBundle _ _) contMDiff_subtypeVal
            (symplecticForm (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
              (Fin 1 → AddCircle (2 * π)))) =
        SmoothForm.mpullback (Subtype.val : U → ℂ) contMDiff_subtypeVal
          (imInnerSymplecticForm ℂ).constSmooth := by
  set b := Complex.orthonormalBasisOneI
  set Φ₀ := polarCovector b fun r ↦ (1 - r ^ 2) / 2
  have hΦ₀ : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) ((ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
      𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)) ∞ Φ₀ {0}ᶜ := fun q ↦
    isLocalDiffeomorphAt_polarCovector_one_sub_sq_div_two b q.property
  let Φ := hΦ₀.partialDiffeomorphOfInjOn isOpen_compl_singleton
    (injOn_polarCovector_one_sub_sq_div_two b)
  have hsrc : Φ.source = {0}ᶜ := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have htgt : Φ.target = Φ₀ '' {0}ᶜ := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  -- `ψ` is the chart `(r, θ) ↦ (θ, (1 - r²) / 2)`, from the punctured plane onto its image.
  let ψ := Φ.toDiffeomorphSourceTarget
  have hψ (x) : (ψ x : CotangentBundle _ _) = Φ₀ x := by
    rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
  refine ⟨_, _, ψ, hsrc, htgt.trans (polarCovector_one_sub_sq_div_two_image_compl_zero b), hψ,
    fun θ ↦ ?_, ?_⟩
  · -- The point `e^{it}` of the unit circle is `1 • e_r(t)` in polar coordinates.
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (θ 0)
    have hθ : θ = fun _ ↦ (t : AddCircle (2 * π)) := funext fun i ↦ by
      rw [Subsingleton.elim i 0, ← ht]
    have hx : (AddCircle.toCircle (θ 0) : ℂ) = (1 : ℝ) • polarRadialUnit (b 0) (b 1) t := by
      rw [← ht]
      simp [b, AddCircle.toCircle_apply_mk, Circle.coe_exp, polarRadialUnit_apply,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h0 : (AddCircle.toCircle (θ 0) : ℂ) ∈ Φ.source := by
      rw [hsrc]
      exact Circle.coe_ne_zero _
    refine ⟨h0, ?_⟩
    -- It has norm `1`, so it goes to the zero covector over its polar angle, which is `t`.
    rw [hψ]
    change polarCovector b (fun r ↦ (1 - r ^ 2) / 2) (AddCircle.toCircle (θ 0) : ℂ) = _
    rw [hx, (polarCovector_eq_zeroSection_iff b _ _).2
        (by rw [b.norm_smul_polarRadialUnit zero_le_one]; norm_num),
      ← proj_polarCovector b (fun r ↦ (1 - r ^ 2) / 2)
        ((1 : ℝ) • polarRadialUnit (b 0) (b 1) t),
      polarCovector_smul_polarRadialUnit b one_pos, proj_actionAngleCover, hθ]
  · refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    have hcomp : Subtype.val ∘ ψ = Φ₀ ∘ Subtype.val := funext hψ
    have hx0 : (x : ℂ) ≠ 0 := (Set.ext_iff.1 hsrc _).1 x.property
    rw [SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (hcomp ▸ contMDiff_subtypeVal.comp ψ.contMDiff) hcomp,
      SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_comp_subtype_val_apply,
      Manifold.mfderiv_subtype_val_apply, Manifold.mfderiv_subtype_val_apply,
      Function.comp_apply]
    exact (eval₂_symplecticForm_mfderiv_polarCovector_one_sub_sq_div_two b hx0 u v).trans
      ((det_orthonormalBasisOneI u v).trans
        (SymplecticForm.fromTangentSpace_constSmooth_apply _ _ u v).symm)

/-- **The chart `I = 1 - r` is not symplectic off the unit circle.** At every point `q` of the
punctured plane with `‖q‖ ≠ 1`, the chart `(r, θ) ↦ (θ, I = 1 - r)` does not pull `dθ ∧ dI` back to
the area form `dx ∧ dy`, although like the chart `I = (1 - r²) / 2` of
`exists_diffeomorph_opens_cotangent_unitCircle` it sends the unit circle to the zero section
(`TauCeti.CotangentBundle.polarCovector_eq_zeroSection_iff`). -/
theorem exists_eval₂_mfderiv_polarCovector_one_sub_ne {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 2) ℝ V) {q : V} (hq : q ≠ 0)
    (h1 : ‖q‖ ≠ 1) :
    ∃ u v : TangentSpace 𝓘(ℝ, V) q,
      SmoothBundleForm.eval₂
          (symplecticForm (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (Fin 1 → AddCircle (2 * π)))
          (polarCovector b (fun r ↦ 1 - r) q)
          (mfderiv 𝓘(ℝ, V) ((ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
            𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)) (polarCovector b fun r ↦ 1 - r) q u)
          (mfderiv 𝓘(ℝ, V) ((ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
            𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)) (polarCovector b fun r ↦ 1 - r) q v) ≠
        b.toBasis.det ![u, v] := by
  -- On the basis vectors `b₀, b₁`, of area `1`, the pullback is `1 / ‖q‖`.
  have hdet : b.toBasis.det ![b 0, b 1] = 1 := by
    have hb : ![b 0, b 1] = b.toBasis := by
      ext i
      fin_cases i <;> simp
    rw [hb, Module.Basis.det_self]
  refine ⟨b 0, b 1, fun h ↦ h1 ?_⟩
  have h' := (eval₂_symplecticForm_mfderiv_polarCovector_one_sub b hq (b 0) (b 1)).symm.trans h
  rw [hdet, mul_one] at h'
  exact inv_eq_one.1 h'

end TauCeti.Examples.CotangentCircleNeighborhood
