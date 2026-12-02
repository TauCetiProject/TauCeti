/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Lagrangian.HalfTurn
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ApplyEq
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Lagrangian
import TauCeti.Topology.UnitInterval.Contractible

/-!
# The Conley–Zehnder index in twisted vertical frames of a cotangent bundle

Let `T*M` be the cotangent bundle of a finite-dimensional manifold `M` of dimension `n`, with its
canonical symplectic form, and `γ` a loop in `T*M` whose projection `π ∘ γ` reverses the
orientations of `TM`: the orientation character of `TM` along `π ∘ γ` is not `1`. There is no
periodic vertical frame along `γ`
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_loop_map_eq_ker_mfderiv_proj_iff`), so the
canonical grading `TauCeti.CotangentBundle.verticalConleyZehnderIndex` is not defined there.
Instead, for a unit vector `u` of a real inner product space `F` of dimension `n`, there are
**twisted vertical frames** `χ` along `γ`, with model `(F × F, ω_std)`, carrying `0 × F` onto the
vertical tangent spaces, with monodromy the reflection `R` of `F` in `u^⊥` acting on both factors:
`χ 1 = χ 0 ∘ (R × R)`
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_twisted_iff_orientationCharacter_ne_one`).

The map `R × R` is the half-turn `stdRotation u π` in the complex line of `u`
(`TauCeti.stdRotation_pi_apply`), the end of the path `B(t) = stdRotation u (π t)` of linear
symplectomorphisms of `(F × F, ω_std)` from the identity. Correcting a twisted vertical frame by
it, `t ↦ χ(t) ∘ B(t)`, gives a periodic symplectic frame along `γ`, in which the vertical tangent
spaces are the loop of Lagrangian subspaces `B(t)⁻¹ (0 × F)` of the model: the line of `(0, u)`
turns by a half-turn and `0 × u^⊥` stays fixed. This file defines the Conley–Zehnder index of a
family `Φ` of linear symplectic maps along `γ`, such as the linearized Hamiltonian flow along a
one-periodic orbit, **read in twisted vertical frames**
(`TauCeti.CotangentBundle.twistedVerticalConleyZehnderIndex`): the index of `Φ` read in the
periodic frame `χ ∘ B`. It does not depend on the twisted vertical frame, on the model `F` or on
the unit vector `u` (`TauCeti.CotangentBundle.twistedVerticalConleyZehnderIndex_eq`).

* Two twisted vertical frames with the same model and the same `u` are both corrected by `B`, and
  `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_monodromy` compares them: their
  change of frame `g` preserves `0 × F`, and the change of frame `B⁻¹ g B` of the corrected frames,
  run twice, is conjugate to the loop `g ⋆ (R × R) g (R × R)`, which preserves `0 × F` and so has
  Maslov index zero.
* A linear isometry `e : F ≃ F'` with `e u = u'` carries twisted vertical frames for `(F, u)` to
  twisted vertical frames for `(F', u')`, and intertwines the half-turns
  (`TauCeti.stdRotation_map_apply`), so the corrected frames differ by a constant change of model.

The corrected frame is periodic, so for a nondegenerate orbit the index is an integer `k` with
`(-1) ^ (n - k) = sign det (1 - P)`, `P` the return map
(`TauCeti.CotangentBundle.exists_int_twistedVerticalConleyZehnderIndex_eq_and_negOnePow_eq`).
Together with `TauCeti.CotangentBundle.verticalConleyZehnderIndex` on the loops preserving the
orientations of `TM`, this grades the periodic orbits of every free homotopy class of loops of
`T*M`, including those of a nonorientable base.

## Main definitions

* `TauCeti.CotangentBundle.twistedVerticalConleyZehnderIndex`: the Conley–Zehnder index in twisted
  vertical frames along a loop whose projection reverses the orientations of `TM`.

## Main results

* `TauCeti.CotangentBundle.twistedVerticalConleyZehnderIndex_eq`: it is the index read in the
  correction `χ ∘ B` of every twisted vertical frame `χ`, with any model and any unit vector.
* `TauCeti.CotangentBundle.exists_int_twistedVerticalConleyZehnderIndex_eq_and_negOnePow_eq`: it is
  an integer of the parity of the return map.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of Floer
  homology of cotangent bundles, including nonorientable bases).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. **24**, EMS, 2015, §1.4 (gradings from trivializations
  of the vertical distribution).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Comparison of twisted vertical frames -/

section Comparison

variable {γ : unitInterval → CotangentBundle I M}
  {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}

/-- A tangent space of `T*M` isomorphic to `F × F` has `dim F = dim M`. -/
private theorem finrank_eq_of_continuousLinearEquiv {z : CotangentBundle I M}
    (e : (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    finrank ℝ F = finrank ℝ E := by
  have h := e.toLinearEquiv.finrank_eq
  -- The tangent spaces of `T*M` are the model space `E × E*` by definition.
  change finrank ℝ (F × F) = finrank ℝ (E × (E →L[ℝ] ℝ)) at h
  rw [Module.finrank_prod, Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq] at h
  omega

/-- **Twisted vertical frames with the same model and unit vector give the same corrected index.**
This is `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_monodromy` for the half-turn
`R × R`, which maps `0 × F` into itself, and the half-turn path. -/
private theorem frameConleyZehnderIndex_twisted_eq_of_unit {u : F} (hu : ‖u‖ = 1)
    {χ χ' : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ)
    (hχ' : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ')
    (hχT : ∀ v, χ 1 v = χ 0 (stdRotation hu Real.pi v))
    (hχ'T : ∀ v, χ' 1 v = χ' 0 (stdRotation hu Real.pi v))
    (hχL : ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
      (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker)
    (hχ'L : ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
      (χ' t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) :
    SmoothTwoForm.frameConleyZehnderIndex stdSymplecticForm
        (hχ'.trans_of_continuous (continuous_stdRotation_pi_mul hu)
          fun _ ↦ stdSymplecticForm_stdRotation hu _) hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex stdSymplecticForm
        (hχ.trans_of_continuous (continuous_stdRotation_pi_mul hu)
          fun _ ↦ stdSymplecticForm_stdRotation hu _) hΦ hΦσ :=
  SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_monodromy hχ hχ'
    (stdRotation_pi_apply_stdRotation_pi_apply hu) hχT hχ'T SymplecticForm.isLagrangian_prod_bot_top
    (stdRotation_pi_mem_prod_bot_top hu) (fun t ↦ (hχ'L t).trans (hχL t).symm)
    (continuous_stdRotation_pi_mul hu) (fun _ ↦ stdSymplecticForm_stdRotation hu _)
    (fun v ↦ by simp) (fun v ↦ by simp) hΦ hΦσ

/-- **Twisted vertical frames give the same corrected index, whatever their model and unit
vector.** A linear isometry `e : F ≃ F'` with `e u = u'` carries a twisted vertical frame for
`(F, u)` to one for `(F', u')`, and the corrected frames differ by the constant change of model
`e × e`. -/
private theorem frameConleyZehnderIndex_twisted_eq {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {u : F} (hu : ‖u‖ = 1) {u' : F'}
    (hu' : ‖u'‖ = 1)
    {χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    {χ' : ∀ t, (F' × F') ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ)
    (hχ' : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ')
    (hχT : ∀ v, χ 1 v = χ 0 (stdRotation hu Real.pi v))
    (hχ'T : ∀ v, χ' 1 v = χ' 0 (stdRotation hu' Real.pi v))
    (hχL : ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
      (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker)
    (hχ'L : ∀ t, ((⊥ : Submodule ℝ F').prod ⊤).map
      (χ' t : F' × F' →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) :
    SmoothTwoForm.frameConleyZehnderIndex stdSymplecticForm
        (hχ.trans_of_continuous (continuous_stdRotation_pi_mul hu)
          fun _ ↦ stdSymplecticForm_stdRotation hu _) hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex stdSymplecticForm
        (hχ'.trans_of_continuous (continuous_stdRotation_pi_mul hu')
          fun _ ↦ stdSymplecticForm_stdRotation hu' _) hΦ hΦσ := by
  -- A linear isometry `e : F ≃ F'` with `e u = u'`.
  have hFF' : finrank ℝ F = finrank ℝ F' :=
    (finrank_eq_of_continuousLinearEquiv (χ 0)).trans
      (finrank_eq_of_continuousLinearEquiv (χ' 0)).symm
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq hFF' (hu.trans hu'.symm)
  -- `e × e` is a linear symplectomorphism carrying `0 × F` onto `0 × F'`.
  let Λ : (F × F) ≃L[ℝ] (F' × F') :=
    e.toContinuousLinearEquiv.prodCongr e.toContinuousLinearEquiv
  have hΛω (v w : F × F) : stdSymplecticForm (Λ v) (Λ w) = stdSymplecticForm v w := by
    simp [Λ, LinearIsometryEquiv.inner_map_map]
  -- The twisted vertical frame `χ' ∘ Λ` for `(F, u)`.
  have hχ₁ := hχ'.trans Λ hΛω
  have hχ₁T (v : F × F) : (Λ.trans (χ' 1)) v = (Λ.trans (χ' 0)) (stdRotation hu Real.pi v) := by
    simp only [ContinuousLinearEquiv.trans_apply, hχ'T]
    congr 1
    exact stdRotation_map_apply hu hu' e he _ v
  have hχ₁L (t : unitInterval) : ((⊥ : Submodule ℝ F).prod ⊤).map
      ((Λ.trans (χ' t) : (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) :
        F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
        (γ t)).ker := by
    have hcomp : ((Λ.trans (χ' t) : (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) :
        F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (χ' t : F' × F' →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) ∘ₗ
          LinearMap.prodMap (e : F →ₗ[ℝ] F') (e : F →ₗ[ℝ] F') :=
      LinearMap.ext fun v ↦ rfl
    rw [hcomp, Submodule.map_comp, LinearMap.prodMap_map_prod, Submodule.map_bot,
      Submodule.map_top, LinearMap.range_eq_top_of_surjective (e : F →ₗ[ℝ] F') e.surjective, hχ'L t]
  rw [← frameConleyZehnderIndex_twisted_eq_of_unit hu hχ hχ₁ hχT hχ₁T hχL hχ₁L hΦ hΦσ,
    ← SmoothTwoForm.frameConleyZehnderIndex_trans (hχ'.trans_of_continuous
      (continuous_stdRotation_pi_mul hu') fun _ ↦ stdSymplecticForm_stdRotation hu' _) Λ hΛω]
  -- The frames `(χ' ∘ Λ) ∘ B_u` and `(χ' ∘ B_u') ∘ Λ` agree, since `Λ` intertwines the half-turns.
  have hframe : (fun t : unitInterval ↦ (stdRotation hu (Real.pi * t)).trans (Λ.trans (χ' t))) =
      fun t : unitInterval ↦ Λ.trans ((stdRotation hu' (Real.pi * t)).trans (χ' t)) :=
    funext fun t ↦ ContinuousLinearEquiv.ext <| funext fun v ↦ by
      simp only [ContinuousLinearEquiv.trans_apply]
      congr 1
      exact (stdRotation_map_apply hu hu' e he _ v).symm
  -- The two indices differ only in the frame, and the frames agree by `hframe`.
  simp only [hframe]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **The correction of a frame twisted by the half-turn is periodic**: the frame
`t ↦ χ(t) ∘ stdRotation u (π t)` takes the same value at both ends when
`χ 1 = χ 0 ∘ stdRotation u π`. -/
private theorem stdRotation_pi_mul_trans_apply_zero {u : F} (hu : ‖u‖ = 1)
    {χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχT : ∀ v, χ 1 v = χ 0 (stdRotation hu Real.pi v)) (v : F × F) :
    ((stdRotation hu (Real.pi * ((0 : unitInterval) : ℝ))).trans (χ 0)) v =
      ((stdRotation hu (Real.pi * ((1 : unitInterval) : ℝ))).trans (χ 1)) v := by
  simp only [ContinuousLinearEquiv.trans_apply, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero,
    mul_one, stdRotation_zero, ContinuousLinearEquiv.refl_apply, hχT,
    stdRotation_pi_apply_stdRotation_pi_apply]

end Comparison

/-! ### The grading on loops reversing orientations -/

section Grading

variable [T2Space M] [SigmaCompactSpace M] {γ : unitInterval → CotangentBundle I M}
  {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
  {ι : Type*} [Fintype ι]

/-- A loop of `T*M` whose projection reverses the orientations of `TM` exists only when `M` has
positive dimension: a vertical frame along the path `γ` has a monodromy acting on a space of
dimension `dim M`, and in dimension zero its determinant is `1`. -/
private theorem finrank_pos_of_orientationCharacter_ne_one (hι : Fintype.card ι = finrank ℝ E)
    (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hw : VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
      (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
        (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
        congrArg TotalSpace.proj hγ₀₁.symm⟩)) ≠ 1) :
    0 < finrank ℝ E := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hw ?_
  let F₀ := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨χ, hχ, hχL⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj hγ
    (ω₀ := stdSymplecticForm (V := F₀)) (L₀ := (⊥ : Submodule ℝ F₀).prod ⊤)
    SymplecticForm.isLagrangian_prod_bot_top
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring)
  let S : (F₀ × F₀) ≃L[ℝ] (F₀ × F₀) := (χ 1).trans (χ 0).symm
  have hχS (v : F₀ × F₀) : χ 1 v = χ 0 (S v) :=
    ((χ 0).apply_symm_apply _).symm.trans (congrArg (χ 0) ((χ 1).trans_apply (χ 0).symm v).symm)
  refine (orientationCharacter_eq_one_iff_det_pos_of_map_eq_ker_mfderiv_proj hι hγ hγ₀₁
    (by simp [F₀]) hχ.continuous hχS hχL).2 ?_
  rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_finrank_eq_zero (by simp [F₀, h0])]
  exact one_pos

/-- The unit vector `(1, 0, …, 0)` of `ℝⁿ`, for `n = dim M` positive: the unit vector of the
twisted vertical frames in which the grading is read. -/
private def stdUnit (hn : 0 < finrank ℝ E) : EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

omit [FiniteDimensional ℝ E] in
private theorem norm_stdUnit (hn : 0 < finrank ℝ E) : ‖stdUnit hn‖ = 1 := by
  simp [stdUnit]

/-- Twisted vertical frames with model `ℝⁿ × ℝⁿ`, for the unit vector `(1, 0, …, 0)` of `ℝⁿ`, along
a loop whose projection reverses the orientations of `TM`: the frames in which the grading is
read. -/
private theorem exists_twisted_frame_std (hι : Fintype.card ι = finrank ℝ E)
    (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hw : VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
      (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
        (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
        congrArg TotalSpace.proj hγ₀₁.symm⟩)) ≠ 1) :
    ∃ χ : ∀ t, (EuclideanSpace ℝ (Fin (finrank ℝ E)) × EuclideanSpace ℝ (Fin (finrank ℝ E))) ≃L[ℝ]
        TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ ∧
        (∀ v, χ 1 v = χ 0 (stdRotation (norm_stdUnit
          (finrank_pos_of_orientationCharacter_ne_one hι hγ hγ₀₁ hw)) Real.pi v)) ∧
        ∀ t, ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E)))).prod ⊤).map
          (χ t : EuclideanSpace ℝ (Fin (finrank ℝ E)) × EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
            TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
          (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
            (γ t)).ker := by
  have hn := finrank_pos_of_orientationCharacter_ne_one hι hγ hγ₀₁ hw
  have hu0 : stdUnit hn ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_stdUnit]; exact one_ne_zero)
  -- The half-turn is the reflection `R` in `u^⊥` on both factors, of determinant `-1`.
  have hR : LinearMap.det ((ℝ ∙ stdUnit hn)ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) < 0 := by
    rw [Submodule.det_reflection,
      Submodule.orthogonal_orthogonal, finrank_span_singleton hu0, pow_one]
    exact neg_one_lt_zero
  obtain ⟨χ, hχ, hχT, hχL⟩ :=
    (exists_isSymplecticFrame_twisted_iff_orientationCharacter_ne_one hι hγ hγ₀₁ (by simp) hR).2 hw
  exact ⟨χ, hχ, fun v ↦ by rw [hχT, stdRotation_pi_apply], hχL⟩

/-- **The Conley–Zehnder index in twisted vertical frames.** Let `γ` be a continuous loop in `T*M`
along whose projection `π ∘ γ` the orientation character of `TM` is not `1`, and let `Φ` be a
continuous family of linear maps along `γ` preserving the canonical symplectic form, such as the
linearized flow of a Hamiltonian along a one-periodic orbit. This is the Conley–Zehnder index of
`Φ` read in the periodic frame `t ↦ χ(t) ∘ stdRotation u (π t)`, for a twisted vertical frame `χ`
with model `(ℝⁿ × ℝⁿ, ω_std)`, vertical model `0 × ℝⁿ` and monodromy the half-turn
`stdRotation u π` in the line of a unit vector `u`. It is the index read in the same way in every
twisted vertical frame, whatever its model and unit vector
(`TauCeti.CotangentBundle.twistedVerticalConleyZehnderIndex_eq`). -/
def twistedVerticalConleyZehnderIndex (hι : Fintype.card ι = finrank ℝ E) (hγ : Continuous γ)
    (hγ₀₁ : γ 0 = γ 1)
    (hw : VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
      (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
        (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
        congrArg TotalSpace.proj hγ₀₁.symm⟩)) ≠ 1)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) : ℝ :=
  have hu := norm_stdUnit (finrank_pos_of_orientationCharacter_ne_one hι hγ hγ₀₁ hw)
  SmoothTwoForm.frameConleyZehnderIndex stdSymplecticForm
    ((exists_twisted_frame_std hι hγ hγ₀₁ hw).choose_spec.1.trans_of_continuous
      (continuous_stdRotation_pi_mul hu) fun _ ↦ stdSymplecticForm_stdRotation hu _) hΦ hΦσ

/-- **The Conley–Zehnder index in any twisted vertical frame.** Let `u` be a unit vector of a real
inner product space `F`, and `χ` a symplectic frame along the loop `γ`, with model
`(F × F, ω_std)`, carrying `0 × F` onto the vertical tangent spaces and twisted by the half-turn
in the line of `u`: `χ 1 = χ 0 ∘ stdRotation u π`, that is, by the reflection in `u^⊥` on both
factors. Then the index of `Φ` in twisted vertical frames is its Conley–Zehnder index read in the
periodic frame `t ↦ χ(t) ∘ stdRotation u (π t)`. -/
theorem twistedVerticalConleyZehnderIndex_eq (hι : Fintype.card ι = finrank ℝ E)
    (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hw : VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
      (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
        (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
        congrArg TotalSpace.proj hγ₀₁.symm⟩)) ≠ 1)
    {u : F} (hu : ‖u‖ = 1)
    {χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ)
    (hχT : ∀ v, χ 1 v = χ 0 (stdRotation hu Real.pi v))
    (hχL : ∀ t, ((⊥ : Submodule ℝ F).prod ⊤).map
      (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) :
    twistedVerticalConleyZehnderIndex hι hγ hγ₀₁ hw hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex stdSymplecticForm
        (hχ.trans_of_continuous (continuous_stdRotation_pi_mul hu)
          fun _ ↦ stdSymplecticForm_stdRotation hu _) hΦ hΦσ := by
  obtain ⟨hχ₀, hχ₀T, hχ₀L⟩ := (exists_twisted_frame_std hι hγ hγ₀₁ hw).choose_spec
  exact frameConleyZehnderIndex_twisted_eq _ hu hχ₀ hχ hχ₀T hχT hχ₀L hχL hΦ hΦσ

/-- **The index in twisted vertical frames of a nondegenerate orbit is an integer.** Let `Φ` start
at the identity and end at an endomorphism `P` of the tangent space at `γ 0` without the eigenvalue
`1`, as the linearized flow along a nondegenerate one-periodic orbit does, with return map `P`.
Then its index in twisted vertical frames is an integer `k` with
`(-1) ^ (n - k) = sign det (1 - P)`, where `n` is the dimension of `M`. -/
theorem exists_int_twistedVerticalConleyZehnderIndex_eq_and_negOnePow_eq
    (hι : Fintype.card ι = finrank ℝ E) (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hw : VectorBundleOrientationCover.orientationCharacter E (TangentSpace I) hι (γ 0).proj
      (FundamentalGroup.fromPath (.mk ⟨⟨fun t ↦ (γ t).proj,
        (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hγ⟩, rfl,
        congrArg TotalSpace.proj hγ₀₁.symm⟩)) ≠ 1)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) →ₗ[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0)} (hP : ∀ v, Φ 1 v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ∃ k : ℤ, twistedVerticalConleyZehnderIndex hι hγ hγ₀₁ hw hΦ hΦσ = k ∧
      (((finrank ℝ E : ℤ) - k).negOnePow : ℤ) = SignType.sign (LinearMap.det (1 - P)) := by
  obtain ⟨hχ, hχT, -⟩ := (exists_twisted_frame_std hι hγ hγ₀₁ hw).choose_spec
  obtain ⟨k, hk, hpar⟩ := SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq
    (hχ.trans_of_continuous (continuous_stdRotation_pi_mul _)
      fun _ ↦ stdSymplecticForm_stdRotation _ _) (stdRotation_pi_mul_trans_apply_zero _ hχT) hΦ hΦσ
    hΦ₀ hP hPdet
  refine ⟨k, hk, ?_⟩
  rw [← hpar, Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, ← two_mul,
    Nat.mul_div_cancel_left _ two_pos]

end Grading

end TauCeti.CotangentBundle
