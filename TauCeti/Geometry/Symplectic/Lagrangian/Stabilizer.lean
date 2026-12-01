/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Symplectic.StandardCompatible
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.PositiveDeterminant

/-!
# The stabilizer of the coordinate Lagrangian `0 × F`

Let `F` be a finite-dimensional real inner product space and `ω₀` the standard symplectic form
`ω₀((a, b), (c, d)) = ⟪a, d⟫ - ⟪b, c⟫` on `F × F` (`TauCeti.stdSymplecticForm`). This file studies
the linear symplectomorphisms `U` of `(F × F, ω₀)` that preserve the coordinate Lagrangian `0 × F`.

Such a `U` acts on the quotient `(F × F) ⧸ (0 × F) ≅ F` by `P a = (U (a, 0)).1`, and the first
coordinate of `U x` is `P x.1` (`TauCeti.fst_apply_eq_fst_apply_inl`). Symplecticity pairs `P` with
the action of `U` on `0 × F`: `⟪P a, (U (0, d)).2⟫ = ⟪a, d⟫`
(`TauCeti.inner_fst_apply_inl_snd_apply_inr`). So `P` is injective, with nonzero determinant
(`TauCeti.det_fst_comp_comp_inl_ne_zero`), and `U` carries `0 × F` onto itself
(`TauCeti.map_prod_bot_top_eq_of_stdSymplecticForm`).

The determinant of `P` is the only obstruction to joining `U` to the identity inside this
stabilizer: when `det P > 0`, a continuous path of linear symplectomorphisms preserving `0 × F`
runs from the identity to `U` (`TauCeti.exists_path_stdSymplecticForm_of_det_pos`). The path is
the product of two pieces. Write `Λ(Q)(a, b) = (Q a, (Q⁻¹)† b)` for an automorphism `Q` of `F`, a
linear symplectomorphism preserving `0 × F`. Then `N = Λ(P)⁻¹ ∘ U` acts trivially on the quotient
and on `0 × F`, so it is a shear `N(a, b) = (a, b + κ a)` with `κ` self-adjoint, and
`t ↦ (a, b) ↦ (a, b + t κ a)` joins it to the identity. A path `Q t` from the identity to `P` with
positive determinants gives the path `Λ(Q t)` from the identity to `Λ(P)`.

In a cotangent bundle, two vertical frames along a path differ by a path in this stabilizer, and
the monodromy of a vertical frame along a loop lies in it. Correcting a vertical frame by such a
path changes its monodromy to any element with the same sign of `det P`, which is how vertical
frames with prescribed monodromy are built
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_monodromy_map_eq_ker_mfderiv_proj_iff`).

## Main results

* `TauCeti.fst_apply_eq_fst_apply_inl`, `TauCeti.inner_fst_apply_inl_snd_apply_inr`: the block
  form of a linear symplectomorphism preserving `0 × F`.
* `TauCeti.map_prod_bot_top_eq_of_stdSymplecticForm`: it carries `0 × F` onto itself.
* `TauCeti.det_fst_comp_comp_inl_ne_zero`: its action on the quotient is invertible.
* `TauCeti.exists_path_stdSymplecticForm_of_det_pos`: when its action on the quotient has positive
  determinant, it is joined to the identity by a path of linear symplectomorphisms preserving
  `0 × F`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.3 (linear symplectomorphisms preserving a Lagrangian subspace).
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace unitInterval

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Stabilizer

variable {U : (F × F) ≃L[ℝ] (F × F)}

/-- **The first coordinate only sees the first coordinate.** If a linear automorphism `U` of
`F × F` maps `0 × F` into `0 × F`, then the first coordinate of `U x` is that of `U (x.1, 0)`. -/
theorem fst_apply_eq_fst_apply_inl (hUL : ∀ b, (U (0, b)).1 = 0) (x : F × F) :
    (U x).1 = (U (x.1, 0)).1 := by
  have hx : x = (x.1, 0) + (0, x.2) := by simp
  conv_lhs => rw [hx, map_add]
  simp [hUL]

/-- **The pairing of the two blocks.** If a linear symplectomorphism `U` of `(F × F, ω₀)` maps
`0 × F` into `0 × F`, its action `a ↦ (U (a, 0)).1` on the quotient and its action
`d ↦ (U (0, d)).2` on `0 × F` are adjoint inverses: `⟪(U (a, 0)).1, (U (0, d)).2⟫ = ⟪a, d⟫`. -/
theorem inner_fst_apply_inl_snd_apply_inr
    (hU : ∀ v w, stdSymplecticForm (U v) (U w) = stdSymplecticForm v w)
    (hUL : ∀ b, (U (0, b)).1 = 0) (a d : F) :
    ⟪(U (a, 0)).1, (U (0, d)).2⟫_ℝ = ⟪a, d⟫_ℝ := by
  simpa [hUL] using hU (a, 0) (0, d)

/-- A linear symplectomorphism of `(F × F, ω₀)` mapping `0 × F` into `0 × F` maps no vector
outside `0 × F` into it. -/
theorem fst_eq_zero_of_fst_apply_eq_zero
    (hU : ∀ v w, stdSymplecticForm (U v) (U w) = stdSymplecticForm v w)
    (hUL : ∀ b, (U (0, b)).1 = 0) {x : F × F} (hx : (U x).1 = 0) : x.1 = 0 := by
  rw [fst_apply_eq_fst_apply_inl hUL] at hx
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← inner_fst_apply_inl_snd_apply_inr hU hUL, hx,
    inner_zero_left]

/-- **A linear symplectomorphism mapping `0 × F` into itself carries it onto itself.** -/
theorem map_prod_bot_top_eq_of_stdSymplecticForm
    (hU : ∀ v w, stdSymplecticForm (U v) (U w) = stdSymplecticForm v w)
    (hUL : ∀ b, (U (0, b)).1 = 0) :
    ((⊥ : Submodule ℝ F).prod ⊤).map (U : F × F →ₗ[ℝ] F × F) = (⊥ : Submodule ℝ F).prod ⊤ := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
    and_true]
  refine ⟨?_, fun hy ↦ ⟨U.symm y, fst_eq_zero_of_fst_apply_eq_zero hU hUL (by simpa using hy),
    by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  have h : (U x).1 = 0 := by
    rw [fst_apply_eq_fst_apply_inl hUL, hx]
    simpa using hUL 0
  exact h

/-- **The action on the quotient is invertible.** A linear symplectomorphism `U` of `(F × F, ω₀)`
mapping `0 × F` into itself acts on the quotient `(F × F) ⧸ (0 × F) ≅ F`, by
`a ↦ (U (a, 0)).1`, with nonzero determinant. -/
theorem det_fst_comp_comp_inl_ne_zero [FiniteDimensional ℝ F]
    (hU : ∀ v w, stdSymplecticForm (U v) (U w) = stdSymplecticForm v w)
    (hUL : ∀ b, (U (0, b)).1 = 0) :
    ((ContinuousLinearMap.fst ℝ F F).comp
      ((U : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))).det ≠ 0 := by
  refine (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
    (LinearMap.ker_eq_bot.2 fun a a' h ↦ ?_))).ne_zero
  have h0 : (U (a - a', 0)).1 = 0 := by
    have h' : (U (a, 0)).1 = (U (a', 0)).1 := h
    rw [show ((a - a', 0) : F × F) = (a, 0) - (a', 0) by simp, map_sub, Prod.fst_sub, h', sub_self]
  exact sub_eq_zero.1 (fst_eq_zero_of_fst_apply_eq_zero hU hUL h0)

end Stabilizer

section Path

/-- The shear `(a, b) ↦ (a, b + t κ a)` of `F × F`, with inverse `(a, b) ↦ (a, b - t κ a)`. -/
private def shear (κ : F →L[ℝ] F) (t : ℝ) : (F × F) ≃L[ℝ] (F × F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ (F × F) +
      t • (ContinuousLinearMap.inr ℝ F F).comp (κ.comp (ContinuousLinearMap.fst ℝ F F)))
    (ContinuousLinearMap.id ℝ (F × F) -
      t • (ContinuousLinearMap.inr ℝ F F).comp (κ.comp (ContinuousLinearMap.fst ℝ F F)))
    (ContinuousLinearMap.ext fun x ↦ by simp) (ContinuousLinearMap.ext fun x ↦ by simp)

private theorem shear_apply (κ : F →L[ℝ] F) (t : ℝ) (x : F × F) :
    shear κ t x = (x.1, x.2 + t • κ x.1) := by
  simp [shear, Prod.ext_iff]

/-- A shear by a self-adjoint `κ` is a linear symplectomorphism. -/
private theorem stdSymplecticForm_shear {κ : F →L[ℝ] F} (hκ : ∀ a c, ⟪a, κ c⟫_ℝ = ⟪κ a, c⟫_ℝ)
    (t : ℝ) (v w : F × F) :
    stdSymplecticForm (shear κ t v) (shear κ t w) = stdSymplecticForm v w := by
  simp only [stdSymplecticForm_apply, shear_apply, inner_add_right, inner_add_left,
    inner_smul_right, inner_smul_left, hκ, RCLike.conj_to_real]
  ring

/-- A linear symplectomorphism `N` of `(F × F, ω₀)` that fixes the first coordinate is a shear
`(a, b) ↦ (a, b + κ a)` by a self-adjoint `κ`. -/
private theorem exists_shear_eq_of_fst_apply_eq {N : (F × F) ≃L[ℝ] (F × F)}
    (hN : ∀ v w, stdSymplecticForm (N v) (N w) = stdSymplecticForm v w)
    (hNfst : ∀ x, (N x).1 = x.1) :
    ∃ κ : F →L[ℝ] F, (∀ a c, ⟪a, κ c⟫_ℝ = ⟪κ a, c⟫_ℝ) ∧ ∀ x, N x = shear κ 1 x := by
  have hNL (b : F) : (N (0, b)).1 = 0 := hNfst _
  -- `N` is the identity on `0 × F`, since it pairs with the identity on the quotient.
  have hNsnd (b : F) : (N (0, b)).2 = b := ext_inner_left ℝ fun a ↦
    (congrArg (⟪·, (N (0, b)).2⟫_ℝ) (hNfst (a, 0))).symm.trans
      (inner_fst_apply_inl_snd_apply_inr hN hNL a b)
  let κ : F →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ F F).comp
      ((N : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))
  have hNκ (x : F × F) : N x = shear κ 1 x := by
    have hx : x = (x.1, 0) + (0, x.2) := by simp
    rw [shear_apply, one_smul]
    refine Prod.ext (hNfst x) ?_
    conv_lhs => rw [hx, map_add]
    simp [κ, hNsnd, add_comm]
  refine ⟨κ, fun a c ↦ ?_, hNκ⟩
  have h := hN (a, 0) (c, 0)
  simp only [hNκ, shear_apply, stdSymplecticForm_apply, one_smul, zero_add, inner_zero_right,
    inner_zero_left, sub_zero] at h
  linarith

variable [FiniteDimensional ℝ F]


/-- The linear symplectomorphism `Λ(Q)(a, b) = (Q a, (Q⁻¹)† b)` of `(F × F, ω₀)` induced by an
automorphism `Q` of `F`. -/
private def symplecticLift (Q : F ≃L[ℝ] F) : (F × F) ≃L[ℝ] (F × F) :=
  Q.prodCongr Q.symm.adjointEquiv

private theorem symplecticLift_apply (Q : F ≃L[ℝ] F) (x : F × F) :
    symplecticLift Q x = (Q x.1, ContinuousLinearMap.adjoint (Q.symm : F →L[ℝ] F) x.2) :=
  Prod.ext rfl (ContinuousLinearEquiv.adjointEquiv_apply _ _)

private theorem fst_symplecticLift_symm_apply (Q : F ≃L[ℝ] F) (x : F × F) :
    ((symplecticLift Q).symm x).1 = Q.symm x.1 :=
  rfl

private theorem stdSymplecticForm_symplecticLift (Q : F ≃L[ℝ] F) (v w : F × F) :
    stdSymplecticForm (symplecticLift Q v) (symplecticLift Q w) = stdSymplecticForm v w := by
  simp [symplecticLift_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left]

private theorem stdSymplecticForm_symplecticLift_symm (Q : F ≃L[ℝ] F) (v w : F × F) :
    stdSymplecticForm ((symplecticLift Q).symm v) ((symplecticLift Q).symm w) =
      stdSymplecticForm v w := by
  conv_rhs => rw [← (symplecticLift Q).apply_symm_apply v, ← (symplecticLift Q).apply_symm_apply w]
  rw [stdSymplecticForm_symplecticLift]

/-- The lift of an automorphism equal to the identity is the identity. -/
private theorem symplecticLift_apply_of_forall_eq (Q : F ≃L[ℝ] F) (hQ : ∀ a, Q a = a)
    (x : F × F) : symplecticLift Q x = x := by
  have hQs (a : F) : Q.symm a = a := Q.injective (by rw [Q.apply_symm_apply, hQ])
  refine Prod.ext (hQ x.1) (ext_inner_left ℝ fun y ↦ ?_)
  rw [symplecticLift_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
    hQs]

/-- The lift `Λ(Q t)` of a continuous family of automorphisms `Q t` of `F` is continuous: as maps,
`Λ(Q t) = Q t × ((Q t)⁻¹)†`, and `(Q t)⁻¹` is the ring inverse of `Q t`. -/
private theorem continuous_symplecticLift {Q : ℝ → F ≃L[ℝ] F}
    (hQ : Continuous fun t ↦ (Q t : F →L[ℝ] F)) :
    Continuous fun t ↦ (symplecticLift (Q t) : F × F →L[ℝ] F × F) := by
  have hinv (t : ℝ) : Ring.inverse (Q t : F →L[ℝ] F) = ((Q t).symm : F →L[ℝ] F) := by
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  have hinvc : Continuous fun t ↦ Ring.inverse (Q t : F →L[ℝ] F) :=
    continuous_iff_continuousAt.2 fun t ↦ hQ.continuousAt.ringInverse ⟨(Q t).toUnit, rfl⟩
  refine ((ContinuousLinearMap.prodMapL ℝ F F F F).continuous.comp (hQ.prodMk
    (ContinuousLinearEquiv.continuous_adjointEquiv (hinvc.congr hinv)))).congr fun t ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.prodMapL_apply,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, symplecticLift_apply]
  exact Prod.ext rfl (ContinuousLinearEquiv.adjointEquiv_apply _ _)

/-- **Paths in the stabilizer of `0 × F`.** Let `U` be a linear symplectomorphism of
`(F × F, ω₀)` that maps the coordinate Lagrangian `0 × F` into itself, and whose action
`a ↦ (U (a, 0)).1` on the quotient `(F × F) ⧸ (0 × F) ≅ F` has positive determinant. Then a
continuous path `A` of linear symplectomorphisms of `(F × F, ω₀)`, each mapping `0 × F` into
itself, runs from the identity to `U`. -/
theorem exists_path_stdSymplecticForm_of_det_pos {U : (F × F) ≃L[ℝ] (F × F)}
    (hU : ∀ v w, stdSymplecticForm (U v) (U w) = stdSymplecticForm v w)
    (hUL : ∀ b, (U (0, b)).1 = 0)
    (hdet : 0 < ((ContinuousLinearMap.fst ℝ F F).comp
      ((U : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))).det) :
    ∃ A : I → (F × F) ≃L[ℝ] (F × F), Continuous (fun t ↦ (A t : F × F →L[ℝ] F × F)) ∧
      A 0 = ContinuousLinearEquiv.refl ℝ (F × F) ∧ A 1 = U ∧
      (∀ t v w, stdSymplecticForm (A t v) (A t w) = stdSymplecticForm v w) ∧
      ∀ t b, (A t (0, b)).1 = 0 := by
  -- A path `δ` from the identity to the action `P` of `U` on the quotient, of automorphisms `Q t`.
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδdet⟩ := ContinuousLinearMap.exists_contDiff_det_pos _ hdet
  let Q : ℝ → F ≃L[ℝ] F := fun t ↦ (δ t).toContinuousLinearEquivOfDetNeZero (hδdet t).ne'
  have hQ (t : ℝ) (a : F) : Q t a = δ t a := rfl
  -- `N = Λ(P)⁻¹ ∘ U` fixes the first coordinate, so it is a shear by a self-adjoint `κ`.
  let N := U.trans (symplecticLift (Q 1)).symm
  have hNω (v w : F × F) : stdSymplecticForm (N v) (N w) = stdSymplecticForm v w := by
    simp only [N, ContinuousLinearEquiv.trans_apply, stdSymplecticForm_symplecticLift_symm, hU]
  have hNfst (x : F × F) : (N x).1 = x.1 := by
    simp only [N, ContinuousLinearEquiv.trans_apply, fst_symplecticLift_symm_apply]
    rw [ContinuousLinearEquiv.symm_apply_eq, hQ, hδ₁, fst_apply_eq_fst_apply_inl hUL]
    simp
  obtain ⟨κ, hκ, hN⟩ := exists_shear_eq_of_fst_apply_eq hNω hNfst
  -- The path `t ↦ Λ(Q t) ∘ shear (t κ)` runs from the identity to `Λ(P) ∘ N = U`.
  refine ⟨fun t ↦ (shear κ t).trans (symplecticLift (Q t)), ?_, ?_, ?_, fun t v w ↦ ?_,
    fun t b ↦ ?_⟩
  · have hQc : Continuous fun t ↦ (Q t : F →L[ℝ] F) := hδ.continuous.congr fun t ↦
      (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _).symm
    have hS : Continuous fun t : ℝ ↦ (shear κ t : F × F →L[ℝ] F × F) :=
      (continuous_const.add (continuous_id.smul continuous_const)).congr fun t ↦ rfl
    exact (((continuous_symplecticLift hQc).clm_comp hS).comp continuous_subtypeVal).congr
      fun t ↦ rfl
  · refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.trans_apply, Set.Icc.coe_zero, shear_apply, zero_smul,
      add_zero, ContinuousLinearEquiv.refl_apply]
    exact symplecticLift_apply_of_forall_eq _ (fun a ↦ by rw [hQ, hδ₀]; rfl) x
  · refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.trans_apply, Set.Icc.coe_one, ← hN, N,
      ContinuousLinearEquiv.apply_symm_apply]
  · simp only [ContinuousLinearEquiv.trans_apply, stdSymplecticForm_symplecticLift,
      stdSymplecticForm_shear hκ]
  · simp [symplecticLift_apply, shear_apply]

end Path

end TauCeti
