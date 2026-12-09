/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
import TauCeti.Analysis.Matrix.Exponential.Realify
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Symplectic.ConleyZehnder
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Smooth paths of linear symplectic maps and quasi-periodic symplectic frames

Let `(V, ω)` be a finite-dimensional symplectic vector space. Every linear map `Q` preserving `ω`
is joined to the identity by a smooth path of linear maps preserving `ω`, which is the identity
for times `s ≤ 0` and `Q` for times `s ≥ 1`
(`TauCeti.SymplecticForm.exists_contDiff_symplectic_path`). In a symplectic basis, the matrix of
`Q` factors as `exp X * realify U` with `X` symmetric in the symplectic Lie algebra and `U` unitary
(`TauCeti.GLSymplectic.leftCartanHomeomorph`), and `U = exp (i H)` for a Hermitian `H`
(`Matrix.UnitaryGroup.exists_expUnitary_eq`). Rescaling `X` and `H` by a smooth transition
`β(s)` from `0` to `1` stays inside the symplectic group, and the path
`s ↦ exp (β(s) X) * realify (exp (i β(s) H))` is smooth.

Such a path gives frames that are periodic up to a fixed linear symplectic map. Let `F` be a
complex inner product space of the same real dimension as `V`, with its symplectic form
`Im ⟪·, ·⟫`, and `P` a linear map of `V` preserving `ω`. Then there is a smooth family
`Ψ_t : F → V` of invertible maps carrying `Im ⟪·, ·⟫` to `ω`, with `P ∘ Ψ_{t + 1} = Ψ_t` for every
`t` (`TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one`). It is `G_t ∘ Ψ₀` for a linear
symplectomorphism `Ψ₀ : F ≃ V` and `G_t = (P⁻¹)^⌊t⌋ ∘ g(3 fract(t) - 1)`, where `g` is a smooth
path from the identity to `P⁻¹` as above: `G` is constant near every integer, so it is smooth.

Along a one-periodic orbit `x` of a time-dependent vector field on a manifold, with `P` the
derivative of the return map at `x(0)`, the frames `dφ_{0, t}(x(0)) ∘ Ψ_t` along the orbit are
then one-periodic. This is the frame in which the linearized Floer operator at a nondegenerate
orbit becomes an invertible stationary cylinder operator
(`TauCeti.Floer.exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`).

## Main results

* `TauCeti.SymplecticForm.exists_contDiff_symplectic_path`: a smooth path of linear symplectic
  maps from the identity to any linear symplectic map, constant near its ends.
* `TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one`: a smooth family of symplectic
  frames `Ψ_t : (F, Im ⟪·, ·⟫) → (V, ω)` with `P ∘ Ψ_{t + 1} = Ψ_t`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.2 (the polar decomposition and connectedness of the linear
  symplectic group).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (trivializations along periodic orbits).
-/

public section

noncomputable section

open Matrix Module NormedSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.L2Operator in
/-- **A smooth path of linear symplectic maps, constant near its ends.** Every linear map `Q`
preserving a symplectic form `ω` on a finite-dimensional space is joined to the identity by a
smooth path `g` of linear maps preserving `ω`, with `g s = 1` for `s ≤ 0` and `g s = Q` for
`s ≥ 1`. -/
theorem exists_contDiff_symplectic_path (Q : V →L[ℝ] V) (hQ : ∀ u v, ω (Q u) (Q v) = ω u v) :
    ∃ g : ℝ → V →L[ℝ] V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ s u v, ω (g s u) (g s v) = ω u v) ∧ (∀ s ≤ 0, g s = 1) ∧ ∀ s, 1 ≤ s → g s = Q := by
  obtain ⟨n, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  -- The Cartan factors of the matrix of `Q`: `[Q]_b = exp X * realify (exp (i H))`.
  set p := (GLSymplectic.leftCartanHomeomorph (Fin n)).symm
    (ω.toGLSymplectic hb (Q : V →ₗ[ℝ] V) hQ)
  obtain ⟨H, hH⟩ := Matrix.UnitaryGroup.exists_expUnitary_eq p.2
  let X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    ((p.1 : selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) : Matrix _ _ ℝ)
  let Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    (Complex.I • (H : Matrix (Fin n) (Fin n) ℂ)).realify
  -- Scaling both factors by `r` stays in the symplectic group.
  have hpath (r : ℝ) : exp (r • X) * exp (r • Y) ∈ symplecticGroup (Fin n) ℝ := by
    have hX : (r • (p.1 : selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix _ _ ℝ) ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ :=
      (LieAlgebra.Symplectic.sp (Fin n) ℝ).smul_mem r p.1.property
    have h := (GLSymplectic.leftCartanHomeomorph (Fin n)
      (⟨r • (p.1 : selfAdjoint _), hX⟩, selfAdjoint.expUnitary (r • H))).property
    rw [GLSymplectic.mem_iff_mem_symplecticGroup, GLSymplectic.val_leftCartanHomeomorph_apply,
      selfAdjoint.expUnitary_coe, ← exp_realify] at h
    convert h using 3
    simp [Y, smul_comm Complex.I r]
  have hone : exp X * exp Y = LinearMap.toMatrix b b (Q : V →ₗ[ℝ] V) := by
    have h := GLSymplectic.val_leftCartanHomeomorph_apply p
    rw [Homeomorph.apply_symm_apply, coe_toGLSymplectic] at h
    rw [h, ← hH, selfAdjoint.expUnitary_coe, ← exp_realify]
  -- Matrices in the basis `b`, read as continuous linear maps.
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →L[ℝ] V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V) ≃ₗ[ℝ] V →L[ℝ] V).toLinearMap ∘ₗ
        (Matrix.toLin b b).toLinearMap)
  have hL (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (v : V) :
      L N v = Matrix.toLin b b N v := by
    simp [L]
  have hexp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (exp : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → _) :=
    contDiff_iff_contDiffAt.2 fun x ↦ (exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hβ := Real.smoothTransition.contDiff (n := ⊤)
  refine ⟨fun s ↦ L (exp (Real.smoothTransition s • X) * exp (Real.smoothTransition s • Y)),
    L.contDiff.comp ((hexp.comp (hβ.smul contDiff_const)).mul
      (hexp.comp (hβ.smul contDiff_const))), fun s u v ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simpa only [hL] using ω.apply_toLin_of_mem_symplecticGroup hb (hpath _) u v
  · ext v
    simp [hL, Real.smoothTransition.zero_of_nonpos hs]
  · ext v
    simp [hL, Real.smoothTransition.one_of_one_le hs, hone]

/-- The invertible linear maps preserving `ω`, as a subgroup of the units of `V →L[ℝ] V`. -/
private def symplecticUnits : Subgroup (V →L[ℝ] V)ˣ where
  carrier := {A | ∀ u v, ω ((A : V →L[ℝ] V) u) ((A : V →L[ℝ] V) v) = ω u v}
  mul_mem' {A B} hA hB u v := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_apply_eq_comp] at hA hB ⊢
    rw [hA, hB]
  one_mem' u v := by simp
  inv_mem' {A} hA u v := by
    have h := hA ((↑A⁻¹ : V →L[ℝ] V) u) ((↑A⁻¹ : V →L[ℝ] V) v)
    simp only [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at h
    exact h.symm

/-- A continuous linear map preserving `ω` is invertible. -/
private theorem isInvertible_of_forall_apply_apply {A : V →L[ℝ] V}
    (hA : ∀ u v, ω (A u) (A v) = ω u v) : A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℝ] V)
    ((TauCeti.BilinForm.isIsometry_iff.2 hA).injective ω.nondegenerate.1)).toContinuousLinearEquiv,
    by ext; simp [LinearEquiv.coe_ofInjectiveEndo]⟩

/-- A continuous linear map preserving `ω` is a unit of `V →L[ℝ] V`. -/
private theorem isUnit_of_forall_apply_apply {A : V →L[ℝ] V}
    (hA : ∀ u v, ω (A u) (A v) = ω u v) : IsUnit A := by
  obtain ⟨e, he⟩ := ω.isInvertible_of_forall_apply_apply hA
  refine ⟨⟨A, e.symm, ?_, ?_⟩, rfl⟩ <;> ext v <;> simp [← he]

omit [FiniteDimensional ℝ V] in
/-- The rescaled sawtooth `(P⁻¹)^⌊t⌋ ∘ g(3 fract(t) - 1)` is, on `[m - 1/3, m + 1)`, the map
`(P⁻¹)^m ∘ g(3 (t - m) - 1)`, when `g` is `1` on `(-∞, 0]` and `P⁻¹` on `[1, ∞)`. -/
private theorem zpow_floor_comp_eq {Qu : (V →L[ℝ] V)ˣ} {g : ℝ → V →L[ℝ] V}
    (hg₀ : ∀ s ≤ 0, g s = 1) (hg₁ : ∀ s, 1 ≤ s → g s = Qu) {m : ℤ} {t : ℝ}
    (ht₀ : (m : ℝ) - 1 / 3 ≤ t) (ht₁ : t < m + 1) :
    ((Qu ^ ⌊t⌋ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∘L g (3 * Int.fract t - 1) =
      ((Qu ^ m : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∘L g (3 * (t - m) - 1) := by
  rcases le_or_gt (m : ℝ) t with hmt | hmt
  · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.2 ⟨hmt, ht₁⟩
    rw [Int.fract, hfl]
  · -- Just below `m`, both sides are `(P⁻¹)^m`.
    have hfl : ⌊t⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, hfl, hg₁ _ (by push_cast; linarith), hg₀ _ (by linarith),
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_one, ← Units.val_mul,
      _root_.zpow_sub_one, inv_mul_cancel_right]

/-- **Smooth symplectic frames periodic up to a linear symplectic map.** Let `(V, ω)` be a
finite-dimensional symplectic vector space, `F` a finite-dimensional complex inner product space
of the same real dimension, and `P` a linear map of `V` preserving `ω`. Then there is a smooth
family `Ψ_t : F → V` of invertible linear maps carrying `Im ⟪·, ·⟫` to `ω`, with
`P ∘ Ψ_{t + 1} = Ψ_t` for every `t`. -/
theorem exists_contDiff_frame_comp_add_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (hF : finrank ℝ F = finrank ℝ V)
    (P : V →L[ℝ] V) (hP : ∀ u v, ω (P u) (P v) = ω u v) :
    ∃ Ψ : ℝ → F →L[ℝ] V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ (∀ t, (Ψ t).IsInvertible) ∧
      (∀ t v w, ω (Ψ t v) (Ψ t w) = (inner ℂ v w).im) ∧ ∀ t, P ∘L Ψ (t + 1) = Ψ t := by
  obtain ⟨e, he⟩ := exists_isSymplectomorphism (imInnerSymplecticForm F) ω hF
  obtain ⟨Pu, rfl⟩ := ω.isUnit_of_forall_apply_apply hP
  have hPu : Pu⁻¹ ∈ ω.symplecticUnits := ω.symplecticUnits.inv_mem hP
  -- A smooth path `g` from the identity to `P⁻¹`.
  obtain ⟨g, hg, hgω, hg₀, hg₁⟩ := ω.exists_contDiff_symplectic_path (↑Pu⁻¹ : V →L[ℝ] V) hPu
  let Ψ₀ : F ≃L[ℝ] V := e.toContinuousLinearEquiv
  refine ⟨fun t ↦ ((Pu⁻¹ ^ ⌊t⌋ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∘L g (3 * Int.fract t - 1) ∘L
    (Ψ₀ : F →L[ℝ] V), ?_, fun t ↦ ?_, fun t v w ↦ ?_, fun t ↦ ?_⟩
  · -- Near `t`, the frame is `(P⁻¹)^m ∘ g(3 (s - m) - 1) ∘ Ψ₀` with `m = ⌊t⌋`.
    simp_rw [← ContinuousLinearMap.comp_assoc]
    refine ContDiff.clm_comp (contDiff_iff_contDiffAt.2 fun t ↦ ?_) contDiff_const
    have hev : (fun s ↦ ((Pu⁻¹ ^ ⌊t⌋ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∘L
          g (3 * (s - ⌊t⌋) - 1)) =ᶠ[nhds t]
        fun s ↦ ((Pu⁻¹ ^ ⌊s⌋ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∘L g (3 * Int.fract s - 1) := by
      filter_upwards [Ioo_mem_nhds (by linarith [Int.floor_le t] : (⌊t⌋ : ℝ) - 1 / 3 < t)
        (Int.lt_floor_add_one t)] with s hs
      exact (zpow_floor_comp_eq hg₀ hg₁ hs.1.le hs.2).symm
    exact ((contDiff_const.clm_comp (hg.comp (by fun_prop))).contDiffAt).congr_of_eventuallyEq
      hev.symm
  · -- A composite of maps preserving `ω` and a linear symplectomorphism.
    exact (ω.isInvertible_of_forall_apply_apply (ω.symplecticUnits.zpow_mem hPu ⌊t⌋)).comp
      ((ω.isInvertible_of_forall_apply_apply (hgω _)).comp
        ContinuousLinearMap.isInvertible_equiv)
  · exact ((ω.symplecticUnits.zpow_mem hPu ⌊t⌋ _ _).trans (hgω _ _ _)).trans
      ((he.apply v w).trans (imInnerSymplecticForm_apply v w))
  · dsimp only
    rw [Int.floor_add_one, Int.fract_add_one, add_comm, _root_.zpow_one_add,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
      mul_inv_cancel_left]

end TauCeti.SymplecticForm
