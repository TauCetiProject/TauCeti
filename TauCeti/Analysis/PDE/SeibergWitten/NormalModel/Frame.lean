/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line
public import TauCeti.Analysis.PDE.Vortex.Deformation
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Eight-component normal frame intertwiners for the Seiberg–Witten model

Around a complex curve in an oriented four-manifold with compatible almost complex structure `J`, a
positively oriented `J`-unitary tangent-normal frame `e` (`J e₀ = e₁`, `J e₂ = e₃`) and a unit
canonical spinor `u₀ ∈ W⁺` compare the four-dimensional gauge-fixed linearized Seiberg–Witten
operator between `Ω¹(V) × W⁺` and `ℝ × Λ⁺ V × W⁻` with the planar vortex operators `(L_x, L_x*)`
on pairs `(y, η) ∈ ℝ⁴ × ℝ⁴`.

Under the rank and Clifford hypotheses (`finrank ℂ W⁺ = 2`, `Q v = -‖v‖²`, skew-adjoint Clifford
multiplication `c(v)† = -c(v)`) together with a unit canonical spinor `u₀ ∈ W⁺` (`P_α u₀ = u₀`,
`‖u₀‖ = 1`), using the self-dual orthonormal basis `(ω_u, ρ₁, ρ₂)` of `Λ⁺ V` from
`TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic` and the half-spinor frames `(u₀, -β₀)`
of `W⁺` (where `β₀ = pairedSpinor e u₀`) and `(c(e₂) u₀, c(e₀) u₀)` of `W⁻` from
`TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line`,
this file constructs the eight-real-component domain and target linear equivalences
`normalDomainEquiv` and `normalTargetEquiv` together with `normalFrameForm`, `normalFrameSpinor`,
`normalFrameSelfDual`, `normalFrameNegSpinor`, and their weighted component norm identities.

## Main definitions

* `SeibergWitten.normalFrameForm`: the one-form `-η₀ e₀* + η₁ e₁* + y₀ e₂* + y₁ e₃*`.
* `SeibergWitten.normalFrameSpinor`: the spinor `2(y₂ + i y₃) u₀ - 2(η₂ + i η₃) β₀`.
* `SeibergWitten.normalFrameSelfDual`: the self-dual two-vector `L₁ ω_u + A₀ ρ₁ + A₁ ρ₂`.
* `SeibergWitten.normalFrameNegSpinor`: the negative half-spinor
  `2(L₂ + i L₃) c(e₂) u₀ - 2(A₂ + i A₃) c(e₀) u₀`.
* `SeibergWitten.normalDomainEquiv`: the eight-component domain intertwiner
  `(ℝ⁴ × ℝ⁴) ≃L[ℝ] Ω¹(V) × W⁺`.
* `SeibergWitten.normalTargetEquiv`: the eight-component target intertwiner
  `(ℝ⁴ × ℝ⁴) ≃L[ℝ] ℝ × Λ⁺ V × W⁻`.

## Main results

* `SeibergWitten.normalFrameForm_eq_of_apply`: reconstruction of a `1`-form from its
  values on the orthonormal frame `e`.
* `SeibergWitten.normalFrameSelfDual_eq_sum`: expansion of `normalFrameSelfDual` in
  `J.selfDualOrthonormalBasis`.
* `SeibergWitten.alternatingFormInner_normalFrameForm_add_norm_sq_normalFrameSpinor_div_four` and
  `SeibergWitten.alternatingFormInner_add_norm_sq_div_four_normalDomainEquiv`: weighted domain
  norm identity `‖b‖² + ‖ζ‖² / 4 = ‖y‖² + ‖η‖²`.
* `SeibergWitten.sq_add_norm_sq_add_norm_sq_div_four_normalTargetEquiv`: weighted target
  norm identity `f² + ‖τ‖² + ‖ν‖² / 4 = ‖L‖² + ‖A‖²`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334, §2–3.
-/

public section

noncomputable section

open CliffordAlgebra Complex Module exteriorPower
open scoped RealInnerProductSpace InnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

attribute [local instance] finiteDimensional_of_finrank_four

/-! ### Eight-real-component weighted-isometric domain and target intertwiners -/

section Intertwiners
section
omit [Fact (finrank ℝ V = 4)] [FiniteDimensional ℂ W]
/-- The one-form `-η₀ e₀* + η₁ e₁* + y₀ e₂* + y₁ e₃*` for normal `y` and tangential `η`. -/
def normalFrameForm (e : OrthonormalBasis (Fin 4) ℝ V)
    (y η : EuclideanSpace ℝ (Fin 4)) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((-η 0) • innerSL ℝ (e 0) + η 1 • innerSL ℝ (e 1) +
      y 0 • innerSL ℝ (e 2) + y 1 • innerSL ℝ (e 3))
/-- Definitional unfolding of `normalFrameForm`. -/
theorem normalFrameForm_def (e : OrthonormalBasis (Fin 4) ℝ V) (y η : EuclideanSpace ℝ (Fin 4)) :
    normalFrameForm e y η = ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
      ((-η 0) • innerSL ℝ (e 0) + η 1 • innerSL ℝ (e 1) +
        y 0 • innerSL ℝ (e 2) + y 1 • innerSL ℝ (e 3)) := (rfl)
/-- Pointwise evaluation of `normalFrameForm` on a vector `v`. -/
@[simp] theorem normalFrameForm_apply (e : OrthonormalBasis (Fin 4) ℝ V)
    (y η : EuclideanSpace ℝ (Fin 4)) (v : V) :
    normalFrameForm e y η (fun _ ↦ v) = -η 0 * ⟪e 0, v⟫ + η 1 * ⟪e 1, v⟫ +
      y 0 * ⟪e 2, v⟫ + y 1 * ⟪e 3, v⟫ := by simp [normalFrameForm]
/-- `normalFrameForm` is additive in `(y, η)`. -/
theorem normalFrameForm_add (e : OrthonormalBasis (Fin 4) ℝ V)
    (y₁ y₂ η₁ η₂ : EuclideanSpace ℝ (Fin 4)) :
    normalFrameForm e (y₁ + y₂) (η₁ + η₂) = normalFrameForm e y₁ η₁ + normalFrameForm e y₂ η₂ := by
  simp only [normalFrameForm, ← map_add, PiLp.add_apply]; congr 1; module
/-- `normalFrameForm` is `ℝ`-homogeneous in `(y, η)`. -/
theorem normalFrameForm_smul (e : OrthonormalBasis (Fin 4) ℝ V) (r : ℝ)
    (y η : EuclideanSpace ℝ (Fin 4)) :
    normalFrameForm e (r • y) (r • η) = r • normalFrameForm e y η := by
  ext v; simp [normalFrameForm]; ring
/-- `normalFrameForm e` maps `(0, 0)` to `0`. -/
@[simp] theorem normalFrameForm_zero (e : OrthonormalBasis (Fin 4) ℝ V) :
    normalFrameForm e 0 0 = 0 := by ext v; simp [normalFrameForm]
/-- Any continuous real `1`-form `ω` is reconstructed by `normalFrameForm e` from its frame
evaluations on `e 0, e 1, e 2, e 3`. -/
theorem normalFrameForm_eq_of_apply {e : OrthonormalBasis (Fin 4) ℝ V}
    {y η : EuclideanSpace ℝ (Fin 4)} {ω : V [⋀^Fin 1]→L[ℝ] ℝ}
    (h0 : -η 0 = ω (fun _ ↦ e 0)) (h1 : η 1 = ω (fun _ ↦ e 1))
    (h2 : y 0 = ω (fun _ ↦ e 2)) (h3 : y 1 = ω (fun _ ↦ e 3)) : normalFrameForm e y η = ω := by
  apply (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.injective
  refine ContinuousLinearMap.ext (LinearMap.congr_fun (e.toBasis.ext fun i ↦ ?_))
  fin_cases i <;> simp [ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
    e.orthonormal.inner_eq_zero, e.orthonormal.1, h0, h1, h2, h3]
end
section
omit [FiniteDimensional ℂ W]
variable (o ρ) in
/-- The positive half-spinor `2(y₂ + i y₃) u₀ - 2(η₂ + i η₃) β₀` in `(u₀, β₀)`. -/
def normalFrameSpinor (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (y η : EuclideanSpace ℝ (Fin 4)) : positiveHalfSpinors o ρ :=
  Vortex.sectionCoeff y • u₀ - Vortex.sectionCoeff η • pairedSpinor e u₀
/-- Definitional unfolding of `normalFrameSpinor`. -/
theorem normalFrameSpinor_def (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (y η : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSpinor o ρ e u₀ y η =
      Vortex.sectionCoeff y • u₀ - Vortex.sectionCoeff η • pairedSpinor e u₀ := (rfl)
variable (o ρ) in
/-- `normalFrameSpinor` is additive in `(y, η)`. -/
theorem normalFrameSpinor_add (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (y₁ y₂ η₁ η₂ : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSpinor o ρ e u₀ (y₁ + y₂) (η₁ + η₂) =
      normalFrameSpinor o ρ e u₀ y₁ η₁ + normalFrameSpinor o ρ e u₀ y₂ η₂ := by
  simp only [normalFrameSpinor, map_add, add_smul]; abel
variable (o ρ) in
/-- `normalFrameSpinor` is `ℝ`-homogeneous in `(y, η)`. -/
theorem normalFrameSpinor_smul (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (r : ℝ) (y η : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSpinor o ρ e u₀ (r • y) (r • η) = r • normalFrameSpinor o ρ e u₀ y η := by
  simp only [normalFrameSpinor, map_smul, smul_assoc, smul_sub]
variable (o ρ) in
/-- `normalFrameSpinor` maps `(0, 0)` to `0`. -/
@[simp] theorem normalFrameSpinor_zero (e : OrthonormalBasis (Fin 4) ℝ V)
    (u₀ : positiveHalfSpinors o ρ) :
    normalFrameSpinor o ρ e u₀ 0 0 = 0 := by simp [normalFrameSpinor]
variable (o) in
/-- The self-dual two-vector `L₁ ω_u + A₀ ρ₁ + A₁ ρ₂` in the frame `(ω_u, ρ₁, ρ₂)` of
`Λ⁺ V`. -/
def normalFrameSelfDual (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
    (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (L A : EuclideanSpace ℝ (Fin 4)) :
    Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  L 1 • J.kahlerSelfDual o hkl (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he) +
    A 0 • AlmostComplexStructure.antiInvariantSelfDual₁ o e hkl +
    A 1 • AlmostComplexStructure.antiInvariantSelfDual₂ o e hkl
variable (o) in
/-- Definitional unfolding of `normalFrameSelfDual`. -/
theorem normalFrameSelfDual_def (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
    (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (L A : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSelfDual o hkl he h₀ h₂₃ L A =
      L 1 • J.kahlerSelfDual o hkl (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he) +
        A 0 • AlmostComplexStructure.antiInvariantSelfDual₁ o e hkl +
        A 1 • AlmostComplexStructure.antiInvariantSelfDual₂ o e hkl := (rfl)
variable (o) in
/-- `normalFrameSelfDual` is additive in `(L, A)`. -/
theorem normalFrameSelfDual_add (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
    (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (L₁ L₂ A₁ A₂ : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSelfDual o hkl he h₀ h₂₃ (L₁ + L₂) (A₁ + A₂) =
      normalFrameSelfDual o hkl he h₀ h₂₃ L₁ A₁ + normalFrameSelfDual o hkl he h₀ h₂₃ L₂ A₂ := by
  simp only [normalFrameSelfDual, PiLp.add_apply]; module
variable (o) in
/-- `normalFrameSelfDual` is `ℝ`-homogeneous in `(L, A)`. -/
theorem normalFrameSelfDual_smul (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
    (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (r : ℝ) (L A : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSelfDual o hkl he h₀ h₂₃ (r • L) (r • A) =
      r • normalFrameSelfDual o hkl he h₀ h₂₃ L A := by
  simp only [normalFrameSelfDual, PiLp.smul_apply, smul_eq_mul]; module
variable (o) in
/-- `normalFrameSelfDual` maps `(0, 0)` to `0`. -/
@[simp] theorem normalFrameSelfDual_zero (hkl : 2 + 2 = finrank ℝ V)
    (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) :
    normalFrameSelfDual o hkl he h₀ h₂₃ 0 0 = 0 := by simp [normalFrameSelfDual]
variable (o) in
/-- `normalFrameSelfDual` expanded in `J.selfDualOrthonormalBasis`. -/
theorem normalFrameSelfDual_eq_sum (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
    (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (L A : EuclideanSpace ℝ (Fin 4)) :
    normalFrameSelfDual o hkl he h₀ h₂₃ L A =
      ∑ i : Fin 3, ![L 1, A 0, A 1] i • J.selfDualOrthonormalBasis o e hkl he h₀ h₂₃ i := by
  simp [normalFrameSelfDual, Fin.sum_univ_three]
variable (o ρ) in
private abbrev positiveHalfSpinorsEquiv :
    positiveHalfSpinors o ρ ≃ₗ[ℂ] Module.End.eigenspace (ρ (chirality Q o)) 1 :=
  LinearEquiv.ofEq _ _ (positiveHalfSpinors_eq_eigenspace o ρ)
variable (o ρ) in
/-- The negative half-spinor linear combination `2(L₂ + i L₃) c(e₂) u₀ - 2(A₂ + i A₃) c(e₀) u₀`
(which expresses coordinates in the orthonormal frame `(c(e₂) u₀, c(e₀) u₀)` of `W⁻` when
`finrank ℂ W⁺ = 2`, `Q v = -‖v‖²`, `c(v)† = -c(v)`, and `u₀` is a unit canonical spinor). -/
def normalFrameNegSpinor (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (L A : EuclideanSpace ℝ (Fin 4)) : Module.End.eigenspace (ρ (chirality Q o)) (-1) :=
  Vortex.sectionCoeff L • halfSpinCliffordMul o ρ 1 (e 2) (positiveHalfSpinorsEquiv o ρ u₀) -
    Vortex.sectionCoeff A • halfSpinCliffordMul o ρ 1 (e 0) (positiveHalfSpinorsEquiv o ρ u₀)
/-- Definitional unfolding of `normalFrameNegSpinor`. -/
theorem normalFrameNegSpinor_def (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (L A : EuclideanSpace ℝ (Fin 4)) :
    let ePos := LinearEquiv.ofEq _ _ (positiveHalfSpinors_eq_eigenspace o ρ)
    normalFrameNegSpinor o ρ e u₀ L A =
      Vortex.sectionCoeff L • halfSpinCliffordMul o ρ 1 (e 2) (ePos u₀) -
        Vortex.sectionCoeff A • halfSpinCliffordMul o ρ 1 (e 0) (ePos u₀) := (rfl)
variable (o ρ) in
/-- `normalFrameNegSpinor` is additive in `(L, A)`. -/
theorem normalFrameNegSpinor_add (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (L₁ L₂ A₁ A₂ : EuclideanSpace ℝ (Fin 4)) :
    normalFrameNegSpinor o ρ e u₀ (L₁ + L₂) (A₁ + A₂) =
      normalFrameNegSpinor o ρ e u₀ L₁ A₁ + normalFrameNegSpinor o ρ e u₀ L₂ A₂ := by
  simp only [normalFrameNegSpinor, map_add, add_smul]; abel
variable (o ρ) in
/-- `normalFrameNegSpinor` is `ℝ`-homogeneous in `(L, A)`. -/
theorem normalFrameNegSpinor_smul (e : OrthonormalBasis (Fin 4) ℝ V) (u₀ : positiveHalfSpinors o ρ)
    (r : ℝ) (L A : EuclideanSpace ℝ (Fin 4)) :
    normalFrameNegSpinor o ρ e u₀ (r • L) (r • A) = r • normalFrameNegSpinor o ρ e u₀ L A := by
  simp only [normalFrameNegSpinor, map_smul, smul_assoc, smul_sub]
variable (o ρ) in
/-- `normalFrameNegSpinor` maps `(0, 0)` to `0`. -/
@[simp] theorem normalFrameNegSpinor_zero (e : OrthonormalBasis (Fin 4) ℝ V)
    (u₀ : positiveHalfSpinors o ρ) :
    normalFrameNegSpinor o ρ e u₀ 0 0 = 0 := by simp [normalFrameNegSpinor]
end
section Equivs
variable (o ρ) (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  (hu₀₁ : ‖u₀‖ = 1)
private lemma orthonormal_spinorPair {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {u v : S} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) : Orthonormal ℂ ![u, v] :=
  ⟨fun i ↦ by fin_cases i <;> assumption, fun {i j} _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [inner_eq_zero_symm]⟩
private def spinorOrthonormalBasis {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {u v : S} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    (hdim : finrank ℂ S = 2) : OrthonormalBasis (Fin 2) ℂ S :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_spinorPair hu hv huv)
    (by rw [Fintype.card_fin, hdim])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_spinorPair hu hv huv)
@[simp] private lemma spinorOrthonormalBasis_apply {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {u v : S} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) (hdim : finrank ℂ S = 2) (i : Fin 2) :
    spinorOrthonormalBasis hu hv huv hdim i = ![u, v] i := by
  rw [spinorOrthonormalBasis, Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
private def posSpinorBasis : OrthonormalBasis (Fin 2) ℂ (positiveHalfSpinors o ρ) :=
  spinorOrthonormalBasis hu₀₁ (norm_pairedSpinor_eq_one (e := e) hQ hρ hu₀₁)
    (inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self hQ h₀ h₂₃ hρ hu₀) h₂
private def negSpinorBasis :
    OrthonormalBasis (Fin 2) ℂ (Module.End.eigenspace (ρ (chirality Q o)) (-1)) :=
  have hnorm (k : Fin 4) :
      ‖halfSpinCliffordMul o ρ 1 (e k) (positiveHalfSpinorsEquiv o ρ u₀)‖ = 1 := by
    rw [norm_halfSpinCliffordMul o hQ hρ, e.orthonormal.1 k, one_mul]
    simpa [LinearEquiv.coe_ofEq_apply] using hu₀₁
  have hv0 : Q (e 0) ≠ 0 := by rw [hQ, e.orthonormal.1 0]; norm_num
  spinorOrthonormalBasis (hnorm 2) (hnorm 0)
    (inner_halfSpinCliffordMul_two_zero hQ h₀ h₂₃ hρ hu₀) <| by
      rw [← h₂]
      exact ((halfSpinCliffordMulEquiv o ρ 1 hv0).symm.trans
        (positiveHalfSpinorsEquiv o ρ).symm).finrank_eq
private def normalSpinorCoordEquiv {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis (Fin 2) ℂ S) : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] S :=
  LinearEquiv.trans
    { toFun p := !₂[(2 : ℝ) • Complex.equivRealProdLm.symm p.1,
        (-2 : ℝ) • Complex.equivRealProdLm.symm p.2]
      map_add' _ _ := by ext i; fin_cases i <;> simp [smul_add]
      map_smul' r p := by ext i; fin_cases i <;> (simp [Complex.real_smul]; ring)
      invFun v := (Complex.equivRealProdLm ((2⁻¹ : ℝ) • v 0),
        Complex.equivRealProdLm ((-2⁻¹ : ℝ) • v 1))
      left_inv _ := by ext <;> simp
      right_inv _ := by ext i; fin_cases i <;> apply Complex.ext <;> simp [Complex.real_smul] }
    (b.repr.toLinearEquiv.symm.restrictScalars ℝ)
private lemma normalSpinorCoordEquiv_apply {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (b : OrthonormalBasis (Fin 2) ℂ S)
    (a c d f : ℝ) :
    normalSpinorCoordEquiv b ((a, c), (d, f)) =
      (2 * ((a : ℂ) + c * I)) • b 0 - (2 * ((d : ℂ) + f * I)) • b 1 := by
  change b.repr.symm !₂[(2 : ℝ) • Complex.equivRealProdLm.symm (a, c),
    (-2 : ℝ) • Complex.equivRealProdLm.symm (d, f)] = _
  rw [← b.sum_repr_symm, Fin.sum_univ_two,
    show Complex.equivRealProdLm.symm (a, c) = (a : ℂ) + c * I by apply Complex.ext <;> simp,
    show Complex.equivRealProdLm.symm (d, f) = (d : ℂ) + f * I by apply Complex.ext <;> simp]
  simp only [Fin.isValue, real_smul, ofReal_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; module
private lemma normalSpinorCoordEquiv_symm_apply {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (b : OrthonormalBasis (Fin 2) ℂ S) (s : S) :
    (normalSpinorCoordEquiv b).symm s =
      (((⟪b 0, s⟫_ℂ).re / 2, (⟪b 0, s⟫_ℂ).im / 2),
        (-(⟪b 1, s⟫_ℂ).re / 2, -(⟪b 1, s⟫_ℂ).im / 2)) := by
  simp only [normalSpinorCoordEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_symm,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_symm_mk]
  rw [show (b.repr s).ofLp 0 = ⟪b 0, s⟫_ℂ from b.repr_apply_apply s 0,
    show (b.repr s).ofLp 1 = ⟪b 1, s⟫_ℂ from b.repr_apply_apply s 1]
  ext <;> simp [Complex.real_smul] <;> ring
private lemma norm_sq_div_four_spinorPair {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {u v : S} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (a c d f : ℝ) :
    ‖(2 * ((a : ℂ) + c * I)) • u - (2 * ((d : ℂ) + f * I)) • v‖ ^ 2 / 4 =
      a ^ 2 + c ^ 2 + d ^ 2 + f ^ 2 := by
  rw [sub_eq_add_neg, ← neg_smul, norm_smul_add_smul_sq_of_inner_eq_zero hu hv huv,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]; simp [normSq_apply]; ring
private def normalFormCoordEquiv (e : OrthonormalBasis (Fin 4) ℝ V) :
    ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
  let c : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun p := !₂[-p.2.1, p.2.2, p.1.1, p.1.2]
      map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
      map_smul' _ _ := by ext i; fin_cases i <;> simp
      invFun v := ((v 2, v 3), (-v 0, v 1))
      left_inv _ := by ext <;> simp
      right_inv _ := by ext i; fin_cases i <;> simp }
  c.trans (e.repr.symm.trans ((InnerProductSpace.toDual ℝ V).trans
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)))).toLinearEquiv
private lemma normalFormCoordEquiv_apply (e : OrthonormalBasis (Fin 4) ℝ V)
    (y η : EuclideanSpace ℝ (Fin 4)) :
    normalFormCoordEquiv e ((y 0, y 1), (η 0, η 1)) = normalFrameForm e y η := by
  change ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    (InnerProductSpace.toDual ℝ V (e.repr.symm !₂[-η 0, η 1, y 0, y 1])) = normalFrameForm e y η
  rw [← e.sum_repr_symm !₂[-η 0, η 1, y 0, y 1], Fin.sum_univ_four]
  simp [normalFrameForm, map_add, map_smul]; rfl
private lemma normalFormCoordEquiv_symm_apply (e : OrthonormalBasis (Fin 4) ℝ V)
    (ω : V [⋀^Fin 1]→L[ℝ] ℝ) :
    (normalFormCoordEquiv e).symm ω =
      ((ω (fun _ ↦ e 2), ω (fun _ ↦ e 3)), (-ω (fun _ ↦ e 0), ω (fun _ ↦ e 1))) := by
  let y := (InnerProductSpace.toDual ℝ V).symm
    ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm ω)
  change ((e.repr y 2, e.repr y 3), (-e.repr y 0, e.repr y 1)) = _
  simp only [e.repr_apply_apply]
  rw [real_inner_comm y (e 2), real_inner_comm y (e 3), real_inner_comm y (e 0),
    real_inner_comm y (e 1)]
  simp [y, InnerProductSpace.toDual_symm_apply,
    ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁
private def domainSplit :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ]
      ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun p := (((p.1 0, p.1 1), (p.2 0, p.2 1)), ((p.1 2, p.1 3), (p.2 2, p.2 3)))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun q := (!₂[q.1.1.1, q.1.1.2, q.2.1.1, q.2.1.2], !₂[q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2])
  left_inv _ := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  right_inv _ := rfl
/-- **The eight-component domain frame intertwiner** `(y, η) ≃ (b, ζ) ∈ Ω¹(V) × W⁺`. -/
def normalDomainEquiv :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃L[ℝ]
      (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ :=
  have _ := hkl; have _ := he
  (domainSplit.trans ((normalFormCoordEquiv e).prodCongr
    (normalSpinorCoordEquiv (posSpinorBasis o ρ hQ h₀ h₂₃ h₂ hρ hu₀ hu₀₁)))).toContinuousLinearEquiv
/-- Pointwise formula for `normalDomainEquiv`. -/
@[simp] theorem normalDomainEquiv_apply (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    normalDomainEquiv o ρ hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ p =
      (normalFrameForm e p.fst p.snd, normalFrameSpinor o ρ e u₀ p.fst p.snd) := by
  change (normalFormCoordEquiv e ((p.1 0, p.1 1), (p.2 0, p.2 1)),
    normalSpinorCoordEquiv (posSpinorBasis o ρ hQ h₀ h₂₃ h₂ hρ hu₀ hu₀₁)
      ((p.1 2, p.1 3), (p.2 2, p.2 3))) = _
  simp [normalFormCoordEquiv_apply, normalSpinorCoordEquiv_apply, posSpinorBasis,
    normalFrameSpinor, Vortex.sectionCoeff_apply]
/-- Pointwise formula for the inverse of `normalDomainEquiv`. -/
@[simp] theorem normalDomainEquiv_symm_apply
    (q : (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ) :
    (normalDomainEquiv o ρ hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁).symm q =
      (!₂[q.fst (fun _ ↦ e 2), q.fst (fun _ ↦ e 3),
          (⟪u₀, q.snd⟫_ℂ).re / 2, (⟪u₀, q.snd⟫_ℂ).im / 2],
       !₂[-q.fst (fun _ ↦ e 0), q.fst (fun _ ↦ e 1),
          -(⟪pairedSpinor e u₀, q.snd⟫_ℂ).re / 2, -(⟪pairedSpinor e u₀, q.snd⟫_ℂ).im / 2]) := by
  simp [normalDomainEquiv, normalFormCoordEquiv_symm_apply, normalSpinorCoordEquiv_symm_apply,
    posSpinorBasis, domainSplit]; rfl
omit hkl he h₂ in
/-- Weighted component norm identity for `(normalFrameForm e y η, normalFrameSpinor o ρ e u₀ y η)`:
`‖b‖² + ‖ζ‖² / 4 = ‖y‖² + ‖η‖²`. -/
theorem alternatingFormInner_normalFrameForm_add_norm_sq_normalFrameSpinor_div_four
    (y η : EuclideanSpace ℝ (Fin 4)) :
    alternatingFormInner V 1 (normalFrameForm e y η) (normalFrameForm e y η) +
        ‖normalFrameSpinor o ρ e u₀ y η‖ ^ 2 / 4 = ‖y‖ ^ 2 + ‖η‖ ^ 2 := by
  have hform : alternatingFormInner V 1 (normalFrameForm e y η) (normalFrameForm e y η) =
      η 0 ^ 2 + η 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
    rw [← normalFormCoordEquiv_apply, ← Real.sq_sqrt (alternatingFormInner_self_nonneg _),
      ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one, normalFormCoordEquiv]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hspin : ‖normalFrameSpinor o ρ e u₀ y η‖ ^ 2 / 4 =
      y 2 ^ 2 + y 3 ^ 2 + η 2 ^ 2 + η 3 ^ 2 := by
    simpa [normalFrameSpinor, Vortex.sectionCoeff_apply] using
      norm_sq_div_four_spinorPair hu₀₁ (norm_pairedSpinor_eq_one (e := e) hQ hρ hu₀₁)
        (inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self hQ h₀ h₂₃ hρ hu₀)
        (y 2) (y 3) (η 2) (η 3)
  rw [hform, hspin, EuclideanSpace.real_norm_sq_eq y, EuclideanSpace.real_norm_sq_eq η,
    Fin.sum_univ_four, Fin.sum_univ_four]; ring
/-- Weighted component norm identity for `normalDomainEquiv`:
`‖b‖² + ‖ζ‖² / 4 = ‖y‖² + ‖η‖²`. -/
theorem alternatingFormInner_add_norm_sq_div_four_normalDomainEquiv
    (y η : EuclideanSpace ℝ (Fin 4)) :
    let q := normalDomainEquiv o ρ hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ (y, η)
    alternatingFormInner V 1 q.fst q.fst + ‖q.snd‖ ^ 2 / 4 = ‖y‖ ^ 2 + ‖η‖ ^ 2 := by
  simpa [normalDomainEquiv_apply] using
    alternatingFormInner_normalFrameForm_add_norm_sq_normalFrameSpinor_div_four
      o ρ hQ h₀ h₂₃ hρ hu₀ hu₀₁ y η
private def targetSplit :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 3)) × ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun p := ((p.1 0, !₂[p.1 1, p.2 0, p.2 1]), ((p.1 2, p.1 3), (p.2 2, p.2 3)))
  map_add' _ _ := Prod.ext (Prod.ext rfl (by ext i; fin_cases i <;> rfl)) rfl
  map_smul' _ _ := Prod.ext (Prod.ext rfl (by ext i; fin_cases i <;> rfl)) rfl
  invFun q := (!₂[q.1.1, q.1.2 0, q.2.1.1, q.2.1.2], !₂[q.1.2 1, q.1.2 2, q.2.2.1, q.2.2.2])
  left_inv _ := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  right_inv _ := Prod.ext (Prod.ext rfl (by ext i; fin_cases i <;> rfl)) rfl
/-- **The eight-component target frame intertwiner** `(L, A) ≃ (f, τ, ν) ∈ ℝ × Λ⁺ V × W⁻`. -/
def normalTargetEquiv :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃L[ℝ]
      ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 ×
        Module.End.eigenspace (ρ (chirality Q o)) (-1) :=
  let b := J.selfDualOrthonormalBasis o e hkl he h₀ h₂₃
  let block := ((LinearEquiv.refl ℝ ℝ).prodCongr b.repr.symm.toLinearEquiv).prodCongr
    (normalSpinorCoordEquiv (negSpinorBasis o ρ hQ h₀ h₂₃ h₂ hρ hu₀ hu₀₁))
  (targetSplit.trans (block.trans (LinearEquiv.prodAssoc ℝ _ _ _))).toContinuousLinearEquiv
/-- Pointwise formula for `normalTargetEquiv`. -/
@[simp] theorem normalTargetEquiv_apply (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    normalTargetEquiv o ρ hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ p =
      (p.fst 0, normalFrameSelfDual o hkl he h₀ h₂₃ p.fst p.snd,
        normalFrameNegSpinor o ρ e u₀ p.fst p.snd) := by
  let b := J.selfDualOrthonormalBasis o e hkl he h₀ h₂₃
  simp only [normalTargetEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearEquiv.prodAssoc_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, targetSplit, LinearEquiv.coe_mk]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [← b.sum_repr_symm, normalFrameSelfDual_eq_sum]; simp [b]
  · simp [normalSpinorCoordEquiv_apply, negSpinorBasis, normalFrameNegSpinor,
      Vortex.sectionCoeff_apply]
/-- Pointwise formula for the inverse of `normalTargetEquiv`. -/
@[simp] theorem normalTargetEquiv_symm_apply
    (q : ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 ×
      Module.End.eigenspace (ρ (chirality Q o)) (-1)) :
    let ePos := LinearEquiv.ofEq _ _ (positiveHalfSpinors_eq_eigenspace o ρ)
    (normalTargetEquiv o ρ hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁).symm q =
      (!₂[q.fst,
          ⟪J.kahlerSelfDual o hkl (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he),
            q.snd.fst⟫,
          (⟪halfSpinCliffordMul o ρ 1 (e 2) (ePos u₀), q.snd.snd⟫_ℂ).re / 2,
          (⟪halfSpinCliffordMul o ρ 1 (e 2) (ePos u₀), q.snd.snd⟫_ℂ).im / 2],
       !₂[⟪AlmostComplexStructure.antiInvariantSelfDual₁ o e hkl, q.snd.fst⟫,
          ⟪AlmostComplexStructure.antiInvariantSelfDual₂ o e hkl, q.snd.fst⟫,
          -(⟪halfSpinCliffordMul o ρ 1 (e 0) (ePos u₀), q.snd.snd⟫_ℂ).re / 2,
          -(⟪halfSpinCliffordMul o ρ 1 (e 0) (ePos u₀), q.snd.snd⟫_ℂ).im / 2]) := by
  simp [normalTargetEquiv, targetSplit, normalSpinorCoordEquiv_symm_apply, negSpinorBasis,
    OrthonormalBasis.repr_apply_apply, LinearEquiv.prodAssoc, AddEquiv.prodAssoc]
/-- Weighted component norm identity for `normalTargetEquiv`:
`f² + ‖τ‖² + ‖ν‖² / 4 = ‖L‖² + ‖A‖²`. -/
theorem sq_add_norm_sq_add_norm_sq_div_four_normalTargetEquiv (L A : EuclideanSpace ℝ (Fin 4)) :
    let q := normalTargetEquiv o ρ hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ (L, A)
    q.fst ^ 2 + ‖q.snd.fst‖ ^ 2 + ‖q.snd.snd‖ ^ 2 / 4 = ‖L‖ ^ 2 + ‖A‖ ^ 2 := by
  intro q; let b := J.selfDualOrthonormalBasis o e hkl he h₀ h₂₃
  have hq1 : ‖q.snd.fst‖ ^ 2 = L 1 ^ 2 + A 0 ^ 2 + A 1 ^ 2 := by
    have hqsd : q.snd.fst = b.repr.symm !₂[L 1, A 0, A 1] := by
      rw [← b.sum_repr_symm !₂[L 1, A 0, A 1]]
      simpa [q, b] using normalFrameSelfDual_eq_sum o hkl he h₀ h₂₃ L A
    rw [hqsd, b.repr.symm.norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
  have hq2 : ‖q.snd.snd‖ ^ 2 / 4 = L 2 ^ 2 + L 3 ^ 2 + A 2 ^ 2 + A 3 ^ 2 := by
    let nb := negSpinorBasis o ρ hQ h₀ h₂₃ h₂ hρ hu₀ hu₀₁
    simpa [q, normalFrameNegSpinor, Vortex.sectionCoeff_apply, nb, negSpinorBasis] using
      norm_sq_div_four_spinorPair (nb.orthonormal.1 0) (nb.orthonormal.1 1)
        (nb.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)) (L 2) (L 3) (A 2) (A 3)
  rw [show q.fst = L 0 from rfl, hq1, hq2, EuclideanSpace.real_norm_sq_eq L,
    EuclideanSpace.real_norm_sq_eq A, Fin.sum_univ_four, Fin.sum_univ_four]; ring
end Equivs
end Intertwiners
end TauCeti.SeibergWitten
