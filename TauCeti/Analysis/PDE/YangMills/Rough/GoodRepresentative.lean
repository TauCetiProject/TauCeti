/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.ExteriorCutoff
public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Homogeneous
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership

/-!
# Good global representatives and gauges at infinity

Let `S` be a compact matrix structure group with group `G` and Lie algebra `𝔤`, and let `E` be a
real inner product space of finite dimension `d`. A connection of finite energy on `E` need not have
a global potential in the critical space `\dot W^{1,d/2}(E)`: its topological class obstructs this.
Oh and Tataru describe such a connection by a global potential of the form

`A = B - η O;x`, where

* `B ∈ \dot W^{1,d/2}(E; 𝔤)`;
* `O : E ∖ {0} → G` is smooth and homogeneous of degree zero;
* `η` is a smooth function that vanishes near the origin and is `1` outside a compact set
  (`TauCeti.IsExteriorCutoff`).

The pair `(O, B)` is a *good global representative* of `A`, and `O` is a *gauge at infinity* for
`A`. The form `O;x` is of size at most `C |x|⁻¹`, with derivatives of size at most `C |x|⁻²`
(`ClosedSubgroup.IsSmoothHomogeneous.exists_norm_rightLieMaurerCartan_le`). These bounds just fail
to give `η O;x ∈ \dot W^{1,d/2}(E)`.

This file defines good representatives and proves their elementary properties. The choice of `η` is
immaterial: another choice changes `B` by a smooth compactly supported form. The gauge at infinity
is not determined by `A` pointwise: `O` may be multiplied on the right by a constant in `G`, and a
constant gauge transformation `g ∈ G` of `A` multiplies it on the left by `g`.

For `d ≠ 1` the homotopy class of `O` is determined by the gauge equivalence class of `A` up to
multiplication by constants; this is in
`TauCeti.Analysis.PDE.YangMills.Rough.GaugeAtInfinity.Uniqueness`. That every connection of finite
energy has a good representative is a theorem of Oh and Tataru that is not proved here.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative`: good global representatives, with
  `TauCeti.CompactMatrixStructureGroup.isGoodRepresentative_of_isExteriorCutoff`.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeAtInfinity`: gauges at infinity.
* `TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.exists_ae_coe_eq`: `A = B - O;x` outside
  a ball.
* `TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.exists_contDiff_hasCompactSupport`:
  independence of the cut-off.
* `TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.isRoughPotential`: `A` is of class
  `W^{1,d/2}_loc`.
* `TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.mul_const` and
  `TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.const_mul`: the action of constants
  in `G`.
* `TauCeti.CompactMatrixStructureGroup.isGaugeAtInfinity_const_iff`: a constant is a gauge at
  infinity for `A` exactly when `A ∈ \dot W^{1,d/2}(E)`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-! ### Good representatives -/

/-- `S.IsGoodRepresentative O B A μ` says that the pair `(O, B)` is a **good global representative**
of the one-form `A` on `E`: `O` is a smooth map `E ∖ {0} → G` homogeneous of degree zero, `B` is in
`\dot W^{1,d/2}(E; 𝔤) = {B ∈ L^d : ∇B ∈ L^{d/2}}`, and `A = B - η O;x` almost everywhere for some
smooth `η` that vanishes near the origin and is `1` outside a compact set. If `E` is
finite-dimensional and `μ` is a Haar measure, the choice of `η` only affects `B`, and by a smooth
compactly supported form
(`TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.exists_contDiff_hasCompactSupport`). -/
structure IsGoodRepresentative (O : E → Matrix n n ℂ) (B A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop where
  /-- The gauge at infinity is smooth and homogeneous of degree zero. -/
  isSmoothHomogeneous : S.group.IsSmoothHomogeneous O
  /-- The remainder is in the critical homogeneous Sobolev space. -/
  memD1p : MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ B μ
  /-- The decomposition of the potential. -/
  exists_ae_eq : ∃ η, IsExteriorCutoff η ∧ A =ᵐ[μ] fun x ↦ B x - η x • S.rightLieMaurerCartan O x

/-- `S.IsGaugeAtInfinity O A μ` says that `O` is a **gauge at infinity** for the potential `A`: it
is the first member of a good global representative of `A`. -/
def IsGaugeAtInfinity (O : E → Matrix n n ℂ) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop :=
  ∃ B, S.IsGoodRepresentative O B A μ

variable {S} {μ : Measure E} {O : E → Matrix n n ℂ} {A A' B : E → E →L[ℝ] S.NormedLieAlgebra}
  {η : E → ℝ}

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.IsGaugeAtInfinity`. -/
theorem isGaugeAtInfinity_iff :
    S.IsGaugeAtInfinity O A μ ↔ ∃ B, S.IsGoodRepresentative O B A μ :=
  Iff.rfl

/-- **Every admissible triple gives a potential**: `(O, B)` is a good representative of
`B - η O;x`. -/
theorem isGoodRepresentative_of_isExteriorCutoff (hO : S.group.IsSmoothHomogeneous O)
    (hB : MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ B μ) (hη : IsExteriorCutoff η) :
    S.IsGoodRepresentative O B (fun x ↦ B x - η x • S.rightLieMaurerCartan O x) μ :=
  ⟨hO, hB, η, hη, .rfl⟩

namespace IsGoodRepresentative

theorem isGaugeAtInfinity (h : S.IsGoodRepresentative O B A μ) : S.IsGaugeAtInfinity O A μ :=
  ⟨B, h⟩

/-- The potential may be changed on a null set. -/
theorem congr_ae (h : S.IsGoodRepresentative O B A μ) (hA : A =ᵐ[μ] A') :
    S.IsGoodRepresentative O B A' μ :=
  let ⟨η, hη, hAη⟩ := h.exists_ae_eq
  ⟨h.isSmoothHomogeneous, h.memD1p, η, hη, hA.symm.trans hAη⟩

/-- **A good representative at infinity.** Outside a ball about the origin `A = B - O;x`. -/
theorem exists_ae_coe_eq (h : S.IsGoodRepresentative O B A μ) :
    ∃ r > 0, ∀ᵐ x ∂μ, r < ‖x‖ → ∀ v,
      (A x v : Matrix n n ℂ) = (B x v : Matrix n n ℂ) - fderiv ℝ O x v * (O x)⁻¹ := by
  obtain ⟨η, hη, hA⟩ := h.exists_ae_eq
  obtain ⟨r, hr, hηr⟩ := hη.exists_forall_eq_one
  refine ⟨r, hr, hA.mono fun x hx hxr v ↦ ?_⟩
  have hO := h.isSmoothHomogeneous.eventually_mem (norm_pos_iff.1 (hr.trans hxr))
  simp [hx, hηr x hxr.le, S.coe_rightLieMaurerCartan_apply hO]

/-- Right multiplication of the gauge at infinity by a constant `g ∈ G` does not change `O;x`, so it
gives another good representative with the same remainder. -/
theorem mul_const (h : S.IsGoodRepresentative O B A μ) (g : S.group) :
    S.IsGoodRepresentative
      (fun x ↦ O x * ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) B A μ := by
  obtain ⟨η, hη, hAη⟩ := h.exists_ae_eq
  refine ⟨h.isSmoothHomogeneous.mul (ClosedSubgroup.isSmoothHomogeneous_const g), h.memD1p, η, hη,
    hAη.trans (.of_eq ?_)⟩
  have hg : IsUnit ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := Unitary.isUnit_coe
  funext x
  rw [S.rightLieMaurerCartan_mul_const hg]

/-- The constant gauge transformation `g` sends a potential with good representative `(O, B)` to one
with good representative `(gO, Ad(g)B)`. By
`TauCeti.CompactMatrixStructureGroup.isGaugeTransformOn_const` the form `Ad(g)A` is the gauge
transform of `A` by `g`. -/
theorem const_mul [OpensMeasurableSpace E]
    (h : S.IsGoodRepresentative O B A μ) (g : S.group) :
    S.IsGoodRepresentative
      (fun x ↦ ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * O x)
      (fun x ↦ (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L B x)
      (fun x ↦ (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ := by
  obtain ⟨η, hη, hAη⟩ := h.exists_ae_eq
  have hO := h.isSmoothHomogeneous
  refine ⟨(ClosedSubgroup.isSmoothHomogeneous_const g).mul hO,
    h.memD1p.clm_comp (ContinuousLinearMap.compL ℝ E _ _
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap), η, hη, ?_⟩
  filter_upwards [hAη] with x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · -- At the origin `O` is arbitrary, but the cut-off vanishes.
    simp [hx, hη.eventually_eq_zero.self_of_nhds]
  rw [hx, S.rightLieMaurerCartan_const_mul g (hO.eventually_mem hx0), ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_smul]

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **Independence of the cut-off.** If `(O, B)` is a good representative of `A`, then for every
admissible cut-off `η` there is a smooth compactly supported one-form `ψ` such that `(O, B + ψ)` is
a good representative of `A` and `A = (B + ψ) - η O;x`. -/
theorem exists_contDiff_hasCompactSupport (h : S.IsGoodRepresentative O B A μ)
    (hη : IsExteriorCutoff η) :
    ∃ ψ : E → E →L[ℝ] S.NormedLieAlgebra, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      S.IsGoodRepresentative O (B + ψ) A μ ∧
      A =ᵐ[μ] fun x ↦ (B + ψ) x - η x • S.rightLieMaurerCartan O x := by
  obtain ⟨η₀, hη₀, hA⟩ := h.exists_ae_eq
  have hω := h.isSmoothHomogeneous.contDiffOn_rightLieMaurerCartan
  have hψ : ContDiff ℝ ∞ (fun x ↦ (η x - η₀ x) • S.rightLieMaurerCartan O x) := by
    simpa only [sub_smul] using (hη.contDiff_smul hω).sub (hη₀.contDiff_smul hω)
  have hψc : HasCompactSupport (fun x ↦ (η x - η₀ x) • S.rightLieMaurerCartan O x) :=
    (hη₀.hasCompactSupport_sub hη).smul_right (f' := S.rightLieMaurerCartan O)
  have hA' : A =ᵐ[μ] fun x ↦ (B + fun x ↦ (η x - η₀ x) • S.rightLieMaurerCartan O x) x -
      η x • S.rightLieMaurerCartan O x := by
    filter_upwards [hA] with x hx
    simp only [hx, Pi.add_apply, sub_smul]
    abel
  exact ⟨_, hψ, hψc, ⟨h.isSmoothHomogeneous,
    h.memD1p.add ((hψ.of_le (by simp)).memD1p hψc), η, hη, hA'⟩, hA'⟩

/-- **A potential with a good representative is of class `W^{1,d/2}_loc`.** -/
theorem isRoughPotential (h : S.IsGoodRepresentative O B A μ) : S.IsRoughPotential ⊤ A μ := by
  obtain ⟨η, hη, hA⟩ := h.exists_ae_eq
  have hω := hη.contDiff_smul h.isSmoothHomogeneous.contDiffOn_rightLieMaurerCartan
  have hω' : MemW1pLoc (finrank ℝ E / 2) ⊤ (fun x ↦ η x • S.rightLieMaurerCartan O x) μ :=
    (hω.of_le (by simp)).memW1pLoc
  exact isRoughPotential_iff.2 <| ((h.memD1p.memW1pLoc ENNReal.half_le_self).sub hω').congr_ae
    (ae_restrict_of_ae hA.symm)

end IsGoodRepresentative

/-! ### Gauges at infinity -/

namespace IsGaugeAtInfinity

theorem isSmoothHomogeneous (h : S.IsGaugeAtInfinity O A μ) : S.group.IsSmoothHomogeneous O :=
  let ⟨_, hB⟩ := isGaugeAtInfinity_iff.1 h
  hB.isSmoothHomogeneous

/-- The potential may be changed on a null set. -/
theorem congr_ae (h : S.IsGaugeAtInfinity O A μ) (hA : A =ᵐ[μ] A') : S.IsGaugeAtInfinity O A' μ :=
  let ⟨_, hB⟩ := isGaugeAtInfinity_iff.1 h
  (hB.congr_ae hA).isGaugeAtInfinity

/-- If `O` is a gauge at infinity for `A` and `g, h ∈ G`, then `g O h` is one for `Ad(g)A`. -/
theorem const_mul_mul_const [OpensMeasurableSpace E]
    (hO : S.IsGaugeAtInfinity O A μ) (g h : S.group) :
    S.IsGaugeAtInfinity
      (fun x ↦ ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
        (O x * ((h : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)))
      (fun x ↦ (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ :=
  let ⟨_, hB⟩ := isGaugeAtInfinity_iff.1 hO
  ((hB.mul_const h).const_mul g).isGaugeAtInfinity

/-- A potential with a gauge at infinity is of class `W^{1,d/2}_loc`. -/
theorem isRoughPotential [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (h : S.IsGaugeAtInfinity O A μ) : S.IsRoughPotential ⊤ A μ :=
  let ⟨_, hB⟩ := isGaugeAtInfinity_iff.1 h
  hB.isRoughPotential

end IsGaugeAtInfinity

/-! ### Constant gauges at infinity -/

/-- For a constant gauge at infinity the potential is its own remainder: `(g, B)` is a good
representative of `A` exactly when `B ∈ \dot W^{1,d/2}(E)` and `A = B` almost everywhere. -/
theorem isGoodRepresentative_const_iff [FiniteDimensional ℝ E] (g : S.group) :
    S.IsGoodRepresentative
      (fun _ ↦ ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) B A μ ↔
      MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ B μ ∧ A =ᵐ[μ] B := by
  constructor
  · intro h
    obtain ⟨η, -, hA⟩ := h.exists_ae_eq
    exact ⟨h.memD1p, by simpa using hA⟩
  · rintro ⟨hB, hA⟩
    obtain ⟨η, hη⟩ := exists_isExteriorCutoff E
    exact ⟨ClosedSubgroup.isSmoothHomogeneous_const g, hB, η, hη, by simpa using hA⟩

/-- **Potentials in the critical space.** A constant `g ∈ G` is a gauge at infinity for `A` exactly
when `A ∈ \dot W^{1,d/2}(E)`. So for such `A` all constants in `G` are gauges at infinity: for
`G = {1, -1}` and `A = 0` these are two maps whose restrictions to the unit sphere are not homotopic
if `d ≥ 1`. -/
theorem isGaugeAtInfinity_const_iff [FiniteDimensional ℝ E] (g : S.group) :
    S.IsGaugeAtInfinity (fun _ ↦ ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) A μ ↔
      MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ A μ := by
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨hB, hA⟩ := (isGoodRepresentative_const_iff g).1 h
    exact hB.congr_ae (ae_restrict_of_ae hA.symm)
  · exact fun hA ↦ ⟨A, (isGoodRepresentative_const_iff g).2 ⟨hA, .rfl⟩⟩

end CompactMatrixStructureGroup

end TauCeti
