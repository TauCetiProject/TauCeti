/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic

/-!
# The frame intertwiners of the normal model

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `V = ℂ_base × ℂ_normal` by a plane vortex `x` in the normal factor, and the gauge-fixed
linearization of the flat limiting equations acts on variations `(b', ζ)`: a real one-form `b'`
(four components) and a positive spinor `ζ ∈ W⁺` (two complex components)
(`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic`). That file computes the operator on the
*normal model* of a family `(Ξ, Η)` of pairs of plane fields over the base
(`familyNormalModelConnection`, `familyNormalModelSpinor`), where it is
`L_x ⊕ L_x*` coupled along the base. This file shows that the normal model is a change of frame,
so that this computation describes the operator on every variation.

Fix a positively oriented unitary frame `(e₀, e₁, e₂, e₃)`, `J e₀ = e₁`, `J e₂ = e₃`, and a unit
spinor `u₀` of the canonical line, with paired spinor `β₀ = c(e₂) c(e₀) u₀` (`pairedSpinor`).

**The pointwise frame map.** A pair `(ξ, η)` of vectors of `ℝ⁴` gives the value
(`normalModelFrame`)

`b' = η₀ e⁰ - η₁ e¹ + ξ₀ e² + ξ₁ e³`,  `ζ = 2 (ξ₂ + i ξ₃) u₀ + 2 (η₂ + i η₃) β₀`,

the value of the normal model at a point where the family takes the values `(ξ, η)`
(`familyNormalModel_eq_normalModelFrame`). Its left inverse reads off the coefficients
`b'(e_k)` and the coordinates `⟪u₀, ζ⟫`, `⟪β₀, ζ⟫` (`normalModelFrameCoord`,
`normalModelFrameCoord_normalModelFrame`). When `W⁺` has rank two, `(u₀, β₀)` is a unitary frame of
`W⁺`, so the frame map is a linear equivalence of `ℝ⁴ × ℝ⁴` with the space of values
(`normalModelFrameEquiv`). It is an isometry for the coefficient metric `|b'|² + |ζ|² / 4` of the
gauge-fixing row (`sum_sq_add_norm_sq_div_four_normalModelFrame`):

`∑ₖ b'(e_k)² + |ζ|² / 4 = |ξ|² + |η|²`.

**Every variation is a normal model.** Reading a variation `(b', ζ)` in the frame coordinates
`(w, z)` of the points of `V` (`baseNormalCoordHomeomorph`) gives a family
(`normalModelFrameFamily`) whose normal model is `(b', ζ)`
(`familyNormalModelConnection_normalModelFrameFamily`,
`familyNormalModelSpinor_normalModelFrameFamily`), the only such family
(`normalModelFrameFamily_familyNormalModel`), and which is differentiable where the variation is
(`differentiableAt_normalModelFrameFamily`). Consequently, at the pullback `(b_x, α_x u₀)` of a
plane field `x`, the three rows of the linearized flat limiting equations vanish at a point on any
variation differentiable there exactly when the two rows
`N = L_x Ξ (w, ·) + normalBaseCoupling (D_w Η)` and `P = L_x* Η (w, ·) + pairedBaseCoupling (D_w Ξ)`
of its family vanish (`flatDeformation_eq_zero_iff_normalModelFrameFamily`).

**The target.** On a normal model, the gauge row, the self-dual curvature row and the Dirac row in
`W⁻` are `N₀`, the coordinates `(N₁, -P₀, -P₁)` along `e₀ ∧ e₁`, `e₀ ∧ e₂`, `e₀ ∧ e₃`, and
`2 (P₂ + i P₃) c(e₀) u₀ + 2 (N₂ + i N₃) c(e₂) u₀`. Since `c(e₀) u₀` and `c(e₂) u₀` are orthonormal
and a self-dual two-vector has squared norm twice the sum of the squares of these coordinates, the
outputs carry the norms of `N` and `P`
(`sq_add_norm_sq_div_two_add_norm_sq_div_four_flatDeformation_familyNormalModel`):

`|d₀*|² + |F'⁺|² / 2 + |D'|² / 4 = |N|² + |P|²`.

So, when `W⁺` has rank two and `u₀` is a unit vector, the frame map identifies variations with
families isometrically; on a variation differentiable at `y` the outputs vanish exactly when `N`
and `P` do, and on a normal model their weighted norms equal `|N|² + |P|²`. That the outputs
exhaust `ℝ ⊕ Λ⁺ ⊕ W⁻` when `W⁻` has rank two is not used here.

## Main definitions

* `TauCeti.SeibergWitten.normalModelFrame`, `TauCeti.SeibergWitten.normalModelFrameCoord`: the
  frame map and its coordinates.
* `TauCeti.SeibergWitten.normalModelFrameEquiv`: the frame map as a linear equivalence when `W⁺`
  has rank two.
* `TauCeti.SeibergWitten.normalModelFrameFamily`: the family of a variation.

## Main results

* `TauCeti.SeibergWitten.sum_sq_add_norm_sq_div_four_normalModelFrame`: the frame map is an
  isometry for the coefficient metric.
* `TauCeti.SeibergWitten.familyNormalModelConnection_normalModelFrameFamily`,
  `TauCeti.SeibergWitten.familyNormalModelSpinor_normalModelFrameFamily`: every variation is the
  normal model of its family.
* `TauCeti.SeibergWitten.flatDeformation_eq_zero_iff_normalModelFrameFamily`: the kernel at a
  point of the linearized flat limiting equations on every variation.
* `sq_add_norm_sq_div_two_add_norm_sq_div_four_flatDeformation_familyNormalModel` (in
  `TauCeti.SeibergWitten`): the norms of the outputs on a normal model.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The pointwise frame map -/

section Frame

variable [Fact (finrank ℝ V = 4)]

variable (e) in
/-- The **frame map of the normal model** at a unit canonical spinor `u₀`: the pair `(ξ, η)` of
vectors of `ℝ⁴` goes to the value at the origin of the normal model of the constant family
`(ξ, η)`, that is the one-form `η₀ e⁰ - η₁ e¹ + ξ₀ e² + ξ₁ e³` and the positive spinor
`2 (ξ₂ + i ξ₃) u₀ + 2 (η₂ + i η₃) β₀`, `β₀` the paired spinor. It is the value of the normal model
of any family at a point where the family takes the values `(ξ, η)`
(`familyNormalModel_eq_normalModelFrame`). -/
def normalModelFrame (u₀ : positiveHalfSpinors o ρ) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ]
      (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ where
  toFun p := (familyNormalModelConnection e (fun _ ↦ p.1) (fun _ ↦ p.2) 0,
    familyNormalModelSpinor e u₀ (fun _ ↦ p.1) (fun _ ↦ p.2) 0)
  map_add' p q := Prod.ext
    (congrFun (familyNormalModelConnection_add (fun _ ↦ p.1) (fun _ ↦ q.1) (fun _ ↦ p.2)
      (fun _ ↦ q.2)) 0)
    (congrFun (familyNormalModelSpinor_add u₀ (fun _ ↦ p.1) (fun _ ↦ q.1) (fun _ ↦ p.2)
      (fun _ ↦ q.2)) 0)
  map_smul' c p := by
    refine Prod.ext (ContinuousAlternatingMap.ext fun v ↦ ?_) ?_
    · rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
      simp only [familyNormalModelConnection_apply, Prod.smul_fst, Prod.smul_snd,
        PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk,
        ContinuousAlternatingMap.smul_apply]
      ring
    · simp only [familyNormalModelSpinor_apply, Vortex.sectionValue_apply, Prod.smul_fst,
        Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ofReal_mul,
        RCLike.real_smul_eq_coe_smul (K := ℂ) c]
      module

variable (e) in
/-- The **frame coordinates** of a value `(b', ζ)` of a variation: the pair
`(b'(e₂), b'(e₃), Re ⟪u₀, ζ⟫ / 2, Im ⟪u₀, ζ⟫ / 2)`,
`(b'(e₀), -b'(e₁), Re ⟪β₀, ζ⟫ / 2, Im ⟪β₀, ζ⟫ / 2)` of vectors of `ℝ⁴`, `β₀` the paired spinor. It
inverts the frame map (`normalModelFrameCoord_normalModelFrame`,
`normalModelFrame_normalModelFrameCoord`). -/
def normalModelFrameCoord (u₀ : positiveHalfSpinors o ρ) :
    (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) where
  toFun q := (!₂[q.1 (fun _ ↦ e 2), q.1 (fun _ ↦ e 3), (⟪u₀, q.2⟫_ℂ).re / 2,
      (⟪u₀, q.2⟫_ℂ).im / 2],
    !₂[q.1 (fun _ ↦ e 0), -q.1 (fun _ ↦ e 1), (⟪pairedSpinor e u₀, q.2⟫_ℂ).re / 2,
      (⟪pairedSpinor e u₀, q.2⟫_ℂ).im / 2])
  map_add' q r := by
    simp only [Prod.fst_add, Prod.snd_add, ContinuousAlternatingMap.add_apply, inner_add_right,
      add_re, add_im, Prod.mk_add_mk]
    congr 1 <;> ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c q := by
    simp only [Prod.smul_fst, Prod.smul_snd, ContinuousAlternatingMap.smul_apply,
      RingHom.id_apply, Prod.smul_mk]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c q.2, inner_smul_right, inner_smul_right]
    congr 1 <;> ext i <;> fin_cases i <;> simp <;> ring

/-- The connection of the frame map on a vector. -/
@[simp]
theorem normalModelFrame_apply_fst_apply (u₀ : positiveHalfSpinors o ρ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (v : V) :
    (normalModelFrame e u₀ p).1 (fun _ ↦ v) =
      p.2 0 * ⟪e 0, v⟫ - p.2 1 * ⟪e 1, v⟫ + p.1 0 * ⟪e 2, v⟫ + p.1 1 * ⟪e 3, v⟫ :=
  familyNormalModelConnection_apply _ _ 0 v

/-- The spinor of the frame map: `2 (ξ₂ + i ξ₃) u₀ + 2 (η₂ + i η₃) β₀`. -/
@[simp]
theorem normalModelFrame_apply_snd (u₀ : positiveHalfSpinors o ρ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (normalModelFrame e u₀ p).2 =
      (2 * ((p.1 2 : ℂ) + p.1 3 * I)) • u₀ +
        (2 * ((p.2 2 : ℂ) + p.2 3 * I)) • pairedSpinor e u₀ := by
  simp only [normalModelFrame, LinearMap.coe_mk, AddHom.coe_mk, familyNormalModelSpinor_apply,
    Vortex.sectionValue_apply]

/-- The frame coordinates of a value of a variation. -/
@[simp]
theorem normalModelFrameCoord_apply (u₀ : positiveHalfSpinors o ρ)
    (q : (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ) :
    normalModelFrameCoord e u₀ q =
      (!₂[q.1 (fun _ ↦ e 2), q.1 (fun _ ↦ e 3), (⟪u₀, q.2⟫_ℂ).re / 2, (⟪u₀, q.2⟫_ℂ).im / 2],
        !₂[q.1 (fun _ ↦ e 0), -q.1 (fun _ ↦ e 1), (⟪pairedSpinor e u₀, q.2⟫_ℂ).re / 2,
          (⟪pairedSpinor e u₀, q.2⟫_ℂ).im / 2]) :=
  (rfl)

end Frame

section Unitary

variable [Fact (finrank ℝ V = 4)] [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)

include hQ h₀ h₂ hρ hu₀

/-- **The frame coordinates invert the frame map**: for a unit canonical spinor `u₀`, the frame
coordinates of the value `normalModelFrame e u₀ (ξ, η)` are `(ξ, η)`. -/
theorem normalModelFrameCoord_normalModelFrame (hu₀₁ : ‖u₀‖ = 1)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    normalModelFrameCoord e u₀ (normalModelFrame e u₀ p) = p := by
  have hon := orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀ hρ hu₀₁
  have hi := orthonormal_iff_ite.1 hon
  have h00 : ⟪u₀, u₀⟫_ℂ = 1 := by simpa using hi 0 0
  have h01 : ⟪u₀, pairedSpinor e u₀⟫_ℂ = 0 := by simpa using hi 0 1
  have h10 : ⟪pairedSpinor e u₀, u₀⟫_ℂ = 0 := by simpa using hi 1 0
  have h11 : ⟪pairedSpinor e u₀, pairedSpinor e u₀⟫_ℂ = 1 := by simpa using hi 1 1
  obtain ⟨ξ, η⟩ := p
  simp only [normalModelFrameCoord_apply, normalModelFrame_apply_fst_apply,
    normalModelFrame_apply_snd, inner_add_right, inner_smul_right, h00, h01, h10, h11,
    e.inner_eq_ite]
  congr 1 <;> ext i <;> fin_cases i <;> simp

/-- **The frame map inverts the frame coordinates**: when `W⁺` has rank two, every value `(b', ζ)`
of a variation is the frame map of its frame coordinates, since `(u₀, β₀)` is then a unitary frame
of `W⁺`. -/
theorem normalModelFrame_normalModelFrameCoord (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) (q : (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ) :
    normalModelFrame e u₀ (normalModelFrameCoord e u₀ q) = q := by
  obtain ⟨β, ζ⟩ := q
  obtain ⟨f, rfl⟩ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).surjective β
  refine Prod.ext (ContinuousAlternatingMap.ext fun v ↦ ?_) ?_
  · rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
    have h := congrArg f (e.sum_repr' (v 0))
    simp only [Fin.sum_univ_four] at h
    simp only [normalModelFrame_apply_fst_apply, normalModelFrameCoord_apply]
    simp [← h, real_inner_comm]
    ring
  · rw [normalModelFrame_apply_snd]
    conv_rhs => rw [← inner_smul_add_inner_smul_pairedSpinor_of_cliffordProjection_apply_eq_self
      hQ h₀ h₂ hu₀ hρ hW hu₀₁ ζ]
    congr 2 <;> simp only [Complex.ext_iff] <;> constructor <;> simp <;> ring

/-- **The frame map is an isometry for the coefficient metric**: the value `(b', ζ)` of the frame
map at `(ξ, η)` has `∑ₖ b'(e_k)² + |ζ|² / 4 = |ξ|² + |η|²`, the coefficient metric of the
gauge-fixing row (`flatDeformationGauge`). -/
theorem sum_sq_add_norm_sq_div_four_normalModelFrame (hu₀₁ : ‖u₀‖ = 1)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    ∑ k, (normalModelFrame e u₀ p).1 (fun _ ↦ e k) ^ 2 + ‖(normalModelFrame e u₀ p).2‖ ^ 2 / 4 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have hon := orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀ hρ hu₀₁
  have h01 : ⟪u₀, pairedSpinor e u₀⟫_ℂ = 0 := by simpa using (orthonormal_iff_ite.1 hon) 0 1
  have h1 : ‖pairedSpinor e u₀‖ = 1 := by rw [norm_pairedSpinor hQ hρ, hu₀₁]
  rw [normalModelFrame_apply_snd, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (by rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]), norm_smul, norm_smul,
    hu₀₁, h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [e.inner_eq_ite, Fin.sum_univ_four, ← sq, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The frame intertwiner of the normal model**: when `W⁺` has rank two, the frame map is a linear
equivalence of `ℝ⁴ × ℝ⁴` with the values `(b', ζ)` of a variation, with inverse the frame
coordinates. -/
def normalModelFrameEquiv (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ]
      (V [⋀^Fin 1]→L[ℝ] ℝ) × positiveHalfSpinors o ρ :=
  LinearEquiv.ofLinearMap (normalModelFrame e u₀) (normalModelFrameCoord e u₀)
    (LinearMap.ext <| normalModelFrame_normalModelFrameCoord hQ h₀ h₂ hρ hu₀ hW hu₀₁)
    (LinearMap.ext <| normalModelFrameCoord_normalModelFrame hQ h₀ h₂ hρ hu₀ hu₀₁)

@[simp]
theorem coe_normalModelFrameEquiv (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) :
    ⇑(normalModelFrameEquiv hQ h₀ h₂ hρ hu₀ hW hu₀₁) = normalModelFrame e u₀ :=
  (rfl)

@[simp]
theorem coe_normalModelFrameEquiv_symm (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) :
    ⇑(normalModelFrameEquiv hQ h₀ h₂ hρ hu₀ hW hu₀₁).symm = normalModelFrameCoord e u₀ :=
  (rfl)

end Unitary

/-! ### Every variation is a normal model -/

section Family

variable [Fact (finrank ℝ V = 4)]

/-- The value at `y` of the normal model of a family `(Ξ, Η)` is the frame map of the values of the
family at the frame coordinates `(w(y), z(y))` of `y`. -/
theorem familyNormalModel_eq_normalModelFrame (u₀ : positiveHalfSpinors o ρ)
    (Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    (familyNormalModelConnection e Ξ Η y, familyNormalModelSpinor e u₀ Ξ Η y) =
      normalModelFrame e u₀ (Ξ (baseCoord e y, normalCoord e y),
        Η (baseCoord e y, normalCoord e y)) := by
  refine Prod.ext (ContinuousAlternatingMap.ext fun v ↦ ?_) ?_
  · rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
    simp
  · simp [familyNormalModelSpinor_apply, normalModelFrame_apply_snd, Vortex.sectionValue_apply]

variable (e) in
/-- The **family of a variation** `(b', ζ)`: at `(w, z)`, the frame coordinates of the value of the
variation at the point of `V` with base coordinate `w` and normal coordinate `z`. Its normal model
is the variation (`familyNormalModelConnection_normalModelFrameFamily`,
`familyNormalModelSpinor_normalModelFrameFamily`). -/
def normalModelFrameFamily (u₀ : positiveHalfSpinors o ρ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ : V → positiveHalfSpinors o ρ) (p : ℂ × ℂ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  normalModelFrameCoord e u₀
    (b' ((baseNormalCoordHomeomorph e).symm p), ζ ((baseNormalCoordHomeomorph e).symm p))

/-- The family of a variation at `p`: the frame coordinates of the value of the variation at the
point of `V` with frame coordinates `p` (`baseNormalCoordHomeomorph_symm_apply`). -/
theorem normalModelFrameFamily_apply (u₀ : positiveHalfSpinors o ρ)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ) (p : ℂ × ℂ) :
    normalModelFrameFamily e u₀ b' ζ p = normalModelFrameCoord e u₀
      (b' ((baseNormalCoordHomeomorph e).symm p), ζ ((baseNormalCoordHomeomorph e).symm p)) :=
  (rfl)

/-- The family of a variation at the frame coordinates of `y` is the frame coordinates of the value
of the variation at `y`. -/
@[simp]
theorem normalModelFrameFamily_baseCoord_normalCoord (u₀ : positiveHalfSpinors o ρ)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ) (y : V) :
    normalModelFrameFamily e u₀ b' ζ (baseCoord e y, normalCoord e y) =
      normalModelFrameCoord e u₀ (b' y, ζ y) := by
  rw [normalModelFrameFamily_apply, ← baseNormalCoordHomeomorph_apply,
    Homeomorph.symm_apply_apply]

/-- The family of a variation is differentiable at the frame coordinates of a point where the
variation is differentiable. -/
theorem differentiableAt_normalModelFrameFamily [FiniteDimensional ℂ W]
    (u₀ : positiveHalfSpinors o ρ)
    {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ζ : V → positiveHalfSpinors o ρ} {y : V}
    (hb : DifferentiableAt ℝ b' y) (hζ : DifferentiableAt ℝ ζ y) :
    DifferentiableAt ℝ (normalModelFrameFamily e u₀ b' ζ) (baseCoord e y, normalCoord e y) := by
  have hL : (baseNormalCoordHomeomorph e).symm = fun p : ℂ × ℂ ↦
      p.1.re • e 0 + p.1.im • e 1 + p.2.re • e 2 + p.2.im • e 3 :=
    funext fun p ↦ baseNormalCoordHomeomorph_symm_apply p.1 p.2
  have hy : (baseNormalCoordHomeomorph e).symm (baseCoord e y, normalCoord e y) = y := by
    rw [← baseNormalCoordHomeomorph_apply, Homeomorph.symm_apply_apply]
  have hLd : DifferentiableAt ℝ (baseNormalCoordHomeomorph e).symm
      (baseCoord e y, normalCoord e y) := by
    rw [hL]
    fun_prop
  -- One-forms are finite-dimensional, so the frame coordinates are a continuous linear map.
  have hC : FiniteDimensional ℝ (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
      (0 : Fin 1)).toLinearEquiv.finiteDimensional
  have hg : DifferentiableAt ℝ (fun y' ↦ (b' y', ζ y')) ((baseNormalCoordHomeomorph e).symm
      (baseCoord e y, normalCoord e y)) := by
    rw [hy]
    exact hb.prodMk hζ
  exact (LinearMap.toContinuousLinearMap (normalModelFrameCoord e u₀)).differentiableAt.comp _
    (hg.comp _ hLd)

end Family

section Realization

variable [Fact (finrank ℝ V = 4)] [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)

include hQ h₀ h₂ hρ hu₀

/-- The values of a variation are the frame map of its family at the frame coordinates. -/
private theorem familyNormalModel_normalModelFrameFamily_apply
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ) (y : V) :
    (familyNormalModelConnection e (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).1)
        (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).2) y,
      familyNormalModelSpinor e u₀ (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).1)
        (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).2) y) = (b' y, ζ y) := by
  rw [familyNormalModel_eq_normalModelFrame, normalModelFrameFamily_baseCoord_normalCoord,
    normalModelFrame_normalModelFrameCoord hQ h₀ h₂ hρ hu₀ hW hu₀₁]

/-- **Every connection variation is the connection of a normal model**: when `W⁺` has rank two, the
connection of the normal model of the family of a variation `(b', ζ)` is `b'`. -/
theorem familyNormalModelConnection_normalModelFrameFamily
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ) :
    familyNormalModelConnection e (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).1)
      (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).2) = b' :=
  funext fun y ↦ congrArg Prod.fst
    (familyNormalModel_normalModelFrameFamily_apply hQ h₀ h₂ hρ hu₀ hW hu₀₁ b' ζ y)

/-- **Every spinor variation is the spinor of a normal model**: when `W⁺` has rank two, the spinor
of the normal model of the family of a variation `(b', ζ)` is `ζ`. -/
theorem familyNormalModelSpinor_normalModelFrameFamily
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ) :
    familyNormalModelSpinor e u₀ (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).1)
      (fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).2) = ζ :=
  funext fun y ↦ congrArg Prod.snd
    (familyNormalModel_normalModelFrameFamily_apply hQ h₀ h₂ hρ hu₀ hW hu₀₁ b' ζ y)

/-- **The family of a normal model is the family itself**: for a unit canonical spinor `u₀`, the
family of the normal model of `(Ξ, Η)` is `(Ξ, Η)`. So a variation is the normal model of exactly
one family. -/
theorem normalModelFrameFamily_familyNormalModel (hu₀₁ : ‖u₀‖ = 1)
    (Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    normalModelFrameFamily e u₀ (familyNormalModelConnection e Ξ Η)
      (familyNormalModelSpinor e u₀ Ξ Η) = fun p ↦ (Ξ p, Η p) := by
  funext p
  obtain ⟨y, rfl⟩ := (baseNormalCoordHomeomorph e).surjective p
  rw [baseNormalCoordHomeomorph_apply, normalModelFrameFamily_baseCoord_normalCoord,
    familyNormalModel_eq_normalModelFrame,
    normalModelFrameCoord_normalModelFrame hQ h₀ h₂ hρ hu₀ hu₀₁]

variable (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
include hkl he

/-- **The kernel of the linearized flat limiting equations at a point, on every variation**: let
`W⁺` have rank two. At the pullback `(b_x, α_x u₀)` of a plane field `x`, the three rows of the
linearized flat limiting equations vanish at `y` on a variation `(b', ζ)` differentiable at `y`
exactly when, for its family `(Ξ, Η)` (`normalModelFrameFamily`), the rows
`L_x Ξ (w, ·) + normalBaseCoupling (D_w Η)` and `L_x* Η (w, ·) + pairedBaseCoupling (D_w Ξ)`
vanish at the frame coordinates `(w, z)` of `y`, `D_w Φ` being the real derivative of the base
slice `Φ (·, z)` at `w`. -/
theorem flatDeformation_eq_zero_iff_normalModelFrameFamily
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {ζ : V → positiveHalfSpinors o ρ} {y : V} (hb : DifferentiableAt ℝ b' y)
    (hζ : DifferentiableAt ℝ ζ y) :
    (flatDeformationGauge e b' (normalModelSpinor e u₀ x 0) ζ y = 0 ∧
        flatDeformationCurvature o ρ hkl b' (normalModelSpinor e u₀ x 0) ζ y = 0 ∧
        flatDeformationDirac e (normalModelConnection e x 0) b' (normalModelSpinor e u₀ x 0) ζ y =
          0) ↔
      Vortex.gaugeFixedOperator x
          (fun z ↦ (normalModelFrameFamily e u₀ b' ζ (baseCoord e y, z)).1) (normalCoord e y) +
          normalBaseCoupling (fderiv ℝ (fun w ↦ (normalModelFrameFamily e u₀ b' ζ
            (w, normalCoord e y)).2) (baseCoord e y)) = 0 ∧
        Vortex.gaugeFixedAdjoint x
          (fun z ↦ (normalModelFrameFamily e u₀ b' ζ (baseCoord e y, z)).2) (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ (normalModelFrameFamily e u₀ b' ζ
            (w, normalCoord e y)).1) (baseCoord e y)) = 0 := by
  have hF := differentiableAt_normalModelFrameFamily (e := e) u₀ hb hζ
  have h := flatDeformation_familyNormalModel_eq_zero_iff hkl he hQ h₀ h₂ hρ hu₀ x hu₀₁
    (Ξ := fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).1)
    (Η := fun p ↦ (normalModelFrameFamily e u₀ b' ζ p).2) (y := y) hF.fst hF.snd
  rwa [familyNormalModelConnection_normalModelFrameFamily hQ h₀ h₂ hρ hu₀ hW hu₀₁,
    familyNormalModelSpinor_normalModelFrameFamily hQ h₀ h₂ hρ hu₀ hW hu₀₁] at h

/-- **The outputs of the normal model carry the norms of its rows**: at the pullback
`(b_x, α_x u₀)` of a plane field `x`, the gauge row `d₀*`, the self-dual curvature row `F'⁺` and the
Dirac row `D'` of the linearized flat limiting equations on the normal model of a family `(Ξ, Η)`
satisfy `|d₀*|² + |F'⁺|² / 2 + |D'|² / 4 = |N|² + |P|²` at `y`, where
`N = L_x Ξ (w, ·) + normalBaseCoupling (D_w Η)` and `P = L_x* Η (w, ·) + pairedBaseCoupling (D_w Ξ)`
at the frame coordinates `(w, z)` of `y`. -/
theorem sq_add_norm_sq_div_two_add_norm_sq_div_four_flatDeformation_familyNormalModel
    (hu₀₁ : ‖u₀‖ = 1) (x : ℂ → EuclideanSpace ℝ (Fin 4)) {Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    {y : V} (hΞ : DifferentiableAt ℝ Ξ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y)) :
    flatDeformationGauge e (familyNormalModelConnection e Ξ Η) (normalModelSpinor e u₀ x 0)
          (familyNormalModelSpinor e u₀ Ξ Η) y ^ 2 +
        ‖flatDeformationCurvature o ρ hkl (familyNormalModelConnection e Ξ Η)
          (normalModelSpinor e u₀ x 0) (familyNormalModelSpinor e u₀ Ξ Η) y‖ ^ 2 / 2 +
        ‖flatDeformationDirac e (normalModelConnection e x 0) (familyNormalModelConnection e Ξ Η)
          (normalModelSpinor e u₀ x 0) (familyNormalModelSpinor e u₀ Ξ Η) y‖ ^ 2 / 4 =
      ‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (baseCoord e y, z)) (normalCoord e y) +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y))‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, normalCoord e y)) (baseCoord e y))‖ ^ 2 := by
  -- `c(e₀) u₀` and `c(e₂) u₀` are orthonormal in `W⁻`.
  have hn (k : Fin 4) : ‖ρ (ι Q (e k)) (u₀ : W)‖ = 1 := by
    rw [norm_map_ι_apply hQ hρ, e.orthonormal.1 k, Submodule.norm_coe, hu₀₁, one_mul]
  have h02 : ⟪ρ (ι Q (e 0)) (u₀ : W), ρ (ι Q (e 2)) (u₀ : W)⟫_ℂ = 0 := by
    rw [inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self hQ
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) hρ hu₀, h₂,
      e.orthonormal.2 (by decide : (0 : Fin 4) ≠ 2), e.orthonormal.2 (by decide : (0 : Fin 4) ≠ 3)]
    simp
  -- Read off the rows of the normal model, then expand the squared norms in the frames.
  rw [o.norm_sq_of_hodgeStar_eq_self hkl he (hodgeStar_flatDeformationCurvature hkl _ _ _ _),
    flatDeformationGauge_familyNormalModel hQ h₀ h₂ hρ hu₀ x hu₀₁ hΞ hΗ,
    inner_flatDeformationCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ x hu₀₁ hΞ hΗ,
    inner_flatDeformationCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ x hu₀₁ hΞ hΗ,
    inner_flatDeformationCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ x hu₀₁ hΞ
      hΗ,
    flatDeformationDirac_familyNormalModel hQ h₀ h₂ hu₀ x hΞ hΗ, sq (‖_ + _‖),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (by rw [inner_smul_left, inner_smul_right, h02, mul_zero, mul_zero]),
    norm_smul, norm_smul, hn, hn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  set N := Vortex.gaugeFixedOperator x (fun z ↦ Ξ (baseCoord e y, z)) (normalCoord e y) +
    normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y))
  set P := Vortex.gaugeFixedAdjoint x (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) +
    pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, normalCoord e y)) (baseCoord e y))
  clear_value N P
  simp [Fin.sum_univ_four, ← sq, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  ring

end Realization

end TauCeti.SeibergWitten
