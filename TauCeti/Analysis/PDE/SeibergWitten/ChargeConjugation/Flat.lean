/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Charge conjugation of the flat Seiberg–Witten equations

Charge conjugation sends a Seiberg–Witten configuration `(A, ψ)` with forcing `η` to
`(conj A, j ψ)` with forcing `-η`, where `j` is a conjugate-linear isometry of the spinors
commuting with Clifford multiplication, such as the quaternionic structure of the spinors of
`Spinᶜ(4)`. The pointwise algebra of the curvature equation is
`TauCeti.Analysis.PDE.SeibergWitten.ChargeConjugation`: `q(j ψ) = -q(ψ)`. This file adds the
differential part, on a flat chart. As in `TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock`,
the imaginary connection form `a = i b` is indexed by a real one-form `b`, with covariant
derivative `∇_v ψ = dψ(v) + i b(v) ψ` (`TauCeti.SeibergWitten.covariantDeriv`) and Dirac operator
`D_b ψ = ∑ₖ c(eₖ) ∇_{eₖ} ψ` (`TauCeti.SeibergWitten.flatDirac`). Conjugating the connection
`d + i b` gives `d - i b`, the connection of the real form `-b`.

**The Dirac intertwining law.** Let `L : W ≃ W'` be a continuous real-linear equivalence with
`L (i w) = -i L w`. Since `L` conjugates the scalar `i`, it carries the connection term
`i b(v) ψ` to `-i b(v) L ψ`, and it commutes with differentiation, so for every field `ψ`

`∇^{-b}_v (L ψ) = L (∇^b_v ψ)`

(`TauCeti.SeibergWitten.covariantDeriv_neg_continuousLinearEquiv_comp`). If moreover `L` commutes
with Clifford multiplication, `L (c(v) w) = c'(v) (L w)`, then

`D_{-b} (L ψ) = L (D_b ψ)`

(`TauCeti.SeibergWitten.flatDirac_neg_continuousLinearEquiv_comp`). A conjugate-linear
isometric equivalence `j` is such an `L`.

**The equations.** In dimension four, for a spinor field `ψ` with values in the positive
half-spinors `W⁺`, write `j ψ` for the field with values in `W'⁺` obtained by charge conjugation
(`CliffordAlgebra.positiveHalfSpinorsConjEquiv`). With the real curvature `F_b = -db` read as a
two-vector, as in `TauCeti.Analysis.PDE.SeibergWitten.FlatLimit`:

* the Dirac equation is preserved: `D_{-b} (j ψ) = j (D_b ψ)`
  (`TauCeti.SeibergWitten.flatDirac_neg_positiveHalfSpinorsConjEquiv`), so
  `D_{-b} (j ψ) = 0` exactly when `D_b ψ = 0`
  (`TauCeti.SeibergWitten.flatDirac_neg_positiveHalfSpinorsConjEquiv_eq_zero_iff`);
* the curvature equation with forcing `η` becomes the one with forcing `-η`:
  `F_b + ⋆F_b = c q(ψ) + η` exactly when `F_{-b} + ⋆F_{-b} = c q(j ψ) - η`, for every real
  constant `c` (`TauCeti.SeibergWitten.add_hodgeStar_neg_eq_smul_quadraticTwoForm_sub_iff`).
  For `c = -1/2` and `η = ω / 8` this is the flat limiting curvature equation.

**The linearization.** The gauge-fixed linearization of the flat equations at `(b, ψ)` has three
rows (`TauCeti.SeibergWitten.flatDeformationGauge`,
`TauCeti.SeibergWitten.flatDeformationCurvature`, `TauCeti.SeibergWitten.flatDeformationDirac`).
Conjugating the base point to `(-b, j ψ)` and the variation `(b', ζ)` to `(-b', j ζ)` multiplies
the gauge row and the curvature row by `-1` and applies `j` to the Dirac row
(`TauCeti.SeibergWitten.flatDeformationGauge_neg_positiveHalfSpinorsConjEquiv`,
`TauCeti.SeibergWitten.flatDeformationCurvature_neg_positiveHalfSpinorsConjEquiv`,
`TauCeti.SeibergWitten.flatDeformationDirac_neg_positiveHalfSpinorsConjEquiv`). So charge
conjugation acts on the domain of the linearization by `(-1) × j` and on its target by
`(-1) × (-1) × j`, intertwining the linearizations at the two configurations; these are the maps
whose action on determinant lines gives the charge-conjugation sign of
`TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign`.

## Main results

* `TauCeti.SeibergWitten.covariantDeriv_neg_continuousLinearEquiv_comp`:
  `∇^{-b}_v (L ψ) = L (∇^b_v ψ)` when `L (i w) = -i L w`.
* `TauCeti.SeibergWitten.flatDirac_neg_continuousLinearEquiv_comp`: `D_{-b} (L ψ) = L (D_b ψ)`
  when moreover `L` commutes with Clifford multiplication.
* `TauCeti.SeibergWitten.flatDirac_neg_positiveHalfSpinorsConjEquiv`:
  `D_{-b} (j ψ) = j (D_b ψ)` for half-spinor fields.
* `TauCeti.SeibergWitten.add_hodgeStar_neg_eq_smul_quadraticTwoForm_sub_iff`: charge conjugation
  carries the curvature equation with forcing `η` to the one with forcing `-η`.
* `TauCeti.SeibergWitten.flatDeformationDirac_neg_positiveHalfSpinorsConjEquiv` and its
  companions: charge conjugation intertwines the gauge-fixed linearizations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace ComplexConjugate

/-! ### The covariant derivative -/

section CovariantDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → W} {x : V}

/-- **Charge conjugation of the covariant derivative.** A real-linear equivalence `L` that
conjugates the scalar `i`, `L (i w) = -i L w`, carries the covariant derivative of the connection
`d + i b` to that of the conjugate connection `d - i b`: `∇^{-b}_v (L ψ) = L (∇^b_v ψ)`. -/
theorem covariantDeriv_neg_continuousLinearEquiv_comp (L : W ≃L[ℝ] W')
    (hL : ∀ w, L (I • w) = -(I • L w)) (v : V) :
    covariantDeriv (-b) (fun y ↦ L (ψ y)) x v = L (covariantDeriv b ψ x v) := by
  have H : fderiv ℝ (fun y ↦ L (ψ y)) x = (L : W →L[ℝ] W').comp (fderiv ℝ ψ x) :=
    L.comp_fderiv
  simp [covariantDeriv_apply, H, hL]

end CovariantDeriv

/-! ### The Dirac operator -/

section Dirac

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : QuadraticForm ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  (ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W')
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → W} {x : V}

/-- **The Dirac intertwining law of charge conjugation.** A real-linear equivalence `L` that
conjugates the scalar `i` and commutes with Clifford multiplication carries the flat Dirac operator
of the connection `d + i b` to that of the conjugate connection: `D_{-b} (L ψ) = L (D_b ψ)`. -/
theorem flatDirac_neg_continuousLinearEquiv_comp (L : W ≃L[ℝ] W')
    (hL : ∀ w, L (I • w) = -(I • L w)) (hLρ : ∀ v w, L (ρ (ι Q v) w) = ρ' (ι Q v) (L w)) :
    flatDirac ρ' (-b) (fun y ↦ L (ψ y)) x = L (flatDirac ρ b ψ x) := by
  simp only [flatDirac_eq_sum _ (stdOrthonormalBasis ℝ V), map_sum, hLρ,
    covariantDeriv_neg_continuousLinearEquiv_comp L hL]

end Dirac

/-! ### The flat Seiberg–Witten equations in dimension four -/

section SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  (ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W')
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → positiveHalfSpinors o ρ} {x : V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-- The real-linear continuous equivalence underlying the conjugate-linear isometry `j`. -/
private def realEquiv : W ≃L[ℝ] W' :=
  j.toLinearEquiv.toAddEquiv.toRealLinearEquiv j.continuous j.symm.continuous

-- `AddEquiv.toRealLinearEquiv` keeps the underlying function, and Mathlib has no lemma saying so.
private theorem realEquiv_apply (w : W) : realEquiv j w = j w :=
  (rfl)

/-- A conjugate-linear map conjugates the scalar `i`. -/
private theorem map_I_smul (w : W) : j (I • w) = -(I • j w) := by
  rw [LinearIsometryEquiv.map_smulₛₗ, conj_I, neg_smul]

/-- **Charge conjugation preserves the Dirac equation**: for a half-spinor field `ψ`, the flat
Dirac operator of the conjugate connection on the conjugate field is `D_{-b} (j ψ) = j (D_b ψ)`. -/
theorem flatDirac_neg_positiveHalfSpinorsConjEquiv :
    flatDirac ρ' (-b) (fun y ↦ (positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y) : W')) x =
      j (flatDirac ρ b (fun y ↦ (ψ y : W)) x) := by
  simpa [realEquiv_apply] using flatDirac_neg_continuousLinearEquiv_comp ρ ρ' (realEquiv j)
    (by simpa [realEquiv_apply] using map_I_smul j) (by simpa [realEquiv_apply] using hj)
    (ψ := fun y ↦ (ψ y : W)) (b := b) (x := x)

/-- A half-spinor field solves the flat Dirac equation for the connection `d + i b` exactly when
its charge conjugate solves it for the conjugate connection `d - i b`. -/
theorem flatDirac_neg_positiveHalfSpinorsConjEquiv_eq_zero_iff :
    flatDirac ρ' (-b) (fun y ↦ (positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y) : W')) x = 0 ↔
      flatDirac ρ b (fun y ↦ (ψ y : W)) x = 0 := by
  rw [flatDirac_neg_positiveHalfSpinorsConjEquiv o ρ ρ' j hj,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- **Charge conjugation of the gauge-fixing row**: conjugating the base spinor and the variation
`(b', ζ)` to `(-b', j ζ)` negates `d₀*(b', ζ) = div b' + Re⟪i ψ, ζ⟫ / 4`. -/
theorem flatDeformationGauge_neg_positiveHalfSpinorsConjEquiv (e : OrthonormalBasis (Fin 4) ℝ V)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDeformationGauge e (-b') (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y))
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ζ y)) y =
      -flatDeformationGauge e b' ψ ζ y := by
  have hinner : ⟪I • j (ψ y : W), j (ζ y : W)⟫_ℂ = conj ⟪-(I • (ψ y : W)), (ζ y : W)⟫_ℂ := by
    rw [← j.toLinearIsometry.inner_map_map_eq_conj]
    simp [map_I_smul j]
  simp only [flatDeformationGauge_def, coe_positiveHalfSpinorsConjEquiv_apply, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib, hinner,
    conj_re, inner_neg_left, neg_re]
  ring

/-- **Charge conjugation of the Dirac row**: conjugating the base point `(b, ψ)` to `(-b, j ψ)`
and the variation `(b', ζ)` to `(-b', j ζ)` applies `j` to the derivative
`∑ₖ c(eₖ) (∇_{eₖ} ζ + i b'(eₖ) ψ)` of the flat Dirac operator. -/
theorem flatDeformationDirac_neg_positiveHalfSpinorsConjEquiv
    (e : OrthonormalBasis (Fin 4) ℝ V) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDeformationDirac e (-b) (-b') (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y))
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ζ y)) y =
      j (flatDeformationDirac e b b' ψ ζ y) := by
  have H : fderiv ℝ (fun y ↦ j (ζ y : W)) y =
      (realEquiv j : W →L[ℝ] W').comp (fderiv ℝ (fun y ↦ (ζ y : W)) y) :=
    (realEquiv j).comp_fderiv
  have hsmul (r : ℝ) (w : W) : j ((I * r) • w) = (I * (-r : ℝ)) • j w := by
    rw [LinearIsometryEquiv.map_smulₛₗ, map_mul, conj_I, conj_ofReal, ofReal_neg]
    ring_nf
  simp only [flatDeformationDirac_def, coe_positiveHalfSpinorsConjEquiv_apply, H,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, realEquiv_apply, map_sum,
    map_add, hj, hsmul, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] (hkl : 2 + 2 = finrank ℝ V)

/-- **Charge conjugation of the curvature equation.** With the real curvature `F_b = -db` read as
a two-vector, `F_b + ⋆F_b = c q(ψ) + η` holds exactly when the conjugate configuration satisfies
the curvature equation with forcing `-η`: `F_{-b} + ⋆F_{-b} = c q(j ψ) - η`. -/
theorem add_hodgeStar_neg_eq_smul_quadraticTwoForm_sub_iff (c : ℝ) (η : ⋀[ℝ]^2 V) :
    (alternatingFormEquiv V 2).symm (-extDeriv (-b) x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (-b) x)) =
      c • (quadraticTwoForm o ρ' hkl (positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ x)) :
        ⋀[ℝ]^2 V) - η ↔
    (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      c • (quadraticTwoForm o ρ hkl (ψ x) : ⋀[ℝ]^2 V) + η := by
  have hd : extDeriv (-b) x = -extDeriv b x := by simpa using extDeriv_smul (x := x) (-1 : ℝ) b
  rw [hd, quadraticTwoForm_positiveHalfSpinorsConjEquiv, Submodule.coe_neg, smul_neg,
    neg_neg, map_neg, map_neg, ← neg_add, ← neg_add', neg_eq_iff_eq_neg]

/-- **Charge conjugation of the curvature row**: conjugating the base spinor and the variation
`(b', ζ)` to `(-b', j ζ)` negates `F' + ⋆F' + q'(ψ, ζ) / 2`, `F' = -db'`. -/
theorem flatDeformationCurvature_neg_positiveHalfSpinorsConjEquiv
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDeformationCurvature o ρ' hkl (-b')
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y))
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ζ y)) y =
      -flatDeformationCurvature o ρ hkl b' ψ ζ y := by
  have hd : extDeriv (-b') y = -extDeriv b' y := by
    simpa using extDeriv_smul (x := y) (-1 : ℝ) b'
  rw [flatDeformationCurvature_def, flatDeformationCurvature_def, hd,
    quadraticTwoFormPolar_positiveHalfSpinorsConjEquiv, Submodule.coe_neg, smul_neg, neg_neg,
    map_neg, map_neg, neg_add, neg_add, neg_neg, neg_neg]

end SeibergWitten

end TauCeti.SeibergWitten
