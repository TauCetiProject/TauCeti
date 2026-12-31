/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.Continuous
public import TauCeti.Analysis.SpecialFunctions.Complex.DetCpowCharacter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Index
public import TauCeti.RepresentationTheory.Continuous.Char.Twist
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.Nonzero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic

/-!
# The discrete series representations `D_n(μ)` of `GL(2, ℝ)`

Let `π_n` be the holomorphic discrete series of `SL(2, ℝ)` on the weighted Bergman space `A²_n` of
the upper half-plane (`TauCeti.holomorphicDiscreteSeries`). It extends to the group `GL(2, ℝ)⁺` of
matrices of positive determinant, with the positive scalars acting trivially, by
`g ↦ π_n((det g) ^ (-1/2) g)` (`TauCeti.gl2PosDiscreteSeries`). For `n ∈ ℕ` and `μ ∈ ℂ` this file
defines the representation

`D_n(μ) = Ind_{GL(2, ℝ)⁺}^{GL(2, ℝ)} (π_n) ⊗ |det| ^ (μ / 2)`

of `GL(2, ℝ)` (`TauCeti.gl2DiscreteSeries`), a twist in the sense of `ContRepresentation.charTwist`.
Since `GL(2, ℝ)⁺` has index two, the space is the sum of two copies of `A²_n`. On the first copy
`g ∈ GL(2, ℝ)⁺` acts by `(det g) ^ (μ / 2)` times the extension of `π_n`, and on the second by
`(det g) ^ (μ / 2)` times the conjugate of this extension by `diag(-1, 1)`, which on `SL(2, ℝ)` is
the antiholomorphic discrete series. The matrix `diag(-1, 1)` exchanges the two copies.

The normalization is such that `D_n(0)` is unitary, `D_n(μ) = D_n(0) ⊗ |det| ^ (μ / 2)`,
and a scalar matrix `a` acts by `sign(a) ^ n |a| ^ μ`, so that the Lie algebra of the centre acts
through `μ`. For `n ≥ 2` these are the discrete series representations of `GL(2, ℝ)` and their
twists; for `n ≤ 1` the space `A²_n` is zero.

## Main definitions

* `TauCeti.gl2PosDiscreteSeries n`: the extension of `π_n` to `GL(2, ℝ)⁺`.
* `TauCeti.gl2DiscreteSeries n μ`: the representation `D_n(μ)` of `GL(2, ℝ)`.

## Main statements

* `TauCeti.gl2DiscreteSeries_add`: `D_n(μ + ν) = D_n(ν) ⊗ |det| ^ (μ / 2)`.
* `TauCeti.gl2DiscreteSeries_scalar`: the central character of `D_n(μ)` is `sign ^ n |·| ^ μ`.
* `TauCeti.continuous_gl2DiscreteSeries_apply`: `D_n(μ)` is strongly continuous.
* `TauCeti.isUnitary_gl2DiscreteSeries_iff`: for `n ≥ 2`, `D_n(μ)` is unitary exactly when
  `re μ = 0`.

Irreducibility, the `SO(2)`-types and square integrability modulo the centre are in
`DiscreteSeries/GL2/Irreducible.lean`, `DiscreteSeries/GL2/KType.lean` and
`DiscreteSeries/GL2/SquareIntegrable.lean`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 399–400 (the representations
  `D_l ⊗ |det| ^ t` of `GL(2, ℝ)`; `D_n(μ)` is the case `l = n - 1`, `t = μ / 2`).
* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open Matrix ContRepresentation
open scoped MatrixGroups

namespace TauCeti

variable {n : ℕ} {μ : ℂ}

/-! ### The extension of `π_n` to `GL(2, ℝ)⁺` -/

/-- The extension of the holomorphic discrete series `π_n` of `SL(2, ℝ)` to `GL(2, ℝ)⁺` on which the
positive scalars act trivially: `g` acts by `π_n((det g) ^ (-1/2) g)`. -/
def gl2PosDiscreteSeries (n : ℕ) : ContRepresentation ℂ GL(2, ℝ)⁺ (discreteSeriesSpace n) :=
  (holomorphicDiscreteSeriesContRepresentation n).restrict GLPos.toSL

/-- The extension of `π_n` to `GL(2, ℝ)⁺` is its pullback along the rescaling
`Matrix.GLPos.toSL`. -/
theorem gl2PosDiscreteSeries_def (n : ℕ) :
    gl2PosDiscreteSeries n =
      (holomorphicDiscreteSeriesContRepresentation n).restrict GLPos.toSL :=
  (rfl)

@[simp]
theorem gl2PosDiscreteSeries_apply (g : GL(2, ℝ)⁺) (u : discreteSeriesSpace n) :
    gl2PosDiscreteSeries n g u = holomorphicDiscreteSeries n (GLPos.toSL g) u :=
  holomorphicDiscreteSeriesContRepresentation_apply _ _

/-- On `SL(2, ℝ)` the extension is `π_n`. -/
theorem gl2PosDiscreteSeries_toGLPos (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    gl2PosDiscreteSeries n (SpecialLinearGroup.toGLPos g) u = holomorphicDiscreteSeries n g u := by
  rw [gl2PosDiscreteSeries_apply, SpecialLinearGroup.toSL_toGLPos]

theorem isUnitary_gl2PosDiscreteSeries : (gl2PosDiscreteSeries n).IsUnitary :=
  isUnitary_holomorphicDiscreteSeriesContRepresentation.restrict _

theorem continuous_gl2PosDiscreteSeries_apply (u : discreteSeriesSpace n) :
    Continuous fun g ↦ gl2PosDiscreteSeries n g u := by
  simp only [gl2PosDiscreteSeries_apply]
  exact (continuous_holomorphicDiscreteSeries_apply u).comp GLPos.continuous_toSL

/-- A nonzero scalar matrix `a` acts on `A²_n` by `sign(a) ^ n`. -/
theorem gl2PosDiscreteSeries_scalar (a : ℝˣ) (u : discreteSeriesSpace n) :
    gl2PosDiscreteSeries n
        ⟨GeneralLinearGroup.scalar (Fin 2) a, GLPos.scalar_mem (by simp) a⟩ u =
      (SignType.sign (a : ℝ) : ℂ) ^ n • u := by
  have ha : GeneralLinearGroup.scalar (Fin 2) a ∈ GL(2, ℝ)⁺ := GLPos.scalar_mem (by simp) a
  have hroot : (((GeneralLinearGroup.scalar (Fin 2) a).det : ℝ) ^ (Fintype.card (Fin 2) : ℝ)⁻¹) =
      |(a : ℝ)| := by
    rw [GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, Fintype.card_fin, ← sq_abs,
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero]
  -- the rescaled matrix is the scalar matrix `sign a`
  have hmat : ((GLPos.toSL ⟨GeneralLinearGroup.scalar (Fin 2) a, ha⟩ : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = (|(a : ℝ)|⁻¹ * a) • 1 := by
    rw [GLPos.toSL_coe_matrix, hroot, GeneralLinearGroup.coe_scalar, scalar_apply,
      ← smul_one_eq_diagonal, smul_smul]
  rw [gl2PosDiscreteSeries_apply]
  rcases a.ne_zero.lt_or_gt with h | h
  · have : GLPos.toSL ⟨GeneralLinearGroup.scalar (Fin 2) a, ha⟩ = -1 := Subtype.ext <| by
      rw [hmat, abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ a.ne_zero, neg_one_smul,
        SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
    rw [this, holomorphicDiscreteSeries_neg_one, sign_neg h]
    simp
  · have : GLPos.toSL ⟨GeneralLinearGroup.scalar (Fin 2) a, ha⟩ = 1 := Subtype.ext <| by
      rw [hmat, abs_of_pos h, inv_mul_cancel₀ a.ne_zero, one_smul, SpecialLinearGroup.coe_one]
    rw [this, map_one, sign_pos h]
    simp

/-! ### The representations `D_n(μ)` -/

/-- The space of `D_n(μ)`: the sum of two copies of `A²_n`, indexed by the cosets of
`GL(2, ℝ)⁺`. -/
abbrev gl2DiscreteSeriesSpace (n : ℕ) : Type :=
  PiLp 2 fun _ : GL (Fin 2) ℝ ⧸ GL(2, ℝ)⁺ ↦ discreteSeriesSpace n

/-- **The representation `D_n(μ)` of `GL(2, ℝ)`**: the representation induced from the extension
`TauCeti.gl2PosDiscreteSeries n` of the holomorphic discrete series to `GL(2, ℝ)⁺`, twisted by
`|det| ^ (μ / 2)`. For `n ≥ 2` and `re μ = 0` it is a discrete series representation of
`GL(2, ℝ)`. -/
def gl2DiscreteSeries (n : ℕ) (μ : ℂ) :
    ContRepresentation ℂ (GL (Fin 2) ℝ) (gl2DiscreteSeriesSpace n) :=
  charTwist (GeneralLinearGroup.normDetCpowCharacter (Fin 2) ℝ (μ / 2)).toMonoidHom
    (induced (gl2PosDiscreteSeries n))

/-- `D_n(μ)` is the twist of the induced representation by the character `|det| ^ (μ / 2)`. -/
theorem gl2DiscreteSeries_def (n : ℕ) (μ : ℂ) :
    gl2DiscreteSeries n μ =
      charTwist (GeneralLinearGroup.normDetCpowCharacter (Fin 2) ℝ (μ / 2)).toMonoidHom
        (induced (gl2PosDiscreteSeries n)) :=
  (rfl)

/-- In `D_n(μ)` the matrix `g` acts by `|det g| ^ (μ / 2)` times the induced action. -/
theorem gl2DiscreteSeries_apply (g : GL (Fin 2) ℝ) (f : gl2DiscreteSeriesSpace n) :
    gl2DiscreteSeries n μ g f =
      ((|g.det.val| : ℝ) : ℂ) ^ (μ / 2) • induced (gl2PosDiscreteSeries n) g f := by
  rw [gl2DiscreteSeries_def, charTwist_apply_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass, GeneralLinearGroup.coe_normDetCpowCharacter_apply, Real.norm_eq_abs]

/-- On `SL(2, ℝ)`, where the determinant is one, `D_n(μ)` is the induced representation. -/
theorem gl2DiscreteSeries_mapGL (g : SL(2, ℝ)) (f : gl2DiscreteSeriesSpace n) :
    gl2DiscreteSeries n μ (SpecialLinearGroup.mapGL ℝ g) f =
      induced (gl2PosDiscreteSeries n) (SpecialLinearGroup.toGLPos g : GL(2, ℝ)⁺) f := by
  rw [gl2DiscreteSeries_apply, SpecialLinearGroup.det_mapGL, SpecialLinearGroup.coe_toGLPos,
    Units.val_one, abs_one, Complex.ofReal_one, Complex.one_cpow, one_smul]

/-- `D_n(0)` is the induced representation. -/
theorem gl2DiscreteSeries_zero (n : ℕ) :
    gl2DiscreteSeries n 0 = induced (gl2PosDiscreteSeries n) :=
  DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun f ↦ by
    rw [gl2DiscreteSeries_apply, zero_div, Complex.cpow_zero, one_smul]

/-- `D_n(μ + ν) = D_n(ν) ⊗ |det| ^ (μ / 2)`. In particular `D_n(μ) = D_n(0) ⊗ |det| ^ (μ / 2)`. -/
theorem gl2DiscreteSeries_add (n : ℕ) (μ ν : ℂ) :
    gl2DiscreteSeries n (μ + ν) =
      charTwist (GeneralLinearGroup.normDetCpowCharacter (Fin 2) ℝ (μ / 2)).toMonoidHom
        (gl2DiscreteSeries n ν) := by
  rw [gl2DiscreteSeries_def, gl2DiscreteSeries_def, charTwist_charTwist, add_div]
  congr 1
  ext g
  simp

/-- The action of `D_n(μ)` in the function model of the induced representation. -/
theorem inducedEval_gl2DiscreteSeries (g a : GL (Fin 2) ℝ) (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) a (gl2DiscreteSeries n μ g f) =
      ((|g.det.val| : ℝ) : ℂ) ^ (μ / 2) • inducedEval (gl2PosDiscreteSeries n) (g⁻¹ * a) f := by
  rw [gl2DiscreteSeries_apply, map_smul, inducedEval_induced]

/-- The value at `1` of `D_n(μ)(J) f`, `J = diag(-1, 1)`, is the value of `f` at `J`: the matrix `J`
exchanges the two components of `D_n(μ)`. -/
theorem inducedEval_one_gl2DiscreteSeries_J (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) 1 (gl2DiscreteSeries n μ UpperHalfPlane.J f) =
      inducedEval (gl2PosDiscreteSeries n) UpperHalfPlane.J f := by
  have hJ : UpperHalfPlane.J⁻¹ * 1 = UpperHalfPlane.J := by
    rw [mul_one, inv_eq_iff_mul_eq_one, ← sq, UpperHalfPlane.J_sq]
  rw [inducedEval_gl2DiscreteSeries, hJ, UpperHalfPlane.det_J]
  simp

/-- **The central character of `D_n(μ)`**: the scalar matrix `a` acts by `sign(a) ^ n |a| ^ μ`. -/
theorem gl2DiscreteSeries_scalar (a : ℝˣ) (f : gl2DiscreteSeriesSpace n) :
    gl2DiscreteSeries n μ (GeneralLinearGroup.scalar (Fin 2) a) f =
      ((SignType.sign (a : ℝ) : ℂ) ^ n * ((|(a : ℝ)| : ℝ) : ℂ) ^ μ) • f := by
  have hdet : ((GeneralLinearGroup.scalar (Fin 2) a).det.val : ℝ) = a * a := by
    rw [GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, Fintype.card_fin, sq]
  have hpow : ((|(a : ℝ) * a| : ℝ) : ℂ) ^ (μ / 2) = ((|(a : ℝ)| : ℝ) : ℂ) ^ μ := by
    rw [abs_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (abs_nonneg _),
      ← Complex.cpow_add _ _ (by simp), add_halves]
  rw [gl2DiscreteSeries_apply, hdet, hpow,
    induced_apply_eq_smul_of_mem_center (gl2PosDiscreteSeries n)
      (k := ⟨_, GLPos.scalar_mem (by simp) a⟩) (scalar_mem_center a)
      (gl2PosDiscreteSeries_scalar a),
    smul_smul, mul_comm]

/-- **Strong continuity of `D_n(μ)`.** -/
theorem continuous_gl2DiscreteSeries_apply (f : gl2DiscreteSeriesSpace n) :
    Continuous fun g ↦ gl2DiscreteSeries n μ g f := by
  rw [gl2DiscreteSeries_def]
  exact continuous_charTwist_apply
    (GeneralLinearGroup.normDetCpowCharacter (Fin 2) ℝ (μ / 2)).continuous
    (continuous_induced_apply GLPos.isOpen continuous_gl2PosDiscreteSeries_apply) f

/-- `D_n(μ)` is unitary when `μ` is imaginary, in particular for `μ = 0`. -/
theorem isUnitary_gl2DiscreteSeries (hμ : μ.re = 0) : (gl2DiscreteSeries n μ).IsUnitary := by
  rw [gl2DiscreteSeries_def]
  exact (isUnitary_induced isUnitary_gl2PosDiscreteSeries).charTwist fun g ↦ by
    rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      GeneralLinearGroup.norm_coe_normDetCpowCharacter_apply, Complex.div_ofNat_re, hμ, zero_div,
      Real.rpow_zero]

/-- The space of `D_n(μ)` is nonzero for `n ≥ 2`. -/
theorem nontrivial_gl2DiscreteSeriesSpace (hn : 2 ≤ n) :
    Nontrivial (gl2DiscreteSeriesSpace n) := by
  have : Nontrivial (discreteSeriesSpace n) := Submodule.nontrivial_iff_ne_bot.2
    (weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot ℂ hn)
  exact (WithLp.equiv 2 (GL (Fin 2) ℝ ⧸ GL(2, ℝ)⁺ → discreteSeriesSpace n)).nontrivial

/-- For `n ≥ 2`, the representation `D_n(μ)` is unitary exactly when `μ` is imaginary. -/
theorem isUnitary_gl2DiscreteSeries_iff (hn : 2 ≤ n) :
    (gl2DiscreteSeries n μ).IsUnitary ↔ μ.re = 0 := by
  refine ⟨fun h ↦ ?_, isUnitary_gl2DiscreteSeries⟩
  have := nontrivial_gl2DiscreteSeriesSpace hn
  have h₀ : (gl2DiscreteSeries n 0).IsUnitary := isUnitary_gl2DiscreteSeries Complex.zero_re
  rw [gl2DiscreteSeries_def] at h h₀
  -- compare the two characters at the scalar matrix `2`, of determinant `4`
  have h2 := norm_eq_of_isUnitary_charTwist h h₀
    (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) two_ne_zero))
  have h4 : ‖(GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) two_ne_zero)).det.val‖ = 4 := by
    rw [GeneralLinearGroup.det_scalar]
    norm_num
  simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    GeneralLinearGroup.norm_coe_normDetCpowCharacter_apply, h4, zero_div, Complex.zero_re,
    Complex.div_ofNat_re] at h2
  have := (Real.rpow_right_inj (by norm_num) (by norm_num)).1 h2
  linarith

end TauCeti
