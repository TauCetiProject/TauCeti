/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Vector-valued cusp limits

This file develops the scalar phase untwisting tools used to construct vector-valued limits at
cusps.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open Complex Filter Function UpperHalfPlane
open scoped Manifold

public noncomputable section

/-- Every unit-modulus scalar is `exp (-2πiβ)` for some phase `β` in the half-open interval
`[0, 1)`. This is the phase range needed by the cusp untwist; uniqueness is not asserted. -/
theorem exists_unit_phase {u : Complex} (hu : norm u = 1) :
    exists beta : Real, 0 <= beta ∧ beta < 1 ∧
      Complex.exp (-(2 * Real.pi * beta) * Complex.I) = u := by
  have hper : Periodic (fun t : Real ↦ Complex.exp (-(2 * Real.pi * t) * Complex.I)) 1 :=
    fun t ↦ by
      dsimp only
      rw [show -(2 * (Real.pi : Complex) * ((t + 1 : Real) : Complex)) * Complex.I =
          -(2 * Real.pi * t) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  obtain ⟨beta, ⟨hbeta0, hbeta1⟩, hbeta⟩ :=
    hper.exists_mem_Ico₀ one_pos (-Complex.arg u / (2 * Real.pi))
  refine ⟨beta, hbeta0, hbeta1, hbeta ▸ ?_⟩
  calc
    Complex.exp (-(2 * Real.pi * ((-Complex.arg u / (2 * Real.pi) : Real) : Complex)) *
        Complex.I) = norm u * Complex.exp (Complex.arg u * Complex.I) := by
          rw [hu]
          push_cast
          field_simp [Real.pi_ne_zero]
    _ = u := Complex.norm_mul_exp_arg_mul_I u

/-- If a periodic scalar twist vanishes at the cusp, undoing a phase of
exponent beta < 1 still tends to zero. The scalar q-expansion supplies one
full unit of decay, while the inverse twist consumes beta. -/
theorem tendsto_zero_of_phase_untwist
    {h beta : Real} (hh : 0 < h) (hbeta : beta < 1)
    {f g : UpperHalfPlane -> Complex}
    (hrel : forall z, f z =
      Complex.exp ((2 * Real.pi * beta / h : Real) *
        (-Complex.I * (z : Complex))) * g z)
    (hgper : Periodic (g.comp UpperHalfPlane.ofComplex) h)
    (hghol : MDiff g) (hgbdd : IsBoundedAtImInfty g)
    (hgzero : IsZeroAtImInfty g) :
    Tendsto f atImInfty (nhds 0) := by
  let a : UpperHalfPlane -> Complex := fun z =>
    Complex.exp ((2 * Real.pi * beta / h : Real) *
      (-Complex.I * (z : Complex)))
  let ebeta : UpperHalfPlane -> Real := fun z =>
    Real.exp ((2 * Real.pi * beta / h) * z.im)
  have hanorm (z : UpperHalfPlane) : norm (a z) = ebeta z := by
    simp [a, ebeta, Complex.norm_exp, mul_re]
  have ha : a =O[atImInfty] ebeta := by
    apply Asymptotics.IsBigO.of_norm_le
    intro z
    rw [hanorm]
  have hg := hgzero.exp_decay_atImInfty hh hgper hghol hgbdd
  have hfg := ha.mul hg
  have hf : f =O[atImInfty] fun z =>
      Real.exp (-(2 * Real.pi * (1 - beta) / h) * z.im) := by
    refine (hfg.congr_left fun z => ?_).congr_right fun z => ?_
    · exact (hrel z).symm
    · simp only [ebeta, ← Real.exp_add]
      congr 1
      ring
  have hc : 0 < 2 * Real.pi * (1 - beta) / h :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr hbeta)) hh
  exact UpperHalfPlane.IsZeroAtImInfty.of_exp_decay ⟨_, hc, hf⟩

/-- A bounded holomorphic scalar with a nontrivial unit phase under a positive
translation tends to zero at the cusp. -/
theorem tendsto_zero_of_quasiperiodic_phase
    {h beta : Real} (hh : 0 < h) (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
    {f : UpperHalfPlane -> Complex}
    (htrans : forall z, f (h +ᵥ z) =
      Complex.exp (-(2 * Real.pi * beta) * Complex.I) * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    Tendsto f atImInfty (nhds 0) := by
  let d : UpperHalfPlane -> Complex := fun z =>
    Complex.exp ((2 * Real.pi * beta / h : Real) *
      (Complex.I * (z : Complex)))
  let g : UpperHalfPlane -> Complex := fun z => d z * f z
  have hdhol : MDiff d := by
    exact Complex.differentiable_exp.mdifferentiable.comp
      (mdifferentiable_const.mul (mdifferentiable_const.mul mdifferentiable_coe))
  have hghol : MDiff g := hdhol.mul hfhol
  have hgtrans : forall z, g (h +ᵥ z) = g z := by
    intro z
    simp only [g, d, htrans z, UpperHalfPlane.coe_vadd]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hh.ne']
    ring
  have hgper : Periodic (g ∘ UpperHalfPlane.ofComplex) h :=
    UpperHalfPlane.periodic_comp_ofComplex hgtrans
  have hdtendsto : Tendsto d atImInfty (nhds 0) := by
    have hc : 0 < 2 * Real.pi * beta / h :=
      div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hbeta0) hh
    have hnorm : (fun z => norm (d z)) = fun z : UpperHalfPlane =>
        Real.exp (-(2 * Real.pi * beta / h) * z.im) := by
      funext z
      simp [d, Complex.norm_exp, mul_re]
    exact UpperHalfPlane.IsZeroAtImInfty.of_exp_decay
      ⟨_, hc, Asymptotics.IsBigO.of_norm_le fun z ↦ (congrFun hnorm z).le⟩
  have hgzero : IsZeroAtImInfty g := by
    exact hdtendsto.zero_mul_isBoundedUnder_le hfbdd.isBoundedUnder_le
  refine tendsto_zero_of_phase_untwist hh hbeta1 (g := g) ?_ hgper hghol
    hgzero.isBoundedAtImInfty hgzero
  intro z
  simp only [g, d, ← mul_assoc, ← Complex.exp_add]
  ring_nf
  simp

end

end TauCetiRoadmap.VectorValuedModularFunctions
