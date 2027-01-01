/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Data
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Compatibility of characteristic data to higher order

The data of the characteristic Cauchy problem for the compressible Euler equations are a field `Ū₀`
on a piece of the initial slice and a field `Ū_C` on a hypersurface which issues from its edge. For
a solution of class `C^m` up to the edge to exist, the two must fit together to order `m` there.

A *formal solution of order `m`* at a point `(t₀, x)`, with initial data `Ū₀` on a set `S`, is a
field `Φ` of class `C^m` at the point such that

* `Φ (t₀, ·)` and `Ū₀` agree on `S` up to `o(|y - x|^m)`;
* the residual of `Φ` in the Euler equations is `o(|q - (t₀, x)|^j)` for every `j < m`, so that the
  equations hold at the point together with their derivatives of order less than `m`.

The data are *compatible of order `m`* at an edge point `x` if there is a formal solution `Φ` of
order `m` which agrees with `Ū_C` on the hypersurface up to `o(|q - (t₀, x)|^m)`. In other words,
the `m`-jet of `Ū_C` along the hypersurface is the restriction of an `m`-jet which the equations
allow for the initial data. Data are *smoothly compatible* if they are compatible of every order.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsFormalSolution`: formal solutions of order `m`.
* `TauCeti.CompressibleEuler.EquationOfState.IsFormalSolution.fderiv_eq_cauchyJet`: the derivative
  of a formal solution of order at least `1` is the Cauchy jet of the initial data.
* `TauCeti.CompressibleEuler.EquationOfState.IsCompatibleAt`: compatibility at an edge point.
* `TauCeti.CompressibleEuler.EquationOfState.isCompatibleAt_zero_iff`: compatibility of order `0` is
  the equality of the values.
* `TauCeti.CompressibleEuler.EquationOfState.IsCompatibleAt.hasFDerivWithinAt_cauchyJet` and
  `TauCeti.CompressibleEuler.EquationOfState.IsCompatibleAt.cauchyJet_eq`: compatibility of order at
  least `1` determines the derivatives of `Ū_C` along the hypersurface.
* `TauCeti.CompressibleEuler.EquationOfState.isCompatibleAt_one_of_hasFDerivWithinAt` and
  `TauCeti.CompressibleEuler.EquationOfState.isCompatibleAt_one_of_cauchyJet_eq`: conversely, this
  condition gives compatibility of order `1`.
* `TauCeti.CompressibleEuler.EquationOfState.isCompatibleAt_one_iff`: compatibility of order `1` is
  the equality of the values together with the condition on the Cauchy jet, that is, conditions 1
  and 4 in the definition of a characteristic data set.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.isCompatibleAt`: the two traces of a
  solution in a neighbourhood of the point, of class `C^m` there, are compatible of order `m`.
* `TauCeti.CompressibleEuler.EquationOfState.IsCompatible`,
  `TauCeti.CompressibleEuler.EquationOfState.IsSmoothlyCompatible`: compatibility along the edge.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.isCompatible_one`: characteristic
  data sets are compatible of order `1`.

## References

* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem*, arXiv:2305.06308.
-/

public section

open Asymptotics Filter Set Topology

namespace TauCeti.CompressibleEuler

namespace EquationOfState

variable {n : ℕ} {e : EquationOfState} {m k : ℕ} {t₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {S S' : Set (EuclideanSpace ℝ (Fin n))} {C C' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {Ubar Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {UC UC' Φ U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-! ### Formal solutions -/

/-- `e.IsFormalSolution m t₀ S Ū₀ x Φ`: the field `Φ` is a formal solution of order `m` of the Euler
equations at the point `(t₀, x)` with the initial data `Ū₀` on `S`. It is of class `C^m` at the
point, its restriction to the initial slice has the same expansion of order `m` at `x` as `Ū₀`, and
its residual vanishes to order `m - 1`. -/
structure IsFormalSolution (e : EquationOfState) (m : ℕ) (t₀ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- The field is of class `C^m` at the point. -/
  contDiffAt : ContDiffAt ℝ m Φ (t₀, x)
  /-- On the initial slice the field agrees with the data to order `m`. -/
  initial_isLittleO : (fun y ↦ Φ (t₀, y) - Ubar y) =o[𝓝[S] x] fun y ↦ ‖y - x‖ ^ m
  /-- The residual vanishes to every order less than `m`. -/
  residual_isLittleO : ∀ j < m, (fun q ↦ e.residual (Φ q) (fderiv ℝ Φ q)) =o[𝓝 (t₀, x)]
    fun q ↦ ‖q - (t₀, x)‖ ^ j

namespace IsFormalSolution

/-- A formal solution has the value of the initial data at the point. -/
theorem apply_eq (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hx : x ∈ S) : Φ (t₀, x) = Ubar x :=
  eq_of_isLittleO_sub h.initial_isLittleO hx

/-- The equations hold at the point, if the order is at least one. -/
theorem residual_eq_zero (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hm : m ≠ 0) :
    e.residual (Φ (t₀, x)) (fderiv ℝ Φ (t₀, x)) = 0 := by
  have h₀ := isLittleO_pure.1
    ((h.residual_isLittleO 0 (Nat.pos_of_ne_zero hm)).mono (pure_le_nhds _))
  exact h₀

/-- A formal solution of order `m` is one of every smaller order. -/
theorem of_le (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hkm : k ≤ m) :
    e.IsFormalSolution k t₀ S Ubar x Φ where
  contDiffAt := h.contDiffAt.of_le (by exact_mod_cast hkm)
  initial_isLittleO := h.initial_isLittleO.trans_isBigO
    ((isBigO_norm_sub_pow_norm_sub_pow_nhds_of_le x hkm).mono nhdsWithin_le_nhds)
  residual_isLittleO j hj := h.residual_isLittleO j (hj.trans_le hkm)

/-- The set carrying the initial data can be made smaller. -/
theorem mono (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hS : S' ⊆ S) :
    e.IsFormalSolution m t₀ S' Ubar x Φ :=
  { h with initial_isLittleO := h.initial_isLittleO.mono (nhdsWithin_mono _ hS) }

/-- Only the values of the initial data on `S` matter. -/
theorem congr (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hU : EqOn Ubar' Ubar S) :
    e.IsFormalSolution m t₀ S Ubar' x Φ :=
  { h with
    initial_isLittleO := h.initial_isLittleO.congr'
      (eventually_mem_nhdsWithin.mono fun y hy ↦ by simp only [hU hy]) .rfl }

end IsFormalSolution

/-- A classical solution in a neighbourhood of the point, of class `C^m` there, is a formal solution
of order `m` for its own initial data. -/
theorem IsSolution.isFormalSolution {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hU : e.IsSolution D U) (hD : D ∈ 𝓝 (t₀, x)) (hUm : ContDiffAt ℝ m U (t₀, x)) :
    e.IsFormalSolution m t₀ S (fun y ↦ U (t₀, y)) x U where
  contDiffAt := hUm
  initial_isLittleO := by
    simp only [sub_self]
    exact isLittleO_zero _ _
  residual_isLittleO j _ := by
    refine (isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_mem_nhds_iff.2 hD] with q hq
    rw [← fderivWithin_of_mem_nhds hq, hU.residual_eq_zero (mem_of_mem_nhds hq)]

/-! ### Compatibility at an edge point -/

/-- `e.IsCompatibleAt m t₀ S C Ū₀ Ū_C x`: the initial data `Ū₀` on `S` and the data `Ū_C` on `C` are
compatible of order `m` at the point `x`. Some formal solution of order `m` at `(t₀, x)` for the
data `Ū₀` has the same expansion of order `m` along `C` as `Ū_C`. -/
def IsCompatibleAt (e : EquationOfState) (m : ℕ) (t₀ : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (C : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Φ, e.IsFormalSolution m t₀ S Ubar x Φ ∧
    (fun q ↦ Φ q - UC q) =o[𝓝[C] (t₀, x)] fun q ↦ ‖q - (t₀, x)‖ ^ m

/-- The definition of compatibility at a point. -/
theorem isCompatibleAt_iff : e.IsCompatibleAt m t₀ S C Ubar UC x ↔
    ∃ Φ, e.IsFormalSolution m t₀ S Ubar x Φ ∧
      (fun q ↦ Φ q - UC q) =o[𝓝[C] (t₀, x)] fun q ↦ ‖q - (t₀, x)‖ ^ m := .rfl

namespace IsCompatibleAt

/-- Compatibility of order `m` implies compatibility of every smaller order. -/
theorem of_le (h : e.IsCompatibleAt m t₀ S C Ubar UC x) (hkm : k ≤ m) :
    e.IsCompatibleAt k t₀ S C Ubar UC x := by
  obtain ⟨Φ, hΦ, hC⟩ := h
  exact ⟨Φ, hΦ.of_le hkm,
    hC.trans_isBigO ((isBigO_norm_sub_pow_norm_sub_pow_nhds_of_le (t₀, x) hkm).mono
      nhdsWithin_le_nhds)⟩

/-- Compatibility passes to smaller sets. -/
theorem mono (h : e.IsCompatibleAt m t₀ S C Ubar UC x) (hS : S' ⊆ S) (hC : C' ⊆ C) :
    e.IsCompatibleAt m t₀ S' C' Ubar UC x := by
  obtain ⟨Φ, hΦ, hΦC⟩ := h
  exact ⟨Φ, hΦ.mono hS, hΦC.mono (nhdsWithin_mono _ hC)⟩

/-- Compatibility only depends on the values of the data on the sets where they are given. -/
theorem congr (h : e.IsCompatibleAt m t₀ S C Ubar UC x) (hU : EqOn Ubar' Ubar S)
    (hC : EqOn UC' UC C) : e.IsCompatibleAt m t₀ S C Ubar' UC' x := by
  obtain ⟨Φ, hΦ, hΦC⟩ := h
  exact ⟨Φ, hΦ.congr hU, hΦC.congr'
    (eventually_mem_nhdsWithin.mono fun q hq ↦ by simp only [hC hq]) .rfl⟩

/-- Compatible data have the same value at the point. -/
theorem apply_eq (h : e.IsCompatibleAt m t₀ S C Ubar UC x) (hx : x ∈ S) (hxC : (t₀, x) ∈ C) :
    Ubar x = UC (t₀, x) := by
  obtain ⟨Φ, hΦ, hC⟩ := h
  rw [← hΦ.apply_eq hx, eq_of_isLittleO_sub hC hxC]

end IsCompatibleAt

/-- **The traces of a solution are compatible.** A classical solution in a neighbourhood of the
point, of class `C^m` there, has compatible traces of order `m` on the initial slice and on every
set `C`. -/
theorem IsSolution.isCompatibleAt {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hU : e.IsSolution D U) (hD : D ∈ 𝓝 (t₀, x)) (hUm : ContDiffAt ℝ m U (t₀, x)) :
    e.IsCompatibleAt m t₀ S C (fun y ↦ U (t₀, y)) U x := by
  refine ⟨U, hU.isFormalSolution hD hUm, ?_⟩
  simp only [sub_self]
  exact isLittleO_zero _ _

/-- **Compatibility of order `0`** is the equality of the values at the point, for continuous
data. -/
theorem isCompatibleAt_zero_iff (hx : x ∈ S) (hxC : (t₀, x) ∈ C)
    (hUbar : ContinuousWithinAt Ubar S x) (hUC : ContinuousWithinAt UC C (t₀, x)) :
    e.IsCompatibleAt 0 t₀ S C Ubar UC x ↔ Ubar x = UC (t₀, x) := by
  refine ⟨fun h ↦ h.apply_eq hx hxC, fun h ↦ ⟨fun _ ↦ Ubar x, ⟨contDiffAt_const, ?_, ?_⟩, ?_⟩⟩
  · simp only [pow_zero]
    refine (isLittleO_one_iff ℝ).2 ?_
    simpa using (tendsto_const_nhds (x := Ubar x)).sub hUbar.tendsto
  · exact fun j hj ↦ absurd hj j.not_lt_zero
  · simp only [pow_zero, h]
    refine (isLittleO_one_iff ℝ).2 ?_
    simpa using (tendsto_const_nhds (x := UC (t₀, x))).sub hUC.tendsto

/-! ### Compatibility of order one -/

namespace IsFormalSolution

/-- The initial data are differentiable at the point, if the order is at least one. Their derivative
is the spatial part of the derivative of the formal solution. -/
theorem hasFDerivWithinAt_initial (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hm : m ≠ 0)
    (hx : x ∈ S) : HasFDerivWithinAt Ubar
      ((fderiv ℝ Φ (t₀, x)).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) S x := by
  have h₁ := h.of_le (Nat.one_le_iff_ne_zero.2 hm)
  have hd : DifferentiableAt ℝ Φ (t₀, x) := h₁.contDiffAt.differentiableAt (by simp)
  exact hd.hasFDerivAt_slice_snd.hasFDerivWithinAt.congr_of_isLittleO_sub
    (by simpa only [pow_one, isLittleO_norm_right] using h₁.initial_isLittleO)
    (h₁.apply_eq hx).symm

/-- **The first derivative of a formal solution is the Cauchy jet** of the initial data, if the
order is at least one. -/
theorem fderiv_eq_cauchyJet (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hm : m ≠ 0) (hx : x ∈ S)
    (hS : UniqueDiffWithinAt ℝ S x) :
    fderiv ℝ Φ (t₀, x) = e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) := by
  refine (eq_cauchyJet_iff e).2 ⟨?_, fun v ↦ ?_⟩
  · rw [← h.apply_eq hx]
    exact h.residual_eq_zero hm
  · rw [(h.hasFDerivWithinAt_initial hm hx).fderivWithin hS, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]

end IsFormalSolution

/-- The first-order expansion given by the Cauchy jet is a formal solution of order `1`. -/
theorem isFormalSolution_cauchyJet (hmU : ((Ubar x).1, (Ubar x).2.2) ∈ e.domain)
    (hUbar : DifferentiableWithinAt ℝ Ubar S x) :
    e.IsFormalSolution 1 t₀ S Ubar x fun q ↦
      Ubar x + e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) (q - (t₀, x)) where
  contDiffAt := by fun_prop
  initial_isLittleO := by
    have h := (hasFDerivWithinAt_iff_isLittleO.1 hUbar.hasFDerivWithinAt).neg_left.norm_right
    simp only [pow_one]
    refine h.congr_left fun y ↦ ?_
    have hq : (t₀, y) - (t₀, x) = (0, y - x) := by rw [Prod.mk_sub_mk, sub_self]
    rw [hq, cauchyJet_zero_mk]
    abel
  residual_isLittleO j hj := by
    obtain rfl : j = 0 := by omega
    set J := e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) with hJ
    have hd (q : ℝ × EuclideanSpace ℝ (Fin n)) :
        fderiv ℝ (fun q ↦ Ubar x + J (q - (t₀, x))) q = J := by
      rw [fderiv_const_add, fderiv_comp_sub (f := J), J.fderiv]
    simp only [hd, pow_zero]
    refine (isLittleO_one_iff ℝ).2 ?_
    have h₀ : Ubar x + J ((t₀, x) - (t₀, x)) = Ubar x := by rw [sub_self, map_zero, add_zero]
    have ht := (continuousWithinAt_residual (e := e) (s := univ) (q := (t₀, x))
      (V := fun q ↦ Ubar x + J (q - (t₀, x))) (A := fun _ ↦ J) (by fun_prop)
      continuousWithinAt_const (by rwa [h₀])).tendsto
    rwa [nhdsWithin_univ, h₀, hJ, residual_cauchyJet, ← hJ] at ht

variable {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The Cauchy jet is a derivative of the data on `C`.** If the data are compatible at a point of
`C` of order at least one, the Cauchy jet of the initial data is a derivative of `Ū_C` at the point
within `C`. In particular `Ū_C` is differentiable there. -/
theorem IsCompatibleAt.hasFDerivWithinAt_cauchyJet (h : e.IsCompatibleAt m t₀ S C Ubar UC x)
    (hm : m ≠ 0) (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) (hxC : (t₀, x) ∈ C) :
    HasFDerivWithinAt UC (e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x)) C (t₀, x) := by
  obtain ⟨Φ, hΦ, hC⟩ := h.of_le (Nat.one_le_iff_ne_zero.2 hm)
  have hdΦ : DifferentiableAt ℝ Φ (t₀, x) := hΦ.contDiffAt.differentiableAt (by simp)
  rw [← hΦ.fderiv_eq_cauchyJet one_ne_zero hx hS]
  exact hdΦ.hasFDerivAt.hasFDerivWithinAt.congr_of_isLittleO_sub
    (by simpa only [pow_one, isLittleO_norm_right] using hC) (eq_of_isLittleO_sub hC hxC).symm

/-- **Compatibility determines the tangential derivatives.** If the data are compatible of order at
least one at an edge point of the hypersurface `{φ = 0}`, then on the tangent space `ker dφ` the
Cauchy jet of the initial data is the derivative of the data on the hypersurface. -/
theorem IsCompatibleAt.cauchyJet_eq
    (h : e.IsCompatibleAt m t₀ S (characteristicHypersurface t₀ W φ) Ubar UC x) (hm : m ≠ 0)
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W)
    (hxE : x ∈ characteristicEdge t₀ W φ)
    (hd : (fderiv ℝ φ (t₀, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    {w : ℝ × EuclideanSpace ℝ (Fin n)} (hw : fderiv ℝ φ (t₀, x) w = 0) :
    e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) w =
      fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x) w := by
  have hxC := mk_mem_characteristicHypersurface_iff.2 hxE
  have hJ := h.hasFDerivWithinAt_cauchyJet hm hx hS hxC
  exact apply_eq_of_hasFDerivWithinAt_characteristicHypersurface hW hφ hxC hd hJ
    hJ.differentiableWithinAt.hasFDerivWithinAt hw

/-- Data with the same value at the point are compatible of order `1` if the Cauchy jet of the
initial data is a derivative of `Ū_C` at the point within `C`. -/
theorem isCompatibleAt_one_of_hasFDerivWithinAt (hmU : ((Ubar x).1, (Ubar x).2.2) ∈ e.domain)
    (hUbar : DifferentiableWithinAt ℝ Ubar S x) (hval : Ubar x = UC (t₀, x))
    (hJ : HasFDerivWithinAt UC (e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x)) C (t₀, x)) :
    e.IsCompatibleAt 1 t₀ S C Ubar UC x := by
  refine ⟨_, isFormalSolution_cauchyJet hmU hUbar, ?_⟩
  simp only [pow_one]
  refine (hasFDerivWithinAt_iff_isLittleO.1 hJ).neg_left.norm_right.congr_left fun q ↦ ?_
  rw [hval]
  abel

/-- Data with the same value at a point of `{φ = 0}` are compatible of order `1` if on `ker dφ` the
Cauchy jet of the initial data is the derivative of the data on the hypersurface. -/
theorem isCompatibleAt_one_of_cauchyJet_eq (hmU : ((Ubar x).1, (Ubar x).2.2) ∈ e.domain)
    (hUbar : DifferentiableWithinAt ℝ Ubar S x)
    (hUC : DifferentiableWithinAt ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x))
    (hφx : φ (t₀, x) = 0) (hval : Ubar x = UC (t₀, x))
    (hw : ∀ w, fderiv ℝ φ (t₀, x) w = 0 → e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) w =
      fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x) w) :
    e.IsCompatibleAt 1 t₀ S (characteristicHypersurface t₀ W φ) Ubar UC x :=
  isCompatibleAt_one_of_hasFDerivWithinAt hmU hUbar hval
    (hasFDerivWithinAt_characteristicHypersurface_of_apply_eq hUC.hasFDerivWithinAt hφx hw)

/-- **Compatibility of order `1`** at an edge point of the hypersurface `{φ = 0}`: the data have the
same value, and on the tangent space `ker dφ` the Cauchy jet of the initial data is the derivative
of the data on the hypersurface. -/
theorem isCompatibleAt_one_iff (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x)
    (hmU : ((Ubar x).1, (Ubar x).2.2) ∈ e.domain) (hUbar : DifferentiableWithinAt ℝ Ubar S x)
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W) (hxE : x ∈ characteristicEdge t₀ W φ)
    (hd : (fderiv ℝ φ (t₀, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (hUC : DifferentiableWithinAt ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x)) :
    e.IsCompatibleAt 1 t₀ S (characteristicHypersurface t₀ W φ) Ubar UC x ↔
      Ubar x = UC (t₀, x) ∧ ∀ w, fderiv ℝ φ (t₀, x) w = 0 →
        e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) w =
          fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x) w :=
  ⟨fun h ↦ ⟨h.apply_eq hx (mk_mem_characteristicHypersurface_iff.2 hxE),
      fun _ hw ↦ h.cauchyJet_eq one_ne_zero hx hS hW hφ hxE hd hw⟩,
    fun h ↦ isCompatibleAt_one_of_cauchyJet_eq hmU hUbar hUC (mem_characteristicEdge.1 hxE).2
      h.1 h.2⟩

/-! ### Compatibility along the edge -/

variable {W' : Set (ℝ × EuclideanSpace ℝ (Fin n))} {S₀ S₀' : Set (EuclideanSpace ℝ (Fin n))}

/-- The data `Ū₀` on `S₀`, up to the edge, and `Ū_C` on the hypersurface `{φ = 0}` are *compatible
of order `m`* if they are at every point of the edge. -/
def IsCompatible (e : EquationOfState) (m : ℕ) (t₀ : ℝ) (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (S₀ : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop :=
  ∀ x ∈ characteristicEdge t₀ W φ, e.IsCompatibleAt m t₀ (S₀ ∪ characteristicEdge t₀ W φ)
    (characteristicHypersurface t₀ W φ) Ubar UC x

/-- The definition of compatibility along the edge. -/
theorem isCompatible_iff : e.IsCompatible m t₀ W φ S₀ Ubar UC ↔
    ∀ x ∈ characteristicEdge t₀ W φ, e.IsCompatibleAt m t₀ (S₀ ∪ characteristicEdge t₀ W φ)
      (characteristicHypersurface t₀ W φ) Ubar UC x := .rfl

/-- Data are *smoothly compatible* if they are compatible of every order. -/
def IsSmoothlyCompatible (e : EquationOfState) (t₀ : ℝ) (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (S₀ : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop :=
  ∀ m, e.IsCompatible m t₀ W φ S₀ Ubar UC

/-- The definition of smooth compatibility. -/
theorem isSmoothlyCompatible_iff : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC ↔
    ∀ m, e.IsCompatible m t₀ W φ S₀ Ubar UC := .rfl

namespace IsCompatible

/-- Compatibility of order `m` implies compatibility of every smaller order. -/
theorem of_le (h : e.IsCompatible m t₀ W φ S₀ Ubar UC) (hkm : k ≤ m) :
    e.IsCompatible k t₀ W φ S₀ Ubar UC := fun x hx ↦ (h x hx).of_le hkm

/-- Compatibility only depends on the values of the data on the sets where they are given. -/
theorem congr (h : e.IsCompatible m t₀ W φ S₀ Ubar UC)
    (hU : EqOn Ubar' Ubar (S₀ ∪ characteristicEdge t₀ W φ))
    (hC : EqOn UC' UC (characteristicHypersurface t₀ W φ)) :
    e.IsCompatible m t₀ W φ S₀ Ubar' UC' := fun x hx ↦ (h x hx).congr hU hC

/-- Compatible data agree on the edge. -/
theorem eq_on_edge (h : e.IsCompatible m t₀ W φ S₀ Ubar UC) (hx : x ∈ characteristicEdge t₀ W φ) :
    Ubar x = UC (t₀, x) :=
  (h x hx).apply_eq (mem_union_right _ hx) (mk_mem_characteristicHypersurface_iff.2 hx)

/-- Compatibility passes to smaller regions and to smaller sets carrying the initial data. -/
theorem mono (h : e.IsCompatible m t₀ W φ S₀ Ubar UC) (hW : W' ⊆ W) (hS : S₀' ⊆ S₀) :
    e.IsCompatible m t₀ W' φ S₀' Ubar UC := by
  have hE : characteristicEdge t₀ W' φ ⊆ characteristicEdge t₀ W φ := fun x hx ↦
    mem_characteristicEdge.2 ((mem_characteristicEdge.1 hx).imp_left (hW ·))
  exact fun x hx ↦ (h x (hE hx)).mono (union_subset_union hS hE) fun q hq ↦
    mem_characteristicHypersurface.2 ((mem_characteristicHypersurface.1 hq).imp_left (hW ·))

/-- Compatibility is preserved when the hypersurface is restricted to the times `t < T`. -/
theorem inter_lt (h : e.IsCompatible m t₀ W φ S₀ Ubar UC) (T : ℝ) :
    e.IsCompatible m t₀ (W ∩ {p | p.1 < T}) φ S₀ Ubar UC := h.mono inter_subset_left subset_rfl

end IsCompatible

namespace IsSmoothlyCompatible

/-- Smoothly compatible data are compatible of every order. -/
theorem isCompatible (h : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC) (m : ℕ) :
    e.IsCompatible m t₀ W φ S₀ Ubar UC := h m

/-- Smooth compatibility only depends on the values of the data on the sets where they are given. -/
theorem congr (h : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC)
    (hU : EqOn Ubar' Ubar (S₀ ∪ characteristicEdge t₀ W φ))
    (hC : EqOn UC' UC (characteristicHypersurface t₀ W φ)) :
    e.IsSmoothlyCompatible t₀ W φ S₀ Ubar' UC' := fun m ↦ (h.isCompatible m).congr hU hC

/-- Smoothly compatible data agree on the edge. -/
theorem eq_on_edge (h : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) : Ubar x = UC (t₀, x) := (h.isCompatible 0).eq_on_edge hx

/-- Smooth compatibility passes to smaller regions and to smaller sets carrying the initial data. -/
theorem mono (h : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC) (hW : W' ⊆ W) (hS : S₀' ⊆ S₀) :
    e.IsSmoothlyCompatible t₀ W' φ S₀' Ubar UC := fun m ↦ (h.isCompatible m).mono hW hS

/-- Smooth compatibility is preserved when the hypersurface is restricted to the times `t < T`. -/
theorem inter_lt (h : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC) (T : ℝ) :
    e.IsSmoothlyCompatible t₀ (W ∩ {p | p.1 < T}) φ S₀ Ubar UC :=
  h.mono inter_subset_left subset_rfl

end IsSmoothlyCompatible

/-- **Characteristic data sets are compatible of order `1`.** -/
theorem IsCharacteristicData.isCompatible_one {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) : e.IsCompatible 1 t₀ W φ S₀ Ubar UC :=
  fun x hx ↦ isCompatibleAt_one_of_cauchyJet_eq (h.mem_domain_initial_union_edge (.inr hx))
    (h.contDiffOn_initial.differentiableOn one_ne_zero x (.inr hx))
    (h.contDiffOn_char.differentiableOn one_ne_zero _
      (mk_mem_characteristicHypersurface_iff.2 hx))
    (mem_characteristicEdge.1 hx).2 (h.eq_on_edge x hx) (h.cauchyJet_eq x hx)

/-- The traces of a classical solution in a neighbourhood of the edge, of class `C^∞` at the points
of the edge, are smoothly compatible. -/
theorem IsSolution.isSmoothlyCompatible {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hU : e.IsSolution D U) (hD : ∀ x ∈ characteristicEdge t₀ W φ, D ∈ 𝓝 (t₀, x))
    (hUm : ∀ x ∈ characteristicEdge t₀ W φ, ∀ m : ℕ, ContDiffAt ℝ m U (t₀, x)) :
    e.IsSmoothlyCompatible t₀ W φ S₀ (fun y ↦ U (t₀, y)) U :=
  fun m x hx ↦ hU.isCompatibleAt (hD x hx) (hUm x hx m)

/-- **Equal constant states are smoothly compatible.** -/
theorem isSmoothlyCompatible_const {U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U₀.1, U₀.2.2) ∈ e.domain) :
    e.IsSmoothlyCompatible t₀ W φ S₀ (fun _ ↦ U₀) fun _ ↦ U₀ :=
  (isSolution_const (D := univ) uniqueDiffOn_univ U₀.2.1 hU).isSmoothlyCompatible
    (fun _ _ ↦ univ_mem) fun _ _ _ ↦ contDiffAt_const

end EquationOfState

end TauCeti.CompressibleEuler
