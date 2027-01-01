/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Data
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SMulRight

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
* `TauCeti.CompressibleEuler.EquationOfState.IsCompatibleAt`: compatibility at an edge point.
* `TauCeti.CompressibleEuler.EquationOfState.isCompatibleAt_zero_iff`: compatibility of order `0` is
  the equality of the values.
* `TauCeti.CompressibleEuler.EquationOfState.isCompatibleAt_one_iff`: compatibility of order `1` is
  the condition on the Cauchy jet in the definition of a characteristic data set.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.isCompatibleAt`: the two traces of a
  solution of class `C^m` are compatible of order `m`.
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

/-- Smaller powers of the distance are larger near the point. -/
private theorem isBigO_norm_sub_pow {E : Type*} [NormedAddCommGroup E] (p : E) (hkm : k ≤ m) :
    (fun q ↦ ‖q - p‖ ^ m) =O[𝓝 p] fun q ↦ ‖q - p‖ ^ k := by
  have h : ∀ᶠ q in 𝓝 p, ‖q - p‖ ≤ 1 := by
    have hc : Tendsto (fun q ↦ ‖q - p‖) (𝓝 p) (𝓝 0) := tendsto_norm_sub_self p
    exact (hc.eventually_lt_const one_pos).mono fun _ hq ↦ hq.le
  refine .of_bound 1 (h.mono fun q hq ↦ ?_)
  rw [one_mul, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq hkm

/-- Two fields with the same expansion at a point of the set have the same value there. -/
private theorem eq_of_sub_isLittleO {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Set E} {p : E} {f g : E → F} (h : (fun q ↦ f q - g q) =o[𝓝[s] p] fun q ↦ ‖q - p‖ ^ m)
    (hp : p ∈ s) : f p = g p :=
  sub_eq_zero.1 ((isLittleO_pure (f'' := fun q ↦ f q - g q)).1 (h.mono (pure_le_nhdsWithin hp)))

namespace IsFormalSolution

/-- A formal solution has the value of the initial data at the point. -/
theorem apply_eq (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hx : x ∈ S) : Φ (t₀, x) = Ubar x :=
  eq_of_sub_isLittleO h.initial_isLittleO hx

/-- The equations hold at the point, if the order is at least one. -/
theorem residual_eq_zero (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hm : m ≠ 0) :
    e.residual (Φ (t₀, x)) (fderiv ℝ Φ (t₀, x)) = 0 :=
  (isLittleO_pure (f'' := fun q ↦ e.residual (Φ q) (fderiv ℝ Φ q))).1
    ((h.residual_isLittleO 0 (Nat.pos_of_ne_zero hm)).mono (pure_le_nhds _))

/-- A formal solution of order `m` is one of every smaller order. -/
theorem of_le (h : e.IsFormalSolution m t₀ S Ubar x Φ) (hkm : k ≤ m) :
    e.IsFormalSolution k t₀ S Ubar x Φ where
  contDiffAt := h.contDiffAt.of_le (by exact_mod_cast hkm)
  initial_isLittleO := h.initial_isLittleO.trans_isBigO
    ((isBigO_norm_sub_pow x hkm).mono nhdsWithin_le_nhds)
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
    hC.trans_isBigO ((isBigO_norm_sub_pow (t₀, x) hkm).mono nhdsWithin_le_nhds)⟩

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
  rw [← hΦ.apply_eq hx, eq_of_sub_isLittleO hC hxC]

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

/-- A map with the same first-order expansion as a differentiable map has the same derivative. -/
private theorem hasFDerivWithinAt_of_sub_isLittleO {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {p : E} {f g : E → F}
    {A : E →L[ℝ] F} (hf : HasFDerivWithinAt f A s p)
    (h : (fun q ↦ f q - g q) =o[𝓝[s] p] fun q ↦ ‖q - p‖ ^ 1) (hp : p ∈ s) :
    HasFDerivWithinAt g A s p := by
  have hfg := eq_of_sub_isLittleO h hp
  simp only [pow_one] at h
  rw [hasFDerivWithinAt_iff_isLittleO] at hf ⊢
  refine (hf.sub h.of_norm_right).congr_left fun q ↦ ?_
  rw [hfg]
  abel

/-- For a fixed derivative, the residual is a continuous function of the admissible state. -/
private theorem continuousAt_residual {U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U₀.1, U₀.2.2) ∈ e.domain)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    ContinuousAt (fun V ↦ e.residual V A) U₀ := by
  have hz : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ (V.1, V.2.2)) U₀ := by
    fun_prop
  have hP : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      e.densityDerivative (V.1, V.2.2)) U₀ :=
    ContinuousAt.comp (g := e.densityDerivative)
      (e.contDiffOn_densityDerivative.continuousOn.continuousAt (e.isOpen_domain.mem_nhds hU)) hz
  have hS : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      e.entropyDerivative (V.1, V.2.2)) U₀ :=
    ContinuousAt.comp (g := e.entropyDerivative)
      (e.contDiffOn_entropyDerivative.continuousOn.continuousAt (e.isOpen_domain.mem_nhds hU)) hz
  have hρ : U₀.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hfst : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ V.1) U₀ :=
    continuousAt_fst
  have hA : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ A (1, V.2.1)) U₀ := by
    fun_prop
  simp only [residual_apply, pressureVariation_def]
  refine (hA.fst.add (hfst.mul continuousAt_const)).prodMk
    ((hA.snd.fst.add (tendsto_finsetSum _ fun i _ ↦ ?_)).prodMk hA.snd.snd)
  exact (((hP.mul continuousAt_const).add (hS.mul continuousAt_const)).div hfst hρ).smul
    continuousAt_const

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
    have hc : ContinuousAt (fun q ↦ Ubar x + J (q - (t₀, x))) (t₀, x) := by fun_prop
    have h₀ : Ubar x + J ((t₀, x) - (t₀, x)) = Ubar x := by rw [sub_self, map_zero, add_zero]
    have h := ContinuousAt.comp (g := fun V ↦ e.residual V J) (by
      rw [h₀]
      exact continuousAt_residual hmU J) hc
    have ht := h.tendsto
    rwa [Function.comp_apply, h₀, hJ, residual_cauchyJet, ← hJ] at ht

variable {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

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
          fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x) w := by
  have hxC := mk_mem_characteristicHypersurface_iff.2 hxE
  constructor
  · intro h
    refine ⟨h.apply_eq hx hxC, fun w hw ↦ ?_⟩
    obtain ⟨Φ, hΦ, hC⟩ := h
    have hdΦ : DifferentiableAt ℝ Φ (t₀, x) := hΦ.contDiffAt.differentiableAt (by simp)
    -- The derivative of `Φ` is the Cauchy jet of the initial data.
    have hslice := hasFDerivWithinAt_of_sub_isLittleO
      hdΦ.hasFDerivAt_slice_snd.hasFDerivWithinAt hΦ.initial_isLittleO hx
    have hjet : fderiv ℝ Φ (t₀, x) = e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x) := by
      refine (eq_cauchyJet_iff e).2 ⟨?_, fun v ↦ ?_⟩
      · rw [← hΦ.apply_eq hx]
        exact hΦ.residual_eq_zero one_ne_zero
      · rw [hslice.fderivWithin hS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [← hjet]
    exact apply_eq_of_hasFDerivWithinAt_characteristicHypersurface hW hφ hxC hd
      (hasFDerivWithinAt_of_sub_isLittleO hdΦ.hasFDerivAt.hasFDerivWithinAt hC hxC)
      hUC.hasFDerivWithinAt hw
  · rintro ⟨hval, hw⟩
    refine ⟨_, isFormalSolution_cauchyJet hmU hUbar, ?_⟩
    set J := e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar S x)
    set B := fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x)
    -- The two derivatives differ by a multiple of `dφ`, which vanishes to first order on `C`.
    obtain ⟨Y, hY⟩ := ContinuousLinearMap.exists_eq_smulRight (ζ := fderiv ℝ φ (t₀, x))
      (A := J - B) fun w h ↦ by rw [sub_apply, hw w h, sub_self]
    have hxE' := mem_characteristicEdge.1 hxE
    have hdφ : HasFDerivWithinAt φ (fderiv ℝ φ (t₀, x)) (characteristicHypersurface t₀ W φ)
        (t₀, x) := ((hφ.contDiffAt (hW.mem_nhds hxE'.1)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hphase := (hasFDerivWithinAt_iff_isLittleO.1 hdφ).neg_left
    have hlin : (fun q ↦ (J - B) (q - (t₀, x))) =o[𝓝[characteristicHypersurface t₀ W φ] (t₀, x)]
        fun q ↦ q - (t₀, x) := by
      refine ((ContinuousLinearMap.toSpanSingleton ℝ Y).isBigO_comp _ _).trans_isLittleO
        hphase |>.congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [hY, (mem_characteristicHypersurface.1 hq).2.2, hxE'.2]
      simp
    simp only [pow_one]
    refine ((hlin.sub (hasFDerivWithinAt_iff_isLittleO.1
      hUC.hasFDerivWithinAt)).norm_right).congr_left fun q ↦ ?_
    rw [hval, sub_apply]
    abel

/-! ### Compatibility along the edge -/

variable {S₀ : Set (EuclideanSpace ℝ (Fin n))}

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

/-- Compatibility is preserved when the hypersurface is restricted to the times `t < T`. -/
theorem inter_lt (h : e.IsCompatible m t₀ W φ S₀ Ubar UC) (T : ℝ) :
    e.IsCompatible m t₀ (W ∩ {p | p.1 < T}) φ S₀ Ubar UC := by
  have hE : characteristicEdge t₀ (W ∩ {p | p.1 < T}) φ ⊆ characteristicEdge t₀ W φ :=
    characteristicEdge_inter.subset.trans inter_subset_left
  exact fun x hx ↦ (h x (hE hx)).mono (union_subset_union_right _ hE)
    (characteristicHypersurface_inter.subset.trans inter_subset_left)

end IsCompatible

/-- Smooth compatibility is preserved when the hypersurface is restricted to the times `t < T`. -/
theorem IsSmoothlyCompatible.inter_lt (h : e.IsSmoothlyCompatible t₀ W φ S₀ Ubar UC) (T : ℝ) :
    e.IsSmoothlyCompatible t₀ (W ∩ {p | p.1 < T}) φ S₀ Ubar UC := fun m ↦ (h m).inter_lt T

/-- **Characteristic data sets are compatible of order `1`.** -/
theorem IsCharacteristicData.isCompatible_one {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) : e.IsCompatible 1 t₀ W φ S₀ Ubar UC :=
  fun x hx ↦ (isCompatibleAt_one_iff (mem_union_right S₀ hx)
    (h.uniqueDiffOn_initial x (.inr hx))
    (h.mem_domain_initial_union_edge (.inr hx))
    (h.contDiffOn_initial.differentiableOn one_ne_zero x (.inr hx)) h.isOpen_region
    h.contDiffOn_phase hx (h.fderiv_comp_inr_ne_zero hx)
    (h.contDiffOn_char.differentiableOn one_ne_zero _
      (mk_mem_characteristicHypersurface_iff.2 hx))).2 ⟨h.eq_on_edge x hx, h.cauchyJet_eq x hx⟩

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
