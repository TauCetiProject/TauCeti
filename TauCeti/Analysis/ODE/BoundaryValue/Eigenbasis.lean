/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.ODE.BoundaryValue.Rellich
public import TauCeti.Analysis.ODE.BoundaryValue.Symmetric
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv

/-!
# The eigenbasis of the asymptotic operator of a chord

Let `X` be a finite-dimensional real inner product space with a skew-adjoint invertible operator
`J`, such as `ℂⁿ` with multiplication by `i`, and let `F₀` and `F₁` be subspaces of `X` isotropic
for `ω(u, v) = ⟪J u, v⟫`, such as two Lagrangian subspaces. For a `J`-symmetric coefficient `A`,
the operator

`B = J (d/dt - A) : (w, w') ↦ J (w' - A w)`

from the Sobolev space `TauCeti.PathSobolev.H1 F₀ F₁` of paths on `[0, 1]` with `w 0 ∈ F₀` and
`w 1 ∈ F₁` to `L²((0, 1], X)` is the asymptotic operator of the stationary Floer strip over a
chord from `F₀` to `F₁`, written in a unitary trivialization. This file shows that it is
diagonalizable with real eigenvalues bounded away from `0` when the chord is nondegenerate, and
that for a constant coefficient its eigenvectors are classical solutions of a linear equation.
It is the strip counterpart of
`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul` for loops.

* **Eigenbasis.** Suppose that `w' - A w` is invertible, which for a continuous coefficient is the
  nondegeneracy of the chord (`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_iff`). Then
  `B` is invertible, and its inverse followed by the value map `H1 F₀ F₁ → L²` is a compact
  (Rellich, `TauCeti.PathSobolev.isCompactOperator_valueL`), symmetric
  (`TauCeti.PathSobolev.inner_compLpL_comp_boundaryValueOperator_valueL`) and injective operator
  `K` on `L²`. The spectral theorem for compact self-adjoint operators
  (`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`) gives a Hilbert basis
  of `L²((0, 1], X)` of eigenvectors of `K` with nonzero eigenvalues `μ`. They are the values of
  elements of `H1 F₀ F₁`, which are eigenvectors of `B` with eigenvalues `λ = μ⁻¹`, and
  `|λ| ≥ (‖K‖ + 1)⁻¹`
  (`TauCeti.PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul`).
* **Classical eigenfunctions.** Suppose that `F₀ ∩ F₁ = 0` and `dim F₀ + dim F₁ = dim X`, as for
  two transverse Lagrangian subspaces. If the derivative of an element `x` of `H1 F₀ F₁` is `T`
  applied to its value, for a fixed operator `T`, then the value of `x` is the restriction to
  `(0, 1]` of the solution `e(t) = exp (t T) e(0)` of `e' = T e` on the line, and `e 0 ∈ F₀`,
  `e 1 ∈ F₁` (`TauCeti.PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq`). For the
  eigenvectors of `J d/dt` with `J² = -1` this applies with `T = -λ J`.

The proof of the second point first gives the value of `x` a continuous representative by the
fundamental theorem of calculus for weak derivatives
(`TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral`). The equation `w' = T w`, with
the continuous representative on the right, then has a classical solution with the boundary
conditions (`TauCeti.exists_hasDerivAt_and_mem_of_disjoint`), whose jet is `x` since `d/dt` is
injective on `H1 F₀ F₁`; and on `[0, 1]` it agrees with `exp (t T) e(0)` by uniqueness of solutions
of linear equations.

## Main results

* `TauCeti.PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul`: the
  orthonormal eigenbasis of `J (d/dt - A)` at a nondegenerate chord.
* `TauCeti.PathSobolev.isInvertible_boundaryValueOperator_zero`: `d/dt` is invertible on
  `H1 F₀ F₁` when `F₀ ∩ F₁ = 0` and `dim F₀ + dim F₁ = dim X`.
* `TauCeti.PathSobolev.exists_continuous_and_valueL_ae_eq`: every element of `H1` has a
  continuous representative.
* `TauCeti.PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq`: an element of `H1` whose
  derivative is a fixed operator applied to its value is a classical solution on the line.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the operator `J d/dt` with Lagrangian boundary conditions and its spectrum).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33 (the self-adjoint operators `J (d/dt) + S(t)` with Lagrangian boundary
  conditions).
-/

public section

noncomputable section

open Module.End MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

universe u

namespace TauCeti

namespace PathSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {F₀ F₁ : Submodule ℝ X}

/-- **The orthonormal eigenbasis of the asymptotic operator of a nondegenerate chord.** Let `J` be
skew-adjoint and invertible, let `F₀` and `F₁` be isotropic for `⟪J ·, ·⟫`, let the coefficient
`A` be `J`-symmetric, and let `w ↦ w' - A w` be invertible from `H1 F₀ F₁` onto `L²`. Then
`L²((0, 1], X)` has a Hilbert basis `b` of eigenvectors of `B = J (d/dt - A)`: each `b i` is the
value of some `x i ∈ H1 F₀ F₁` with `B (x i) = λ i • b i`, and the real eigenvalues satisfy
`c ≤ |λ i|` for a constant `c > 0`. -/
theorem exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul [FiniteDimensional ℝ X]
    {J : X →L[ℝ] X} (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {A : Lp (X →L[ℝ] X) ∞ μ₁}
    (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)
    (hA : (boundaryValueOperator F₀ F₁ A).IsInvertible) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Lp X 2 μ₁)) (x : ι → H1 F₀ F₁) (lam : ι → ℝ) (c : ℝ),
      0 < c ∧ ∀ i, valueL F₀ F₁ (x i) = b i ∧ c ≤ |lam i| ∧
        ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) (x i) = lam i • b i := by
  have := FiniteDimensional.completeSpace ℝ X
  set B : H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁ := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)
    with hBdef
  obtain ⟨e, he⟩ := (hJinv.compLpL 2 μ₁).comp hA
  -- `R = B⁻¹`, and `K = R` followed by the value map is compact.
  set R : Lp X 2 μ₁ →L[ℝ] H1 F₀ F₁ := (e.symm : Lp X 2 μ₁ →L[ℝ] H1 F₀ F₁) with hR
  set K : Lp X 2 μ₁ →L[ℝ] Lp X 2 μ₁ := (valueL F₀ F₁).comp R with hK
  have hBR (y : Lp X 2 μ₁) : B (R y) = y := by
    rw [hBdef, ← he, hR]
    exact e.apply_symm_apply y
  have hKc : IsCompactOperator K := isCompactOperator_valueL.comp_clm R
  have hKs : (K : Lp X 2 μ₁ →ₗ[ℝ] Lp X 2 μ₁).IsSymmetric := fun y z ↦ by
    have h := inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm (R y) (R z)
    rw [← hBdef, hBR, hBR] at h
    simpa [hK] using h.symm
  have hKi : LinearMap.ker (K : Lp X 2 μ₁ →ₗ[ℝ] Lp X 2 μ₁) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy ↦ ?_
    rw [← hBR y, show R y = 0 from valueL_injective (by simpa [hK] using hy), map_zero]
  obtain ⟨s, b, nu, hb, hnu0, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hKc hKs hKi
  -- An eigenvector `y` of `K` for `μ ≠ 0` is the value of `μ⁻¹ R y`, an eigenvector of `B` for
  -- `μ⁻¹`, and `|μ| ≤ ‖K‖` since `‖y‖ = 1`.
  refine ⟨s, b, fun i ↦ (nu i)⁻¹ • R i, fun i ↦ (nu i)⁻¹, (‖K‖ + 1)⁻¹, by positivity,
    fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · have h : K i = nu i • (i : Lp X 2 μ₁) := (hev i).apply_eq_smul
    rw [hb, map_smul, show valueL F₀ F₁ (R i) = K i from rfl, h, smul_smul,
      inv_mul_cancel₀ (hnu0 i), one_smul]
  · have h : K i = nu i • (i : Lp X 2 μ₁) := (hev i).apply_eq_smul
    have hn : ‖(i : Lp X 2 μ₁)‖ = 1 := by
      rw [← hb]
      exact b.orthonormal.1 i
    have hle : |nu i| ≤ ‖K‖ := by
      simpa [h, norm_smul, hn] using K.le_opNorm i
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.2 (hnu0 i)) (by linarith)
  · rw [map_smul, hBR, hb]

/-- **The derivative is invertible at transverse boundary conditions.** If `F₀ ∩ F₁ = 0` and
`dim F₀ + dim F₁ = dim X`, the operator `(w, w') ↦ w'` from `H1 F₀ F₁` to `L²((0, 1], X)` is
invertible: the chord of the zero coefficient is nondegenerate. -/
theorem isInvertible_boundaryValueOperator_zero [FiniteDimensional ℝ X] (hF : Disjoint F₀ F₁)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X) :
    (boundaryValueOperator F₀ F₁ (0 : Lp (X →L[ℝ] X) ∞ μ₁)).IsInvertible :=
  isInvertible_boundaryValueOperator (S := fun _ ↦ 0) (Lp.coeFn_zero ..) continuous_const
    (by simpa [dysonSeriesLeft_const, Module.End.one_eq_id, Submodule.map_id] using hF) hdim

/-- A weak derivative on `(0, 1)` for the measure `μ₁` of `(0, 1]` is a weak derivative for
Lebesgue measure: the test functions are supported in `(0, 1)`, where the two measures agree. -/
private theorem hasWeakLineDerivOn_volume_of_restrict {u u' : ℝ → X}
    (h : HasWeakLineDerivOn μ₁ ⟨Ioo 0 1, isOpen_Ioo⟩ u u' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ u u' 1 := by
  obtain ⟨hc, hu, hu', hφ⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  have hloc {g : ℝ → X} (hg : LocallyIntegrableOn g (Ioo 0 1) μ₁) :
      LocallyIntegrableOn g (Ioo 0 1) volume := by
    refine (locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed).2 fun k hk hkc ↦ ?_
    have h' := (locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed).1 hg k hk hkc
    rwa [IntegrableOn, Measure.restrict_restrict hkc.measurableSet,
      inter_eq_left.2 (hk.trans Ioo_subset_Ioc_self)] at h'
  have hsub {g : ℝ → X} (hg : ∀ t ∉ Ioo (0 : ℝ) 1, g t = 0) : ∫ t, g t ∂μ₁ = ∫ t, g t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      hg t fun h ↦ ht (Ioo_subset_Ioc_self h)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hc, hloc hu, hloc hu', fun φ ↦ ?_⟩
  rw [← hsub fun t ht ↦ by
      rw [lineDeriv_of_notMem_tsupport (fun h ↦ ht (φ.tsupport_subset h)) 1, zero_smul],
    ← hsub fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (φ.tsupport_subset h)), zero_smul]]
  exact hφ φ

/-- **Elements of `H1` are continuous.** The value of every element of `H1 F₀ F₁` agrees almost
everywhere on `(0, 1]` with a continuous path: on `(0, 1)` it is a constant plus the primitive of
its derivative, by the fundamental theorem of calculus for weak derivatives, and that primitive
extends continuously to `[0, 1]`, which is then extended constantly to the line. -/
theorem exists_continuous_and_valueL_ae_eq [CompleteSpace X] (x : H1 F₀ F₁) :
    ∃ v : ℝ → X, Continuous v ∧ (valueL F₀ F₁ x : ℝ → X) =ᵐ[μ₁] v := by
  have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc⟩ := (hasWeakLineDerivOn_volume_of_restrict
    (hasWeakLineDerivOn_derivL x)).exists_ae_eq_add_intervalIntegral hmem
  have hint : IntervalIntegrable (derivL F₀ F₁ x : ℝ → X) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((Lp.memLp (derivL F₀ F₁ x)).integrable one_le_two)
  set P : ℝ → X := fun t ↦ c + ∫ s in (1 / 2)..t, (derivL F₀ F₁ x : ℝ → X) s
  have hPc : ContinuousOn P (Icc 0 1) := by
    refine continuousOn_const.add ?_
    have h12 : (1 / 2 : ℝ) ∈ uIcc 0 1 := by
      rw [uIcc_of_le zero_le_one]
      exact Ioo_subset_Icc_self hmem
    have h := intervalIntegral.continuousOn_primitive_interval' hint h12
    rwa [uIcc_of_le zero_le_one] at h
  -- Extend `P` from `[0, 1]` to the line through the retraction `t ↦ max 0 (min t 1)`.
  set q : ℝ → ℝ := fun t ↦ max 0 (min t 1) with hq
  have hqI (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hqt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : q t = t := by
    simp [hq, min_eq_left ht.2, max_eq_right ht.1]
  refine ⟨fun t ↦ P (q t),
    hPc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hqI, ?_⟩
  refine (ae_restrict_congr_set Ioo_ae_eq_Ioc).1 ?_
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht]
  exact congrArg P (hqt (Ioo_subset_Icc_self htI)).symm

/-- At transverse boundary conditions, an element of `H1` whose derivative is a continuous `f` is
the jet of the classical solution of `w' = f` with `w 0 ∈ F₀` and `w 1 ∈ F₁`, since `d/dt` is
injective on `H1 F₀ F₁`. -/
private theorem exists_eq_jetH1_of_derivL_ae_eq [FiniteDimensional ℝ X] (hF : Disjoint F₀ F₁)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X) {x : H1 F₀ F₁}
    {f : ℝ → X} (hf : Continuous f) (hx : (derivL F₀ F₁ x : ℝ → X) =ᵐ[μ₁] f) :
    ∃ w : boundaryPath F₀ F₁, (∀ t, HasDerivAt (w : ℝ → X) (f t) t) ∧ x = jetH1 F₀ F₁ w := by
  have hP0 : Disjoint (F₀.map (↑(dysonSeriesLeft (fun _ ↦ (0 : X →L[ℝ] X)) 1) : X →ₗ[ℝ] X)) F₁ := by
    simpa [dysonSeriesLeft_const, Module.End.one_eq_id, Submodule.map_id] using hF
  obtain ⟨w, hw, hw₀, hw₁⟩ := exists_hasDerivAt_and_mem_of_disjoint continuous_const hP0 hdim hf
  have hwB := mem_boundaryPath_of_hasDerivAt continuous_const hf hw hw₀ hw₁
  refine ⟨⟨w, hwB⟩, fun t ↦ by simpa using hw t,
    (isInvertible_boundaryValueOperator_zero hF hdim).injective ?_⟩
  rw [boundaryValueOperator_jetH1_of_hasDerivAt (w := ⟨w, hwB⟩) (Lp.coeFn_zero ..)
    continuous_const hf hw, boundaryValueOperator_apply, map_zero, zero_apply, sub_zero]
  exact Lp.ext (hx.trans (MemLp.coeFn_toLp _).symm)

/-- **Classical solutions in `H1`.** Let `F₀ ∩ F₁ = 0` with `dim F₀ + dim F₁ = dim X`, as for two
transverse Lagrangian subspaces. If the derivative of an element `x` of `H1 F₀ F₁` is `T` applied
to its value, for a fixed operator `T`, then the value of `x` is the restriction to `(0, 1]` of a
solution `e` of `e' = T e` on the whole line with `e 0 ∈ F₀` and `e 1 ∈ F₁`. -/
theorem exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq [FiniteDimensional ℝ X]
    (hF : Disjoint F₀ F₁)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X) {T : X →L[ℝ] X}
    {x : H1 F₀ F₁} (hx : derivL F₀ F₁ x = T.compLpL 2 μ₁ (valueL F₀ F₁ x)) :
    ∃ e : ℝ → X, (∀ t, HasDerivAt e (T (e t)) t) ∧ e 0 ∈ F₀ ∧ e 1 ∈ F₁ ∧
      (valueL F₀ F₁ x : ℝ → X) =ᵐ[μ₁] e := by
  have := FiniteDimensional.completeSpace ℝ X
  obtain ⟨v, hvc, hxv⟩ := exists_continuous_and_valueL_ae_eq x
  -- The classical solution of `w' = T v` with the boundary conditions has `x` as its jet.
  have hTv : Continuous fun t ↦ T (v t) := T.continuous.comp hvc
  obtain ⟨⟨w, hwB⟩, hw, hxw⟩ := exists_eq_jetH1_of_derivL_ae_eq hF hdim hTv (by
    rw [hx]
    filter_upwards [T.coeFn_compLpL (p := 2) (valueL F₀ F₁ x), hxv] with t h1 h2
    rw [h1, h2])
  -- So `w = v` on `[0, 1]`, and `w' = T w` there.
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t ↦ (hw t).continuousAt
  have hwv : EqOn w v (Icc 0 1) := by
    have hae : w =ᵐ[volume.restrict (Ioo 0 1)] v := by
      refine (ae_restrict_congr_set Ioo_ae_eq_Ioc).2 (hxv.symm.trans ?_).symm
      rw [hxw, valueL_jetH1]
      exact MemLp.coeFn_toLp _
    have h := (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hwc.continuousOn
      hvc.continuousOn).closure hwc hvc
    rwa [closure_Ioo zero_ne_one] at h
  have hwT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt w (T (w t)) (Icc 0 1) t := by
    simpa [hwv ht] using (hw t).hasDerivWithinAt (s := Icc 0 1)
  -- The solution `e(t) = exp (t T) w(0)` on the line agrees with `w` on `[0, 1]`.
  set e : ℝ → X := fun t ↦ dysonSeriesLeft (fun _ ↦ T) t (w 0) with he_def
  have he (t : ℝ) : HasDerivAt e (T (e t)) t :=
    hasDerivAt_dysonSeriesLeft_apply continuous_const (w 0) t
  have hew : EqOn e w (Icc 0 1) :=
    (convex_Icc 0 1).eqOn_of_hasDerivWithinAt_clm_apply continuousOn_const
      (fun t _ ↦ (he t).hasDerivWithinAt) hwT (left_mem_Icc.2 zero_le_one)
      (by simp [he_def])
  refine ⟨e, he, ?_, ?_, ?_⟩
  · rw [hew (left_mem_Icc.2 zero_le_one)]
    exact coe_zero_mem ⟨w, hwB⟩
  · rw [hew (right_mem_Icc.2 zero_le_one)]
    exact coe_one_mem ⟨w, hwB⟩
  · rw [hxw, valueL_jetH1]
    filter_upwards [MemLp.coeFn_toLp (memLp_coe ⟨w, hwB⟩), ae_restrict_mem measurableSet_Ioc]
      with t h1 h2
    rw [h1]
    exact (hew (Ioc_subset_Icc_self h2)).symm

end PathSobolev

end TauCeti
