/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.ODE.EnergyEstimate.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Coordinates
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.L2Space

/-!
# The cokernel of the trajectory operator

Let `A` be an essentially bounded family of operators on a real inner product space `E`, and let

`D_A u = u' + A u : W^{1,2}(ℝ, E) → L²(ℝ, E)`

be its trajectory operator (`TauCeti.WeakDerivStep.trajectoryOperator`, for an `L∞` class of `A`).
This file identifies the orthogonal complement of the range of `D_A` with the kernel of the formal
adjoint `-d/ds + A†`, where `A†` is the pointwise adjoint of `A`.

A path `v` orthogonal to the range pairs to zero with `D_A (φ • e)` for every test function `φ` and
every vector `e`. This says that `v` has weak derivative `A† v`, so `v` lies in `W^{1,2}(ℝ, E)` and
solves the formal adjoint equation `-v' + A† v = 0`: it is in the kernel of `D_{-A†}`. This
inclusion needs neither finite dimensionality of `E` nor any further hypothesis on `A`, and is
stated in that generality, for any essentially bounded `B` with `B = A†` almost everywhere
(`TauCeti.WeakDerivStep.exists_ae_eq_adjoint` provides one). Conversely, when `E` is finite
dimensional, density of test functions in `W^{1,2}(ℝ, E)` shows that every element of the kernel of
`D_{-A†}` is orthogonal to the range of `D_A`.

When the range of `D_A` is closed, its cokernel is the orthogonal complement of the range, so the
index of `D_A` is `dim ker D_A - dim ker D_{-A†}`. For symmetric `A` it reads
`dim ker D_A - dim ker D_{-A}`. The file `TauCeti.Analysis.ODE.EnergyEstimate.Lyapunov` uses this
to prove that `D_A` is Fredholm when the limits of `A` at `±∞` are hyperbolic.

## Main declarations

* `TauCeti.WeakDerivStep.hasWeakLineDerivOn_of_mem_orthogonal_range_trajectoryOperator`: a path
  orthogonal to the range of `D_A` has weak derivative `A† v`.
* `TauCeti.WeakDerivStep.orthogonal_range_trajectoryOperator_le_map_ker`: such a path is the value
  of an element of the kernel of `D_{-A†}`.
* `TauCeti.WeakDerivStep.map_ker_le_orthogonal_range_trajectoryOperator` and
  `TauCeti.WeakDerivStep.orthogonal_range_trajectoryOperator_eq_map_ker`: the values of the kernel
  of `D_{-A†}` are exactly the orthogonal complement of the range of `D_A`.
* `TauCeti.WeakDerivStep.orthogonalRangeTrajectoryOperatorEquivKer`: for a pointwise adjoint `B`
  of the coefficient, the orthogonal complement of the range of `D_A` is linearly equivalent to the
  kernel of `D_{-B}`.
* `TauCeti.WeakDerivStep.index_trajectoryOperator_of_isClosed_range`: whenever the range of `D_A`
  is closed, its index is `dim ker D_A - dim ker D_{-A†}`.
* `TauCeti.WeakDerivStep.surjective_trajectoryOperator_iff_ker_neg_eq_bot`: when the range of
  `D_A` is closed, `D_A` is onto exactly when the kernel of `D_{-A†}` vanishes.
* `TauCeti.WeakDerivStep.surjective_trajectoryOperator`: for a `C¹` symmetric family with a uniform
  spectral gap `α` and `|⟪v, A' v⟫| ≤ β ‖v‖²`, `β < α²`, the operator `D_A` is onto.
* `TauCeti.WeakDerivStep.exists_ae_eq_adjoint`: the pointwise adjoint of an essentially bounded
  family has an `L∞` class.
* `TauCeti.WeakDerivStep.exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint`: such a class `BL`, with
  `-BL` an `L∞` class of the coefficient `-A†` of `D_{-A†}`.
* `TauCeti.WeakDerivStep.exists_hasDerivAt_adjoint_of_mem_orthogonal_range_trajectoryOperator`: for
  a continuous family, a path orthogonal to the range of `D_A` is almost everywhere a classical
  solution of the adjoint equation `w' = A† w`.
* `TauCeti.WeakDerivStep.exists_hasDerivAt_ne_zero_of_mem_orthogonal_range_trajectoryOperator`:
  for a continuous family of self-adjoint operators, a nonzero path orthogonal to the range of
  `D_A` is almost everywhere a classical solution of `u' = A u` vanishing at no time.
* `TauCeti.WeakDerivStep.integral_inner_eq_zero_of_forall_ae_eq`: a continuous compactly supported
  path whose `L²` class is orthogonal to `v` pairs to zero with any representative of `v`.
* `TauCeti.WeakDerivStep.squareIntegrableSolutions_neg_adjoint_eq_bot_of_surjective`: when `D_A`
  is onto, the adjoint equation `w' = A† w` has no nonzero square-integrable solution.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Appendix A.1 (the cokernel of a first-order operator through its formal adjoint).
* M. Schwarz, *Morse Homology*, Chapter 2 (the Fredholm property of linearized trajectory
  operators).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology InnerProductSpace Distributions

namespace TauCeti.WeakDerivStep

section Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pairing `v` with `D_A (φ • e)` for a test function `φ` and a vector `e` gives the pairing of
`e` with `∫ φ' v + ∫ φ B v`, when `B` is almost everywhere the adjoint of `A`. Both directions of
the identification of the cokernel of `D_A` with the kernel of `D_{-B}` are read off from it. -/
private theorem inner_trajectoryOperator_smulRightW1pL
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s))
    (v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) (e : E)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ⟪trajectoryOperator (p := 2) AL (smulRightW1pL e (W1p.ofTestFunctionₗ volume ⊤ 2 φ)), v⟫_ℝ =
      ⟪e, (∫ s, lineDeriv ℝ (φ : ℝ → ℝ) s 1 • v s) + ∫ s, (φ : ℝ → ℝ) s • BL s (v s)⟫_ℝ := by
  have hi1 := integrable_lineDeriv_smul_of_locallyIntegrableOn
    (Lp.locallyIntegrableOn v (by norm_num)) φ 1
  have hi2 := φ.integrable_smul (f := fun s ↦ BL s (v s))
    ((Lp.locallyIntegrableOn _ (by norm_num)).congr
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := 2) BL v))
  have hψ : ContDiff ℝ 1 fun s ↦ (φ : ℝ → ℝ) s • e :=
    (φ.contDiff.of_le (by exact_mod_cast le_top)).smul contDiff_const
  have hDu := trajectoryOperator_apply_ae_eq_deriv_add AL _
    (prev_smulRightW1pL_ofTestFunctionₗ_ae_eq (p := 2) e φ)
    ((hψ.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    fun s _ ↦ hψ.differentiable one_ne_zero s
  have hvol (g : ℝ → ℝ) : ∫ s, g s = ∫ s, g s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ) := by
    simp
  rw [inner_add_right, ← integral_inner hi1, ← integral_inner hi2,
    ← integral_add (hi1.const_inner e) (hi2.const_inner e), L2.inner_def, hvol]
  refine integral_congr_ae ?_
  filter_upwards [hDu, hadj] with s hs hadjs
  have hφd : DifferentiableAt ℝ (φ : ℝ → ℝ) s := φ.contDiff.differentiable (by simp) s
  rw [hs, deriv_smul_const hφd, lineDeriv_one, hadjs]
  simp only [map_smul, inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_right]

/-- An element `z` of `W^{1,2}(ℝ, E)` lies in the kernel of `D_{-B}` exactly when its value `v`
has weak derivative `B v`. -/
private theorem trajectoryOperator_neg_eq_zero_iff
    (BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (z : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectoryOperator (-BL) z = 0 ↔ HasWeakLineDerivOn volume ⊤
      (prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) z
        : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (fun s ↦ BL s
        (prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) z s))
      1 := by
  rw [trajectoryOperator_eq_iff_hasWeakLineDerivOn]
  refine ⟨fun h ↦ h.congr_ae_deriv ?_, fun h ↦ h.congr_ae_deriv ?_⟩ <;>
  · filter_upwards [Lp.coeFn_zero E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      Lp.coeFn_neg BL] with s h0 hneg
    rw [h0, hneg]
    simp

/-- **A path orthogonal to the range solves the adjoint equation weakly.** Let `B` be almost
everywhere the pointwise adjoint of the coefficient of the trajectory operator `D_A u = u' + A u`.
Then every `v ∈ L²(ℝ, E)` orthogonal to the range of `D_A` has weak derivative `B v`: it is a weak
solution of the formal adjoint equation `-v' + B v = 0`. -/
theorem hasWeakLineDerivOn_of_mem_orthogonal_range_trajectoryOperator
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s))
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hv : v ∈ (trajectoryOperator (p := 2) AL).rangeᗮ) :
    HasWeakLineDerivOn volume ⊤ v (fun s ↦ BL s (v s)) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    Lp.locallyIntegrableOn v (by norm_num), (Lp.locallyIntegrableOn _ (by norm_num)).congr
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := 2) BL v), fun φ ↦ ?_⟩
  -- The pairing of `∫ φ' v + ∫ φ B v` with every vector vanishes, so this vector is zero.
  have hpair (e : E) := (inner_trajectoryOperator_smulRightW1pL hadj v e φ).symm.trans
    ((Submodule.mem_orthogonal _ _).mp hv _ (LinearMap.mem_range_self _ _))
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp (hpair _))

/-- **Paths orthogonal to the range lie in the kernel of the formal adjoint.** Let `B` be almost
everywhere the pointwise adjoint of the coefficient of `D_A u = u' + A u`. Every `v ∈ L²(ℝ, E)`
orthogonal to the range of `D_A` is the value of an element of `W^{1,2}(ℝ, E)` in the kernel of
`D_{-B}`; that is, `v` solves `v' - B v = 0` in `W^{1,2}`. -/
theorem orthogonal_range_trajectoryOperator_le_map_ker
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s)) :
    (trajectoryOperator (p := 2) AL).rangeᗮ ≤
      (trajectoryOperator (p := 2) (-BL)).ker.map
        (prevL (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
          : _ →ₗ[ℝ] _) := by
  intro v hv
  have h := hasWeakLineDerivOn_of_mem_orthogonal_range_trajectoryOperator hadj hv
  obtain ⟨z, hzv, hz⟩ := exists_prev_eq_and_trajectoryOperator_eq_of_hasWeakLineDerivOn (F := E)
    (-BL) (f := 0) <| h.congr_ae_deriv <| by
      filter_upwards [Lp.coeFn_zero E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
        Lp.coeFn_neg BL] with s h0 hneg
      rw [h0, hneg]
      simp
  exact ⟨z, hz, by simpa using hzv⟩

/-- **The kernel of the formal adjoint is orthogonal to the range.** Let `B` be almost everywhere
the pointwise adjoint of the coefficient of `D_A u = u' + A u`, and let `E` be finite dimensional.
The value of every solution of `v' - B v = 0` in `W^{1,2}(ℝ, E)` is orthogonal to the range of
`D_A`. -/
theorem map_ker_le_orthogonal_range_trajectoryOperator [FiniteDimensional ℝ E]
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s)) :
    (trajectoryOperator (p := 2) (-BL)).ker.map
        (prevL (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
          : _ →ₗ[ℝ] _) ≤
      (trajectoryOperator (p := 2) AL).rangeᗮ := by
  rintro _ ⟨z, hz, rfl⟩
  set v := prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) z
  -- The value `v` of `z` has weak derivative `B v`.
  have h : HasWeakLineDerivOn volume ⊤ v (fun s ↦ BL s (v s)) 1 :=
    (trajectoryOperator_neg_eq_zero_iff BL z).mp hz
  -- The paths `u` with `⟪v, D_A u⟫ = 0` form a closed subspace containing the test fields.
  let K := ((innerSL ℝ v).comp (trajectoryOperator (p := 2) AL)).ker
  have hK := ((innerSL ℝ v).comp (trajectoryOperator (p := 2) AL)).isClosed_ker
  have mem_K (u) : u ∈ K ↔ ⟪v, trajectoryOperator (p := 2) AL u⟫_ℝ = 0 := by simp [K]
  have htest (e : E) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      smulRightW1pL e (W1p.ofTestFunctionₗ volume ⊤ 2 φ) ∈ K := by
    rw [mem_K, real_inner_comm, inner_trajectoryOperator_smulRightW1pL hadj,
      h.integral_lineDeriv_smul_eq_neg_integral_smul, neg_add_cancel, inner_zero_right]
  -- By density of test functions, `K` contains every coordinate field, hence every path.
  have hcoord (e : E) (w : W1p volume ⊤ 2) : smulRightW1pL e w ∈ K :=
    (W1p.denseRange_ofTestFunctionₗ_top (by norm_num)).induction_on w
      (hK.preimage (smulRightW1pL e).continuous) (htest e)
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨u, rfl⟩
  have hu : u ∈ K := by
    rw [← sum_smulRightW1pL_toW1pL (Module.finBasis ℝ E) u]
    exact K.sum_mem fun i _ ↦ hcoord _ _
  simpa [v, prevL_apply] using (mem_K u).mp hu

/-- **The orthogonal complement of the range of `D_A` is the kernel of its formal adjoint.** Let
`B` be almost everywhere the pointwise adjoint of the coefficient of `D_A u = u' + A u`, and let
`E` be finite dimensional. The orthogonal complement of the range of `D_A` in `L²(ℝ, E)` consists
exactly of the values of the solutions of `v' - B v = 0` in `W^{1,2}(ℝ, E)`, the kernel of
`D_{-B}`. -/
theorem orthogonal_range_trajectoryOperator_eq_map_ker [FiniteDimensional ℝ E]
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s)) :
    (trajectoryOperator (p := 2) AL).rangeᗮ =
      (trajectoryOperator (p := 2) (-BL)).ker.map
        (prevL (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
          : _ →ₗ[ℝ] _) :=
  (orthogonal_range_trajectoryOperator_le_map_ker hadj).antisymm
    (map_ker_le_orthogonal_range_trajectoryOperator hadj)

/-- **The orthogonal complement of the range of `D_A` is the kernel of its formal adjoint**, as a
linear equivalence. Let `B` be almost everywhere the pointwise adjoint of the coefficient of
`D_A u = u' + A u`, and let `E` be finite dimensional. A path orthogonal to the range of `D_A` is
the value of a unique element of the kernel of `D_{-B}`
(`TauCeti.WeakDerivStep.prev_orthogonalRangeTrajectoryOperatorEquivKer`). -/
def orthogonalRangeTrajectoryOperatorEquivKer [FiniteDimensional ℝ E]
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s)) :
    ↥(trajectoryOperator (p := 2) AL).rangeᗮ ≃ₗ[ℝ] (trajectoryOperator (p := 2) (-BL)).ker :=
  LinearEquiv.ofEq _ _ (orthogonal_range_trajectoryOperator_eq_map_ker hadj) ≪≫ₗ
    (Submodule.equivMapOfInjective _ (prevL_injective _) _).symm

/-- `TauCeti.WeakDerivStep.orthogonalRangeTrajectoryOperatorEquivKer` sends a path orthogonal to
the range of `D_A` to the element of the kernel of `D_{-B}` whose value it is. -/
theorem prev_orthogonalRangeTrajectoryOperatorEquivKer [FiniteDimensional ℝ E]
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s))
    (v : ↥(trajectoryOperator (p := 2) AL).rangeᗮ) :
    prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
      (orthogonalRangeTrajectoryOperatorEquivKer hadj v).val = v := by
  -- `equivMapOfInjective` acts as `prevL`, so its inverse picks the kernel element with value `v`.
  simpa only [orthogonalRangeTrajectoryOperatorEquivKer, LinearEquiv.trans_apply,
    Submodule.coe_equivMapOfInjective_apply, ContinuousLinearMap.coe_coe, prevL_apply,
    LinearEquiv.coe_ofEq_apply] using congrArg Subtype.val
      ((Submodule.equivMapOfInjective _ (prevL_injective _) _).apply_symm_apply
        (LinearEquiv.ofEq _ _ (orthogonal_range_trajectoryOperator_eq_map_ker hadj) v))

/-- **The index of a trajectory operator with closed range.** Let `B` be almost everywhere the
pointwise adjoint of the coefficient of `D_A u = u' + A u`, let `E` be finite dimensional and let
the range of `D_A` be closed. Then the index of `D_A` is `dim ker D_A - dim ker D_{-B}`: its
cokernel is the kernel of the formal adjoint `-d/ds + B`, whose solutions are those of
`v' - B v = 0`. -/
theorem index_trajectoryOperator_of_isClosed_range [FiniteDimensional ℝ E]
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s))
    (hclosed : IsClosed ((trajectoryOperator (p := 2) AL).range :
      Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    (trajectoryOperator (p := 2) AL).index =
      (Module.finrank ℝ (trajectoryOperator (p := 2) AL).ker : ℤ) -
        Module.finrank ℝ (trajectoryOperator (p := 2) (-BL)).ker := by
  have := hclosed.completeSpace_coe
  -- The cokernel is the orthogonal complement of the range, which is the kernel of `D_{-B}`.
  have hcoker : Module.finrank ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ⧸
      (trajectoryOperator (p := 2) AL).range) =
        Module.finrank ℝ (trajectoryOperator (p := 2) (-BL)).ker :=
    ((trajectoryOperator (p := 2) AL).range.quotientEquivOrthogonal.toLinearEquiv.trans
      (orthogonalRangeTrajectoryOperatorEquivKer hadj)).finrank_eq
  rw [ContinuousLinearMap.index_eq_finrank_sub, hcoker]

/-- **A trajectory operator with closed range is onto exactly when its formal adjoint is
injective.** Let `B` be almost everywhere the pointwise adjoint of the coefficient of
`D_A u = u' + A u`, let `E` be finite dimensional and let the range of `D_A` be closed. Then `D_A`
is surjective if and only if the only solution of `v' - B v = 0` in `W^{1,2}(ℝ, E)` is zero, that
is, the kernel of `D_{-B}` vanishes. -/
theorem surjective_trajectoryOperator_iff_ker_neg_eq_bot [FiniteDimensional ℝ E]
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      BL s = ContinuousLinearMap.adjoint (AL s))
    (hclosed : IsClosed ((trajectoryOperator (p := 2) AL).range :
      Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Function.Surjective (trajectoryOperator (p := 2) AL) ↔
      (trajectoryOperator (p := 2) (-BL)).ker = ⊥ := by
  have := hclosed.completeSpace_coe
  refine (LinearMap.range_eq_top
    (f := (trajectoryOperator (p := 2) AL).toLinearMap)).symm.trans ?_
  rw [← Submodule.orthogonal_eq_bot_iff, orthogonal_range_trajectoryOperator_eq_map_ker hadj]
  exact ⟨fun h ↦ Submodule.map_injective_of_injective (prevL_injective _)
    (by rw [h, Submodule.map_bot]), fun h ↦ by rw [h, Submodule.map_bot]⟩

variable {A : ℝ → E →L[ℝ] E}

/-- **An `L∞` class of the pointwise adjoint.** If `AL` is an `L∞` class of `A`, then the pointwise
adjoints `s ↦ A(s)†` also have an `L∞` class. It is the coefficient of the formal adjoint
`-d/ds + A†` of the trajectory operator `d/ds + A`. -/
theorem exists_ae_eq_adjoint (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ∃ BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      BL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ ContinuousLinearMap.adjoint (A s) := by
  set adj := (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E))
  set L : (E →L[ℝ] E) →SL[starRingEnd ℝ] (E →L[ℝ] E) :=
    adj.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨L.compLp AL, ?_⟩
  filter_upwards [L.coeFn_compLp AL, hAL] with s hs hAs
  simp [hs, hAs, L, adj]

/-- An `L∞` class of the pointwise adjoint of `A` is almost everywhere the pointwise adjoint of an
`L∞` class of `A`. This is the hypothesis on the coefficient of the formal adjoint in
`TauCeti.WeakDerivStep.orthogonal_range_trajectoryOperator_eq_map_ker`. -/
theorem ae_eq_adjoint_of_ae_eq
    {AL BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (hBL : BL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ ContinuousLinearMap.adjoint (A s)) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), BL s = ContinuousLinearMap.adjoint (AL s) := by
  filter_upwards [hAL, hBL] with s hs hBs
  rw [hBs, hs]

/-- **An `L∞` class of the coefficient `-A†`.** If `AL` is an `L∞` class of `A`, then some `L∞`
class `BL` is almost everywhere the pointwise adjoint of `AL`, and `-BL` is an `L∞` class of
`s ↦ -A(s)†`, the coefficient of the trajectory operator `D_{-A†} = d/ds - A†`. This operator is the
negative of the formal adjoint `-d/ds + A†` of `D_A`, so the two have the same kernel. These are the
two facts about `BL` used to identify the cokernel of `D_A` with the kernel of `D_{-A†}`. -/
theorem exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ∃ BL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      (∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), BL s = ContinuousLinearMap.adjoint (AL s)) ∧
        ⇑(-BL) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          fun s ↦ -ContinuousLinearMap.adjoint (A s) := by
  obtain ⟨BL, hBL⟩ := exists_ae_eq_adjoint AL hAL
  refine ⟨BL, ae_eq_adjoint_of_ae_eq hAL hBL, ?_⟩
  filter_upwards [Lp.coeFn_neg BL, hBL] with s hs hBs
  rw [hs, Pi.neg_apply, hBs]

/-- **Paths orthogonal to the range are classical solutions of the adjoint equation.** For a
continuous family `A` with `L∞` class `AL`, every `v ∈ L²(ℝ, E)` orthogonal to the range of
`D_A u = u' + A u` agrees almost everywhere with a differentiable solution `w` of the formal adjoint
equation `w' = A(s)† w`. By uniqueness for linear equations, `w` is determined by its value at any
one time. -/
theorem exists_hasDerivAt_adjoint_of_mem_orthogonal_range_trajectoryOperator (hA : Continuous A)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hv : v ∈ (trajectoryOperator (p := 2) AL).rangeᗮ) :
    ∃ w : ℝ → E, (∀ s, HasDerivAt w (ContinuousLinearMap.adjoint (A s) (w s)) s) ∧
      v =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w := by
  obtain ⟨BL, hBL⟩ := exists_ae_eq_adjoint AL hAL
  obtain ⟨z, hz, hzv⟩ := orthogonal_range_trajectoryOperator_le_map_ker
    (ae_eq_adjoint_of_ae_eq hAL hBL) hv
  obtain ⟨w, hw, hzw⟩ := exists_hasDerivAt_of_trajectoryOperator_eq_zero hA.clm_adjoint.neg
    ((Lp.coeFn_neg BL).trans (hBL.mono fun s hs ↦ by simp [hs])) (LinearMap.mem_ker.1 hz)
  refine ⟨w, fun s ↦ by simpa using hw s, ?_⟩
  rw [← hzv, ContinuousLinearMap.coe_coe, prevL_apply]
  exact hzw

/-- **Nonzero paths orthogonal to the range of a symmetric trajectory operator vanish nowhere.**
For a continuous family `A` of self-adjoint operators with `L∞` class `AL`, a nonzero
`v ∈ L²(ℝ, E)` orthogonal to the range of `D_A u = u' + A u` agrees almost everywhere with a
classical solution `u` of `u' = A(s) u` which vanishes at no time: by uniqueness for linear
equations, a solution vanishing at one time vanishes identically. -/
theorem exists_hasDerivAt_ne_zero_of_mem_orthogonal_range_trajectoryOperator (hA : Continuous A)
    (hsa : ∀ s, IsSelfAdjoint (A s))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hv : v ∈ (trajectoryOperator (p := 2) AL).rangeᗮ) (hv0 : v ≠ 0) :
    ∃ u : ℝ → E, (∀ s, HasDerivAt u (A s (u s)) s) ∧
      v =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] u ∧ ∀ s, u s ≠ 0 := by
  obtain ⟨u, hu, hvu⟩ :=
    exists_hasDerivAt_adjoint_of_mem_orthogonal_range_trajectoryOperator hA hAL hv
  have hu' (s : ℝ) : HasDerivAt u (A s (u s)) s := by
    simpa only [(hsa s).adjoint_eq] using hu s
  refine ⟨u, hu', hvu, fun s₀ h ↦ hv0 ?_⟩
  have hu0 : u = fun _ ↦ 0 :=
    hA.eq_of_hasDerivAt_clm_apply hu' (fun s ↦ by simpa using hasDerivAt_const s (0 : E)) h
  exact Lp.eq_zero_iff_ae_eq_zero.2 (hvu.trans (.of_forall fun s ↦ by simp [hu0]))

omit [CompleteSpace E] in
/-- **Orthogonality in `L²(ℝ, E)` read on representatives.** Let `w` represent `v ∈ L²(ℝ, E)`, and
let `φ` be a continuous compactly supported path whose class is orthogonal to `v`. Then
`∫ ⟪φ, w⟫ = 0`. For `v` orthogonal to the range of a trajectory operator and to a set of variations,
this tests the solution `w` of the adjoint equation that represents `v` against each variation. -/
theorem integral_inner_eq_zero_of_forall_ae_eq
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))} {φ w : ℝ → E}
    (hvw : v =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ)
    (h : ∀ c : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] φ → ⟪c, v⟫_ℝ = 0) :
    ∫ s, ⟪φ s, w s⟫_ℝ = 0 := by
  have hφ2 : MemLp φ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    hφ.memLp_of_hasCompactSupport hφc
  simpa using (L2.toLp_inner_of_ae_eq (𝕜 := ℝ) hφ2 hvw).symm.trans (h _ hφ2.coeFn_toLp)

/-- **An onto trajectory operator has no square-integrable adjoint solutions.** If the trajectory
operator `D_A u = u' + A u` of a continuous family on a finite-dimensional space maps
`W^{1,2}(ℝ, E)` onto `L²(ℝ, E)`, then the adjoint equation `v' = A(s)† v` has no nonzero
square-integrable solution: such a solution would be orthogonal to the range of `D_A`. -/
theorem squareIntegrableSolutions_neg_adjoint_eq_bot_of_surjective [FiniteDimensional ℝ E]
    (hA : Continuous A) {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (hsurj : Function.Surjective (trajectoryOperator (p := 2) AL)) :
    squareIntegrableSolutions (fun s ↦ -ContinuousLinearMap.adjoint (A s)) = ⊥ := by
  obtain ⟨AL', hAL'⟩ := exists_ae_eq_adjoint AL hAL
  rw [← ker_trajectoryOperator_eq_bot_iff (A := fun s ↦ -ContinuousLinearMap.adjoint (A s))
    hA.clm_adjoint.neg (-AL')
    ((Lp.coeFn_neg AL').trans (hAL'.mono fun s hs ↦ by simp [hs]))]
  refine (surjective_trajectoryOperator_iff_ker_neg_eq_bot (ae_eq_adjoint_of_ae_eq hAL hAL') ?_).1
    hsurj
  rw [LinearMap.range_eq_top.2 hsurj]
  exact isClosed_univ

/-- **The trajectory operator of a coercive symmetric family is onto.** If a `C¹` family of
symmetric operators on a finite-dimensional space satisfies `α ‖v‖ ≤ ‖A s v‖` and
`|⟪v, A' s v⟫| ≤ β ‖v‖²` everywhere with `β < α²`, then `D_A u = u' + A u` maps `W^{1,2}(ℝ, E)`
onto `L²(ℝ, E)`. Together with `TauCeti.WeakDerivStep.ker_trajectoryOperator_eq_bot`, `D_A` is
then a linear isomorphism, with the inverse bound of
`TauCeti.WeakDerivStep.min_one_mul_norm_le_norm_trajectoryOperator`. The coefficient of the
operator is any `L∞` class `AL` of `A`. -/
theorem surjective_trajectoryOperator [FiniteDimensional ℝ E] (hA : ContDiff ℝ 1 A)
    (hsym : ∀ s, (A s).toLinearMap.IsSymmetric) {α β : ℝ} (hα : 0 ≤ α)
    (hgap : ∀ s v, α * ‖v‖ ≤ ‖A s v‖) (hsmall : ∀ s v, |⟪v, deriv A s v⟫_ℝ| ≤ β * ‖v‖ ^ 2)
    (hβ : β < α ^ 2) (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    Function.Surjective (trajectoryOperator (p := 2) AL) := by
  -- The coercive estimate bounds `u` by `D_A u`, so the range of `D_A` is closed.
  set m := min 1 (α ^ 2 - β)
  have hm : 0 < m := lt_min one_pos (sub_pos.2 hβ)
  have hbound (u) : ‖u‖ ≤ (m⁻¹).toNNReal * ‖trajectoryOperator (p := 2) AL u‖ := by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hm.le), ← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    exact min_one_mul_norm_le_norm_trajectoryOperator hA hsym hα hgap
      (fun s v ↦ (le_abs_self _).trans (hsmall s v)) AL hAL u
  have hclosed : IsClosed ((trajectoryOperator (p := 2) AL).range :
      Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) :=
    (ContinuousLinearMap.antilipschitz_of_bound _ hbound).isClosed_range
      (trajectoryOperator (p := 2) AL).uniformContinuous
  -- The family is symmetric, so the formal adjoint is `-D_{-A}`, and `-A` is coercive as well.
  have hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      AL s = ContinuousLinearMap.adjoint (AL s) := by
    filter_upwards [hAL] with s hs
    rw [hs, (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (hsym s)).adjoint_eq]
  have hnegAL : -AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] -A := by
    filter_upwards [Lp.coeFn_neg AL, hAL] with s hs hAs
    rw [hs, Pi.neg_apply, hAs, Pi.neg_apply]
  refine (surjective_trajectoryOperator_iff_ker_neg_eq_bot hadj hclosed).2 <|
    ker_trajectoryOperator_eq_bot (A := -A) hA.neg (fun s ↦ ?_) hα (fun s v ↦ ?_) (fun s v ↦ ?_)
      hβ (-AL) hnegAL
  · intro x y
    simpa using hsym s x y
  · simpa using hgap s v
  · rw [deriv.neg, neg_apply, inner_neg_right]
    exact (neg_le_abs _).trans (hsmall s v)

end Orthogonal

end TauCeti.WeakDerivStep
