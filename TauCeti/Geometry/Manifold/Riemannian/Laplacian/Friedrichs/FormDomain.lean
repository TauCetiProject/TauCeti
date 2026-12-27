/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OfLinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.SquareRoot
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Friedrichs.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WeakGradient.Sobolev
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Factorization
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# The form domain and the domain of the Friedrichs Laplacian

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, complete or not.
The energy form `𝔞(u, v) = ⟪∇u, ∇v⟫`, conjugate-linear in `u`, is a closed nonnegative Hermitian
form on `H¹(M)` (`TauCeti.Manifold.energyForm I M`) and on `H¹₀(M)`
(`TauCeti.Manifold.energyFormZero I M`).

The Friedrichs Laplacian `Δ_F` is the operator of the energy form on `H¹₀(M)`: this form is the
closure of `⟪Δ₀ u, v⟫` on test functions
(`TauCeti.Manifold.friedrichsClosedForm_initialNegLaplacian_eq_energyFormZero`). Hence

* `dom Δ_F = H¹₀(M) ∩ dom Δ₀†`, where `Δ₀†` is the maximal Laplacian, and `Δ_F` acts as `Δ₀†`
  (`TauCeti.Manifold.domain_friedrichsNegLaplacian`);
* `⟪Δ_F u, v⟫ = ⟪∇u, ∇v⟫` for `u ∈ dom Δ_F` and `v ∈ H¹₀(M)`
  (`TauCeti.Manifold.inner_friedrichsNegLaplacian`);
* `Δ_F = D†D` for the minimal gradient `D`
  (`TauCeti.Manifold.friedrichsNegLaplacian_eq_adjointComp`);
* `dom Δ_F^{1/2} = H¹₀(M)`, with `‖Δ_F^{1/2} u‖ = ‖∇u‖`
  (`TauCeti.Manifold.domain_sqrtPosPart_friedrichsNegLaplacian`,
  `TauCeti.Manifold.norm_sqrtPosPart_friedrichsNegLaplacian`).

If `Δ₀` is essentially self-adjoint, then `H¹₀(M) = H¹(M)`
(`TauCeti.Manifold.complexSobolevH1Zero_eq_top_of_isSelfAdjoint_closure`), and `dom Δ_F` consists
of the `u ∈ H¹(M)` with `Δu ∈ L²` (`TauCeti.Manifold.domain_friedrichsNegLaplacian_of_eq_top`).

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 4.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace LinearPMap

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The energy form -/

/-- **The energy form on `H¹(M)`**: `𝔞(u, v) = ⟪∇u, ∇v⟫` on the domain of the weak gradient. -/
def energyForm : SemiboundedForm ℂ (Lp ℂ 2 (riemannianVolume I M)) :=
  SemiboundedForm.ofLinearPMap (weakGradient I M) 0

/-- **The energy form on `H¹₀(M)`**: `𝔞(u, v) = ⟪∇u, ∇v⟫` on the domain of the minimal gradient. -/
def energyFormZero : SemiboundedForm ℂ (Lp ℂ 2 (riemannianVolume I M)) :=
  SemiboundedForm.ofLinearPMap (minimalGradient I M) 0

/-- The domain of the energy form on `H¹(M)`. -/
@[simp]
theorem domain_energyForm : (energyForm I M).domain = (weakGradient I M).domain :=
  SemiboundedForm.ofLinearPMap_domain _ _

/-- The domain of the energy form on `H¹₀(M)`. -/
@[simp]
theorem domain_energyFormZero : (energyFormZero I M).domain = (minimalGradient I M).domain :=
  SemiboundedForm.ofLinearPMap_domain _ _

variable {I M}

/-- The energy form on `H¹(M)` is `⟪∇u, ∇v⟫`. -/
theorem energyForm_form_apply (u v : (energyForm I M).domain) :
    (energyForm I M).form u v =
      ⟪weakGradient I M ⟨u, (domain_energyForm I M).le u.property⟩,
        weakGradient I M ⟨v, (domain_energyForm I M).le v.property⟩⟫_ℂ := by
  simpa using SemiboundedForm.form_eq_of_eq_ofLinearPMap (q := energyForm I M) rfl u v _ _

/-- The energy form on `H¹₀(M)` is `⟪∇u, ∇v⟫`. -/
theorem energyFormZero_form_apply (u v : (energyFormZero I M).domain) :
    (energyFormZero I M).form u v =
      ⟪minimalGradient I M ⟨u, (domain_energyFormZero I M).le u.property⟩,
        minimalGradient I M ⟨v, (domain_energyFormZero I M).le v.property⟩⟫_ℂ := by
  simpa using SemiboundedForm.form_eq_of_eq_ofLinearPMap (q := energyFormZero I M) rfl u v _ _

/-- The energy form on `H¹(M)` is nonnegative. -/
theorem isLowerBound_energyForm : (energyForm I M).IsLowerBound 0 :=
  SemiboundedForm.isLowerBound_ofLinearPMap _ _

/-- The energy form on `H¹₀(M)` is nonnegative. -/
theorem isLowerBound_energyFormZero : (energyFormZero I M).IsLowerBound 0 :=
  SemiboundedForm.isLowerBound_ofLinearPMap _ _

variable [T2Space M]

/-- **The energy form on `H¹(M)` is closed.** -/
theorem isClosed_energyForm : (energyForm I M).IsClosed :=
  (SemiboundedForm.isClosed_ofLinearPMap_iff _ _).2 isClosed_weakGradient

/-- **The energy form on `H¹₀(M)` is closed.** -/
theorem isClosed_energyFormZero : (energyFormZero I M).IsClosed :=
  (SemiboundedForm.isClosed_ofLinearPMap_iff _ _).2 isClosed_minimalGradient

variable [I.Boundaryless]

/-- The energy form on `H¹(M)` is densely defined. -/
theorem dense_domain_energyForm :
    Dense ((energyForm I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) := by
  rw [domain_energyForm]
  exact dense_domain_weakGradient

/-- The energy form on `H¹₀(M)` is densely defined. -/
theorem dense_domain_energyFormZero :
    Dense ((energyFormZero I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) := by
  rw [domain_energyFormZero]
  exact dense_domain_minimalGradient

/-- On test functions the energy form is the Dirichlet integral `∫ ⟨du, dv⟩_g dV`. -/
theorem energyFormZero_form_toL2 (u v : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u ∈ (energyFormZero I M).domain)
    (hv : LieTestFunction.toL2 (riemannianVolume I M) v ∈ (energyFormZero I M).domain) :
    (energyFormZero I M).form ⟨_, hu⟩ ⟨_, hv⟩ =
      ∫ x, gradientPairing I u v x ∂riemannianVolume I M := by
  rw [energyFormZero_form_apply, minimalGradient_toL2, minimalGradient_toL2, inner_testGradient]

/-! ### The Friedrichs Laplacian -/

/-- `⟪Δ₀ u, v⟫ = ⟪∇u, ∇v⟫` on test functions. -/
private theorem inner_initialNegLaplacian_eq_inner_minimalGradient
    (x y : (initialNegLaplacian I M).domain) :
    ⟪initialNegLaplacian I M x, (y : Lp ℂ 2 (riemannianVolume I M))⟫_ℂ =
      ⟪minimalGradient I M ⟨x, hasCore_minimalGradient.le_domain x.property⟩,
        minimalGradient I M ⟨y, hasCore_minimalGradient.le_domain y.property⟩⟫_ℂ +
          ((0 : ℝ) : ℂ) *
            ⟪(x : Lp ℂ 2 (riemannianVolume I M)), (y : Lp ℂ 2 (riemannianVolume I M))⟫_ℂ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hx
  obtain ⟨v, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hy
  rw [minimalGradient_toL2, minimalGradient_toL2, initialNegLaplacian_toL2, Complex.ofReal_zero,
    zero_mul, add_zero, ← weakGradient_toL2 v (toL2_mem_domain_weakGradient v),
    inner_testGradient_weakGradient]

/-- **The Friedrichs form domain is `H¹₀(M)`**: the closure of the form `⟪Δ₀ u, v⟫` on test
functions is the energy form on `H¹₀(M)`. -/
theorem friedrichsClosedForm_initialNegLaplacian_eq_energyFormZero :
    LinearPMap.friedrichsClosedForm isSymmetricBoundedBelow_initialNegLaplacian =
      energyFormZero I M :=
  LinearPMap.friedrichsClosedForm_eq_ofLinearPMap _ dense_domain_initialNegLaplacian
    isClosed_minimalGradient hasCore_minimalGradient
    inner_initialNegLaplacian_eq_inner_minimalGradient

/-- **The Friedrichs Laplacian is the operator of the energy form on `H¹₀(M)`.** -/
theorem operator_energyFormZero :
    (energyFormZero I M).operator dense_domain_energyFormZero = friedrichsNegLaplacian I M := by
  rw [friedrichsNegLaplacian_eq_friedrichsExtension, ← LinearPMap.operator_friedrichsClosedForm]
  congr 1
  exact friedrichsClosedForm_initialNegLaplacian_eq_energyFormZero.symm

/-- **The Friedrichs Laplacian is `D†D`** for the minimal gradient `D`. -/
theorem friedrichsNegLaplacian_eq_adjointComp :
    friedrichsNegLaplacian I M = (minimalGradient I M).adjointComp := by
  rw [friedrichsNegLaplacian_eq_friedrichsExtension,
    LinearPMap.friedrichsExtension_eq_adjointComp_subScalar _ _ isClosed_minimalGradient
      hasCore_minimalGradient inner_initialNegLaplacian_eq_inner_minimalGradient]
  have h0 : -((0 : ℝ) : ℂ) = 0 := by simp
  exact (congrArg (minimalGradient I M).adjointComp.subScalar h0).trans
    (LinearPMap.subScalar_zero _)

/-- **The graph of the Friedrichs Laplacian**: `Δ_F u = f` exactly when `u ∈ H¹₀(M)` and `Δu = f`
for the maximal Laplacian `Δ₀†`. -/
theorem mem_graph_friedrichsNegLaplacian_iff {u f : Lp ℂ 2 (riemannianVolume I M)} :
    (u, f) ∈ (friedrichsNegLaplacian I M).graph ↔
      u ∈ (minimalGradient I M).domain ∧ (u, f) ∈ (initialNegLaplacian I M)†.graph := by
  rw [friedrichsNegLaplacian_eq_friedrichsExtension,
    LinearPMap.mem_graph_friedrichsExtension_iff_mem_graph_adjoint,
    friedrichsClosedForm_initialNegLaplacian_eq_energyFormZero, domain_energyFormZero]

variable (I M) in
/-- **The domain of the Friedrichs Laplacian** is `H¹₀(M) ∩ dom Δ₀†`, where `Δ₀†` is the maximal
Laplacian. -/
theorem domain_friedrichsNegLaplacian :
    (friedrichsNegLaplacian I M).domain =
      (complexSobolevH1Zero I M).map ((weakGradient I M).graphFst : _ →ₗ[ℂ] _) ⊓
        (initialNegLaplacian I M)†.domain := by
  ext u
  rw [map_graphFst_complexSobolevH1Zero, Submodule.mem_inf]
  simp only [LinearPMap.mem_domain_iff (f := friedrichsNegLaplacian I M),
    LinearPMap.mem_domain_iff (f := (initialNegLaplacian I M)†),
    mem_graph_friedrichsNegLaplacian_iff, exists_and_left]

/-- The domain of the Friedrichs Laplacian lies in the domain `H¹₀(M)` of the minimal gradient. -/
theorem domain_friedrichsNegLaplacian_le_domain_minimalGradient :
    (friedrichsNegLaplacian I M).domain ≤ (minimalGradient I M).domain := fun _ hu ↦
  (mem_graph_friedrichsNegLaplacian_iff.1 ((friedrichsNegLaplacian I M).mem_graph ⟨_, hu⟩)).1

/-- **Green's formula**: `⟪Δ_F u, v⟫ = ⟪∇u, ∇v⟫` for `u ∈ dom Δ_F` and `v ∈ H¹₀(M)`. -/
theorem inner_friedrichsNegLaplacian (u : (friedrichsNegLaplacian I M).domain)
    (v : (minimalGradient I M).domain) :
    ⟪friedrichsNegLaplacian I M u, (v : Lp ℂ 2 (riemannianVolume I M))⟫_ℂ =
      ⟪minimalGradient I M ⟨u, domain_friedrichsNegLaplacian_le_domain_minimalGradient u.property⟩,
        minimalGradient I M v⟫_ℂ := by
  obtain ⟨u, hu⟩ := u
  have h : friedrichsNegLaplacian I M ≤ (minimalGradient I M).adjointComp :=
    friedrichsNegLaplacian_eq_adjointComp.le
  rw [h.2 (y := ⟨u, h.1 hu⟩) rfl]
  exact LinearPMap.inner_adjointComp dense_domain_minimalGradient _ v.property

/-! ### The square root -/

/-- **The domain of `Δ_F^{1/2}` is `H¹₀(M)`.** -/
theorem domain_sqrtPosPart_friedrichsNegLaplacian :
    ((friedrichsNegLaplacian I M).sqrtPosPart isSelfAdjoint_friedrichsNegLaplacian).domain =
      (minimalGradient I M).domain :=
  (SemiboundedForm.domain_eq_domain_sqrtPosPart_of_operator_eq isClosed_energyFormZero
    dense_domain_energyFormZero _ operator_energyFormZero isLowerBound_energyFormZero).symm.trans
      (domain_energyFormZero I M)

/-- **`‖Δ_F^{1/2} u‖ = ‖∇u‖`** for `u ∈ H¹₀(M)`. -/
theorem norm_sqrtPosPart_friedrichsNegLaplacian (u : (minimalGradient I M).domain) :
    ‖(friedrichsNegLaplacian I M).sqrtPosPart isSelfAdjoint_friedrichsNegLaplacian
        ⟨u, domain_sqrtPosPart_friedrichsNegLaplacian.ge u.property⟩‖ =
      ‖minimalGradient I M u‖ := by
  have hu : (u : Lp ℂ 2 (riemannianVolume I M)) ∈ (energyFormZero I M).domain :=
    (domain_energyFormZero I M).ge u.property
  have h := SemiboundedForm.norm_sq_sqrtPosPart_of_operator_eq
    (isClosed_energyFormZero (I := I) (M := M)) dense_domain_energyFormZero
    isSelfAdjoint_friedrichsNegLaplacian operator_energyFormZero isLowerBound_energyFormZero ⟨u, hu⟩
  rw [energyFormZero_form_apply, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-! ### When `H¹₀ = H¹` -/

/-- **`H¹₀(M) = H¹(M)` when the Laplacian is essentially self-adjoint** on test functions. -/
theorem complexSobolevH1Zero_eq_top_of_isSelfAdjoint_closure
    (h : IsSelfAdjoint (initialNegLaplacian I M).closure) : complexSobolevH1Zero I M = ⊤ := by
  refine complexSobolevH1Zero_eq_top_of_deficiencySubspace_eq_bot ((Submodule.eq_bot_iff _).2 ?_)
  intro w hw
  obtain ⟨hw', hval⟩ :=
    (LinearPMap.mem_deficiencySubspace_iff_adjoint dense_domain_initialNegLaplacian).1 hw
  -- The maximal Laplacian is the adjoint of the closure, hence the closure.
  have hadj : (initialNegLaplacian I M)† ≤ friedrichsNegLaplacian I M := by
    have hc := LinearPMap.adjoint_isClosed (dense_domain_initialNegLaplacian (I := I) (M := M))
    have h' := LinearPMap.adjoint_adjoint_eq_closure hc.isClosable
      (dense_domain_initialNegLaplacian.mono initialNegLaplacian_le_adjoint.1)
    rw [LinearPMap.adjoint_adjoint_eq_closure isClosable_initialNegLaplacian
      dense_domain_initialNegLaplacian, LinearPMap.isSelfAdjoint_def.1 h, hc.closure_eq] at h'
    rw [friedrichsNegLaplacian_eq_closure h, h']
  -- The Friedrichs Laplacian is nonnegative and maps `w` to `-w`.
  have h0 := re_inner_friedrichsNegLaplacian_self_nonneg ⟨w, hadj.1 hw'⟩
  rw [← hadj.2 (x := ⟨w, hw'⟩) rfl, hval, inner_smul_right, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg w])

/-- **If `H¹₀(M) = H¹(M)`, then `dom Δ_F = {u ∈ H¹(M) | Δu ∈ L²}`**, with `Δu` in the weak sense. -/
theorem domain_friedrichsNegLaplacian_of_eq_top (h : complexSobolevH1Zero I M = ⊤) :
    (friedrichsNegLaplacian I M).domain =
      (weakGradient I M).domain ⊓ (initialNegLaplacian I M)†.domain := by
  rw [domain_friedrichsNegLaplacian, map_graphFst_complexSobolevH1Zero,
    complexSobolevH1Zero_eq_top_iff.1 h]

end TauCeti.Manifold
