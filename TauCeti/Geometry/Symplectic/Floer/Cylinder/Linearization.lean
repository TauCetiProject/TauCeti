/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.End
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Periodic
import TauCeti.Geometry.Symplectic.Floer.Cylinder.FrameIndex
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.PropagatorIndex
import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The index of the linearized Floer operator along a cylinder in a symplectic manifold

Let `(M, σ)` be a symplectic manifold and let `u` be a map of the cylinder `ℝ × S¹` into `M`, such
as a solution of the Floer equation, which converges as `s → ∞` to a contractible nondegenerate
one-periodic orbit `x₁` (the input) of a Hamiltonian `H₁` and as `s → -∞` to such an orbit `x₀` (the
output) of a Hamiltonian `H₀`. The almost complex structures `J` and the perturbation
`Ks ds + Kt dt` may depend on both coordinates of the cylinder, as for continuation maps, and equal
`H₀ dt` and `H₁ dt` far out. This file proves that the linearized Floer operator `D_u`
(`TauCeti.SmoothTwoForm.floerLinearization`), read in a unitary frame along `u` which far out is a
unitary frame near the orbits, is a Fredholm operator `W^{1,p}(ℝ × S¹) → L^p(ℝ × S¹)` for
`2 ≤ p < ∞`, and that its index on `W^{1,2}` is

`μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)`

for all cap classes `κ₀`, `κ₁` of the orbits. Here `μ` is the grading by the Conley–Zehnder index
(`TauCeti.Floer.CappedOrbit.grading`) and `A = κ₀ + u - κ₁` is the class of the cylinder relative to
the caps: the class in the period group by which `κ₀` differs from the cap of `x₀` obtained by
following `κ₁` along `u` (`TauCeti.Floer.OrbitCapClass.transportAlong`; compare
`TauCeti.Floer.cylinderClass`). When the caps are matched by `u` the index is `μ(x₁) - μ(x₀)`. It is
the virtual dimension of the moduli space of cylinders with these capped asymptotics.

## Method

In the frame, `D_u` is `∂s + i (∂t - S(s, t))`, where `-i S` is its zeroth-order coefficient. The
coefficient is continuous and one-periodic in `t`
(`TauCeti.SmoothTwoForm.floerFrameCoeff_add_of_forall_eq`), so `S` is a continuous path of loops. At
the ends it converges to the loops `S₀`, `S₁` of the orbits
(`TauCeti.Floer.IsUnitaryOrbitEnd.tendstoUniformlyOn_floerFrameCoeff`), whose propagators the
asymptotic frames carry to the linearized flows
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.apply_dysonSeriesLeft_eq_orbitLinearizedFlow`). The
index theorem for paths of loops (`TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops`) gives the
Fredholm property and the index as the difference of the Conley–Zehnder indices of the linearized
flows in the asymptotic frames, and
`TauCeti.Floer.IsCylinderFrame.two_mul_chern_add_grading_sub_eq` converts these to gradings.

## Main results

The declarations are in the namespace `TauCeti.Floer.IsUnitaryCylinderFrame`.

* `isFredholm_jetOperator_floerFrameConformalJetCoeff`: the linearized operator is Fredholm.
* `index_jetOperator_floerFrameConformalJetCoeff`: its index, for arbitrary caps.
* `index_jetOperator_floerFrameConformalJetCoeff_transportAlong`: its index, for matched caps.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. 45 (1992), 1303–1360, Section 4.
* H. Hofer and D. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), Section 2, on the index for capped orbits.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory AlgebraicTopology
  TauCeti.Manifold HomotopyGroup
open TauCeti.StripSobolev (stripMeasure)
open scoped Topology Manifold ENNReal InnerProductSpace

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

/-! ### Uniform convergence of loops on a period -/

/-- A family of loops which converges uniformly on one period `[0, 1]` converges in the space of
loops. -/
private theorem tendsto_loop_of_tendstoUniformlyOn {V : Type*} [NormedAddCommGroup V]
    {S : ℝ → C(AddCircle (1 : ℝ), V)} {S' : C(AddCircle (1 : ℝ), V)} {l : Filter ℝ}
    (h : TendstoUniformlyOn (fun s (t : ℝ) ↦ S s t) (fun t : ℝ ↦ S' t) l (Icc 0 1)) :
    Tendsto S l (𝓝 S') := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with s hs θ
  obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).ge (mem_univ θ)
  exact hs t (by simpa using ht)

/-! ### The coefficients -/

/-- A Hamiltonian which is the `dt` component of a periodic perturbation far out is periodic. -/
private theorem periodic_of_eventually_eq {M : Type*} {Kt : ℝ × ℝ → M → ℝ} {H : ℝ → M → ℝ}
    {l : Filter ℝ} [l.NeBot] (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)
    (h : ∀ᶠ s in l, ∀ t, Kt (s, t) = H t) :
    Periodic H 1 := by
  obtain ⟨s, hs⟩ := h.exists
  intro t
  rw [← hs, ← hs, ← hKtp (s, t), Prod.mk_add_mk, add_zero]

section Coeff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] {σ : SmoothTwoForm I M}

/-- The coefficient `S` of a nondegenerate one-periodic orbit in a unitary frame, as a loop: it is
infinitesimally symplectic and its return map has no fixed vector. -/
private theorem exists_loop_trivializedCoeff (hσ : σ.IsSymplectic) {H : ℝ → M → ℝ}
    (hHp : Periodic H 1) (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))
    (hΘ : σ.IsUnitaryOrbitFrame J H (x.val 0) Θ Ψ) :
    ∃ S : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      (fun t : ℝ ↦ S t) = trivializedCoeff Ψ (fun _ ↦ 0) ∧
      (∀ θ v w, (⟪S θ v, w⟫_ℂ).im + (⟪v, S θ w⟫_ℂ).im = 0) ∧
      ¬ Module.End.HasEigenvalue
        ((dysonSeriesLeft (fun r : ℝ ↦ S r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hX₁ := hX.of_le one_le_two
  have hγ := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1
  have hfix : IsFixedPt (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 (0 + 1))
      (x.val 0) :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX₁ hγ 0 (0 + 1)).trans
      ((mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0)
  have hper := hΘ.periodic_trivializedCoeff hX₁ hHp
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 (0 + 1)) hfix
  let S : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hper.lift, hΘ.contDiff_trivializedCoeff.continuous.quotient_liftOn' _⟩
  have hS : (fun t : ℝ ↦ S t) = trivializedCoeff Ψ (fun _ ↦ 0) := rfl
  refine ⟨S, hS, fun θ v w ↦ ?_, ?_⟩
  · induction θ using QuotientAddGroup.induction_on with
    | H t => exact hΘ.im_inner_trivializedCoeff_add_eq_zero hσ.isNondegenerate t v w
  · obtain ⟨ρ, -, hρ⟩ := hΘ.exists_isSymplecticFrame_orbitLoop hσ hH hX
    rw [hS]
    exact not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_eq (hΘ.apply_zero_eq_apply_one hρ)
      (hΘ.apply_dysonSeriesLeft_eq_orbitLinearizedFlow hρ)
      ((isNondegenerateFixedPt_iff_orbitLinearizedFlow hX₁ x).1 hx)

variable {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}

omit [I.Boundaryless] in
/-- The coefficient of the linearized operator along a cylinder in a unitary frame is `-i S(s, t)`
for a continuous path `s ↦ S(s, ·)` of loops of real-linear maps. -/
private theorem exists_path_floerFrameCoeff (hσ : σ.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Kt) (z, u z))
    (hJp : ∀ z, J (z + (0, 1)) = J z) (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
    (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z) (hχ : IsUnitaryCylinderFrame σ J u χ) :
    ∃ S : C(ℝ, C(AddCircle (1 : ℝ), F →L[ℝ] F)), ∀ s t : ℝ, S s t =
      Complex.I • σ.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (s, t) := by
  have hC : Continuous (σ.floerFrameCoeff cov
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) :=
    continuous_iff_continuousAt.2 fun z ↦ σ.continuousAt_floerFrameCoeff cov (hJ z)
      (hσ.contMDiffAt_hamiltonianVectorField_uncurry (by simp)
        (by simpa [one_add_one_eq_two] using hKs z))
      (hσ.contMDiffAt_hamiltonianVectorField_uncurry (by simp)
        (by simpa [one_add_one_eq_two] using hKt z))
      ⟨χ z, rfl⟩ fun v ↦ hχ.contMDiff v z
  refine ⟨AddCircle.liftCurry (fun z ↦ Complex.I • σ.floerFrameCoeff cov
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
    (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) z) (hC.const_smul Complex.I) fun s t ↦ ?_,
    fun s t ↦ AddCircle.liftCurry_apply_coe _ _ _ s t⟩
  have h := σ.floerFrameCoeff_add_of_forall_eq cov (τ := (0, 1)) (z := (s, t))
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Φ := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    (fun z ↦ by simp only [hJp]) hKsp hKtp hχ.add_period ⟨χ _, rfl⟩
  rw [← h, Prod.mk_add_mk, add_zero]

/-- At an end converging to an orbit, the loops of the coefficient of the linearized operator
converge to the loop of the coefficient of the orbit. -/
private theorem tendsto_path_floerFrameCoeff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    {l : Filter ℝ} (hl : ∀ s ∈ l, interior s ∈ l) {H : ℝ → M → ℝ}
    {J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x.val Θ Ψ) (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : ∀ s t : ℝ, S s t =
      Complex.I • σ.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (s, t))
    {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS' : (fun t : ℝ ↦ S' t) = trivializedCoeff Ψ (fun _ ↦ 0)) : Tendsto S l (𝓝 S') := by
  refine tendsto_loop_of_tendstoUniformlyOn ?_
  have hlim := TendstoUniformlyOn.const_smul
    (h.tendstoUniformlyOn_floerFrameCoeff hl cov htor hX hu) Complex.I
  refine (hlim.congr (.of_forall fun s t _ ↦ (hS s t).symm)).congr_right fun t _ ↦ ?_
  simp [← congrFun hS' t, smul_smul]

end Coeff

/-! ### The Fredholm property and the index -/

namespace IsUnitaryCylinderFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]

section Fredholm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {σ : SmoothTwoForm I M}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}

variable (hχ : IsUnitaryCylinderFrame σ J u χ)
  (hσ : σ.IsSymplectic) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
  (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
        (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
  (hKs : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ks) (z, u z))
  (hKt : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Kt) (z, u z))
  (hJp : ∀ z, J (z + (0, 1)) = J z) (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
  (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₁))
  (hx₀ : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x₀.val 0))
  (hx₁ : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x₁.val 0))
  (h₀ : IsUnitaryOrbitEnd σ J Ks Kt u χ atBot H₀ J₀ x₀.val Θ₀ Ψ₀)
  (h₁ : IsUnitaryOrbitEnd σ J Ks Kt u χ atTop H₁ J₁ x₁.val Θ₁ Ψ₁)
include hχ hσ htor hJ hKs hKt hJp hKsp hKtp hH₀ hH₁ hx₀ hx₁ h₀ h₁

/-- The coefficient field of the linearized operator along a cylinder between two nondegenerate
orbits is that of `∂s + i (∂t - S(s, t))` for a continuous path `S` of loops, which converges at
the ends to the loops of the coefficients of the orbits. -/
private theorem exists_path_forall_apply_eq :
    ∃ (S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)) (S₀ S₁ : C(AddCircle (1 : ℝ), F →L[ℝ] F)),
      Continuous S ∧ Tendsto S atBot (𝓝 S₀) ∧ Tendsto S atTop (𝓝 S₁) ∧
      ((fun t : ℝ ↦ S₀ t) = trivializedCoeff Ψ₀ (fun _ ↦ 0) ∧
        (∀ θ v w, (⟪S₀ θ v, w⟫_ℂ).im + (⟪v, S₀ θ w⟫_ℂ).im = 0) ∧
        ¬ Module.End.HasEigenvalue
          ((dysonSeriesLeft (fun r : ℝ ↦ S₀ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) ∧
      ((fun t : ℝ ↦ S₁ t) = trivializedCoeff Ψ₁ (fun _ ↦ 0) ∧
        (∀ θ v w, (⟪S₁ θ v, w⟫_ℂ).im + (⟪v, S₁ θ w⟫_ℂ).im = 0) ∧
        ¬ Module.End.HasEigenvalue
          ((dysonSeriesLeft (fun r : ℝ ↦ S₁ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) ∧
      ∀ z v, σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) z v =
          v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1) := by
  have hX {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) :
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun p : ℝ × M ↦
        (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (by simp)
      (by simpa [two_add_one_eq_three] using hH)
  have hHam {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) (t : ℝ) :
      ContMDiff I 𝓘(ℝ) 2 (H t) :=
    (hH.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by norm_num)
  obtain ⟨S, hS⟩ := exists_path_floerFrameCoeff hσ.isNondegenerate cov hJ hKs hKt hJp hKsp hKtp hχ
  obtain ⟨S₀, hS₀⟩ := exists_loop_trivializedCoeff hσ (periodic_of_eventually_eq hKtp h₀.snd_eq)
    (hHam hH₀) (hX hH₀) hx₀ h₀.isUnitaryOrbitFrame
  obtain ⟨S₁, hS₁⟩ := exists_loop_trivializedCoeff hσ (periodic_of_eventually_eq hKtp h₁.snd_eq)
    (hHam hH₁) (hX hH₁) hx₁ h₁.isUnitaryOrbitFrame
  have hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u := hχ.contMDiff_map.mdifferentiable one_ne_zero
  refine ⟨S, S₀, S₁, S.continuous,
    tendsto_path_floerFrameCoeff cov htor (fun s hs ↦ ?_) h₀ hu (hX hH₀) hS hS₀.1,
    tendsto_path_floerFrameCoeff cov htor (fun s hs ↦ ?_) h₁ hu (hX hH₁) hS hS₁.1,
    hS₀, hS₁, fun z v ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
    exact mem_of_superset (Iio_mem_atBot a) (interior_maximal (fun b hb ↦ ha b hb.le) isOpen_Iio)
  · obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
    exact mem_of_superset (Ioi_mem_atTop a) (interior_maximal (fun b hb ↦ ha b hb.le) isOpen_Ioi)
  · rw [floerFrameConformalJetCoeff_apply, hS]
    simp [smul_sub, smul_smul, add_assoc]

/-- **The linearized Floer operator along a cylinder is Fredholm.** Let `(M, σ)` be a symplectic
manifold, let the almost complex structures `J` and the perturbation `Ks ds + Kt dt` on the cylinder
be one-periodic in `t`, with `J` of class `C¹` and `Ks`, `Kt` of class `C²` near the graph of a map
`u`, and let `χ` be a unitary frame along `u`. Suppose that `u`, with this frame, converges at the
ends `s → -∞` and `s → ∞` to contractible one-periodic orbits `x₀` and `x₁` of `C³` Hamiltonians,
nondegenerate as fixed points of the time-one maps (`TauCeti.Floer.IsUnitaryOrbitEnd`). Then the
linearized Floer operator along `u` for a torsion-free connection, read in the frame `χ`, is a
Fredholm operator
`W^{1,p}(ℝ × S¹, F) → L^p(ℝ × S¹, F)` for `2 ≤ p < ∞`.

The operator is given by its coefficient field on jets for the weight `1`, that is, by
`(ζ, ∂_s ζ, ∂_t ζ) ↦ χ⁻¹ D_u (χ ζ)`
(`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`). -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p ≠ ∞) :
    ((jetOperator p stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (CylinderSobolev.W1p F p).subtypeL).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨S, S₀, S₁, hSc, hbot, htop, ⟨hS₀, hSω₀, hev₀⟩, ⟨hS₁, hSω₁, hev₁⟩, hM⟩ :=
    hχ.exists_path_forall_apply_eq hσ cov htor hJ hKs hKt hJp hKsp hKtp hH₀ hH₁ hx₀ hx₁ h₀ h₁
  exact isFredholm_jetOperator_comp_subtypeL_of_tendsto_of_two_le hSc hbot htop
    (hS₀ ▸ h₀.isUnitaryOrbitFrame.contDiff_trivializedCoeff.of_le (by norm_num))
    (hS₁ ▸ h₁.isUnitaryOrbitFrame.contDiff_trivializedCoeff.of_le (by norm_num))
    hSω₀ hSω₁ hev₀ hev₁ (.of_forall hM) hp2 hpt

/-- The index of the linearized Floer operator along a cylinder, in the frames
`ρ = dφ_{0,t}(x(0)) ∘ Ψ_t` along the orbits: the difference of the Conley–Zehnder indices of the
linearized flows read in these frames. -/
private theorem index_eq_frameConleyZehnderIndex_sub
    {hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H₀ p.1) p.2⟩ : TangentBundle I M))}
    {hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H₁ p.1) p.2⟩ : TangentBundle I M))}
    {ρ₀ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x₀ t)}
    {ρ₁ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x₁ t)}
    (hρ₀ : IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x₀) ρ₀)
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x₁) ρ₁)
    (hρΨ₀ : ∀ t v, ρ₀ t v = orbitLinearizedFlow hX₀ x₀ t (Ψ₀ t v))
    (hρΨ₁ : ∀ t v, ρ₁ t v = orbitLinearizedFlow hX₁ x₁ t (Ψ₁ t v))
    (hσ₀ : ∀ t a b, σ.eval₂ (orbitLoop x₀ t) (orbitLinearizedFlow hX₀ x₀ t a)
      (orbitLinearizedFlow hX₀ x₀ t b) = σ.eval₂ (orbitLoop x₀ 0) a b)
    (hσ₁ : ∀ t a b, σ.eval₂ (orbitLoop x₁ t) (orbitLinearizedFlow hX₁ x₁ t a)
      (orbitLinearizedFlow hX₁ x₁ t b) = σ.eval₂ (orbitLoop x₁ 0) a b) :
    (((jetOperator 2 stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (CylinderSobolev.H1 F).subtypeL).index : ℝ) =
      frameConleyZehnderIndex (imInnerSymplecticForm F) hρ₁
          (continuous_orbitLinearizedFlow hX₁ x₁) hσ₁ -
        frameConleyZehnderIndex (imInnerSymplecticForm F) hρ₀
          (continuous_orbitLinearizedFlow hX₀ x₀) hσ₀ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨S, S₀, S₁, hSc, hbot, htop, ⟨hS₀, hSω₀, hev₀⟩, ⟨hS₁, hSω₁, hev₁⟩, hM⟩ :=
    hχ.exists_path_forall_apply_eq hσ cov htor hJ hKs hKt hJp hKsp hKtp hH₀ hH₁ hx₀ hx₁ h₀ h₁
  have hc₀ : Continuous fun t : ℝ ↦ S₀ t := S₀.continuous.comp (AddCircle.continuous_mk' 1)
  have hc₁ : Continuous fun t : ℝ ↦ S₁ t := S₁.continuous.comp (AddCircle.continuous_mk' 1)
  rw [index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub hSc hbot htop hSω₀ hSω₁ hev₀ hev₁
    (.of_forall hM) (propagatorPath hc₀) (propagatorPath hc₁)
    (imInnerSymplecticForm_propagatorPath_apply hc₀ fun t ↦ hSω₀ t)
    (imInnerSymplecticForm_propagatorPath_apply hc₁ fun t ↦ hSω₁ t)
    (propagatorPath_apply hc₀) (propagatorPath_apply hc₁)]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine conleyZehnderIndex_propagatorPath_eq_frameConleyZehnderIndex hρ₁ _ hσ₁ hc₁
      (fun t ↦ hSω₁ t) ?_
    rw [hS₁]
    exact h₁.isUnitaryOrbitFrame.apply_dysonSeriesLeft_eq_orbitLinearizedFlow hρΨ₁
  · refine conleyZehnderIndex_propagatorPath_eq_frameConleyZehnderIndex hρ₀ _ hσ₀ hc₀
      (fun t ↦ hSω₀ t) ?_
    rw [hS₀]
    exact h₀.isUnitaryOrbitFrame.apply_dysonSeriesLeft_eq_orbitLinearizedFlow hρΨ₀

end Fredholm

section Index

variable {M : Type} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}

variable (hχ : IsUnitaryCylinderFrame σ J u χ)
  (hσ : σ.IsSymplectic)
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
  (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
        (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
  (hKs : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ks) (z, u z))
  (hKt : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Kt) (z, u z))
  (hJp : ∀ z, J (z + (0, 1)) = J z) (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
  (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (hx₀ : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x₀.val 0))
  (hx₁ : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x₁.val 0))
  (h₀ : IsUnitaryOrbitEnd σ J Ks Kt u χ atBot H₀ J₀ x₀.val Θ₀ Ψ₀)
  (h₁ : IsUnitaryOrbitEnd σ J Ks Kt u χ atTop H₁ J₁ x₁.val Θ₁ Ψ₁)
include hχ hσ htor hJ hKs hKt hJp hKsp hKtp hH₀ hH₁ hx₀ hx₁ h₀ h₁

/-- **The index of the linearized Floer operator along a cylinder.** Let `(M, σ)` be a symplectic
manifold, let the almost complex structures `J` and the perturbation `Ks ds + Kt dt` on the cylinder
be one-periodic in `t`, with `J` of class `C¹` and `Ks`, `Kt` of class `C²` near the graph of a map
`u`, and let `χ` be a unitary frame along `u`. Suppose that `u`, with this frame, converges at the
ends `s → -∞` and `s → ∞` to contractible one-periodic orbits `x₀` and `x₁` of smooth Hamiltonians,
nondegenerate as fixed points of the time-one maps (`TauCeti.Floer.IsUnitaryOrbitEnd`). Then for all
cap classes `κ₀` of `x₀` and `κ₁` of `x₁`, the linearized Floer operator along `u`, read in the
frame `χ` as an operator `W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)`, has index

`μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)`,

where `A` is the class of the period group by which `κ₀` differs from the cap of `x₀` obtained by
following `κ₁` along `u`, `c₁(A)` is the value on `A` of a homomorphism `c` on `H₂(M; ℤ)` which is
the first Chern number of `σ` on spherical classes (the hypothesis `hc`), and `μ` is the grading of
capped orbits (`TauCeti.Floer.CappedOrbit.grading`). -/
theorem index_jetOperator_floerFrameConformalJetCoeff
    (κ₀ : OrbitCapClass ω c x₀) (κ₁ : OrbitCapClass ω c x₁) :
    ((jetOperator 2 stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (CylinderSobolev.H1 F).subtypeL).index =
      CappedOrbit.grading (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₁)
          hσ (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
          (fun t ↦ (hH₁.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
          hc ⟨x₁, κ₁⟩ -
        CappedOrbit.grading (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₀)
          hσ (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
          (fun t ↦ (hH₀.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
          hc ⟨x₀, κ₀⟩ +
        2 * PeriodGroup.chern _ _ (κ₀ -ᵥ OrbitCapClass.transportAlong
          (cylinderLoopHomotopy hχ.contMDiff_map.continuous hχ.map_zero_eq_map_one
            (h₀.tendsto_cylinderLoops _) (h₁.tendsto_cylinderLoops _)) κ₁) := by
  have hω := hσ.isNondegenerate
  have hX₀ := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₀
  have hX₁ := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₁
  have hHam₀ (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H₀ t) :=
    (hH₀.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  have hHam₁ (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H₁ t) :=
    (hH₁.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  obtain ⟨ρ₀, hρ₀, hρΨ₀⟩ := h₀.isUnitaryOrbitFrame.exists_isSymplecticFrame_orbitLoop hσ hHam₀
    (hX₀.of_le (by simp))
  obtain ⟨ρ₁, hρ₁, hρΨ₁⟩ := h₁.isUnitaryOrbitFrame.exists_isSymplecticFrame_orbitLoop hσ hHam₁
    (hX₁.of_le (by simp))
  have hσ₀ := eval₂_orbitLinearizedFlow hσ.isClosed
    (fun _ ↦ hω.isHamiltonianVectorField_hamiltonianVectorField _) hHam₀ (hX₀.of_le (by simp)) x₀
  have hσ₁ := eval₂_orbitLinearizedFlow hσ.isClosed
    (fun _ ↦ hω.isHamiltonianVectorField_hamiltonianVectorField _) hHam₁ (hX₁.of_le (by simp)) x₁
  have hF := hχ.isCylinderFrame h₀ h₁ (hX₀.of_le (by simp)) (hX₁.of_le (by simp)) hρ₀ hρ₁ hρΨ₀ hρΨ₁
  have hidx := hχ.index_eq_frameConleyZehnderIndex_sub hσ cov htor hJ hKs hKt hJp hKsp hKtp
    (hH₀.of_le (by simp)) (hH₁.of_le (by simp)) hx₀ hx₁ h₀ h₁ hρ₀ hρ₁ hρΨ₀ hρΨ₁ hσ₀ hσ₁
  have hgr := hF.two_mul_chern_add_grading_sub_eq hω (hc _) (hc _)
    (exists_isSmoothBasedCap_orbitLoop hX₀ x₀) (exists_isSmoothBasedCap_orbitLoop hX₁ x₁)
    (continuous_orbitLinearizedFlow _ x₀) (continuous_orbitLinearizedFlow _ x₁) hσ₀ hσ₁
    (orbitLinearizedFlow_zero _ x₀) (orbitLinearizedFlow_zero _ x₁)
    ((isNondegenerateFixedPt_iff_orbitLinearizedFlow _ x₀).1 hx₀)
    ((isNondegenerateFixedPt_iff_orbitLinearizedFlow _ x₁).1 hx₁)
    (OrbitCapClass.toSphericalCapClass κ₀) (OrbitCapClass.toSphericalCapClass κ₁)
  have h := Int.cast_injective (hidx.trans hgr.symm)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (CappedOrbit.grading_def _ _ _ _ _ _).symm (CappedOrbit.grading_def _ _ _ _ _ _).symm) rfl)
  rw [h, OrbitCapClass.vsub_def, OrbitCapClass.toSphericalCapClass_transportAlong,
    SphericalCapClass.neg_vsub_eq_vsub_rev]
  exact (add_sub_assoc _ _ _).trans (add_comm _ _)

/-- **The index for matched caps.** Under the hypotheses of
`TauCeti.Floer.IsUnitaryCylinderFrame.index_jetOperator_floerFrameConformalJetCoeff`, if the output
`x₀` is capped by following the cap class `κ₁` of the input `x₁` along `u`, the linearized Floer
operator along `u` has index `μ(x₁, κ₁) - μ(x₀, κ₀)`, the difference of the gradings. -/
theorem index_jetOperator_floerFrameConformalJetCoeff_transportAlong (κ₁ : OrbitCapClass ω c x₁) :
    ((jetOperator 2 stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (CylinderSobolev.H1 F).subtypeL).index =
      CappedOrbit.grading (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₁)
          hσ (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
          (fun t ↦ (hH₁.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
          hc ⟨x₁, κ₁⟩ -
        CappedOrbit.grading (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₀)
          hσ (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
          (fun t ↦ (hH₀.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
          hc ⟨x₀, OrbitCapClass.transportAlong
            (cylinderLoopHomotopy hχ.contMDiff_map.continuous hχ.map_zero_eq_map_one
              (h₀.tendsto_cylinderLoops _) (h₁.tendsto_cylinderLoops _)) κ₁⟩ := by
  refine (hχ.index_jetOperator_floerFrameConformalJetCoeff hσ hc cov htor hJ hKs hKt hJp hKsp hKtp
    hH₀ hH₁ hx₀ hx₁ h₀ h₁ (OrbitCapClass.transportAlong _ κ₁) κ₁).trans (add_eq_left.2 ?_)
  have h (q : OrbitCapClass ω c x₀) : 2 * PeriodGroup.chern _ _ (q -ᵥ q) = 0 := by
    rw [OrbitCapClass.vsub_def, SphericalCapClass.vsub_eq_zero_iff_eq.2 rfl, neg_zero, map_zero,
      mul_zero]
  exact h _

end Index

end IsUnitaryCylinderFrame

end TauCeti.Floer
