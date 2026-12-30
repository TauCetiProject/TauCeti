/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Reducible.Basic
public import TauCeti.Geometry.Manifold.DeRham.LogDeriv
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle

/-!
# The torsor of reducible Seiberg–Witten solutions modulo gauge

Let `s` be a `Spinᶜ` structure over a closed oriented Riemannian four-manifold `B`, and let the
perturbation `η` lie on the wall of `s`, so that the Seiberg–Witten equations have solutions
`(A, 0)`. This file describes these reducible solutions up to gauge transformations.

* **Two reducible solutions differ by a closed form.** If `(A, 0)` and `(A + i θ, 0)` are solutions,
  then `(dθ)⁺ = 0`. An exact form with vanishing self-dual part on a closed manifold is zero, so
  `dθ = 0`. Conversely `(A + i θ, 0)` is a solution for every closed `θ`.
* **The gauge group acts through periods.** A gauge transformation `u` sends `A` to
  `A + i (-2 λ_u)`, `λ_u = -i dlog u`, and the forms `λ_u` are the closed forms with periods in
  `2πℤ`. So `(A, 0)` and `(A + i θ, 0)` are gauge equivalent exactly when the periods of `θ` lie in
  `4πℤ`, that is `[θ] ∈ 4π H¹(B; ℤ)`.

Hence the reducible solutions modulo gauge are a torsor for `H¹(B; ℝ) / 4π H¹(B; ℤ)`. The lattice is
written `2 • 2π H¹(B; ℤ)`, twice `TauCeti.deRhamCohomology.circlePeriodLattice`. The factor `2` is
there because `A` is a connection on the determinant line, on which `u` acts by `u²`.

The spaces are spaces of smooth objects and are considered as sets. No topology is constructed on
them.

## Main definitions

* `TauCeti.SpinCStructure.reducibleSolutions`: the gauge-invariant set of reducible solutions.
* `TauCeti.SpinCStructure.ReducibleModuli`: the reducible solutions modulo gauge.
* `TauCeti.SpinCStructure.reducibleModuliDifference`: the difference of two classes of reducible
  solutions, in `H¹(B; ℝ) / 4π H¹(B; ℤ)`.
* `TauCeti.SpinCStructure.reducibleModuliAddTorsor`: the torsor structure.

## Main results

* `TauCeti.SpinCStructure.nonempty_reducibleModuli_iff`: there are reducible solutions exactly on
  the wall.
* `TauCeti.SpinCStructure.existsUnique_closedForm_connection_eq_add`: two reducible solutions
  differ by a unique closed form.
* `TauCeti.SpinCStructure.MonopoleConfiguration.exists_smul_eq_iff_mk_mem`: the criterion for gauge
  equivalence.
* `TauCeti.SpinCStructure.subsingleton_reducibleModuli`: if `H¹(B; ℝ) = 0`, all reducible solutions
  are gauge equivalent.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, Proposition 4, pp. 4–6.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.deRhamCohomology (circlePeriodLattice)
open scoped ContDiff Manifold InnerProductSpace Pointwise

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}

/-! ### Reducible solutions -/

section Solutions

variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [IB.Boundaryless]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov}
  {om : Manifold.Orientation IB B (Fin (2 + 2))}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {η : SmoothForm IB B ℝ 2}

/-- The gauge group `C^∞(B, U(1))`. -/
local notation "𝒢" => C^∞⟮IB, B; 𝓡 1, Circle⟯

/-- The pullback `π^* (i θ)` to the determinant circle bundle. -/
local notation "lift" θ:max => SmoothForm.mpullback _
  (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
  (SmoothForm.mapCoeff realToCircleLieAlgebra θ)

section SigmaCompact

variable [SigmaCompactSpace B]

variable (o hQ b ρ hρ hs hcov η) in
/-- **The reducible solutions** `(A, 0)` of the Seiberg–Witten equations with perturbation `η`, as a
gauge-invariant subset of the configurations. -/
def reducibleSolutions : SubMulAction 𝒢 (s.MonopoleConfiguration o hQ b ρ hρ IB) where
  carrier := {c | c.IsSolution hs hcov η ∧ c.spinor = 0}
  smul_mem' u c hc := ⟨(MonopoleConfiguration.isSolution_smul_iff u).2 hc.1,
    (MonopoleConfiguration.spinor_smul_eq_zero_iff u c).2 hc.2⟩

/-- A reducible solution is a solution with zero spinor. -/
@[simp]
theorem mem_reducibleSolutions {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    c ∈ reducibleSolutions o hQ b ρ hρ hs hcov η ↔ c.IsSolution hs hcov η ∧ c.spinor = 0 :=
  Iff.rfl

variable (o hQ b ρ hρ hs hcov η) in
/-- **The reducible solutions modulo gauge**: the orbits of the smooth gauge group on the solutions
`(A, 0)`, as a set. -/
abbrev ReducibleModuli : Type _ :=
  MulAction.orbitRel.Quotient 𝒢 (reducibleSolutions o hQ b ρ hρ hs hcov η)

/-- **Translating a reducible solution by a closed one-form.** For a reducible solution `(A, 0)` and
a closed real one-form `θ`, the pair `(A + i θ, 0)` is a reducible solution. -/
def translateReducible (θ : closedForms IB B 1)
    (c : reducibleSolutions o hQ b ρ hρ hs hcov η) : reducibleSolutions o hQ b ρ hρ hs hcov η :=
  ⟨⟨⟨c.val.connection.val + lift θ.val, mem_connectionForms_iff.2
      (c.val.connection.isConnectionForm.add_mpullback_proj _)⟩, 0⟩, by
    refine ⟨(MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero hom rfl).2 ?_, rfl⟩
    rw [c.val.connection.isConnectionForm.circleCurvature_eq_add_mextDerivₗ _ (θ := θ.val) rfl,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 θ.property, add_zero]
    exact (MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero hom c.property.2).1 c.property.1⟩

/-- The connection of the translate of `(A, 0)` by `θ` is `A + i θ`. -/
@[simp]
theorem coe_connection_translateReducible (θ : closedForms IB B 1)
    (c : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    (translateReducible hom θ c).val.connection.val = c.val.connection.val + lift θ.val :=
  (rfl)

/-- Translating by the zero form is the identity. -/
@[simp]
theorem translateReducible_zero (c : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    translateReducible hom 0 c = c := by
  refine Subtype.ext (MonopoleConfiguration.ext (Subtype.ext ?_) c.property.2.symm)
  simp only [coe_connection_translateReducible, ZeroMemClass.coe_zero, map_zero, add_zero]

/-- Translating by `θ + θ'` is translating by `θ'` and then by `θ`. -/
theorem translateReducible_add (θ θ' : closedForms IB B 1)
    (c : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    translateReducible hom (θ + θ') c = translateReducible hom θ (translateReducible hom θ' c) := by
  refine Subtype.ext (MonopoleConfiguration.ext (Subtype.ext ?_) rfl)
  simp only [coe_connection_translateReducible, Submodule.coe_add, map_add]
  abel

/-- **Translation commutes with the gauge action.** -/
theorem translateReducible_smul (θ : closedForms IB B 1) (u : 𝒢)
    (c : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    translateReducible hom θ (u • c) = u • translateReducible hom θ c := by
  refine Subtype.ext (MonopoleConfiguration.ext (Subtype.ext ?_)
    ((MonopoleConfiguration.spinor_smul_eq_zero_iff u _).2 rfl).symm)
  simp only [coe_connection_translateReducible, SubMulAction.val_smul,
    MonopoleConfiguration.coe_connection_smul]
  abel

include hom in
/-- **There are reducible solutions exactly when `η` lies on the wall.** -/
theorem nonempty_reducibleModuli_iff :
    Nonempty (ReducibleModuli o hQ b ρ hρ hs hcov η) ↔ η ∈ s.reducibleWall om := by
  rw [← exists_isSolution_and_spinor_eq_zero_iff (o := o) (hQ := hQ) (ρ := ρ) (hρ := hρ) (hs := hs)
    (hcov := hcov) hom, nonempty_quotient_iff, nonempty_subtype]
  exact exists_congr fun _ ↦ mem_reducibleSolutions

end SigmaCompact


section Compact

variable [CompactSpace B]

include hom in
/-- **Two reducible solutions differ by a closed one-form**: for solutions `(A, 0)` and `(A', 0)`
there is exactly one closed real one-form `θ` with `A = A' + i θ`. -/
theorem existsUnique_closedForm_connection_eq_add
    (c c' : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    ∃! θ : closedForms IB B 1,
      c.val.connection.val = c'.val.connection.val + lift θ.val := by
  obtain ⟨θ, hθ, huniq⟩ :=
    c'.val.connection.isConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff
      c.val.connection.isConnectionForm
  beta_reduce at hθ
  have h := (MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero hom c.property.2).1 c.property.1
  have h' := (MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero hom
    c'.property.2).1 c'.property.1
  rw [c'.val.connection.isConnectionForm.circleCurvature_eq_add_mextDerivₗ _ hθ, map_add, h',
    add_eq_left] at h
  have hd : mextDerivₗ IB 1 θ = 0 :=
    SmoothForm.eq_zero_of_selfDualPart_eq_zero om (by rw [exactForms_succ]; exact ⟨θ, rfl⟩)
      (by simp [compactlySupportedForms_eq_top]) h
  exact ⟨⟨θ, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).2 hd⟩, hθ,
    fun θ' hθ' ↦ Subtype.ext (huniq θ'.val hθ')⟩

end Compact

end Solutions

/-! ### Gauge equivalence and the torsor

The lattice `4π H¹(B; ℤ)` is defined for a base in the lowest universe. -/

section Gauge

variable {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]

/-- The gauge group `C^∞(B, U(1))`. -/
local notation "𝒢" => C^∞⟮IB, B; 𝓡 1, Circle⟯

/-- `H¹(B; ℝ)`. -/
local notation "H¹" => deRhamCohomology IB B 1

/-- The lattice `4π H¹(B; ℤ)`. -/
local notation "Λ" => (2 : ℝ) • circlePeriodLattice IB B

/-- The pullback `π^* (i θ)` to the determinant circle bundle. -/
local notation "lift" θ:max => SmoothForm.mpullback _
  (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
  (SmoothForm.mapCoeff realToCircleLieAlgebra θ)

section Configuration

variable {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s : SpinCStructure F E 4} [ContMDiffFiberBundle ∞ SpinC s.P IB IC]

/-- **Gauge equivalence of reducible configurations.** Reducible configurations `(A, 0)` and
`(A + i θ, 0)`, for a closed real one-form `θ`, are gauge equivalent exactly when the class of `θ`
lies in `4π H¹(B; ℤ)`. -/
theorem MonopoleConfiguration.exists_smul_eq_iff_mk_mem
    {c c' : s.MonopoleConfiguration o hQ b ρ hρ IB} (hc : c.spinor = 0) (hc' : c'.spinor = 0)
    {θ : closedForms IB B 1} (hθ : c'.connection.val = c.connection.val + lift θ.val) :
    (∃ u : 𝒢, u • c = c') ↔ deRhamCohomology.mk IB 1 θ ∈ Λ := by
  rw [AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem₀ two_ne_zero,
    ← _root_.map_smul, deRhamCohomology.mk_mem_circlePeriodLattice_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have h : (-2 : ℝ) • u.circleLogDeriv = θ.val :=
      mpullback_proj_mapCoeff_realToCircleLieAlgebra_injective
        (add_left_cancel ((coe_connection_smul u c).symm.trans hθ))
    refine ⟨u⁻¹, ?_⟩
    rw [ContMDiffMap.circleLogDeriv_inv, Submodule.coe_smul, ← h, smul_smul]
    norm_num
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, MonopoleConfiguration.ext (Subtype.ext ?_) ?_⟩
    · rw [coe_connection_smul, hθ, ContMDiffMap.circleLogDeriv_inv, hu, Submodule.coe_smul,
        smul_neg, smul_smul]
      norm_num
    · exact ((spinor_smul_eq_zero_iff _ _).2 hc).trans hc'.symm

end Configuration

/-! ### Reducible solutions modulo gauge -/

section Torsor

variable [IB.Boundaryless]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov}
  {om : Manifold.Orientation IB B (Fin (2 + 2))}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {η : SmoothForm IB B ℝ 2}
  [CompactSpace B]

/-- The class in `H¹(B; ℝ)` of the closed form `θ` with `A = A' + i θ`. -/
private def differenceClass (c c' : reducibleSolutions o hQ b ρ hρ hs hcov η) : H¹ :=
  deRhamCohomology.mk IB 1
    (existsUnique_closedForm_connection_eq_add hom c c').choose

private theorem differenceClass_eq {c c' : reducibleSolutions o hQ b ρ hρ hs hcov η}
    {θ : closedForms IB B 1}
    (h : c.val.connection.val = c'.val.connection.val + lift θ.val) :
    differenceClass hom c c' = deRhamCohomology.mk IB 1 θ :=
  congrArg _ ((existsUnique_closedForm_connection_eq_add hom c c').unique
    (existsUnique_closedForm_connection_eq_add hom c c').choose_spec.1 h)

private theorem differenceClass_add_differenceClass_cancel
    (c c' c'' : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    differenceClass hom c c' + differenceClass hom c' c'' = differenceClass hom c c'' := by
  obtain ⟨θ, hθ, -⟩ := existsUnique_closedForm_connection_eq_add hom c c'
  obtain ⟨θ', hθ', -⟩ := existsUnique_closedForm_connection_eq_add hom c' c''
  rw [differenceClass_eq hom hθ, differenceClass_eq hom hθ', ← map_add]
  refine (differenceClass_eq hom ?_).symm
  rw [hθ, hθ', Submodule.coe_add, map_add, map_add, add_assoc, add_comm (lift θ'.val)]

private theorem exists_smul_eq_iff (c c' : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    (∃ u : 𝒢, u • c = c') ↔ differenceClass hom c' c ∈ Λ := by
  obtain ⟨θ, hθ, -⟩ := existsUnique_closedForm_connection_eq_add hom c' c
  rw [differenceClass_eq hom hθ,
    ← MonopoleConfiguration.exists_smul_eq_iff_mk_mem c.property.2 c'.property.2 hθ]
  exact exists_congr fun u ↦ Subtype.ext_iff

/-- The **difference of two classes of reducible solutions**, in `H¹(B; ℝ) / 4π H¹(B; ℤ)`: the
difference of the classes of `(A + i θ, 0)` and `(A, 0)` is the class of `θ`. -/
def reducibleModuliDifference (x y : ReducibleModuli o hQ b ρ hρ hs hcov η) : H¹ ⧸ Λ :=
  Quotient.liftOn₂ x y (fun c c' ↦ (differenceClass hom c c' : H¹ ⧸ Λ)) <| by
    rintro c₁ c₂ d₁ d₂ h₁ h₂
    obtain ⟨u, hu⟩ := MulAction.orbitRel_apply.1 h₁
    obtain ⟨v, hv⟩ := MulAction.orbitRel_apply.1 h₂
    have hu' := (exists_smul_eq_iff hom d₁ c₁).1 ⟨u, hu⟩
    have hv' := (exists_smul_eq_iff hom d₂ c₂).1 ⟨v, hv⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, ← differenceClass_add_differenceClass_cancel hom c₁ d₁ c₂,
      ← differenceClass_add_differenceClass_cancel hom d₁ c₂ d₂]
    convert sub_mem hu' hv' using 1
    abel

/-- The difference of the classes of `(A + i θ, 0)` and `(A, 0)` is the class of `θ`. -/
theorem reducibleModuliDifference_mk {c c' : reducibleSolutions o hQ b ρ hρ hs hcov η}
    {θ : closedForms IB B 1}
    (h : c.val.connection.val = c'.val.connection.val + lift θ.val) :
    reducibleModuliDifference hom (Quotient.mk'' c) (Quotient.mk'' c') =
      (deRhamCohomology.mk IB 1 θ : H¹ ⧸ Λ) :=
  congrArg _ (differenceClass_eq hom h)

/-- Consecutive differences of classes of reducible solutions cancel:
`(x - y) + (y - z) = x - z`. -/
@[simp]
theorem reducibleModuliDifference_add_reducibleModuliDifference_cancel
    (x y z : ReducibleModuli o hQ b ρ hρ hs hcov η) :
    reducibleModuliDifference hom x y + reducibleModuliDifference hom y z =
      reducibleModuliDifference hom x z := by
  induction x, y using Quotient.inductionOn₂ with | h c d =>
  induction z using Quotient.inductionOn with | h e =>
  exact congrArg _ (differenceClass_add_differenceClass_cancel hom c d e)

/-- The difference of a class of reducible solutions with itself is zero. -/
@[simp]
theorem reducibleModuliDifference_self (x : ReducibleModuli o hQ b ρ hρ hs hcov η) :
    reducibleModuliDifference hom x x = 0 := by
  have h := reducibleModuliDifference_add_reducibleModuliDifference_cancel hom x x x
  rwa [add_eq_right] at h

/-- For a fixed class `y` of reducible solutions, `x ↦ x - y` is a bijection from the reducible
solutions modulo gauge onto `H¹(B; ℝ) / 4π H¹(B; ℤ)`. -/
theorem bijective_reducibleModuliDifference (y : ReducibleModuli o hQ b ρ hρ hs hcov η) :
    Function.Bijective (reducibleModuliDifference hom · y) := by
  constructor
  · intro x z h
    have h₀ : reducibleModuliDifference hom z x = 0 := by
      have h₁ := reducibleModuliDifference_add_reducibleModuliDifference_cancel hom z x y
      beta_reduce at h
      rwa [h, add_eq_right] at h₁
    induction x, z using Quotient.inductionOn₂ with | h c d =>
    exact TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2
      ((exists_smul_eq_iff hom c d).2 ((QuotientAddGroup.eq_zero_iff _).1 h₀))
  · intro g
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨θ, rfl⟩ := deRhamCohomology.mk_surjective IB 1 a
    induction y using Quotient.inductionOn with | h c =>
    exact ⟨Quotient.mk'' (translateReducible hom θ c), reducibleModuliDifference_mk hom rfl⟩

/-- Two classes of reducible solutions agree exactly when their difference is zero. -/
@[simp]
theorem reducibleModuliDifference_eq_zero_iff {x y : ReducibleModuli o hQ b ρ hρ hs hcov η} :
    reducibleModuliDifference hom x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ (bijective_reducibleModuliDifference hom y).injective ?_, ?_⟩
  · rw [h, reducibleModuliDifference_self]
  · rintro rfl
    exact reducibleModuliDifference_self hom x

include hom in
/-- **Reducible solutions are unique up to gauge when `H¹(B; ℝ) = 0`.** -/
theorem subsingleton_reducibleModuli [Subsingleton H¹] :
    Subsingleton (ReducibleModuli o hQ b ρ hρ hs hcov η) :=
  ⟨fun _ y ↦ (bijective_reducibleModuliDifference hom y).injective <|
    (QuotientAddGroup.mk_surjective.subsingleton).elim _ _⟩

/-- **The reducible solutions modulo gauge form a torsor for `H¹(B; ℝ) / 4π H¹(B; ℤ)`** when `η`
lies on the wall. The difference is `TauCeti.SpinCStructure.reducibleModuliDifference`, and the
class of a closed form `θ` sends the class of `(A, 0)` to that of `(A + i θ, 0)`
(`TauCeti.SpinCStructure.reducibleModuliAddTorsor_vadd_mk`). -/
abbrev reducibleModuliAddTorsor (hη : η ∈ s.reducibleWall om) :
    AddTorsor (H¹ ⧸ Λ) (ReducibleModuli o hQ b ρ hρ hs hcov η) where
  nonempty := (nonempty_reducibleModuli_iff hom).2 hη
  vsub := reducibleModuliDifference hom
  vadd g y := (Equiv.ofBijective _ (bijective_reducibleModuliDifference hom y)).symm g
  zero_vadd y := (Equiv.symm_apply_eq _).2 (reducibleModuliDifference_self hom y).symm
  add_vadd g h y := (Equiv.symm_apply_eq _).2 <| Eq.symm <|
    (reducibleModuliDifference_add_reducibleModuliDifference_cancel hom _ _ y).symm.trans <|
      congrArg₂ (· + ·)
      ((Equiv.ofBijective _ (bijective_reducibleModuliDifference hom _)).apply_symm_apply g)
      ((Equiv.ofBijective _ (bijective_reducibleModuliDifference hom y)).apply_symm_apply h)
  vsub_vadd' x y :=
    (Equiv.ofBijective _ (bijective_reducibleModuliDifference hom y)).symm_apply_apply x
  vadd_vsub' g y :=
    (Equiv.ofBijective _ (bijective_reducibleModuliDifference hom y)).apply_symm_apply g

/-- In the torsor of reducible solutions modulo gauge, the difference is
`TauCeti.SpinCStructure.reducibleModuliDifference`. -/
theorem reducibleModuliAddTorsor_vsub (hη : η ∈ s.reducibleWall om)
    (x y : ReducibleModuli o hQ b ρ hρ hs hcov η) :
    (letI := reducibleModuliAddTorsor (hQ := hQ) (hρ := hρ) (hs := hs) (hcov := hcov) hom hη;
      x -ᵥ y) = reducibleModuliDifference hom x y :=
  (rfl)

/-- In the torsor of reducible solutions modulo gauge, the class of a closed form `θ` sends the
class of `(A, 0)` to the class of `(A + i θ, 0)`. -/
theorem reducibleModuliAddTorsor_vadd_mk (hη : η ∈ s.reducibleWall om)
    (θ : closedForms IB B 1) (c : reducibleSolutions o hQ b ρ hρ hs hcov η) :
    (letI := reducibleModuliAddTorsor (hQ := hQ) (hρ := hρ) (hs := hs) (hcov := hcov) hom hη;
      (deRhamCohomology.mk IB 1 θ : H¹ ⧸ Λ) +ᵥ
        (Quotient.mk'' c : ReducibleModuli o hQ b ρ hρ hs hcov η)) =
      Quotient.mk'' (translateReducible hom θ c) :=
  (Equiv.symm_apply_eq _).2 (reducibleModuliDifference_mk hom rfl).symm

end Torsor

end Gauge

end TauCeti.SpinCStructure
