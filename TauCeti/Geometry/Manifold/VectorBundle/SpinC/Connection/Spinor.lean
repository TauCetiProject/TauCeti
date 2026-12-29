/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Gauge

/-!
# The `Spinᶜ` connection on the spinor bundle `W = W⁺ ⊕ W⁻`

Let `P` be a smooth principal `Spinᶜ(4)`-bundle over `B`, with half-spinor bundles
`W^ε = P ×_{Spinᶜ(4)} W^ε` (`Orientation.spinorBundle`) associated with the `ε`-eigenspaces of the
chirality element `Γ` of a Clifford module, and let `A` be a connection form on `P`. The spinor
bundle is `W = W⁺ ⊕ W⁻ = W^1 ×ᵇ W^{-1}`, and `Γ` acts on it by `(ψ⁺, ψ⁻) ↦ (ψ⁺, -ψ⁻)`. The
**`Spinᶜ` connection** `∇_A` on `W` (`Orientation.spinorCovariantDerivative`) is the direct sum
(`CovariantDerivative.prod`) of the connections `A` induces on `W⁺` and on `W⁻`
(`TauCeti.AssociatedBundle.covariantDerivative`). The representation of `Spinᶜ(4)` on the Clifford
module preserves its chirality eigenspaces, so the bundle associated with the whole module is
identified with `W⁺ ⊕ W⁻` (`TauCeti.AssociatedBundle.prodContinuousLinearEquiv`); that the
connection induced on it corresponds to `∇_A` under this identification is not proved here. This
file records the statements of the `Spinᶜ` connection on `W` that follow from those on its
summands:

* `∇_A` **preserves `Γ`**: `∇_A (Γ ψ) = Γ ∇_A ψ`
  (`Orientation.spinorCovariantDerivative_apply_neg_snd`);
* **the factor `1/2`**: translating `A` by the central lift `ã` of a real one-form `a`, which
  changes the connection on the determinant line by `i a`, changes `∇_A` by `(i a / 2) Id`
  (`Orientation.spinorCovariantDerivative_add_mpullback_proj_realDetLiftForm_apply`);
* **active gauge covariance**: for a smooth `u : B → U(1)`,
  `∇_(A - 2 u⁻¹ du) (u ψ) = u ∇_A ψ`
  (`Orientation.spinorCovariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul`).

Its curvature is the direct sum of the curvatures of the two summands
(`CovariantDerivative.curvatureOperator_prod_apply`), and it is Clifford compatible with a
multiplication exchanging `W⁺` and `W⁻` as soon as the two pieces of that multiplication satisfy
the Leibniz rule (`CovariantDerivative.isCliffordCompatibleAt_prod`).

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §1.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
open scoped Manifold ContDiff

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SpinC P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle SpinC P] [∀ x, MulAction SpinCᵐᵒᵖ (P x)] [PrincipalBundle SpinC P]
  [ContMDiffFiberBundle ∞ SpinC P IB I]

variable (o hQ b ρ) in
/-- The **`Spinᶜ` connection** `∇_A` of a connection form `A` on a principal `Spinᶜ(4)`-bundle `P`,
on the spinor bundle `W = W⁺ ⊕ W⁻`: the direct sum of the covariant derivatives `A` induces on the
half-spinor bundles `W⁺ = W^1` and `W⁻ = W^{-1}`. -/
def spinorCovariantDerivative
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1) :
    CovariantDerivative IB (SpinCHalfSpinor o hQ b ρ 1 × SpinCHalfSpinor o hQ b ρ (-(1 : ℂ)))
      (o.spinorBundle hQ b ρ 1 P ×ᵇ o.spinorBundle hQ b ρ (-(1 : ℂ)) P) :=
  (AssociatedBundle.covariantDerivative A).prod (AssociatedBundle.covariantDerivative A)

/-- The `Spinᶜ` connection on `W = W⁺ ⊕ W⁻` is `∇_A (ψ⁺, ψ⁻) = (∇_A ψ⁺, ∇_A ψ⁻)`. -/
@[simp]
theorem spinorCovariantDerivative_apply
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    (ψ : ∀ y, o.spinorBundle hQ b ρ 1 P y × o.spinorBundle hQ b ρ (-(1 : ℂ)) P y) (x : B)
    (v : TangentSpace IB x) :
    spinorCovariantDerivative o hQ b ρ A ψ x v =
      (AssociatedBundle.covariantDerivative A (fun y ↦ (ψ y).1) x v,
        AssociatedBundle.covariantDerivative A (fun y ↦ (ψ y).2) x v) :=
  CovariantDerivative.prod_apply _ _ ψ x v

/-- **The `Spinᶜ` connection preserves `Γ`.** On `W = W⁺ ⊕ W⁻` the chirality acts by
`Γ (ψ⁺, ψ⁻) = (ψ⁺, -ψ⁻)`, and `∇_A (Γ ψ) = Γ ∇_A ψ` for a spinor whose negative part is
differentiable at the base point. -/
theorem spinorCovariantDerivative_apply_neg_snd
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    {ψ : ∀ y, o.spinorBundle hQ b ρ 1 P y × o.spinorBundle hQ b ρ (-(1 : ℂ)) P y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ (-(1 : ℂ))))
      (fun y ↦ TotalSpace.mk' (SpinCHalfSpinor o hQ b ρ (-(1 : ℂ))) y (ψ y).2) x)
    (v : TangentSpace IB x) :
    spinorCovariantDerivative o hQ b ρ A (fun y ↦ ((ψ y).1, -(ψ y).2)) x v =
      ((spinorCovariantDerivative o hQ b ρ A ψ x v).1,
        -(spinorCovariantDerivative o hQ b ρ A ψ x v).2) :=
  CovariantDerivative.prod_apply_neg_snd _ _ hψ v

/-- **The `Spinᶜ` connection on `W` changes by `i a / 2`.** Translating a connection form `A` by
the central lift of a real one-form `a`, which changes the connection on the determinant line by
`i a`, changes the `Spinᶜ` connection on `W = W⁺ ⊕ W⁻` by half of it:
`∇_(A + π^* ã) ψ = ∇_A ψ + (i a / 2) ψ`. -/
theorem spinorCovariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1)
    (ψ : ∀ y, o.spinorBundle hQ b ρ 1 P y × o.spinorBundle hQ b ρ (-(1 : ℂ)) P y) {x : B}
    (v : TangentSpace IB x) :
    spinorCovariantDerivative o hQ b ρ (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a)) ψ x v =
      spinorCovariantDerivative o hQ b ρ A ψ x v + ((a.val x ![v] : ℂ) / 2 * Complex.I) • ψ x := by
  -- The central circle acts on both half-spinor models with weight one.
  have hk (ε : ℂ) (z : Circle) (w : SpinCHalfSpinor o hQ b ρ ε) :
      spinCGroup.ofCircle _ hpos z • w = (z : ℂ) ^ (1 : ℤ) • w := by
    rw [SpinCHalfSpinor.ofCircle_smul, zpow_one]
  refine Prod.ext ?_ ?_ <;>
    simp only [spinorCovariantDerivative_apply,
      AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply 1 (hk _),
      Int.cast_one, one_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]

/-- **Active gauge covariance of the `Spinᶜ` connection on `W`.** For a smooth map
`u : B → U(1)`, with `u⁻¹ du = i λ_u`, translating a connection form `A` by the central lift of
`-2 λ_u`, which changes the connection on the determinant line by `-2 u⁻¹ du`, intertwines
multiplication by `u` on spinors: `∇_(A - 2 u⁻¹ du) (u ψ) = u ∇_A ψ` for a spinor `ψ`
differentiable at the base point. -/
theorem spinorCovariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul
    {A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : PrincipalBundle.IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, o.spinorBundle hQ b ρ 1 P y × o.spinorBundle hQ b ρ (-(1 : ℂ)) P y} {x : B}
    (hψ : MDifferentiableAt IB
      (IB.prod 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ 1 × SpinCHalfSpinor o hQ b ρ (-(1 : ℂ))))
      (fun y ↦ TotalSpace.mk' (SpinCHalfSpinor o hQ b ρ 1 × SpinCHalfSpinor o hQ b ρ (-(1 : ℂ)))
        (E := o.spinorBundle hQ b ρ 1 P ×ᵇ o.spinorBundle hQ b ρ (-(1 : ℂ)) P) y (ψ y)) x)
    (v : TangentSpace IB x) :
    spinorCovariantDerivative o hQ b ρ (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ (u y : ℂ) • ψ y) x v =
      (u x : ℂ) • spinorCovariantDerivative o hQ b ρ A ψ x v := by
  rw [Bundle.mdifferentiableAt_section_prod_iff] at hψ
  simp only [spinorCovariantDerivative_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul hA u hψ.1 v,
    covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul hA u hψ.2 v]

end Orientation
