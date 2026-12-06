/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.SpinC
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection

/-!
# The curvature of a `Spinᶜ` connection on spinors

Let `R` be a smooth principal `Spinᶜ(n)`-bundle over `B` with a smooth map `f : R → P ×_B Q` into
the fibre product of a principal `SO(n)`-bundle `P` and a principal circle bundle `Q`, as for a
`Spinᶜ` structure, where `P` is the oriented orthonormal frame bundle and `Q` the circle bundle of
the determinant line `L`. Connection forms `A` on `P` and `A'` on `Q` lift to the `Spinᶜ`
connection form `ω = e⁻¹ ∘ f^* (A, A')` on `R`
(`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`), through the isomorphism
`e : spinᶜ(n) ≃ so(n) × u(1)` of Lie algebras, the differential at the identity of
`[s, z] ↦ (π(s), z²)`. This file computes the curvature of the connections `ω` induces on
associated bundles, in particular the curvature `R^W` of the connection on the spinor bundle
`W^ε = R ×_{Spinᶜ(4)} W^ε` of a four-manifold (`Orientation.spinorBundle`):

`R^W = ρ_*(R_A) + (F_A' / 2) Id`.

Here `R_A` is the curvature of the `SO(n)`-connection `A`, acting on spinors through the spin Lie
algebra, `ρ_*(ξ) = ρ(e⁻¹(ξ, 0))`, and `F_A'` is the curvature of the circle connection `A'`, read
as an imaginary number. For the `Spinᶜ` connection of a Riemannian manifold, `A` is the
Levi-Civita connection, whose connection form on the frame bundle is not constructed here, and
`R_A` is the Riemann curvature.

**Splitting the curvature.** The curvature `F_ω` of the lift has, under `e`, the components
`f^* pr₁^* R_A` and `f^* pr₂^* F_A'`
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm` and
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm`), because
both components of `e` are differentials of homomorphisms and so preserve brackets. The curvature
of the connection induced on an associated bundle is `F_ω` acting through the infinitesimal action
(`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`), and
`F_ω = e⁻¹(f^* pr₁^* R_A, 0) + e⁻¹(0, f^* pr₂^* F_A')`.

**The factor `1 / 2`.** The inverse of `e` sends `(0, γ)` to the central direction `ι_*(γ / 2)`,
with `ι z = [1, z]` the central circle, since `[s, z] ↦ (π(s), z²)` doubles it. On a representation
on which the central circle acts with weight `k`, `ι_*(γ / 2)` acts by `k γ / 2`, with `γ` read as
an imaginary number through the inclusion `Circle → ℂ`
(`fundamentalLinearMap_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`).
So on the bundle associated with a representation of central weight `k`, in any dimension `n`,
the curvature is `ρ_*(R_A) + (k F_A' / 2) Id`
(`CliffordAlgebra.spinCGroup.curvatureOperator_covariantDerivative_spinCConnectionForm`).
Half-spinors have weight one, so the determinant part of the curvature acts on them by
`F_A' / 2`, while on the determinant line, of weight two, it acts by `F_A'`.

## Main results

* `fundamentalLinearMap_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`: the
  determinant direction `e⁻¹(0, γ)` acts with half the central weight.
* `CliffordAlgebra.spinCGroup.curvatureOperator_covariantDerivative_spinCConnectionForm`: the
  curvature of a `Spinᶜ(n)` connection on a representation of central weight `k` is
  `ρ_*(R_A) + (k F_A' / 2) Id`, along every `C²` local section of the principal bundle.
* `Orientation.curvatureOperator_covariantDerivative_spinCConnectionForm`: the curvature of the
  `Spinᶜ` connection on spinors is `ρ_*(R_A) + (F_A' / 2) Id`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D (the curvature of a `Spinᶜ` connection).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1 (the
  decomposition of the curvature of the `Spinᶜ` connection).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped Manifold ContDiff Topology Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace finrank_real_complex_fact'

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

/-! ### The determinant direction -/

namespace CliffordAlgebra.spinCGroup

section Weight

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

/-- **The determinant direction acts with half the central weight.** If the central circle acts on
a complex representation `V` of `Spinᶜ(n)` with weight `k`, `[1, z] • v = z ^ k • v`, then the
preimage `e⁻¹(0, γ)` of a tangent vector `γ` of the circle under `e : spinᶜ(n) ≃ so(n) × u(1)` acts
infinitesimally by multiplication by `k γ / 2`, where `γ` is read as an imaginary number through
the differential of `Circle → ℂ` at `1`. -/
theorem fundamentalLinearMap_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ V]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, V) 1
      (spinCGroup (realCliffordForm n 0) hQ) V] (k : ℤ)
    (hk : ∀ (z : Circle) (v : V), ofCircle _ hQ z • v = ((z : ℂ) ^ k) • v)
    (γ : GroupLieAlgebra (𝓡 1) Circle) (v : V) :
    fundamentalLinearMap (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
        (spinCGroup (realCliffordForm n 0) hQ) V
        ((realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).symm (0, γ)) v =
      ((k : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 γ / 2) • v := by
  rw [realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod,
    MonoidHom.groupLieAlgebraMap_apply]
  refine (fundamentalLinearMap_mfderiv_ofCircle n hQ k hk _ v).trans ?_
  rw [map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring_nf

end Weight

open FiberProd in
/-- **The curvature of a `Spinᶜ` connection on a representation of central weight `k`.** Let `ω`
be the `Spinᶜ` connection form of a connection form `A` on the principal `SO(n)`-bundle `P` and a
connection form `A'` on the circle bundle `Q`, along `f : R → P ×_B Q`, and suppose `ω` is a
connection form. Let the central circle act on the representation `V` with weight `k`. If a section
`σ` of `R ×_{Spinᶜ(n)} V` is `[s, u]` near `x`, for a local section `s` of `R` and a map `u` into
`V`, both `C²` at `x`, then for vector fields `X` and `Y` differentiable at `x`

`R^ω(X, Y) σ x = [s x, ρ(e⁻¹(R_A(X, Y), 0)) (u x) + (k F_A'(X, Y) / 2) u x]`,

where `R_A(X, Y)` and `F_A'(X, Y)` are the curvatures of `A` and `A'` pulled back to `B` along
`s` and `f`, and `F_A'(X, Y)` is read as an imaginary number through the differential of
`Circle → ℂ` at `1`. Here `βK`, `β` and `β'` are the brackets of `spinᶜ(n)`, `so(n)` and `u(1)`,
read on the model spaces. -/
theorem curvatureOperator_covariantDerivative_spinCConnectionForm
    {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {R : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)]
    [∀ x, TopologicalSpace (R x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) R]
    [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (R x)]
    [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) R]
    [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) R IB
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
    {P : B → Type*} [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(n)) P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(n)) P]
    [ContMDiffFiberBundle ∞ (SpecialOrthogonalUnitsRange(n)) P IB
      𝓘(ℝ, SpecialOrthogonalLieModel(n))]
    {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle Circle Q] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
    {f : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R →
      ManifoldTotalSpace (SpecialOrthogonalUnitsRange(n) × Circle) (FiberProd P Q)}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℝ V] [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) V]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, V) 1
      (spinCGroup (realCliffordForm n 0) hQ) V]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, V)
      (minSmoothness ℝ 2) (spinCGroup (realCliffordForm n 0) hQ) V] (k : ℤ)
    (hk : ∀ (z : Circle) (v : V), ofCircle _ hQ z • v = ((z : ℂ) ^ k) • v)
    {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
    {β : SpecialOrthogonalLieModel(n) →L[ℝ] SpecialOrthogonalLieModel(n) →L[ℝ]
      SpecialOrthogonalLieModel(n)}
    {β' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1)}
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n)), β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆)
    (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, SpecialOrthogonalLieModel(n)).prod (𝓡 1))) ∞ f)
    {A : SmoothForm (IB.prod 𝓘(ℝ, SpecialOrthogonalLieModel(n)))
      (ManifoldTotalSpace (SpecialOrthogonalUnitsRange(n)) P) (SpecialOrthogonalLieModel(n)) 1}
    {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hω : IsConnectionForm (FiberProd.spinCConnectionForm hQ hf A A'))
    {s : ∀ y, R y} {u : B → V}
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) R V y}
    {X Y : Π y : B, TangentSpace IB y} {x : B}
    (hs : ContMDiffAt IB (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) 2
      (fun y ↦ ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) R ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, V) 2 u x)
    (hX : MDifferentiableAt IB IB.tangent (fun y ↦ (X y : TangentBundle IB B)) x)
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x)
    (hσ : ∀ᶠ y in 𝓝 x,
      σ y = AssociatedBundle.mk (spinCGroup (realCliffordForm n 0) hQ) (s y) (u y)) :
    CovariantDerivative.curvatureOperator
        (AssociatedBundle.covariantDerivative (FiberProd.spinCConnectionForm hQ hf A A'))
        X Y σ x =
      AssociatedBundle.mk (spinCGroup (realCliffordForm n 0) hQ) (s x)
        (fundamentalLinearMap (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
            (spinCGroup (realCliffordForm n 0) hQ) V
            ((realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).symm
              (mpullback (F := SpecialOrthogonalLieModel(n)) IB
                (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
                (fun y ↦ ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) R
                  ⟨y, s y⟩)
                (SmoothForm.mpullback f hf (SmoothForm.mpullback _
                  FiberProd.contMDiff_fiberwiseMap_fst (gaugeCurvature β A))).val
                x ![X x, Y x], 0)) (u x) +
          ((k : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1
              (mpullback (F := EuclideanSpace ℝ (Fin 1)) IB
                (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
                (fun y ↦ ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) R
                  ⟨y, s y⟩)
                (SmoothForm.mpullback f hf (SmoothForm.mpullback _
                  FiberProd.contMDiff_fiberwiseMap_snd (gaugeCurvature β' A'))).val
                x ![X x, Y x]) / 2) • u x) := by
  rw [AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk βK hβK hω hs hu hX
    hY hσ]
  congr 1
  -- Read the two components of the curvature of `ω` under `e`.
  simp only [mpullback_apply_pair,
    ← fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_gaugeCurvature_spinCConnectionForm
      hf A A' hβK hβ,
    ← snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_gaugeCurvature_spinCConnectionForm
      hf A A' hβK hβ']
  -- Split the value `η` of the curvature through `e` into its two components.
  generalize (gaugeCurvature βK (FiberProd.spinCConnectionForm hQ hf A A')).val _ _ = η
  have hη (e : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ) ≃L[ℝ] SpecialOrthogonalLieModel(n) ×
        EuclideanSpace ℝ (Fin 1)) :
      η = e.symm ((e η).1, 0) + e.symm (0, (e η).2) :=
    (e.symm_apply_apply η).symm.trans ((congrArg e.symm
      (Prod.ext (add_zero (e η).1).symm (zero_add (e η).2).symm)).trans (e.symm.map_add _ _))
  conv_lhs => rw [hη (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ), map_add,
    LinearMap.add_apply]
  congr 1
  exact fundamentalLinearMap_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod n hQ
    k hk _ (u x)

end CliffordAlgebra.spinCGroup

/-! ### The curvature on spinors -/

namespace Orientation

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- **The curvature of a `Spinᶜ` connection on spinors is `ρ_*(R_A) + (F_A' / 2) Id`.** Let `ω`
be the `Spinᶜ` connection form of a connection form `A` on the principal `SO(4)`-bundle `P` and a
connection form `A'` on the circle bundle `Q'`, along `f : R → P ×_B Q'`, and suppose `ω` is a
connection form. If a spinor field `σ` is `[s, u]` near `x`, for a local section `s` of `R` and a
map `u` into the half-spinors, both `C²` at `x`, then for vector fields `X` and `Y` differentiable
at `x` the curvature of the induced connection on the spinor bundle is

`R^W(X, Y) σ x = [s x, ρ(e⁻¹(R_A(X, Y), 0)) (u x) + (F_A'(X, Y) / 2) u x]`,

where `R_A(X, Y)` and `F_A'(X, Y)` are the curvatures of `A` and `A'` pulled back to `B` along
`s` and `f`, and `F_A'(X, Y)` is read as an imaginary number through the differential of
`Circle → ℂ` at `1`. Here `βK`, `β` and `β'` are the brackets of `spinᶜ(4)`, `so(4)` and `u(1)`,
read on the model spaces. -/
theorem curvatureOperator_covariantDerivative_spinCConnectionForm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
    {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {ε : ℂ}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {R : B → Type*} [TopologicalSpace (TotalSpace SpinC R)] [∀ x, TopologicalSpace (R x)]
    [FiberBundle SpinC R] [∀ x, MulAction SpinCᵐᵒᵖ (R x)] [PrincipalBundle SpinC R]
    [ContMDiffFiberBundle ∞ SpinC R IB I]
    {P : B → Type*} [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(4)) P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(4)) P]
    [ContMDiffFiberBundle ∞ (SpecialOrthogonalUnitsRange(4)) P IB
      𝓘(ℝ, SpecialOrthogonalLieModel(4))]
    {Q' : B → Type*} [TopologicalSpace (TotalSpace Circle Q')] [∀ b, TopologicalSpace (Q' b)]
    [FiberBundle Circle Q'] [ContMDiffFiberBundle ∞ Circle Q' IB (𝓡 1)]
    {f : ManifoldTotalSpace SpinC R →
      ManifoldTotalSpace (SpecialOrthogonalUnitsRange(4) × Circle) (FiberProd P Q')}
    {βK : realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)}
    {β : SpecialOrthogonalLieModel(4) →L[ℝ] SpecialOrthogonalLieModel(4) →L[ℝ]
      SpecialOrthogonalLieModel(4)}
    {β' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1)}
    (hβK : ∀ a b : GroupLieAlgebra I SpinC, βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(4))
      (SpecialOrthogonalUnitsRange(4)), β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆)
    (hf : ContMDiff (IB.prod I) (IB.prod (𝓘(ℝ, SpecialOrthogonalLieModel(4)).prod (𝓡 1))) ∞ f)
    {A : SmoothForm (IB.prod 𝓘(ℝ, SpecialOrthogonalLieModel(4)))
      (ManifoldTotalSpace (SpecialOrthogonalUnitsRange(4)) P) (SpecialOrthogonalLieModel(4)) 1}
    {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q') (EuclideanSpace ℝ (Fin 1)) 1}
    (hω : IsConnectionForm (FiberProd.spinCConnectionForm hpos hf A A'))
    {s : ∀ y, R y} {u : B → SpinCHalfSpinor o hQ b ρ ε}
    {σ : ∀ y, o.spinorBundle hQ b ρ ε R y} {X Y : Π y : B, TangentSpace IB y} {x : B}
    (hs : ContMDiffAt IB (IB.prod I) 2 (fun y ↦ ManifoldTotalSpace.homeomorph SpinC R ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ ε) 2 u x)
    (hX : MDifferentiableAt IB IB.tangent (fun y ↦ (X y : TangentBundle IB B)) x)
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x)
    (hσ : ∀ᶠ y in 𝓝 x, σ y = AssociatedBundle.mk SpinC (s y) (u y)) :
    CovariantDerivative.curvatureOperator
        (AssociatedBundle.covariantDerivative (FiberProd.spinCConnectionForm hpos hf A A'))
        X Y σ x =
      AssociatedBundle.mk SpinC (s x)
        (fundamentalLinearMap I SpinC (SpinCHalfSpinor o hQ b ρ ε)
            ((spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv 4 hpos).symm
              (mpullback (F := SpecialOrthogonalLieModel(4)) IB (IB.prod I)
                (fun y ↦ ManifoldTotalSpace.homeomorph SpinC R ⟨y, s y⟩)
                (SmoothForm.mpullback f hf
                  (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst
                    (gaugeCurvature β A))).val x ![X x, Y x], 0)) (u x) +
          (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1
              (mpullback (F := EuclideanSpace ℝ (Fin 1)) IB (IB.prod I)
                (fun y ↦ ManifoldTotalSpace.homeomorph SpinC R ⟨y, s y⟩)
                (SmoothForm.mpullback f hf
                  (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd
                    (gaugeCurvature β' A'))).val x ![X x, Y x]) / 2) • u x) := by
  have : ContMDiffSMul I 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ ε) (minSmoothness ℝ 2) SpinC
      (SpinCHalfSpinor o hQ b ρ ε) :=
    ContMDiffSMul.of_le (M := SpinCHalfSpinor o hQ b ρ ε) (by
      rw [minSmoothness_of_isRCLikeNormedField])
  have h := spinCGroup.curvatureOperator_covariantDerivative_spinCConnectionForm 1
    (fun z ψ ↦ by rw [SpinCHalfSpinor.ofCircle_smul, zpow_one]) hβK hβ hβ' hf hω hs hu hX hY hσ
  rwa [Int.cast_one, one_mul] at h

end Orientation
