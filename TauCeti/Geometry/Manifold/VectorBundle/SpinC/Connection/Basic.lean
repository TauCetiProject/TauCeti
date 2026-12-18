/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Basic

/-!
# Changing a `Spinᶜ` connection by a determinant one-form

Let `P` be a smooth principal `Spinᶜ(4)`-bundle over `B`, with spinor bundles
`W^ε = P ×_{Spinᶜ(4)} W^ε` (`Orientation.spinorBundle`) and determinant line
`L = P ×_{Spinᶜ(4)} ℂ` (`CliffordAlgebra.spinCGroup.detLineBundle`). A connection form `A` on `P`
induces covariant derivatives on both (`TauCeti.AssociatedBundle.covariantDerivative`): the `Spinᶜ`
connection on spinors and the connection it induces on `L`. This file computes how both change
when `A` is translated in the direction of the central circle of `Spinᶜ(4)`.

The central circle `z ↦ [1, z]` acts on half-spinors with weight one and on `L`, through the
determinant character `[s, z] ↦ z²`, with weight two. So the derivative `ζ_t` of
`t ↦ [1, exp (t i)]` at `0` (`CliffordAlgebra.spinCGroup.realCentralLift`), a vector of the Lie
algebra, acts infinitesimally by `t i` on half-spinors and by `2 t i` on `L`
(`Orientation.SpinCHalfSpinor.fundamentalLinearMap_realCentralLift`,
`CliffordAlgebra.spinCGroup.fundamentalLinearMap_realCentralLift_detFiber`). For a real one-form `a`
on the base, the **central lift** `ã = ζ_(a / 2)` of `a`
(`CliffordAlgebra.spinCGroup.realDetLiftForm`) is the `𝔤`-valued one-form whose action on `L` is
multiplication by `i a`. It is fixed by the adjoint action, so `A + π^* ã` is again a connection
form (`TauCeti.PrincipalBundle.IsConnectionForm.add_mpullback_proj_realDetLiftForm`), and

* the connection induced on `L` changes by the imaginary one-form `i a`,
  `∇^(A + π^* ã) λ = ∇^A λ + i a λ`
  (`CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`);
* the `Spinᶜ` connection on spinors changes by half of it,
  `∇^(A + π^* ã) ψ = ∇^A ψ + (i a / 2) ψ`
  (`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`).

In the convention in which the connections on `L` are written `A` with imaginary connection
one-forms, this is `∇_(A + i a) = ∇_A + (i a / 2) Id`: the factor `1/2` is the ratio of the weights
of the central circle on spinors and on `L`, the derivative of `z ↦ z²`. The central lift does not
change the rotation part of `A`, since `z ↦ [1, z]` lies in the kernel of `Spinᶜ(4) → SO(4)`. For a
twisted structure with `L = K⁻¹ E²` and `A = A₀ + 2 b`, with `b` a connection on `E`, these are
Taubes's charge-two and charge-one formulas: changing `b` by `i a` changes the connection on `L` by
`2 i a` and the `Spinᶜ` connection on spinors by `i a`.

The translation of an induced covariant derivative by a form pulled back from the base whose
values act by scalars is `TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_apply`.

## Main definitions

* `CliffordAlgebra.spinCGroup.realDetLiftForm n hQ a`: the central lift `ζ_(a / 2)` of a real
  one-form `a`.

## Main results

* `CliffordAlgebra.spinCGroup.realDetLiftForm_add`,
  `CliffordAlgebra.spinCGroup.realDetLiftForm_smul`,
  `CliffordAlgebra.spinCGroup.mpullback_realDetLiftForm`: the central lift is linear and commutes
  with pullback along smooth maps.
* `CliffordAlgebra.spinCGroup.fundamentalLinearMap_realDetLiftForm_apply`: on a representation of
  central weight `k`, the central lift of `a` acts by `k i a / 2`.
* `TauCeti.PrincipalBundle.IsConnectionForm.add_mpullback_proj_realDetLiftForm`: translating a
  connection form by the central lift of a one-form gives a connection form.
* `CliffordAlgebra.spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm`: pulling back along a
  map of total spaces covering `f` takes the translate by the central lift of `a` to the translate
  by the central lift of `f^* a`.
* `CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`: the
  connection on `L` changes by `i a`.
* `Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`: the `Spinᶜ`
  connection on spinors changes by `i a / 2`.
* `CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm`,
  `Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm`: the same laws
  as twists by scalar one-forms (`CovariantDerivative.smulRightOneForm`), with `J` the
  multiplication by `i`: `∇^(A + π^* ã) = ∇^A + a ⊗ J` on `L` and `∇^A + (a / 2) ⊗ J` on spinors.
* `CliffordAlgebra.spinCGroup.`
  `curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm`: the curvature of the
  determinant line changes by `i da`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 (the `Spinᶜ`
  connection determined by a connection on the determinant line).
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §1.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
open scoped Manifold ContDiff

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

attribute [local instance] finrank_real_complex_fact'

/-! ### The central lift of a one-form -/

namespace CliffordAlgebra.spinCGroup

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "EC" => realSpinLieModel n × EuclideanSpace ℝ (Fin 1)
local notation "G" => spinCGroup (realCliffordForm n 0) hQ

/-- The **central lift** of a real one-form `a` on `B`: the one-form `v ↦ ζ_(a(v) / 2)` with
values in the Lie algebra of `Spinᶜ(n)`, read in its model space, where `t ↦ ζ_t` is the
derivative of the central circle `t ↦ [1, exp (t i)]`
(`CliffordAlgebra.spinCGroup.realCentralLift`). Its infinitesimal action on the determinant line
is multiplication by `i a`, and on half-spinors by `i a / 2`. -/
def realDetLiftForm (a : SmoothForm IB B ℝ 1) : SmoothForm IB B EC 1 :=
  SmoothForm.mapCoeff ((realCentralLift n hQ).comp ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ)) a

/-- The central lift of `a` takes the value `ζ_(a(v) / 2)` on `v`. -/
@[simp]
theorem realDetLiftForm_apply (a : SmoothForm IB B ℝ 1) (x : B) (v : Fin 1 → TangentSpace IB x) :
    (realDetLiftForm n hQ a).val x v = realCentralLift n hQ (2⁻¹ * a.val x v) := by
  rw [realDetLiftForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]

/-- The central lift is additive. -/
@[simp]
theorem realDetLiftForm_add (a b : SmoothForm IB B ℝ 1) :
    realDetLiftForm n hQ (a + b) = realDetLiftForm n hQ a + realDetLiftForm n hQ b :=
  map_add _ a b

/-- The central lift commutes with real scalars. -/
theorem realDetLiftForm_smul (c : ℝ) (a : SmoothForm IB B ℝ 1) :
    realDetLiftForm n hQ (c • a) = c • realDetLiftForm n hQ a :=
  map_smul _ c a

/-- The central lift is natural: it commutes with the pullback of forms along smooth maps. -/
@[simp]
theorem mpullback_realDetLiftForm {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
    {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
    {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] (f : B' → B)
    (hf : ContMDiff IB' IB ∞ f) (a : SmoothForm IB B ℝ 1) :
    SmoothForm.mpullback f hf (realDetLiftForm n hQ a) =
      realDetLiftForm n hQ (SmoothForm.mpullback f hf a) :=
  SmoothForm.mpullback_mapCoeff _ f hf a

/-- The central lift of a one-form takes values fixed by the adjoint action. -/
theorem adjointContinuousLinearMap_realDetLiftForm_apply (g : G) (a : SmoothForm IB B ℝ 1)
    (x : B) (v : Fin 1 → TangentSpace IB x) :
    Lie.adjointContinuousLinearMap («I» := IC) g ((realDetLiftForm n hQ a).val x v) =
      (realDetLiftForm n hQ a).val x v := by
  -- The value is read in the model space, so it is rewritten under the adjoint action by
  -- `congrArg` rather than `rw`.
  have h := realDetLiftForm_apply n hQ a x v
  exact (congrArg (fun y ↦ Lie.adjointContinuousLinearMap («I» := IC) g y) h).trans
    ((adjointContinuousLinearMap_realCentralLift n hQ g _).trans h.symm)

/-- **The central lift of `a` acts with the weight of a representation.** If the central circle
acts on a complex representation `V` of `Spinᶜ(n)` with weight `k`, `[1, z] • w = z ^ k • w`, then
the central lift of `a` acts on `V` by multiplication by `k i a(v) / 2`. -/
theorem fundamentalLinearMap_realDetLiftForm_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContMDiffSMul IC 𝓘(ℝ, V) 1 G V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hQ z • w = ((z : ℂ) ^ k) • w)
    (a : SmoothForm IB B ℝ 1) (x : B) (v : Fin 1 → TangentSpace IB x) (w : V) :
    fundamentalLinearMap IC G V ((realDetLiftForm n hQ a).val x v) w =
      ((k : ℂ) * a.val x v / 2 * Complex.I) • w := by
  have h := realDetLiftForm_apply n hQ a x v
  refine (congrArg (fun y ↦ fundamentalLinearMap IC G V y w) h).trans
    ((fundamentalLinearMap_realCentralLift n hQ k hk _ w).trans ?_)
  congr 1
  push_cast
  ring

/-- The central lift of `a` acts on the determinant fiber by multiplication by `i a(v)`. -/
theorem fundamentalLinearMap_realDetLiftForm_apply_detFiber (a : SmoothForm IB B ℝ 1) (x : B)
    (v : Fin 1 → TangentSpace IB x) (w : DetFiber n hQ) :
    fundamentalLinearMap IC G (DetFiber n hQ) ((realDetLiftForm n hQ a).val x v) w =
      ((a.val x v : ℂ) * Complex.I) • w := by
  rw [fundamentalLinearMap_realDetLiftForm_apply n hQ 2
    (fun z w ↦ by rw [DetFiber.ofCircle_smul, zpow_ofNat]) a x v w, Int.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

end CliffordAlgebra.spinCGroup

/-! ### The translated connection form -/

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

/-- **Translating a `Spinᶜ` connection form by the central lift of a one-form.** If `A` is a
connection form on a principal `Spinᶜ(n)`-bundle and `a` is a real one-form on the base, then
`A + π^* ã`, with `ã` the central lift of `a`, is a connection form. -/
theorem add_mpullback_proj_realDetLiftForm
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (a : SmoothForm IB B ℝ 1) :
    IsConnectionForm (A + SmoothForm.mpullback
      (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (spinCGroup.realDetLiftForm n hQ a)) :=
  hA.add_mpullback_proj_of_forall_adjoint _ fun g x v ↦
    spinCGroup.adjointContinuousLinearMap_realDetLiftForm_apply n hQ g a x v

end TauCeti.PrincipalBundle.IsConnectionForm

/-! ### Pullback of the translated connection form -/

namespace CliffordAlgebra.spinCGroup

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
  {P' : B' → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P')]
  [∀ x, TopologicalSpace (P' x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P']
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P' IB'
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

/-- **Translates by central lifts are compatible with pullback.** Let `F` be a smooth map from the
total space of a principal `Spinᶜ(n)`-bundle `P'` over `B'` to that of `P`, covering a smooth map
`f : B' → B`, such as the canonical map from the pullback bundle `f *ᵖ P`. Pulling back along `F`
the translate of a form `A` by the central lift of a real one-form `a` gives the translate of
`F^* A` by the central lift of `f^* a`: `F^* (A + π^* ã) = F^* A + π'^* (f^* a)~`. -/
theorem mpullback_add_mpullback_proj_realDetLiftForm
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1) {f : B' → B} (hf : ContMDiff IB' IB ∞ f)
    {F : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P' →
      ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P}
    (hF : ContMDiff (IB'.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) ∞ F)
    (hFf : ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P ∘ F =
      f ∘ ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P') :
    SmoothForm.mpullback F hF (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (realDetLiftForm n hQ a)) =
      SmoothForm.mpullback F hF A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P')
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P' IB' _)
        (realDetLiftForm n hQ (SmoothForm.mpullback f hf a)) := by
  rw [map_add, SmoothForm.mpullback_mpullback_of_comp_eq hF
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P' IB' _) hf hFf, mpullback_realDetLiftForm]

end CliffordAlgebra.spinCGroup

/-! ### The connections on the determinant line and on spinors -/

namespace CliffordAlgebra.spinCGroup

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

/-- **The connection on the determinant line changes by `i a`.** Translating a connection form
`A` on a principal `Spinᶜ(n)`-bundle by the central lift of a real one-form `a` translates the
covariant derivative induced on the determinant line `L` by the imaginary one-form `i a`:
`∇^(A + π^* ã)_v λ = ∇^A_v λ + i a(v) λ(x)`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1) (σ : ∀ y, detLineBundle n hQ P y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (realDetLiftForm n hQ a)) σ x v =
      AssociatedBundle.covariantDerivative A σ x v + ((a.val x ![v] : ℂ) * Complex.I) • σ x :=
  AssociatedBundle.covariantDerivative_add_mpullback_proj_apply A _ σ v
    (fundamentalLinearMap_realDetLiftForm_apply_detFiber n hQ a x ![v])

open CovariantDerivative in
/-- **The connection on the determinant line is twisted by `a ⊗ J`.** Translating a connection
form `A` on a principal `Spinᶜ(n)`-bundle by the central lift of a real one-form `a` twists the
connection induced on the determinant line `L` by the scalar one-form `a`, acting through the
multiplication `J` by `i`: `∇^(A + π^* ã) = ∇^A + a ⊗ J`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1)
    {J : Π x, detLineBundle n hQ P x →L[ℝ] detLineBundle n hQ P x}
    (hJ : ∀ x l, J x l = Complex.I • l) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (realDetLiftForm n hQ a)) =
      (AssociatedBundle.covariantDerivative A).addOneForm (smulRightOneForm a J) := by
  ext σ x v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_apply,
    addOneForm_smulRightOneForm_apply, hJ, mul_smul,
    ← algebraMap_smul ℂ (a.val x ![v]), Complex.coe_algebraMap]

open CovariantDerivative in
/-- **The curvature of the determinant line changes by `i da`.** Translating a connection form `A`
on a principal `Spinᶜ(n)`-bundle by the central lift of a real one-form `a` adds `i da` to the
curvature of the connection induced on the determinant line:

`R^(A + π^* ã)(X, Y) λ = R^A(X, Y) λ + da(X, Y) i λ`

at `x`, for a section `λ` differentiable at `x`. The other hypotheses are the differentiability at
`x` of the vector fields and of the sections `∇^A_X λ`, `∇^A_Y λ`. -/
theorem curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1) {X Y : Π x : B, TangentSpace IB x}
    {σ : Π x : B, detLineBundle n hQ P x} {x : B}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ))
      (fun y ↦ TotalSpace.mk' (DetFiber n hQ) y (σ y)) x)
    (hXσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ)) (fun y ↦ TotalSpace.mk'
      (DetFiber n hQ) y (AssociatedBundle.covariantDerivative A σ y (X y))) x)
    (hYσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ)) (fun y ↦ TotalSpace.mk'
      (DetFiber n hQ) y (AssociatedBundle.covariantDerivative A σ y (Y y))) x) :
    curvatureOperator (AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (realDetLiftForm n hQ a))) X Y σ x =
      curvatureOperator (AssociatedBundle.covariantDerivative A) X Y σ x +
        mextDeriv a.val x ![X x, Y x] • (Complex.I • σ x) := by
  set J : Π x, detLineBundle n hQ P x →L[ℝ] detLineBundle n hQ P x :=
    fun x ↦ (Complex.I • ContinuousLinearMap.id ℂ (detLineBundle n hQ P x)).restrictScalars ℝ
  have hJ (x : B) (l : detLineBundle n hQ P x) : J x l = Complex.I • l := by simp [J]
  -- Multiplication by `i` is smooth, and parallel for the induced connection.
  have hJσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ))
      (fun y ↦ TotalSpace.mk' (DetFiber n hQ) y (J y (σ y))) x :=
    ((AssociatedBundle.contMDiff_of_apply_eq_smul (n := ∞) Complex.I hJ).mdifferentiableAt
      (by simp)).clm_bundle_apply hσ
  have hJpar (v : TangentSpace IB x) :
      AssociatedBundle.covariantDerivative A (fun y ↦ J y (σ y)) x v =
        J x (AssociatedBundle.covariantDerivative A σ x v) := by
    simp only [hJ]
    exact AssociatedBundle.covariantDerivative_const_smul A hσ Complex.I v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm A a hJ,
    curvatureOperator_addOneForm_smulRightOneForm _ a J hX hY hXσ hYσ hJσ hJpar, hJ]

end CliffordAlgebra.spinCGroup

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {ε : ℂ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SpinC P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle SpinC P] [∀ x, MulAction SpinCᵐᵒᵖ (P x)] [PrincipalBundle SpinC P]
  [ContMDiffFiberBundle ∞ SpinC P IB I]

/-- The central lift of `a` acts on half-spinors by multiplication by `i a(v) / 2`. -/
theorem SpinCHalfSpinor.fundamentalLinearMap_realDetLiftForm_apply (a : SmoothForm IB B ℝ 1)
    (x : B) (v : Fin 1 → TangentSpace IB x) (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    fundamentalLinearMap I SpinC (SpinCHalfSpinor o hQ b ρ ε)
        ((spinCGroup.realDetLiftForm 4 hpos a).val x v) ψ =
      ((a.val x v : ℂ) / 2 * Complex.I) • ψ := by
  rw [spinCGroup.fundamentalLinearMap_realDetLiftForm_apply 4 hpos 1
    (fun z ψ ↦ by rw [SpinCHalfSpinor.ofCircle_smul, zpow_one]) a x v ψ, Int.cast_one, one_mul]

/-- **The `Spinᶜ` connection on spinors changes by `i a / 2`.** Translating a connection form `A`
on a principal `Spinᶜ(4)`-bundle by the central lift of a real one-form `a`, which changes the
connection on the determinant line by `i a`, translates the covariant derivative induced on the
spinor bundle `W^ε` by half of it: `∇^(A + π^* ã)_v ψ = ∇^A_v ψ + (i a(v) / 2) ψ(x)`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1) (ψ : ∀ y, o.spinorBundle hQ b ρ ε P y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a)) ψ x v =
      AssociatedBundle.covariantDerivative A ψ x v + ((a.val x ![v] : ℂ) / 2 * Complex.I) • ψ x :=
  AssociatedBundle.covariantDerivative_add_mpullback_proj_apply A _ ψ v
    (SpinCHalfSpinor.fundamentalLinearMap_realDetLiftForm_apply a x ![v])

open CovariantDerivative in
/-- **The `Spinᶜ` connection on spinors is twisted by `(a / 2) ⊗ J`.** Translating a connection
form `A` on a principal `Spinᶜ(4)`-bundle by the central lift of a real one-form `a` twists the
`Spinᶜ` connection on the spinor bundle `W^ε` by the scalar one-form `a / 2`, acting through the
multiplication `J` by `i`: `∇^(A + π^* ã) = ∇^A + (a / 2) ⊗ J`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1)
    {J : Π x, o.spinorBundle hQ b ρ ε P x →L[ℝ] o.spinorBundle hQ b ρ ε P x}
    (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a)) =
      (AssociatedBundle.covariantDerivative A).addOneForm
        (smulRightOneForm ((2⁻¹ : ℝ) • a) J) := by
  ext σ x v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_apply,
    addOneForm_smulRightOneForm_apply, hJ, ← algebraMap_smul ℂ ((2⁻¹ • a).val x ![v]),
    Complex.coe_algebraMap, ← mul_smul]
  congr 2
  simp [div_eq_inv_mul]

end Orientation
