/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Geometry.Lie.Tangent.Bracket

/-!
# The curvature of a `Spinᶜ` connection in a flat direction of the metric connection

Let `E → B` be a smooth Riemannian vector bundle of rank `n ≥ 1` with a metric connection `∇`, and
let `s` be a smooth `Spinᶜ` structure on `E` with principal bundle `P`. With a connection form `A'`
on the determinant circle bundle, `∇` gives the `Spinᶜ` connection form `ω` on `P`
(`TauCeti.SpinCStructure.connectionForm`). Its curvature `F_ω` takes values in
`spinᶜ(n) ≃ o(n) × u(1)`: the `o(n)`-part is the curvature of `∇`, the `u(1)`-part that of `A'`.

**The rotation part.** The `o(n)`-part of `F_ω` is the pullback of the curvature form of the frame
connection along the frame map `P → Fr(E)`
(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_gaugeCurvature`).

**Flat directions.** Hence, at tangent vectors `a` and `b` with `R^∇(a, b) = 0`, only the
`u(1)`-part of `F_ω` remains, which is tangent to the central circle `[1, z]` of `Spinᶜ(n)`. The
central circle acts on a complex representation `W` of weight `k` by `z ↦ zᵏ`, and with weight `2`
on the determinant line `L`. So, if the curvature of `L` on `(a, b)` is multiplication by `z`, then
on sections of `P ×_{Spinᶜ(n)} W`

`R(a, b) w = (k z / 2) w`

(`TauCeti.SpinCStructure.curvatureTensor_connectionForm_eq_smul_of_curvatureTensor_eq_zero`). On
spinors, for which `k = 1`, this is the term `½ F_{A'}` of the curvature `¼ Rⁱʲ eᵢ eⱼ + ½ F_{A'}`
of a `Spinᶜ` connection. On a Riemannian product `ℝ × Y` every pair `(∂_t, v)` is a flat direction.

## Main results

* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_gaugeCurvature`: the rotation part of
  the curvature of the `Spinᶜ` connection form is the curvature of the frame connection.
* `TauCeti.SpinCStructure.curvatureTensor_connectionForm_eq_smul_of_curvatureTensor_eq_zero`: the
  curvature of the `Spinᶜ` connection on a representation of weight `k`, in a flat direction.
* `TauCeti.SpinCStructure.contMDiffVectorBundle_determinantLine`: the determinant line of a smooth
  `Spinᶜ` structure is a smooth vector bundle.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, Theorem 4.15 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

/-- The model space of the orthogonal group `unitary (V →L[ℝ] V)`, which is its Lie algebra. -/
local notation "𝔬(" V ")" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (unitarySubgroup (V →L[ℝ] V)ˣ))

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- If the pullback of a form `θ` along `f` is the image of a form `φ` under a coefficient map `L`,
then the values of the pullback of `θ` along `f ∘ u` are the images under `L` of those of the
pullback of `φ` along `u`. -/
private theorem TauCeti.mpullback_comp_apply_of_mpullback_eq_mapCoeff
    {E₁ E₂ E₃ V W : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃}
    {M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ 1 M₃] {k : ℕ}
    {f : M₂ → M₃} {hf : ContMDiff I₂ I₃ ∞ f} {θ : SmoothForm I₃ M₃ W k} {φ : SmoothForm I₂ M₂ V k}
    {L : V →L[ℝ] W} (h : SmoothForm.mpullback f hf θ = SmoothForm.mapCoeff L φ)
    {u : M₁ → M₂} {x : M₁} (hu : MDifferentiableAt I₁ I₂ u x) (v : Fin k → TangentSpace I₁ x) :
    mpullback (F := W) I₁ I₃ (f ∘ u) θ.val x v = L (mpullback (F := V) I₁ I₂ u φ.val x v) := by
  rw [mpullback_comp_at hu (hf.mdifferentiable (by simp) _), ← SmoothForm.coe_mpullback f hf, h,
    SmoothForm.coe_mapCoeff, mpullback_mapCoeff, RoughForm.mapCoeff_apply]

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [SigmaCompactSpace B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

omit [NeZero n] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)] in
/-- The Lie bracket of the Lie algebra of `O(V)`, read on its model space, is a continuous bilinear
map, and the curvature of the connection form of a metric connection computed with it vanishes in
the flat directions of the connection. -/
private theorem exists_bracket_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = Module.finrank ℝ F)]
    (hcov : cov.IsMetricCompatible) :
    ∃ β : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) →L[ℝ]
        GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) →L[ℝ]
          GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)),
      (∀ a b, β a b = ⁅a, b⁆) ∧
      ∀ (t : ∀ y, Fiber ℝ F E V y) (x : B) (a b : TangentSpace IB x),
        ContMDiffAt IB (IB.prod (Unitary.model (V →L[ℝ] V))) 2
          (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
            ⟨y, t y⟩) x →
        cov.curvatureTensor x a b = 0 →
        mpullback (F := GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))
          IB (IB.prod (Unitary.model (V →L[ℝ] V)))
          (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, t y⟩)
          (gaugeCurvature β (cov.orthonormalFrameConnectionForm V hcov)).val x ![a, b] = 0 := by
  have : LieGroup (Unitary.model (V →L[ℝ] V)) (minSmoothness ℝ 3) (unitary (V →L[ℝ] V)) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hβ := GroupLieAlgebra.bracketCLM_apply (E := 𝔬(V)) (Unitary.model (V →L[ℝ] V))
    (unitary (V →L[ℝ] V))
  exact ⟨GroupLieAlgebra.bracketCLM (E := 𝔬(V)) (Unitary.model (V →L[ℝ] V))
    (unitary (V →L[ℝ] V)), hβ, fun t x a b ht h ↦
      cov.mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero hcov _ hβ ht h⟩

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
/-- **The rotation part of the curvature of the `Spinᶜ` connection form is the curvature of the
frame connection.** Let `ω` be the `Spinᶜ` connection form of a connection form `A` on `Fr(E)` and
a connection form `A'` on the determinant circle bundle. The `o(n)`-component, under
`e : spinᶜ(n) ≃ o(n) × u(1)`, of the curvature of `ω` is the pullback of the curvature of `A` along
the frame map `f : P → Fr(E)`:

`f^* F_A = pr₁ ∘ e ∘ F_ω`.

Here `βK` and `β` are the brackets of `spinᶜ(n)` and `o(n)`, read on the model spaces. -/
theorem mpullback_fiberwiseMap_frameFiber_gaugeCurvature
    {A : SmoothForm (IB.prod IO(n))
      (ManifoldTotalSpace EuclideanOrthogonal(n) (Fiber ℝ F E (EuclideanSpace ℝ (Fin n))))
      (OrthogonalLieAlgebra(n)) 1}
    {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
    {β : OrthogonalLieAlgebra(n) →L[ℝ] OrthogonalLieAlgebra(n) →L[ℝ] OrthogonalLieAlgebra(n)}
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : OrthogonalLieAlgebra(n), β a b = ⁅a, b⁆) :
    SmoothForm.mpullback _ hs (gaugeCurvature β A) =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        ((ContinuousLinearMap.fst ℝ _ _).comp
          (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (s.connectionForm hs A A')) := by
  rw [s.mapCoeff_fst_comp_gaugeCurvature_connectionForm hs A A' hβK hβ,
    SmoothForm.mpullback_mpullback]
  refine SmoothForm.mpullback_congr _ _ ?_ _
  rw [← ManifoldTotalSpace.fiberwiseMap_comp]
  exact congrArg fiberwiseMap (funext fun b ↦ funext fun p ↦
    (fst_spinCToProdDetCircle n hQ s.frameFiber b p).symm)

/-- An element of `spinᶜ(n) ≃ o(n) × u(1)` without rotation part is tangent to the central circle
`[1, z]`. -/
private theorem exists_groupLieAlgebraMap_ofCircle_eq
    {ξ : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ)}
    (h : (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).1 = 0) :
    ∃ γ : GroupLieAlgebra (𝓡 1) Circle,
      ξ = (ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC(n) γ := by
  refine ⟨(2 : ℝ)⁻¹ • (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).2, ?_⟩
  refine Eq.trans ?_ (groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod n hQ
    (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1)
    (realToOrthogonalProdDetSmooth_ofCircle n hQ) _)
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
  rw [← realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  exact Prod.ext h rfl

/-- **In a flat direction the curvature of a `Spinᶜ` connection has no rotation part.** If the
curvature of the metric connection `∇` vanishes on `(a, b)` at `x`, then so does the
`o(n)`-component of the curvature of the `Spinᶜ` connection form of `∇` and `A'`, pulled back along
a local section `t` of the principal bundle which is `C²` at `x`. -/
private theorem fst_mpullback_gaugeCurvature_connectionForm_eq_zero (hcov : cov.IsMetricCompatible)
    {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    {t : ∀ y, s.P y} {x : B} {a b : TangentSpace IB x}
    (ht : ContMDiffAt IB (IB.prod IC(n)) 2 (fun y ↦
      ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P ⟨y, t y⟩) x)
    (h : cov.curvatureTensor x a b = 0) :
    (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ
      (mpullback (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) IB (IB.prod IC(n))
        (fun y ↦ ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P
          ⟨y, t y⟩)
        (gaugeCurvature βK (s.connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov) A')).val
        x ![a, b])).1 = 0 := by
  obtain ⟨β, hβ, hflat⟩ := exists_bracket_orthogonal (V := EuclideanSpace ℝ (Fin n)) cov hcov
  have hfun : (fun y ↦ ManifoldTotalSpace.homeomorph EuclideanOrthogonal(n)
      (Fiber ℝ F E (EuclideanSpace ℝ (Fin n))) ⟨y, s.frameFiber y (t y)⟩) =
      fiberwiseMap s.frameFiber ∘
        fun y ↦ ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P
          ⟨y, t y⟩ :=
    funext fun y ↦ (ManifoldTotalSpace.fiberwiseMap_homeomorph s.frameFiber ⟨y, t y⟩).symm
  have hzero := hflat (fun y ↦ s.frameFiber y (t y)) x a b
    (hfun ▸ ((hs _).of_le ENat.LEInfty.out).comp x ht) h
  rw [hfun] at hzero
  exact (mpullback_comp_apply_of_mpullback_eq_mapCoeff
    (s.mpullback_fiberwiseMap_frameFiber_gaugeCurvature hs A' hβK hβ)
    (ht.mdifferentiableAt (by simp)) _).symm.trans hzero

/-- **The determinant line of a smooth `Spinᶜ` structure is a smooth real vector bundle**, since
`Spinᶜ(n)` acts smoothly on its model fibre. -/
instance contMDiffVectorBundle_determinantLine :
    ContMDiffVectorBundle ∞ (DeterminantModel n) s.determinantLine IB :=
  AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ)
    (G := spinCGroup (realCliffordForm n 0) hQ) IC(n) (P := s.P) (F := DeterminantModel n)

section Representation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ W]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℂ W]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [ContMDiffSMul IC(n) 𝓘(ℝ, W) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [ContMDiffSMul IC(n) 𝓘(ℝ, W) ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [ContMDiffVectorBundle ∞ W (AssociatedBundle (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P W) IB]

omit [SigmaCompactSpace B] in
/-- If the curvature of the `Spinᶜ` connection form, pulled back along the preferred local section
at `x`, takes on `(a, b)` the value `ι_* γ` tangent to the central circle, then the curvature of the
connection induced on a representation of weight `k` is `k` times the complex number `γ`
represents. -/
private theorem curvatureTensor_connectionForm_eq_smul_of_eq_ofCircle
    [∀ b, Nonempty (s.P b)] {A : SmoothForm (IB.prod IO(n))
      (ManifoldTotalSpace EuclideanOrthogonal(n) (Fiber ℝ F E (EuclideanSpace ℝ (Fin n))))
      (OrthogonalLieAlgebra(n)) 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    {x : B} {a b : TangentSpace IB x} {γ : GroupLieAlgebra (𝓡 1) Circle}
    (hγ : mpullback (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) IB (IB.prod IC(n))
        (fun y ↦ ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P
          ⟨y, (trivializationAt (spinCGroup (realCliffordForm n 0) hQ) s.P x).symm y 1⟩)
        (gaugeCurvature βK (s.connectionForm hs A A')).val x ![a, b] =
      (ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC(n) γ)
    (k : ℤ)
    (hk : ∀ (z : Circle) (w : W), ofCircle (realCliffordForm n 0) hQ z • w = ((z : ℂ) ^ k) • w)
    (w : AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P W x) :
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative (F := W)
      (s.isConnectionForm_connectionForm hs A A' hA hA') ⊤
    (AssociatedBundle.covariantDerivative (F := W)
        (s.connectionForm hs A A')).curvatureTensor x a b w =
      ((k : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 γ) • w := by
  obtain ⟨w, rfl⟩ := (AssociatedBundle.mk_bijective
    (G := spinCGroup (realCliffordForm n 0) hQ) (F := W)
    ((trivializationAt (spinCGroup (realCliffordForm n 0) hQ) s.P x).symm x 1)).2 w
  rw [AssociatedBundle.curvatureTensor_covariantDerivative_mk hβK
    (s.isConnectionForm_connectionForm hs A A' hA hA'), hγ, MonoidHom.groupLieAlgebraMap_apply,
    ← AssociatedBundle.mk_smul_scalar]
  exact congrArg _ (fundamentalLinearMap_mfderiv_ofCircle n hQ k hk γ w)

/-- **The curvature of a `Spinᶜ` connection in a flat direction.** Let `ω` be the `Spinᶜ` connection
form of a metric connection `∇` on `E` and a connection form `A'` on the determinant circle bundle,
and let `W` be a complex representation of `Spinᶜ(n)` on which the central circle acts with weight
`k`. If the curvature of `∇` satisfies `R^∇(a, b) = 0`, and the curvature of the connection that `ω`
induces on the determinant line `L` is multiplication by `z` on `(a, b)`, then the curvature of the
connection that `ω` induces on `P ×_{Spinᶜ(n)} W` is

`R(a, b) w = (k z / 2) w`.

The determinant line has weight `2`, spinors have weight `1`: in a flat direction the curvature of
spinors is half that of the determinant line. -/
theorem curvatureTensor_connectionForm_eq_smul_of_curvatureTensor_eq_zero
    (hcov : cov.IsMetricCompatible) (hA' : IsConnectionForm A') {x : B} {a b : TangentSpace IB x}
    (h : cov.curvatureTensor x a b = 0) {z : ℂ}
    (hz :
      haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
        (F := DeterminantModel n) (s.isConnectionForm_connectionForm hs _ A'
          (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
      ∀ l : s.determinantLine x, (AssociatedBundle.covariantDerivative (F := DeterminantModel n)
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov)
          A')).curvatureTensor x a b l = z • l)
    (k : ℤ)
    (hk : ∀ (z : Circle) (w : W), ofCircle (realCliffordForm n 0) hQ z • w = ((z : ℂ) ^ k) • w)
    (w : AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P W x) :
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative (F := W)
      (s.isConnectionForm_connectionForm hs _ A'
        (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
    (AssociatedBundle.covariantDerivative (F := W) (s.connectionForm hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov)
        A')).curvatureTensor x a b w = (k * z / 2) • w := by
  have := s.nonempty_P
  have hβK := GroupLieAlgebra.bracketCLM_apply (𝕜 := ℝ)
    (E := realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) IC(n)
    (spinCGroup (realCliffordForm n 0) hQ)
  have hA := cov.isConnectionForm_orthonormalFrameConnectionForm
    (V := EuclideanSpace ℝ (Fin n)) hcov
  -- Along the preferred section, the curvature form takes a value `ι_* γ` in the central circle.
  obtain ⟨γ, hγ⟩ := exists_groupLieAlgebraMap_ofCircle_eq
    (s.fst_mpullback_gaugeCurvature_connectionForm_eq_zero hs A' cov hcov hβK
      (((PrincipalBundle.preferredSection_def (G := spinCGroup (realCliffordForm n 0) hQ)
        (P := s.P) x ▸ PrincipalBundle.contMDiffAt_preferredSection (n := ∞) (IB := IB)
          (IG := IC(n)) x)).of_le ENat.LEInfty.out) h)
  -- It acts on the determinant line, which has weight two, by `z`.
  have hzγ : z = 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 γ := by
    have : Nontrivial (s.determinantLine x) :=
      Module.nontrivial_of_finrank_eq_succ (s.finrank_determinantLine x)
    obtain ⟨l, hl⟩ := exists_ne (0 : s.determinantLine x)
    refine smul_left_injective ℂ hl ((hz l).symm.trans ?_)
    simpa using s.curvatureTensor_connectionForm_eq_smul_of_eq_ofCircle hs A' hA hA' hβK hγ 2
      (fun z w ↦ by simp) l
  rw [s.curvatureTensor_connectionForm_eq_smul_of_eq_ofCircle hs A' hA hA' hβK hγ k hk, hzγ]
  congr 1
  ring

end Representation

end TauCeti.SpinCStructure
