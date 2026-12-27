/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
public import TauCeti.Analysis.PDE.SeibergWitten.DeformationSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Section
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The abelian deformation operator of a `Spinᶜ` structure

On a Riemannian four-manifold `M` with a smooth `Spinᶜ` structure `s` this file studies the operator

`T θ = (2 div θ♯, d⁺θ)`, `T : Ω¹(M) → Ω⁰(M) ⊕ Γ(Λ⁺_s)`,

(`TauCeti.SpinCStructure.abelianDeformationSection`), where `d⁺` is the self-dual part of the
exterior derivative with values in the self-dual two-form bundle `Λ⁺_s`. It is the one-form part of
the linearized Seiberg–Witten equations with their gauge fixing. The first component is minus twice
the codifferential; the factor two is the normalization of the gauge action by which the
Seiberg–Witten linearization is written.

`TauCeti.SeibergWitten.abelianDeformationSection` is the corresponding operator of an oriented
Riemannian four-manifold, with values in its bundle of self-dual two-vectors. The operator here
takes values in the associated bundle `Λ⁺_s`, as the quadratic map of the Seiberg–Witten equations
does, so that the two can be added.

The commutator of `T` with multiplication by a function `f` is, at `x`, the algebraic symbol
`Orientation.abelianDeformationSymbol` at `grad f`
(`TauCeti.SpinCStructure.abelianDeformationSection_smul_sub_smul`), when `Λ⁺_s` is viewed in the
two-vectors through `TauCeti.SpinCStructure.selfDualTwoVector`. So `T` has order one, and it is
elliptic, since that symbol is injective at nonzero covectors and both bundles have rank four.

## Main definitions

* `TauCeti.SpinCStructure.abelianDeformationSection`: the operator `T` on smooth sections.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationSection_mem_differentialOperators_one`: `T` has order
  one.
* `TauCeti.SpinCStructure.sectionPrincipalSymbol_abelianDeformationSection`: its principal symbol.
* `TauCeti.SpinCStructure.isSectionElliptic_abelianDeformationSection`: `T` is elliptic.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup exteriorPower
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.Manifold (divergence)
open scoped ContDiff Manifold InnerProductSpace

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

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_abelianDeformationSectionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

/-! ### The operator on sections -/

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceAbelianDeformation (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM).symm.trans
    finrank_euclideanSpace_fin⟩

local notation "Λ⁺" => selfDual o hQ b

/-- The smooth one-forms, as sections of `Λ¹ T*M`. -/
local notation "Γ¹" => Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The metric dual of a section of `Λ¹ T*M`. -/
local notation:max θ "♯" => RoughForm.metricDual (fun x ↦ (θ : Γ¹) x)

variable (o hQ b) in
/-- **The abelian deformation operator** `T θ = (2 div θ♯, d⁺θ)` of a smooth `Spinᶜ` structure `s`,
from the smooth one-forms to the smooth sections of `ℝ ⊕ Λ⁺_s`. The self-dual part `d⁺θ` takes its
values in the associated bundle `Λ⁺_s`; for the operator with values in the self-dual two-vectors
of an oriented manifold see `TauCeti.SeibergWitten.abelianDeformationSection`. -/
def abelianDeformationSection :
    Γ¹ →ₗ[ℝ] Cₛ^∞⟮I; ℝ × Λ⁺, Trivial M ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ :=
  ContMDiffSection.inlLinearMap ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
      (ContMDiffSection.trivialEquiv (𝕜 := ℝ) (I := I) (M := M) (n := ∞)
        (F := ℝ)).symm.toLinearMap.restrictScalars ℝ ∘ₗ
        ((2 : ℝ) • smoothDivergence I M) ∘ₗ (metricDualSection I M).restrictScalars ℝ +
    ContMDiffSection.inrLinearMap ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
      s.selfDualDerivSection o hQ b hs

/-- The abelian deformation operator is `θ ↦ (2 div θ♯, d⁺θ)`. -/
@[simp]
theorem abelianDeformationSection_apply (θ : Γ¹) (x : M) :
    s.abelianDeformationSection o hQ b hs θ x =
      (2 * divergence I θ♯ x, s.selfDualDerivSection o hQ b hs θ x) := by
  have h : ⇑(metricDualSection I M θ) = θ♯ := funext (metricDualSection_apply θ)
  refine Prod.ext ?_ ?_ <;> simp [abelianDeformationSection, h]

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

omit [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)] in
/-- The metric dual is linear over the smooth functions. -/
private theorem metricDual_smul_apply (f : C^∞⟮I, M; ℝ⟯) (θ : Γ¹) (x : M) :
    (f • θ)♯ x = f x • θ♯ x := by
  rw [← metricDualSection_apply, ← metricDualSection_apply, (metricDualSection I M).map_smul,
    ContMDiffSection.smul_apply]

omit [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)] in
/-- The two-vector of `df ∧ θ` is `grad f ∧ θ♯`. -/
private theorem alternatingFormEquiv_symm_mextDerivSection_smul (f : C^∞⟮I, M; ℝ⟯) (θ : Γ¹)
    (x : M) :
    (alternatingFormEquiv (TangentSpace I x) 2).symm (mextDerivSection I M 1 (f • θ) x) =
      ιMulti ℝ 2 ![Riemannian.Tensor.rieszDual (I := I) x (mvfderiv I f x), θ♯ x] +
        f x • (alternatingFormEquiv (TangentSpace I x) 2).symm (mextDerivSection I M 1 θ x) := by
  apply (alternatingFormEquiv (TangentSpace I x) 2).injective
  rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
  ext w
  have hw : ![w 0, w 1] = w := funext fun i ↦ by fin_cases i <;> rfl
  rw [mextDerivSection_smul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
  congr 1
  rw [show w ∘ Fin.cast (Nat.add_comm 1 1) = ![w 0, w 1] from hw.symm,
    ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Riemannian.Tensor.inner_rieszDual, RoughForm.inner_metricDual, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  ring

/-- The commutator of the abelian deformation operator with multiplication by a smooth function `f`
is the pointwise symbol at `df`. -/
theorem abelianDeformationSection_smul_sub_smul (f : C^∞⟮I, M; ℝ⟯) (θ : Γ¹) (x : M) :
    ((s.abelianDeformationSection o hQ b hs (f • θ) x).1 -
        f x * (s.abelianDeformationSection o hQ b hs θ x).1,
      s.selfDualTwoVector o hQ b x ((s.abelianDeformationSection o hQ b hs (f • θ) x).2 -
        f x • (s.abelianDeformationSection o hQ b hs θ x).2)) =
      Orientation.abelianDeformationSymbol o[s, x]
          (Riemannian.Tensor.rieszDual (I := I) x (mvfderiv I f x)) (θ♯ x) := by
  have hdiv : divergence I (f • θ)♯ x =
      f x * divergence I θ♯ x + mvfderiv I f x (θ♯ x) := by
    have hθ (η : Γ¹) : η♯ = ⇑(metricDualSection I M η) :=
      funext fun y ↦ (metricDualSection_apply η y).symm
    have h : (f • θ)♯ = ⇑f • θ♯ := funext fun y ↦ metricDual_smul_apply f θ y
    rw [h]
    refine TauCeti.Manifold.divergence_smul_function I f θ♯ x
      (f.contMDiff.mdifferentiable (by simp) x) ?_
    rw [hθ]
    exact (metricDualSection I M θ).contMDiff.mdifferentiable (by simp) x
  have h2 : (√2 / 2 : ℝ) * (√2 / 2) = 2⁻¹ := by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [abelianDeformationSection_apply, abelianDeformationSection_apply,
    Orientation.abelianDeformationSymbol_apply]
  refine Prod.ext ?_ ?_
  · rw [hdiv, SeibergWitten.deformationSymbol_apply_fst, Riemannian.Tensor.inner_rieszDual]
    simp only [smul_eq_mul]
    ring
  · simp only [selfDualDerivSection_apply, selfDualPartSection_apply, map_sub, _root_.map_smul,
      selfDualTwoVector_selfDualPartForm, alternatingFormEquiv_symm_mextDerivSection_smul,
      SeibergWitten.deformationSymbol_apply_snd, smul_smul, h2, map_add]
    module

/-- **The abelian deformation operator has order one.** -/
theorem abelianDeformationSection_mem_differentialOperators_one :
    s.abelianDeformationSection o hQ b hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γ¹
      Cₛ^∞⟮I; ℝ × Λ⁺, Trivial M ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦ mem_differentialOperators_zero_iff.2
    fun g θ ↦ ContMDiffSection.ext fun x ↦ ?_
  have key (η : Γ¹) := s.abelianDeformationSection_smul_sub_smul (o := o) (hQ := hQ) (b := b)
    hs f η x
  have h : ((s.abelianDeformationSection o hQ b hs (f • g • θ) x).1 -
        f x * (s.abelianDeformationSection o hQ b hs (g • θ) x).1,
      s.selfDualTwoVector o hQ b x ((s.abelianDeformationSection o hQ b hs (f • g • θ) x).2 -
        f x • (s.abelianDeformationSection o hQ b hs (g • θ) x).2)) =
      g x • ((s.abelianDeformationSection o hQ b hs (f • θ) x).1 -
          f x * (s.abelianDeformationSection o hQ b hs θ x).1,
        s.selfDualTwoVector o hQ b x ((s.abelianDeformationSection o hQ b hs (f • θ) x).2 -
          f x • (s.abelianDeformationSection o hQ b hs θ x).2)) := by
    rw [key, key, metricDual_smul_apply, LinearMap.map_smul]
  rw [Prod.smul_mk, ← LinearIsometry.map_smul] at h
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply]
  exact Prod.ext (Prod.mk.inj h).1 ((s.selfDualTwoVector o hQ b x).injective (Prod.mk.inj h).2)

variable [T2Space M]

/-- **The principal symbol of the abelian deformation operator.** At an interior point `x` and a
covector `ξ` it is the algebraic symbol `Orientation.abelianDeformationSymbol` at `ξ♯`, applied to
the metric dual of a one-form, when the vectors of `Λ⁺_s` are read as two-vectors. -/
theorem sectionPrincipalSymbol_abelianDeformationSection {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (α : TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) :
    Prod.map id (s.selfDualTwoVector o hQ b x)
        (sectionPrincipalSymbol I hx ⟨s.abelianDeformationSection o hQ b hs,
          s.abelianDeformationSection_mem_differentialOperators_one hs⟩ ξ α) =
      Orientation.abelianDeformationSymbol o[s, x] (Riemannian.Tensor.rieszDual (I := I) x ξ)
        (Riemannian.Tensor.rieszDual (I := I) x
          ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
            (0 : Fin 1)).symm α)) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨θ, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := EM [⋀^Fin 1]→L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M ℝ y) ∞ x α
  have h := s.abelianDeformationSection_smul_sub_smul (o := o) (hQ := hQ) (b := b) hs f θ x
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    ← RoughForm.metricDual_def (fun y ↦ θ y), ← h]
  rfl

/-- **The abelian deformation operator is elliptic**: its principal symbol at every nonzero covector
is an isomorphism from `Λ¹ T*M` to `ℝ ⊕ Λ⁺_s`, both of rank four. -/
theorem isSectionElliptic_abelianDeformationSection :
    IsSectionElliptic ⟨s.abelianDeformationSection o hQ b hs,
      s.abelianDeformationSection_mem_differentialOperators_one hs⟩ := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦
    sectionPrincipalSymbol_bijective_of_injective ?_ hx
      ((injective_iff_map_eq_zero _).2 fun α hα ↦ ?_)
  · have h4 : finrank ℝ EM = 4 :=
      (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM).symm.trans
        finrank_euclideanSpace_fin
    rw [← (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EM) (F := ℝ)
      (0 : Fin 1)).toLinearEquiv.finrank_eq, ContinuousLinearMap.dual_finrank_eq, h4,
      Module.finrank_prod, Module.finrank_self, finrank_selfDual]
  · have h := s.sectionPrincipalSymbol_abelianDeformationSection (o := o) (hQ := hQ) (b := b) hs
      hx ξ α
    rw [hα] at h
    have hξ' : Riemannian.Tensor.rieszDual (I := I) x ξ ≠ 0 := fun h ↦
      hξ ((LinearIsometryEquiv.map_eq_zero_iff _).1 h)
    have h0 := (map_eq_zero_iff _
      (Orientation.abelianDeformationSymbol_injective o[s, x] hξ')).1
        (h.symm.trans (Prod.ext rfl (map_zero (s.selfDualTwoVector o hQ b x))))
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 ((LinearIsometryEquiv.map_eq_zero_iff _).1 h0)

end Smooth

end TauCeti.SpinCStructure
