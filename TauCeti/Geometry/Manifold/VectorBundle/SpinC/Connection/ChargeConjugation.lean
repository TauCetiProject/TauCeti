/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Uniqueness
public import TauCeti.Topology.VectorBundle.SpinStructure.ChargeConjugation

/-!
# The `Spinᶜ` connection of the charge conjugate

Let `s` be a smooth `Spinᶜ` structure on a Riemannian vector bundle `E → B`, with principal bundle
`P`, and let `s' = s.chargeConj` be its charge conjugate, whose principal bundle is
`P ×_χ Spinᶜ(n)` for charge conjugation `χ : [s, z] ↦ [s, z⁻¹]` of `Spinᶜ(n)`
(`TauCeti.SpinCStructure.chargeConj`). The canonical map `ι_χ : p ↦ [p, 1]` from `P` to the
principal bundle of `s'` is smooth (`TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjInl`)
and equivariant along `χ`, it covers the identity on frames, and it carries the determinant circle
bundle of `s` to that of `s'` inverting the circle, since `det (χ g) = (det g)⁻¹`. So the
determinant line of `s'` is the conjugate of that of `s`
(`TauCeti.SpinCStructure.determinantLineChargeConjEquiv`), and a unitary connection `A'` on the
determinant line of `s` has a conjugate `A''` on that of `s'`: the connection form whose pullback
to `P`, along `p ↦ [[p, 1], 1]`, is minus the pullback of `A'` along `p ↦ [p, 1]`.

This file shows that the `Spinᶜ` connection form `ω'` of `s'`, built from a connection form `A` on
the orthonormal frame bundle and such a conjugate connection `A''`, is related by `ι_χ` to the
`Spinᶜ` connection form `ω` of `s` built from `A` and `A'`:

`ι_χ^* ω' = dχ ∘ ω`

(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm`). Both sides are
determined by their rotation and determinant parts
(`TauCeti.SpinCStructure.eq_connectionForm_iff`). The differential of charge conjugation preserves
the rotation part and negates the determinant part, `dπ ∘ dχ = dπ` and `d det ∘ dχ = -d det`
(`CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj`,
`CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det_comp_chargeConj`), and it is an involution. So
`dχ ∘ ι_χ^* ω'` has rotation part `A` pulled back to `P` and determinant part minus the pullback
of `A''`, which is the pullback of `A'`: it is `ω`.

Related connection forms induce intertwined covariant derivatives on associated bundles
(`TauCeti.AssociatedBundle.covariantDerivative_comp_of_apply_mk_eq_mk`), so this is the input for
charge conjugation of the covariant derivatives and Dirac operators of spinors.

## Main results

* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjInl`: `p ↦ [p, 1]` is smooth.
* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm`:
  `ι_χ^* ω' = dχ ∘ ω` for the conjugate determinant connection.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8 (charge
  conjugation `(A, ψ) ↦ (Ā, j ψ)` of Seiberg–Witten configurations).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- The model space of `Spinᶜ(n)`, which is its tangent Lie algebra `spinᶜ(n)`. -/
local notation "SpinCLie(" n ")" => realSpinLieModel n × EuclideanSpace ℝ (Fin 1)

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- `Spinᶜ(n)`. -/
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ

/-- Charge conjugation of `Spinᶜ(n)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0) hQ)

/-- Charge conjugation is continuous. -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm n 0) hQ

/-- The rotation part `π : Spinᶜ(n) → SO(n) ⊆ O(n)`. -/
local notation "rot(" n ")" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal n) (realToSpecialOrthogonalRange n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))

/-- The differential `dπ` of the rotation part `Spinᶜ(n) → O(n)`, on the model space `spinᶜ(n)`. -/
local notation "dπ(" n ")" =>
  (MonoidHom.groupLieAlgebraMap rot(n) IC(n) IO(n) : SpinCLie(n) →L[ℝ] OrthogonalLieAlgebra(n))

/-- The differential `d det` of the determinant `Spinᶜ(n) → U(1)`, on the model space `spinᶜ(n)`. -/
local notation "ddet(" n ")" =>
  (MonoidHom.groupLieAlgebraMap (det (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) IC(n) (𝓡 1) :
    SpinCLie(n) →L[ℝ] EuclideanSpace ℝ (Fin 1))

/-- The differential `dχ` of charge conjugation of `Spinᶜ(n)`, on the model space `spinᶜ(n)`. -/
local notation "dχ(" n ")" =>
  (MonoidHom.groupLieAlgebraMap (MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))) IC(n) IC(n) :
    SpinCLie(n) →L[ℝ] SpinCLie(n))

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E n)

/-- **The canonical map to the charge conjugate is smooth.** The fibrewise map `p ↦ [p, 1]` from
the principal bundle `P` of a smooth `Spinᶜ` structure to the principal bundle `P ×_χ Spinᶜ(n)` of
its charge conjugate is smooth. -/
theorem contMDiff_fiberwiseMap_chargeConjInl :
    ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) (E' := s.chargeConj.P)
        s.chargeConjInl) :=
  (Extend.contMDiff_inl _ (contMDiff_realChargeConj n hQ)).congr
    (congrFun (ManifoldTotalSpace.fiberwiseMap_eq _))

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F E IB] [IsContMDiffRiemannianBundle IB ∞ F E]

/-- The frame of `[p, 1]` in the charge conjugate is the frame of `p`, as a map of total spaces:
the frame map of the charge conjugate composed with `p ↦ [p, 1]` is the frame map of `s`. -/
private theorem fiberwiseMap_frameFiber_chargeConj_comp_chargeConjInl :
    fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) s.chargeConj.frameFiber ∘
        fiberwiseMap (F := SpinC) (F' := SpinC) (E' := s.chargeConj.P)
          s.chargeConjInl =
      fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) s.frameFiber :=
  (ManifoldTotalSpace.fiberwiseMap_comp (E' := s.chargeConj.P) _ _).symm.trans
    (congrArg fiberwiseMap (funext fun _ ↦ funext fun p ↦
      OrthonormalFrameBundle.Fiber.ext ((s.chargeConj.frame_frameFiber _).trans
        ((s.frameAt_chargeConj_inl p).trans (s.frame_frameFiber p).symm))))

variable [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]

variable (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- **The `Spinᶜ` connection of the charge conjugate.** Let `ω` be the `Spinᶜ` connection form of
a smooth `Spinᶜ` structure `s` built from a connection form `A` on the orthonormal frame bundle and
a connection form `A'` on the determinant circle bundle, and let `ω'` be the `Spinᶜ` connection form
of the charge conjugate `s'` built from `A` and a connection form `A''` on the determinant circle
bundle of `s'` that is conjugate to `A'`: its pullback to `P` along `p ↦ [[p, 1], 1]` is minus the
pullback of `A'` along `p ↦ [p, 1]`. Then `ω'` pulls back along `ι_χ : p ↦ [p, 1]` to the image
of `ω` under the differential of charge conjugation `χ`:

`ι_χ^* ω' = dχ ∘ ω`. -/
theorem mpullback_fiberwiseMap_chargeConjInl_connectionForm
    [ContMDiffFiberBundle ∞ SpinC s.chargeConj.P IB IC(n)]
    (hs' : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) s.chargeConj.frameFiber))
    (A'' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.chargeConj.P))
      (EuclideanSpace ℝ (Fin 1)) 1)
    (hA'A'' : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp (s.contMDiff_fiberwiseMap_chargeConjInl)) A'' =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        A') :
    SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_chargeConjInl
        (s.chargeConj.connectionForm hs' A A'') =
      SmoothForm.mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n)) dχ(n)
        (s.connectionForm hs A A') := by
  have hinl := s.contMDiff_fiberwiseMap_chargeConjInl (IB := IB)
  have hι' := contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (IB := IB) (R := s.chargeConj.P)
    (k := ∞) n hQ
  -- The rotation and determinant parts of `ω'`.
  obtain ⟨h₁, h₂⟩ := (s.chargeConj.eq_connectionForm_iff hs' A A'').1 rfl
  -- The identities `dχ ∘ dχ = id`, `dπ ∘ dχ = dπ` and `d det ∘ dχ = -d det`, pointwise.
  have hχχ : ∀ ξ, dχ(n) (dχ(n) ξ) = ξ := fun ξ ↦
    DFunLike.congr_fun (groupLieAlgebraMap_chargeConj_comp_self n hQ) ξ
  have hrot : ∀ ξ, dπ(n) (dχ(n) ξ) = dπ(n) ξ := fun ξ ↦
    DFunLike.congr_fun
      (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj n hQ) ξ
  have hdet : ∀ ξ, ddet(n) (dχ(n) ξ) = ((-1 : ℝ) • ddet(n)) ξ := fun ξ ↦
    (DFunLike.congr_fun (groupLieAlgebraMap_det_comp_chargeConj n hQ) ξ).trans
      (DFunLike.congr_fun (neg_one_smul ℝ _).symm ξ)
  -- `dχ ∘ ι_χ^* ω'` has the rotation and determinant parts of `ω`, so it is `ω`. The coefficient
  -- maps are read on the model space of `spinᶜ(n)`, which is its Lie algebra by definition.
  have hω : SmoothForm.mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n)) dχ(n)
      (SmoothForm.mpullback _ hinl (s.chargeConj.connectionForm hs' A A'')) =
        s.connectionForm hs A A' := by
    refine (s.eq_connectionForm_iff hs A A').2 ⟨?_, ?_⟩
    · -- The rotation part: the frame map of `s` factors through `ι_χ`.
      exact (SmoothForm.mpullback_congr hs (hs'.comp hinl)
        s.fiberwiseMap_frameFiber_chargeConj_comp_chargeConjInl.symm A).trans
        ((SmoothForm.mpullback_mpullback _ _ hinl hs' A).symm.trans
          ((congrArg (SmoothForm.mpullback _ hinl) h₁).trans
            ((SmoothForm.mpullback_mapCoeff (F := SpinCLie(n)) (G := OrthogonalLieAlgebra(n))
              dπ(n) _ hinl _).trans
              (SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n))
                (G' := OrthogonalLieAlgebra(n)) hrot _).symm)))
    · -- The determinant part: `A''` is conjugate to `A'`.
      refine (neg_neg _).symm.trans ((congrArg Neg.neg hA'A'').symm.trans ?_)
      refine (congrArg Neg.neg ((SmoothForm.mpullback_mpullback _ _ hinl hι' A'').symm.trans
        ((congrArg (SmoothForm.mpullback _ hinl) h₂).trans
          (SmoothForm.mpullback_mapCoeff (F := SpinCLie(n)) (G := EuclideanSpace ℝ (Fin 1))
            ddet(n) _ hinl _)))).trans ?_
      refine Eq.trans ?_ (SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := SpinCLie(n))
        (G := SpinCLie(n)) (G' := EuclideanSpace ℝ (Fin 1)) hdet _).symm
      exact (neg_one_smul ℝ _).symm.trans (LinearMap.congr_fun
        (SmoothForm.mapCoeff_smul_left (F := SpinCLie(n)) (G := EuclideanSpace ℝ (Fin 1)) (-1)
          ddet(n)) _).symm
  -- `dχ` is an involution.
  exact ((LinearMap.congr_fun (SmoothForm.mapCoeff_id (F := SpinCLie(n))) _).symm.trans
    (SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n))
      (G' := SpinCLie(n)) (L'' := ContinuousLinearMap.id ℝ SpinCLie(n)) hχχ _).symm).trans
    (congrArg (SmoothForm.mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n)) dχ(n)) hω)

end TauCeti.SpinCStructure
