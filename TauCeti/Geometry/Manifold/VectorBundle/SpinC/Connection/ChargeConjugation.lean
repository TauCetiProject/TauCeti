/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Uniqueness
public import TauCeti.Topology.VectorBundle.SpinStructure.ChargeConjugation
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# The `Spinᶜ` connection of the charge conjugate

Let `s` be a smooth `Spinᶜ` structure on a Riemannian vector bundle `E → B`, with principal bundle
`P`, and let `s' = s.chargeConj` be its charge conjugate, whose principal bundle is
`P ×_χ Spinᶜ(n)` for charge conjugation `χ : [s, z] ↦ [s, z⁻¹]` of `Spinᶜ(n)`
(`TauCeti.SpinCStructure.chargeConj`). The canonical map `ι_χ : p ↦ [p, 1]` from `P` to the
principal bundle of `s'` is smooth (`TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjInl`)
and equivariant along `χ` (`TauCeti.SpinCStructure.chargeConjInl_smul`), it covers the identity
on frames, and it carries the determinant circle bundle of `s` to that of `s'` inverting the
circle, since `det (χ g) = (det g)⁻¹`. So the determinant line of `s'` is the conjugate of that
of `s` (`TauCeti.SpinCStructure.determinantLineChargeConjEquiv`), and a unitary connection `A'` on
the determinant line of `s` has a conjugate `A''` on that of `s'`: the connection form whose
pullback to `P`, along `p ↦ [[p, 1], 1]`, is minus the pullback of `A'` along `p ↦ [p, 1]`.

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
(`TauCeti.AssociatedBundle.covariantDerivative_comp_of_apply_mk_eq_mk`). For a rank-four bundle,
charge conjugation of spinors `Θ : W^ε(s) ≃ W'^ε'(s')`, `ψ ↦ j ψ` with `ε' = conj ε`
(`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`), is the map of associated bundles of
`ι_χ` and the model map `j`, which is equivariant along `χ`. So, writing `∇^{A'}` and `∇^{A''}`
for the covariant derivatives on the half-spinor bundles of the `Spinᶜ` connections built from
`A` and `A'`, and from `A` and `A''`,

`∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`

(`TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleChargeConjEquiv`). This is the input
for charge conjugation of the Dirac operators of spinors.

## Main results

* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjInl`: `p ↦ [p, 1]` is smooth.
* `TauCeti.SpinCStructure.contMDiffFiberBundle_chargeConj`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_frameFiber_chargeConj`: the charge conjugate of a
  smooth `Spinᶜ` structure is smooth, that is, its principal bundle and its frame map are smooth.
* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_ofChargeConj`: the canonical map
  `[p, h] ↦ p · χ(h)` back to the principal bundle of `s` is smooth.
* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm`:
  `ι_χ^* ω' = dχ ∘ ω` for the conjugate determinant connection.
* `TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleChargeConjEquiv`:
  `∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`.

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
        s.chargeConjInl) := by
  -- `ι_χ` is `p ↦ [p, 1]`, whose map of total spaces is smooth.
  rw [show s.chargeConjInl = fun x p ↦ Extend.inl χ hχ p from
    funext fun x ↦ funext (s.chargeConjInl_def x)]
  exact (Extend.contMDiff_inl _ (contMDiff_realChargeConj n hQ)).congr
    (congrFun (ManifoldTotalSpace.fiberwiseMap_eq _))

/-- The principal bundle of the charge conjugate of a smooth `Spinᶜ` structure is a smooth principal
bundle. -/
instance contMDiffFiberBundle_chargeConj [ContMDiffFiberBundle ∞ SpinC s.P IB IC(n)] :
    ContMDiffFiberBundle ∞ SpinC s.chargeConj.P IB IC(n) :=
  Extend.contMDiffFiberBundle (hρ := hχ) IC(n) (contMDiff_realChargeConj n hQ)

/-- **The canonical map from the charge conjugate is smooth.** The fibrewise map `[p, h] ↦ p · χ(h)`
from the principal bundle of the charge conjugate of a smooth `Spinᶜ` structure to that of the
structure is smooth. -/
theorem contMDiff_fiberwiseMap_ofChargeConj :
    ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) (E := s.chargeConj.P) s.ofChargeConj) := by
  refine Extend.contMDiff_fiberwiseMap_of_apply_mk (IG := IC(n)) (hρ := hχ)
    (contMDiff_realChargeConj n hQ) (φ := fun _ p ↦ p) ?_ fun x p h ↦ s.ofChargeConj_mk x p h
  exact contMDiff_id.congr (congrFun ManifoldTotalSpace.fiberwiseMap_id)

/-- **The frame of `[p, 1]`** in the charge conjugate is the frame of `p`, as a point of the
orthonormal frame bundle. -/
@[simp]
theorem frameFiber_chargeConjInl {x : B} (p : s.P x) :
    s.chargeConj.frameFiber x (s.chargeConjInl x p) = s.frameFiber x p :=
  OrthonormalFrameBundle.Fiber.ext ((s.chargeConj.frame_frameFiber _).trans
    ((s.frameAt_chargeConjInl p).trans (s.frame_frameFiber p).symm))

/-- **The frame map of the charge conjugate is smooth** when that of `s` is. -/
theorem contMDiff_fiberwiseMap_frameFiber_chargeConj [FiniteDimensional ℝ F]
    [ContinuousFiberNorm F E]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
    (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) s.frameFiber)) :
    ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) s.chargeConj.frameFiber) := by
  refine Extend.contMDiff_fiberwiseMap_of_apply_mk (IG := IC(n)) (hρ := hχ)
    (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange n hQ) hs
    fun x p g ↦ ?_
  -- `[p, g] = [p, 1] · g`, and `[p, 1]` has the frame of `p`.
  rw [← s.frameFiber_chargeConjInl p, chargeConjInl_def]
  exact (congrArg (s.chargeConj.frameFiber x) (Extend.smul_inl χ hχ p g).symm).trans
    (s.chargeConj.frameFiber_op_smul x (Extend.inl χ hχ p) g)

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
    (congrArg fiberwiseMap (funext fun _ ↦ funext fun p ↦ s.frameFiber_chargeConjInl p))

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
    (A'' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.chargeConj.P))
      (EuclideanSpace ℝ (Fin 1)) 1)
    (hA'A'' : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp (s.contMDiff_fiberwiseMap_chargeConjInl)) A'' =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        A') :
    SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_chargeConjInl
        (s.chargeConj.connectionForm (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) A A'') =
      SmoothForm.mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n)) dχ(n)
        (s.connectionForm hs A A') := by
  have hinl := s.contMDiff_fiberwiseMap_chargeConjInl (IB := IB)
  have hι' := contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (IB := IB) (R := s.chargeConj.P)
    (k := ∞) n hQ
  have hs' := s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs
  -- The rotation and determinant parts of `ω'`.
  obtain ⟨h₁, h₂⟩ := (s.chargeConj.eq_connectionForm_iff hs' A A'').1 rfl
  -- `dχ ∘ ι_χ^* ω'` has the rotation and determinant parts of `ω`, so it is `ω`. The coefficient
  -- maps are read on the model space of `spinᶜ(n)`, which is its Lie algebra by definition.
  have hω : SmoothForm.mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n)) dχ(n)
      (SmoothForm.mpullback _ hinl (s.chargeConj.connectionForm hs' A A'')) =
        s.connectionForm hs A A' := by
    refine (s.eq_connectionForm_iff hs A A').2 ⟨?_, ?_⟩
    · -- The rotation part `π^* A = ι_χ^* (π'^* A) = ι_χ^* (dπ ∘ ω') = dπ ∘ dχ ∘ ι_χ^* ω'`.
      rw [-- The frame map of `s` factors through `ι_χ`, and `ω'` has rotation part `π'^* A`.
        SmoothForm.mpullback_congr hs (hs'.comp hinl)
          s.fiberwiseMap_frameFiber_chargeConj_comp_chargeConjInl.symm A,
        ← SmoothForm.mpullback_mpullback _ _ hinl hs' A, h₁,
        -- Pullback commutes with `dπ`, and `dπ ∘ dχ = dπ`.
        SmoothForm.mpullback_mapCoeff (F := SpinCLie(n)) (G := OrthogonalLieAlgebra(n)) dπ(n),
        SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n))
          (G' := OrthogonalLieAlgebra(n)) fun ξ ↦
            groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj_apply
              n hQ ξ]
    · -- The determinant part
      -- `ι^* A' = -(ι_χ^* (ι'^* A'')) = -(ι_χ^* (d det ∘ ω')) = d det ∘ dχ ∘ ι_χ^* ω'`.
      rw [-- `A''` is conjugate to `A'`, and `ω'` has determinant part `ι'^* A''`.
        ← neg_neg (SmoothForm.mpullback _ _ A'), ← hA'A'',
        ← SmoothForm.mpullback_mpullback _ _ hinl hι' A'', h₂,
        -- Pullback commutes with `d det`, and `d det ∘ dχ = -d det`.
        SmoothForm.mpullback_mapCoeff (F := SpinCLie(n)) (G := EuclideanSpace ℝ (Fin 1)) ddet(n),
        SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n))
          (G' := EuclideanSpace ℝ (Fin 1)) (L'' := -ddet(n))
          fun ξ ↦ groupLieAlgebraMap_det_comp_chargeConj_apply n hQ ξ]
      exact (LinearMap.congr_fun
        (SmoothForm.mapCoeff_neg_left (F := SpinCLie(n)) (G := EuclideanSpace ℝ (Fin 1)) ddet(n))
        _).symm
  -- `dχ` is an involution, so `ι_χ^* ω' = dχ ∘ dχ ∘ ι_χ^* ω' = dχ ∘ ω`.
  rw [← hω, SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := SpinCLie(n)) (G := SpinCLie(n))
    (G' := SpinCLie(n)) (L'' := ContinuousLinearMap.id ℝ SpinCLie(n))
    fun ξ ↦ groupLieAlgebraMap_chargeConj_comp_self_apply n hQ ξ]
  exact (LinearMap.congr_fun (SmoothForm.mapCoeff_id (F := SpinCLie(n))) _).symm

end TauCeti.SpinCStructure

/-! ### Charge conjugation of the covariant derivatives of half-spinors -/

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

/-- `Spinᶜ(4)`. -/
local notation "SpinC₄" => spinCGroup (realCliffordForm 4 0) hpos

/-- Charge conjugation of `Spinᶜ(4)` as a homomorphism. -/
local notation "χ₄" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm 4 0) hpos)

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)} {ε ε' : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E 4)
  [ContMDiffFiberBundle ∞ SpinC₄ s.P IB IC(4)]
  (hs : ContMDiff (IB.prod IC(4)) (IB.prod IO(4)) ∞
    (fiberwiseMap (F := SpinC₄) (F' := EuclideanOrthogonal(4)) s.frameFiber))
  (A : SmoothForm (IB.prod IO(4))
    (ManifoldTotalSpace EuclideanOrthogonal(4)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin 4)))) OrthogonalLieAlgebra(4) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (A'' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.chargeConj.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- **Charge conjugation intertwines the `Spinᶜ` connections.** Let `A''` be the connection on the
determinant line of the charge conjugate `s'` conjugate to the connection `A'` on that of `s`: its
pullback along `p ↦ [[p, 1], 1]` is minus the pullback of `A'` along `p ↦ [p, 1]`. Then charge
conjugation of spinors `Θ` carries the `Spinᶜ` connection of `A` and `A'` on `W^ε(s)` to that of
`A` and `A''` on `W'^ε'(s')`, for the same connection form `A` on the orthonormal frame bundle.
Writing `∇^{A'}` and `∇^{A''}` for these two covariant derivatives, for a section `ψ`
differentiable at `x`,

`∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`. -/
theorem covariantDerivative_halfSpinorBundleChargeConjEquiv (hε : starRingEnd ℂ ε = ε')
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (hA'' : IsConnectionForm A'')
    (hA'A'' : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) 4 hpos).comp (s.contMDiff_fiberwiseMap_chargeConjInl)) A'' =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) 4 hpos)
        A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ' hρ' ε')
        (s.chargeConj.connectionForm (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) A A'')
        (fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y (ψ y)) x v =
      s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x
        (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
          (s.connectionForm hs A A') ψ x v) := by
  -- `j`, as a real-linear map of the model half-spinors, is equivariant along `χ`.
  let L : o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ' hρ' ε' :=
    ((Orientation.HalfSpinModel.conjEquiv (o := o) (hQ := hQ) (b := b) hρ hρ' j hj hε)
      |>.toIsometryEquiv.toRealLinearIsometryEquivOfMapZero
        (map_zero (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε)))
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ ψ, L ψ = Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε ψ :=
    congrFun (IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero _ _)
  refine AssociatedBundle.covariantDerivative_comp_of_apply_mk_eq_mk χ₄
    ((contMDiff_realChargeConj 4 hpos).mdifferentiableAt (by simp)) s.chargeConjInl
    s.contMDiff_fiberwiseMap_chargeConjInl L (fun g ψ ↦ ?_)
    (fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y) (fun _ p ψ ↦ ?_)
    (s.isConnectionForm_connectionForm hs A A' hA hA')
    (s.chargeConj.isConnectionForm_connectionForm _ A A'' hA hA'')
    (s.mpullback_fiberwiseMap_chargeConjInl_connectionForm hs A A' A'' hA'A'') hψ v
  · rw [hL, hL]
    exact Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε g ψ
  · rw [hL]
    exact s.halfSpinorBundleChargeConjEquiv_mk o hQ b hρ hρ' j hj hε p ψ

end TauCeti.SpinCStructure
