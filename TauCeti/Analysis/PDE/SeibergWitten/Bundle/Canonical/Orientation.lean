/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Spinor
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Isomorphism

/-!
# The orientation induced by the canonical `Spinᶜ` structure

A `Spinᶜ` structure of rank four on the tangent bundle of a Riemannian manifold induces an
orientation of every tangent space (`TauCeti.OrthonormalFrameLift.fiberOrientation`). For the
canonical `Spinᶜ` structure of an orthogonal almost complex structure `j`, this file shows that it
is the orientation of `j`, when the model frame is positive (`TauCeti.OrthonormalFrameBundle.`
`isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure`).

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle Manifold Module TauCeti TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

namespace TauCeti.OrthonormalFrameBundle

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  {j : SmoothAlmostComplexStructure IB B}
  (hj : ∀ x (v w : TangentSpace IB x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ EB = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (o : Orientation ℝ V (Fin 4)) (b : OrthonormalBasis (Fin 4) ℝ V)
  {oX : Manifold.Orientation IB B (Fin (2 + 2))}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The orientation of `T_x B` induced by the canonical `Spinᶜ` structure. -/
local notation "o[" x "]" => OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
  (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

include hJV in
/-- **The canonical `Spinᶜ` structure induces the orientation of `j`**: if the frame `e` of the
model is positive for `o`, then `j` is compatible with every orientation of `B` that is induced by
the canonical `Spinᶜ` structure. -/
theorem isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, o[x] = oX.orientationAt x) : j.IsCompatibleOrientation oX := by
  refine (j.isCompatibleOrientation_iff oX).2 fun x ↦ ?_
  have p : (unitaryFrameLift (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF).P x := Classical.arbitrary _
  let q := canonicalSpinCStructureInl (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ p
  let κ := (𝔰).vectorFrame b q
  have hκ (v w : EuclideanSpace ℝ (Fin 4))
      (hvw : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v = w) :
      j x (κ.symm (b.repr.symm v)) = κ.symm (b.repr.symm w) := by
    refine κ.injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, ← hvw, ← hJV,
      ← κ.apply_symm_apply (b.repr.symm v), LinearIsometryEquiv.symm_apply_apply]
    refine Eq.trans (congrArg κ ?_)
      (vectorFrame_canonicalSpinCStructureInl_apply_apply _ _ hJ₀ hF e h₀ h₂ b hJV p _)
    simp
  refine ⟨(e.map b.repr.symm).map κ.symm, ?_, ?_, ?_⟩
  · rw [← hoX x, SpinCStructure.fiberOrientation_map_repr _ q, OrthonormalBasis.toBasis_map,
      Module.Basis.orientation_map, he]
  · simpa using hκ _ _ h₀
  · simpa using hκ _ _ h₂

end TauCeti.OrthonormalFrameBundle
