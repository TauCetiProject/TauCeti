/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Connected

/-!
# Points of a finite constant group in an arbitrary algebra

Let `G` be a finite monoid and let `S` be an algebra over a commutative ring `R`. This file proves
that the `S`-points of the constant monoid `G_R` are the locally constant maps from `Spec S` to `G`.
The value of a point `f` at a prime ideal `p` is the unique `g` such that `f` sends the indicator
function of `g` to an element outside `p`.

If the spectrum of `S` is connected, then each point is the evaluation at one element of `G`. For a
general algebra `S`, the element can change from one connected component to another. This occurs in
the group scheme `Ĝ ⋊ Γ` of an L-group: the component in the finite group `Γ` of an `S`-point is a
locally constant map on `Spec S`.

## Main definitions

* `TauCeti.ConstantGroup.pointsEquivLocallyConstant`: the isomorphism of monoids between `G_R(S)`
  and the locally constant maps from `Spec S` to `G`.

## Main results

* `TauCeti.ConstantGroup.pointsEquivLocallyConstant_apply_eq_iff`: the value at a prime ideal.
* `TauCeti.ConstantGroup.pointsEquivLocallyConstant_comp`: the isomorphism is natural in `S`.
* `TauCeti.ConstantGroup.pointsEquivLocallyConstant_const`: the evaluation at `g` corresponds to
  the constant map with value `g`.
* `TauCeti.ConstantGroup.bijective_ofId_comp_eval`: the points in an algebra with connected
  spectrum are the elements of `G`.

## References

* [Stacks Project, Tag 03YW](https://stacks.math.columbia.edu/tag/03YW)
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §2.3.
-/

public section

open PrimeSpectrum WithConv

namespace TauCeti.ConstantGroup

universe u v w

variable {R : Type u} [CommRing R] {G : Type v} [Finite G] {S : Type w} [CommRing S] [Algebra R S]

/-- A function on `G` is the sum of its values times the indicator functions. -/
private theorem eq_sum_smul_delta [Fintype G] (x : coordinateRing R G) :
    x = ∑ g, functionAlgEquiv R G x g • delta R G g := by
  classical
  apply (functionAlgEquiv R G).injective
  ext h
  simp [Finset.sum_apply]

private theorem completeOrthogonalIdempotents_map_delta [Fintype G]
    (f : coordinateRing R G →ₐ[R] S) :
    CompleteOrthogonalIdempotents fun g ↦ f (delta R G g) := by
  classical
  convert (CompleteOrthogonalIdempotents.single fun _ : G ↦ R).map
    (f.comp (functionAlgEquiv R G).symm.toAlgHom).toRingHom using 1
  ext g
  simp [← functionAlgEquiv_delta]

/-- The locally constant map of an algebra point. -/
private noncomputable def toLocallyConstant (f : coordinateRing R G →ₐ[R] S) :
    LocallyConstant (PrimeSpectrum S) G :=
  have := Fintype.ofFinite G
  ofCompleteOrthogonalIdempotents (completeOrthogonalIdempotents_map_delta f)

private theorem toLocallyConstant_eq_iff (f : coordinateRing R G →ₐ[R] S) (p : PrimeSpectrum S)
    (g : G) : toLocallyConstant f p = g ↔ f (delta R G g) ∉ p.asIdeal := by
  let _ := Fintype.ofFinite G
  exact (ofCompleteOrthogonalIdempotents_apply_eq_iff _ p g).trans (mem_basicOpen _ _)

private theorem map_delta_eq_fiberIdempotent (f : coordinateRing R G →ₐ[R] S) (g : G) :
    f (delta R G g) = fiberIdempotent (toLocallyConstant f).isLocallyConstant g := by
  rw [eq_fiberIdempotent_iff _ ((isIdempotentElem_delta R G g).map f)]
  exact Set.ext fun p ↦ (toLocallyConstant_eq_iff f p g).symm

private theorem apply_eq_sum_fiberIdempotent [Fintype G] (f : coordinateRing R G →ₐ[R] S)
    (x : coordinateRing R G) : f x = ∑ g, algebraMap R S (functionAlgEquiv R G x g) *
      fiberIdempotent (toLocallyConstant f).isLocallyConstant g := by
  conv_lhs => rw [eq_sum_smul_delta x, map_sum]
  simp only [map_smul, map_delta_eq_fiberIdempotent]
  simp only [Algebra.smul_def]

private theorem toLocallyConstant_injective :
    Function.Injective (toLocallyConstant (R := R) (G := G) (S := S)) := fun f f' h ↦ by
  have := Fintype.ofFinite G
  ext x
  rw [apply_eq_sum_fiberIdempotent, apply_eq_sum_fiberIdempotent, h]

private theorem toLocallyConstant_surjective :
    Function.Surjective (toLocallyConstant (R := R) (G := G) (S := S)) := fun φ ↦ by
  classical
  have := Fintype.ofFinite G
  have he : CompleteOrthogonalIdempotents fun g ↦ fiberIdempotent φ.isLocallyConstant g :=
    (CompleteOrthogonalIdempotents.equiv (Equiv.subtypeUnivEquiv Finset.mem_univ)).mp
      (completeOrthogonalIdempotents_fiberIdempotent φ.isLocallyConstant (by simp))
  refine ⟨he.linearCombinationAlgHom.comp (functionAlgEquiv R G).toAlgHom, ?_⟩
  ext p
  rw [toLocallyConstant_eq_iff, AlgHom.comp_apply]
  simp [Pi.single_apply]

section Monoid

variable [Monoid G]

omit [Monoid G] in
/-- At a prime ideal, a point of the constant monoid specializes to the evaluation at its value. -/
private theorem comp_eq_comp_eval (f : coordinateRing R G →ₐ[R] S) (p : PrimeSpectrum S) :
    (IsScalarTower.toAlgHom R S p.asIdeal.ResidueField).comp f =
      (Algebra.ofId R p.asIdeal.ResidueField).comp (eval R G (toLocallyConstant f p)) := by
  have := Fintype.ofFinite G
  ext x
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', eval_apply, Algebra.ofId_apply]
  rw [apply_eq_sum_fiberIdempotent f x, algebraMap_residueField_sum_mul_fiberIdempotent _
    (fun g ↦ algebraMap R S (functionAlgEquiv R G x g))]
  exact (IsScalarTower.algebraMap_apply R S p.asIdeal.ResidueField _).symm

private theorem toLocallyConstant_mul (f f' : WithConv (coordinateRing R G →ₐ[R] S)) :
    toLocallyConstant (f * f').ofConv =
      toLocallyConstant f.ofConv * toLocallyConstant f'.ofConv := by
  classical
  ext p
  let κ := IsScalarTower.toAlgHom R S p.asIdeal.ResidueField
  have hspec (f : WithConv (coordinateRing R G →ₐ[R] S)) : AlgHom.mapValue κ f =
      AlgHom.mapValue (Algebra.ofId R p.asIdeal.ResidueField)
        (toPoints R G (toLocallyConstant f.ofConv p)) :=
    ofConv_injective (by simp [κ, comp_eq_comp_eval f.ofConv p])
  have h := congr(($(map_mul (AlgHom.mapValue (H := coordinateRing R G) κ) f f')).ofConv (delta R G
    (toLocallyConstant f.ofConv p * toLocallyConstant f'.ofConv p)))
  rw [hspec f, hspec f', ← map_mul, ← map_mul] at h
  rw [toLocallyConstant_eq_iff, ← Ideal.algebraMap_residueField_eq_zero]
  change κ _ ≠ 0
  simp only [AlgHom.mapValue_apply, toPoints_apply, ofConv_toConv, AlgHom.comp_apply, eval_apply,
    functionAlgEquiv_delta, Pi.single_eq_same, map_one] at h
  exact h ▸ one_ne_zero

/-- **Points of a finite constant monoid.** The points of `G_R` in an `R`-algebra `S` are the
locally constant maps from the spectrum of `S` to `G`. -/
noncomputable def pointsEquivLocallyConstant :
    WithConv (coordinateRing R G →ₐ[R] S) ≃* LocallyConstant (PrimeSpectrum S) G :=
  MulEquiv.ofBijective (⟨fun f ↦ toLocallyConstant f.ofConv, toLocallyConstant_mul⟩ : _ →ₙ* _)
    ⟨fun _ _ h ↦ ofConv_injective (toLocallyConstant_injective h), fun φ ↦
      (toLocallyConstant_surjective φ).imp' toConv fun _ h ↦ h⟩

/-- The value of a point at a prime ideal `p` is the element `g` whose indicator function has a
value outside `p`. -/
theorem pointsEquivLocallyConstant_apply_eq_iff (f : WithConv (coordinateRing R G →ₐ[R] S))
    (p : PrimeSpectrum S) (g : G) :
    pointsEquivLocallyConstant f p = g ↔ f.ofConv (delta R G g) ∉ p.asIdeal :=
  toLocallyConstant_eq_iff f.ofConv p g

/-- The evaluation at `g` corresponds to the constant map with value `g`. -/
theorem pointsEquivLocallyConstant_const (g : G) :
    pointsEquivLocallyConstant (toConv ((Algebra.ofId R S).comp (eval R G g))) =
      LocallyConstant.const (PrimeSpectrum S) g := by
  classical
  ext p
  rw [pointsEquivLocallyConstant_apply_eq_iff, ofConv_toConv, AlgHom.comp_apply, eval_apply,
    functionAlgEquiv_delta]
  simpa using p.isPrime.one_notMem

/-- The isomorphism with locally constant maps is natural in the algebra. -/
theorem pointsEquivLocallyConstant_comp {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (f : WithConv (coordinateRing R G →ₐ[R] S)) (p : PrimeSpectrum S') :
    pointsEquivLocallyConstant (toConv (φ.comp f.ofConv)) p =
      pointsEquivLocallyConstant f (comap φ.toRingHom p) := by
  rw [pointsEquivLocallyConstant_apply_eq_iff]
  exact (pointsEquivLocallyConstant_apply_eq_iff f (comap φ.toRingHom p) _).mp rfl

/-- If the spectrum of `S` is connected, then each `S`-point of the constant monoid is the
evaluation at exactly one element of `G`. -/
theorem bijective_ofId_comp_eval [ConnectedSpace (PrimeSpectrum S)] :
    Function.Bijective fun g : G ↦ (Algebra.ofId R S).comp (eval R G g) := by
  refine (Function.Bijective.of_comp_iff' ((pointsEquivLocallyConstant (R := R) (G := G)
    (S := S)).bijective.comp toConv_bijective) _).mp ?_
  convert (LocallyConstant.constEquiv (PrimeSpectrum S) G).bijective using 1
  exact funext fun g ↦ (pointsEquivLocallyConstant_const g).trans
    (LocallyConstant.constEquiv_apply _ _ g).symm

end Monoid

end TauCeti.ConstantGroup
