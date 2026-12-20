/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.RingTheory.Idempotents.Combination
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
* `TauCeti.ConstantGroup.ofConv_pointsEquivLocallyConstant_symm_delta`: the point of a locally
  constant map.
* `TauCeti.ConstantGroup.ofId_comp_eval_bijective`: the points in an algebra with connected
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

/-- The locally constant map of an algebra point. -/
private noncomputable def toLocallyConstant (f : coordinateRing R G →ₐ[R] S) :
    LocallyConstant (PrimeSpectrum S) G :=
  have := Fintype.ofFinite G
  ofCompleteOrthogonalIdempotents (completeOrthogonalIdempotents_map_delta R G f)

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
  conv_lhs => rw [eq_sum_smul_delta R G x, map_sum]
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

private theorem toLocallyConstant_ofId_comp_eval (g : G) :
    toLocallyConstant ((Algebra.ofId R S).comp (eval R G g)) =
      LocallyConstant.const (PrimeSpectrum S) g := by
  classical
  ext p
  rw [toLocallyConstant_eq_iff, AlgHom.comp_apply, eval_apply, functionAlgEquiv_delta]
  simpa using p.isPrime.one_notMem

/-- If the spectrum of `S` is connected, then each algebra homomorphism from the coordinate ring to
`S` is the evaluation at exactly one element of `G`. -/
theorem ofId_comp_eval_bijective [ConnectedSpace (PrimeSpectrum S)] :
    Function.Bijective fun g : G ↦ (Algebra.ofId R S).comp (eval R G g) := by
  refine (Function.Bijective.of_comp_iff' (f := toLocallyConstant (R := R) (G := G) (S := S))
    ⟨toLocallyConstant_injective, toLocallyConstant_surjective⟩ _).mp ?_
  convert (LocallyConstant.constEquiv (PrimeSpectrum S) G).bijective using 1
  exact funext fun g ↦ (toLocallyConstant_ofId_comp_eval g).trans
    (LocallyConstant.constEquiv_apply _ _ g).symm

section Monoid

variable [Monoid G]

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
  rw [mul_apply, toLocallyConstant_eq_iff, ← Ideal.algebraMap_residueField_eq_zero]
  simp only [AlgHom.mapValue_apply, toPoints_apply, ofConv_toConv, AlgHom.comp_apply, eval_apply,
    functionAlgEquiv_delta, Pi.single_eq_same, map_one, κ, IsScalarTower.coe_toAlgHom'] at h
  rw [h]
  exact one_ne_zero

/-- **Points of a finite constant monoid.** The points of `G_R` in an `R`-algebra `S` are the
locally constant maps from the spectrum of `S` to `G`. -/
noncomputable def pointsEquivLocallyConstant :
    WithConv (coordinateRing R G →ₐ[R] S) ≃* LocallyConstant (PrimeSpectrum S) G :=
  MulEquiv.ofBijective (⟨fun f ↦ toLocallyConstant f.ofConv, toLocallyConstant_mul⟩ : _ →ₙ* _)
    (Function.Bijective.comp (g := toLocallyConstant) (f := ofConv)
      ⟨toLocallyConstant_injective, toLocallyConstant_surjective⟩ ofConv_bijective)

/-- The value of a point at a prime ideal `p` is the element `g` whose indicator function has a
value outside `p`. -/
theorem pointsEquivLocallyConstant_apply_eq_iff (f : WithConv (coordinateRing R G →ₐ[R] S))
    (p : PrimeSpectrum S) (g : G) :
    pointsEquivLocallyConstant f p = g ↔ f.ofConv (delta R G g) ∉ p.asIdeal :=
  toLocallyConstant_eq_iff f.ofConv p g

private theorem toLocallyConstant_ofConv_symm (φ : LocallyConstant (PrimeSpectrum S) G) :
    toLocallyConstant ((pointsEquivLocallyConstant (R := R)).symm φ).ofConv = φ :=
  pointsEquivLocallyConstant.apply_symm_apply φ

/-- The point of a locally constant map `φ` sends the indicator function of `g` to the idempotent of
the fibre of `φ` over `g`. -/
@[simp]
theorem ofConv_pointsEquivLocallyConstant_symm_delta (φ : LocallyConstant (PrimeSpectrum S) G)
    (g : G) : ((pointsEquivLocallyConstant (R := R)).symm φ).ofConv (delta R G g) =
      fiberIdempotent φ.isLocallyConstant g := by
  rw [map_delta_eq_fiberIdempotent]
  simp only [toLocallyConstant_ofConv_symm]

/-- The point of a locally constant map, as a combination of the idempotents of the fibres. -/
theorem ofConv_pointsEquivLocallyConstant_symm_apply [Fintype G]
    (φ : LocallyConstant (PrimeSpectrum S) G) (x : coordinateRing R G) :
    ((pointsEquivLocallyConstant (R := R)).symm φ).ofConv x =
      ∑ g, algebraMap R S (functionAlgEquiv R G x g) * fiberIdempotent φ.isLocallyConstant g := by
  rw [apply_eq_sum_fiberIdempotent]
  simp only [toLocallyConstant_ofConv_symm]

/-- The evaluation at `g` corresponds to the constant map with value `g`. -/
@[simp]
theorem pointsEquivLocallyConstant_const (g : G) :
    pointsEquivLocallyConstant (toConv ((Algebra.ofId R S).comp (eval R G g))) =
      LocallyConstant.const (PrimeSpectrum S) g :=
  toLocallyConstant_ofId_comp_eval g

/-- The isomorphism with locally constant maps is natural in the algebra. -/
@[simp]
theorem pointsEquivLocallyConstant_comp {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (f : WithConv (coordinateRing R G →ₐ[R] S)) (p : PrimeSpectrum S') :
    pointsEquivLocallyConstant (toConv (φ.comp f.ofConv)) p =
      pointsEquivLocallyConstant f (comap φ.toRingHom p) := by
  rw [pointsEquivLocallyConstant_apply_eq_iff]
  simpa only [ofConv_toConv, AlgHom.comp_apply, comap_asIdeal, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
      (pointsEquivLocallyConstant_apply_eq_iff f (comap φ.toRingHom p) _).mp rfl

end Monoid

end TauCeti.ConstantGroup
