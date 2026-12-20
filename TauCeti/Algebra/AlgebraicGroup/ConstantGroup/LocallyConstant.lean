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
import Mathlib.RingTheory.Idempotents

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

/-- The indicator function of an element is idempotent. -/
private theorem isIdempotentElem_delta (g : G) : IsIdempotentElem (delta R G g) := by
  classical
  apply (functionAlgEquiv R G).injective
  rw [map_mul, functionAlgEquiv_delta, ← Pi.single_mul, one_mul]

/-- The indicator functions of two different elements are orthogonal. -/
private theorem delta_mul_delta {g h : G} (hne : g ≠ h) : delta R G g * delta R G h = 0 := by
  classical
  apply (functionAlgEquiv R G).injective
  ext x
  simp only [map_mul, functionAlgEquiv_delta, map_zero, Pi.mul_apply, Pi.zero_apply,
    Pi.single_apply]
  split_ifs with h₁ h₂ <;> simp_all

/-- A function on `G` is the sum of its values times the indicator functions. -/
private theorem eq_sum_smul_delta [Fintype G] (x : coordinateRing R G) :
    x = ∑ g, functionAlgEquiv R G x g • delta R G g := by
  classical
  apply (functionAlgEquiv R G).injective
  ext h
  simp [Finset.sum_apply]

/-- At each prime ideal, exactly one indicator function has a value outside the ideal. -/
private theorem existsUnique_delta_notMem (f : coordinateRing R G →ₐ[R] S) (p : PrimeSpectrum S) :
    ∃! g, f (delta R G g) ∉ p.asIdeal := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨g, hg⟩ : ∃ g, f (delta R G g) ∉ p.asIdeal := by
    by_contra! h
    refine p.isPrime.one_notMem ?_
    rw [← map_one f, eq_sum_smul_delta (1 : coordinateRing R G), map_sum]
    exact sum_mem fun g _ ↦ by simpa using h g
  refine ⟨g, hg, fun h hh ↦ ?_⟩
  by_contra hne
  have := p.isPrime.mem_or_mem (x := f (delta R G h)) (y := f (delta R G g))
    (by rw [← map_mul, delta_mul_delta hne, map_zero]; exact zero_mem _)
  exact this.elim hh hg

/-- The locally constant map of an algebra point. -/
private noncomputable def toLocallyConstant (f : coordinateRing R G →ₐ[R] S) :
    LocallyConstant (PrimeSpectrum S) G where
  toFun p := (existsUnique_delta_notMem f p).choose
  isLocallyConstant := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun p ↦
      ⟨basicOpen (f (delta R G (existsUnique_delta_notMem f p).choose)), isOpen_basicOpen,
        (existsUnique_delta_notMem f p).choose_spec.1, fun q hq ↦ ?_⟩
    exact ((existsUnique_delta_notMem f q).choose_spec.2 _ hq).symm

private theorem toLocallyConstant_eq_iff (f : coordinateRing R G →ₐ[R] S) (p : PrimeSpectrum S)
    (g : G) : toLocallyConstant f p = g ↔ f (delta R G g) ∉ p.asIdeal := by
  refine ⟨?_, fun h ↦ ((existsUnique_delta_notMem f p).choose_spec.2 g h).symm⟩
  rintro rfl
  exact (existsUnique_delta_notMem f p).choose_spec.1

private theorem toLocallyConstant_injective :
    Function.Injective (toLocallyConstant (R := R) (G := G) (S := S)) := by
  classical
  have := Fintype.ofFinite G
  intro f f' h
  ext x
  rw [eq_sum_smul_delta x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  refine basicOpen_injOn_isIdempotentElem ((isIdempotentElem_delta g).map f)
    ((isIdempotentElem_delta g).map f') ?_
  ext p
  change f (delta R G g) ∉ p.asIdeal ↔ f' (delta R G g) ∉ p.asIdeal
  rw [← toLocallyConstant_eq_iff, ← toLocallyConstant_eq_iff, h]

private theorem toLocallyConstant_surjective :
    Function.Surjective (toLocallyConstant (R := R) (G := G) (S := S)) := by
  classical
  have := Fintype.ofFinite G
  intro φ
  have hex (g : G) : ∃ e : S, IsIdempotentElem e ∧ ∀ p : PrimeSpectrum S,
      e ∉ p.asIdeal ↔ φ p = g := by
    obtain ⟨e, he⟩ := (isIdempotentElemEquivClopens (R := S)).surjective
      ⟨φ ⁻¹' {g}, φ.isLocallyConstant.isClopen_fiber g⟩
    refine ⟨e, e.property, fun p ↦ ?_⟩
    have := congr(p ∈ ($he : Set (PrimeSpectrum S)))
    rw [coe_isIdempotentElemEquivClopens_apply] at this
    exact this.to_iff
  choose e he hφ using hex
  have horth : OrthogonalIdempotents e := by
    refine ⟨he, fun g h hne ↦ ?_⟩
    refine basicOpen_injOn_isIdempotentElem ((he g).mul (he h)) .zero ?_
    ext p
    change e g * e h ∉ p.asIdeal ↔ (0 : S) ∉ p.asIdeal
    refine iff_of_false (fun hp ↦ hne ?_) (not_not.mpr (zero_mem _))
    exact ((hφ g p).mp fun h' ↦ hp (Ideal.mul_mem_right _ _ h')).symm.trans
      ((hφ h p).mp fun h' ↦ hp (Ideal.mul_mem_left _ _ h'))
  have hsum : ∑ g, e g = 1 := by
    refine basicOpen_injOn_isIdempotentElem horth.isIdempotentElem_sum .one ?_
    ext p
    change ∑ g, e g ∉ p.asIdeal ↔ (1 : S) ∉ p.asIdeal
    refine iff_of_true (fun hp ↦ ?_) p.isPrime.one_notMem
    refine (hφ (φ p) p).mpr rfl ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (φ p))] at hp
    refine (Ideal.add_mem_iff_left _ (sum_mem fun g hg ↦ ?_)).mp hp
    exact not_not.mp fun h ↦ Finset.ne_of_mem_erase hg ((hφ g p).mp h).symm
  let F : (G → R) →ₐ[R] S := AlgHom.ofLinearMap (Fintype.linearCombination R e)
    (by simp [Fintype.linearCombination_apply, hsum])
    (fun x y ↦ by
      simp only [Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm,
        horth.mul_eq]
      simp)
  refine ⟨F.comp (functionAlgEquiv R G).toAlgHom, ?_⟩
  ext p
  rw [toLocallyConstant_eq_iff, AlgHom.comp_apply]
  simp [F, Fintype.linearCombination_apply, Pi.single_apply, hφ]

section Monoid

variable [Monoid G]

omit [Monoid G] in
/-- At a prime ideal, a point of the constant monoid specializes to the evaluation at its value. -/
private theorem comp_eq_comp_eval (f : coordinateRing R G →ₐ[R] S) (p : PrimeSpectrum S) :
    (IsScalarTower.toAlgHom R S p.asIdeal.ResidueField).comp f =
      (Algebra.ofId R p.asIdeal.ResidueField).comp (eval R G (toLocallyConstant f p)) := by
  classical
  have := Fintype.ofFinite G
  have hzero (g : G) (hg : g ≠ toLocallyConstant f p) : f (delta R G g) ∈ p.asIdeal :=
    not_not.mp fun h ↦ hg ((toLocallyConstant_eq_iff f p g).mpr h).symm
  have hone : algebraMap S p.asIdeal.ResidueField (f (delta R G (toLocallyConstant f p))) = 1 := by
    have h1 := congr(algebraMap S p.asIdeal.ResidueField
      (f $(eq_sum_smul_delta (1 : coordinateRing R G))))
    rw [map_one, map_one, map_sum, map_sum,
      Finset.sum_eq_single (toLocallyConstant f p) (fun g _ hg ↦ ?_) (by simp)] at h1
    · simpa using h1.symm
    · rw [Ideal.algebraMap_residueField_eq_zero, map_smul]
      exact Submodule.smul_of_tower_mem _ _ (hzero g hg)
  ext x
  rw [eq_sum_smul_delta x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rcases eq_or_ne g (toLocallyConstant f p) with rfl | hg
  · simpa using hone
  · have h0 : algebraMap S p.asIdeal.ResidueField (f (delta R G g)) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr (hzero g hg)
    simpa [hg.symm, Pi.single_apply] using h0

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
  refine ⟨fun g h hgh ↦ ?_, fun f ↦ ?_⟩
  · have hc := (pointsEquivLocallyConstant_const (R := R) (S := S) g).symm.trans
      ((congrArg (fun f ↦ pointsEquivLocallyConstant (toConv f)) hgh).trans
        (pointsEquivLocallyConstant_const h))
    exact congr($hc (Classical.arbitrary (PrimeSpectrum S)))
  · obtain ⟨g, hg⟩ := (pointsEquivLocallyConstant (toConv f)).exists_eq_const
    refine ⟨g, toConv_injective (pointsEquivLocallyConstant.injective ?_)⟩
    rw [pointsEquivLocallyConstant_const, hg]

end Monoid

end TauCeti.ConstantGroup
