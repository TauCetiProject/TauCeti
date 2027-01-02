/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Tower

/-!
# Points that act on a diagonalizable group through its characters

Let `π` be the coordinate map of a homomorphism `D(X) → G` from a diagonalizable group to an affine
group over a commutative semiring `R`, and let `n` be a point of `G` with values in a commutative
`R`-algebra `B`. For an endomorphism `w` of the character group `X`, we say that `n` *acts on `D(X)`
through `w`* if `n t n⁻¹ = w(t)` in `G` for all points `t` of `D(X)` with values in commutative
`B`-algebras. Here `w(t)` is the point of `D(X)` with `χ(w(t)) = (w χ)(t)`. It is enough to ask this
for points `t` with values in `B[X]`, and even for the universal one, at which every character `χ`
takes the value `χ`.

The definition asks `n t = w(t) n`. This makes sense for an affine monoid `G` too, given by a
bialgebra. There `n` may have no inverse.

`BialgHom.normalizerCharacterHom` gives the automorphism of `X` for a rational point of the
normalizer of a closed subgroup `D(X)`, over a base with connected spectrum. Here `n` has values in
any algebra, `w` is given, and `D(X) → G` need not be a closed immersion. The two are compared in
`BialgHom.conjugatesBy_normalizerCharacterHom`.

## Main definitions

* `BialgHom.ConjugatesBy`: a point acts on a diagonalizable group through an endomorphism of its
  character group.

## Main results

* `BialgHom.conjugatesBy_iff_groupLikePoint`: it is enough to check `n t = w(t) n` for the universal
  point `t`.
* `BialgHom.ConjugatesBy.mapValue_mul_mapDomain`, `BialgHom.ConjugatesBy.mul_mapDomain`: if `n` acts
  through `w`, then `n t = w(t) n` for all points `t` with values in commutative `B`-algebras,
  and in particular in `B` itself.
* `BialgHom.conjugatesBy_mapValue_iff`: the action can be tested after an injective homomorphism
  `B → A` of `R`-algebras.
* `BialgHom.conjugatesBy_one`, `BialgHom.ConjugatesBy.mul`: the unit point acts trivially, and if
  `n` and `m` act through `w` and `w'`, then `n m` acts through `w' ∘ w`.
* `BialgHom.ConjugatesBy.inv`: if `G` is a group and `n` acts through an automorphism `w`, then
  `n⁻¹` acts through `w⁻¹`.
* `BialgHom.conjugatesBy_mapDomain`: the points of `D(X)` act trivially.
* `BialgHom.ConjugatesBy.unique`: if `D(X)` is a closed subgroup of a group `G` and `B` is nonzero,
  then `n` determines `w`.
* `BialgHom.ConjugatesBy.comp_eq_comp_of_mapDomain`: if `B` is nonzero, a homomorphism
  `σ : G' → G` restricts to `D(X') → D(X)` as the homomorphism given by `f : X → X'`, `D(X)` is
  closed in `G`, and `n` and `σ(n)` act on `D(X')` and `D(X)` through `w` and `w'`, then
  `w ∘ f = f ∘ w'`.
* `BialgHom.ConjugatesBy.mul_mul_mapDomain_mul_inv`: the twisted conjugation of points of `D(X)` by
  the product of a point of `D(X)` and a point that is fixed by `σ` and acts through `w`.
* `BialgHom.ConjugatesBy.comp`, `BialgHom.conjugatesBy_comp_iff`: homomorphisms `G' → G` preserve
  the action, and if `G'` is closed in `G`, then the action of a point of `G'` can be computed in
  `G`.
* `BialgHom.ConjugatesBy.mapDomainBialgHom_comp`: if `q : X → X'` satisfies `q ∘ w = w' ∘ q` and `n`
  acts through `w` along `D(X) → G`, then it acts through `w'` along the composite
  `D(X') → D(X) → G`. For an isomorphism `q` this relabels the characters. For an
  injective `q` the converse also holds (`BialgHom.conjugatesBy_mapDomainBialgHom_comp_iff`).
* `BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff`: for a point with values in an `S`-algebra,
  the action can be tested after base change to `S`.
* `BialgHom.conjugatesBy_iff_comp_pointConjugationAlgHom`,
  `BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom`: if `G` is a group, the action
  of a rational point through an endomorphism or an automorphism of `X`, as an identity of
  coordinate maps.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, §2.1, for
  normalizers of subgroups of multiplicative type.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

namespace BialgHom

section Bialgebra

variable {R H X : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X}
variable {A : Type*} [CommSemiring A] [Algebra R A] {B : Type*} [CommSemiring B] [Algebra R B]
  {n : WithConv (H →ₐ[R] B)} {w : X →* X}

variable (π) in
/-- A point `n` of `G` acts on `D(X)` through the endomorphism `w` of the character group:
`n t = w(t) n` in `G` for all points `t` of `D(X)`, where `χ(w(t)) = (w χ)(t)`. If `G` is a group,
this says that `n t n⁻¹ = w(t)`. The definition asks it for points `t` with values in `B[X]`. By
`BialgHom.ConjugatesBy.mapValue_mul_mapDomain` it holds then for points with values in every
commutative algebra over the ring `B` of values of `n`. -/
def ConjugatesBy (n : WithConv (H →ₐ[R] B)) (w : X →* X) : Prop :=
  ∀ t : WithConv (MonoidAlgebra R X →ₐ[R] MonoidAlgebra B X),
    AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n * π.mapDomain t =
      π.mapDomain (pointsMap w t) *
        AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n

variable (π) in
/-- A point `n` acts on `D(X)` through `w` if and only if `n t = w(t) n` for the points `t` with
values in `B[X]`. -/
theorem conjugatesBy_iff :
    π.ConjugatesBy n w ↔ ∀ t : WithConv (MonoidAlgebra R X →ₐ[R] MonoidAlgebra B X),
      AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n * π.mapDomain t =
        π.mapDomain (pointsMap w t) *
          AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n :=
  Iff.rfl

/-- If `n t = w(t) n` for the universal point `t`, then this holds for all points `t` with
values in a commutative `B`-algebra. -/
private theorem mapValue_mul_mapDomain_of_groupLikePoint
    (h : AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n *
        π.mapDomain (groupLikePoint R B (.id X)) =
      π.mapDomain (groupLikePoint R B w) *
        AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n)
    (φ : B →ₐ[R] A) (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    AlgHom.mapValue φ n * π.mapDomain t = π.mapDomain (pointsMap w t) * AlgHom.mapValue φ n := by
  let := φ.toRingHom.toAlgebra
  let e := point (R := B) (charOfPoint t.ofConv)
  have he : (e.restrictScalars R).comp (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) = φ :=
    AlgHom.ext fun b ↦ by
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.toAlgHom_apply, e.commutes,
        φ.algebraMap_toAlgebra_apply]
  have ht (f : X →* X) :
      AlgHom.mapValue (e.restrictScalars R) (groupLikePoint R B f) = pointsMap f t :=
    mapValue_groupLikePoint R B f t
  have h' := congrArg (AlgHom.mapValue (e.restrictScalars R)) h
  simpa only [map_mul, AlgHom.mapValue_mapValue, he, ← mapDomain_mapValue_apply, ht, pointsMap_id,
    MonoidHom.id_apply] using h'

/-- A point `n` acts on `D(X)` through `w` if and only if `n t = w(t) n` for the universal point `t`
of `D(X)`, with values in `B[X]`. -/
theorem conjugatesBy_iff_groupLikePoint :
    π.ConjugatesBy n w ↔
      AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n *
          π.mapDomain (groupLikePoint R B (.id X)) =
        π.mapDomain (groupLikePoint R B w) *
          AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ π.conjugatesBy_iff.mpr fun t ↦ mapValue_mul_mapDomain_of_groupLikePoint h _ t⟩
  rw [π.conjugatesBy_iff.mp h, pointsMap_groupLikePoint, MonoidHom.id_comp]

/-- If `n` acts on `D(X)` through `w`, then `n t = w(t) n` for all points `t` with values in a
commutative algebra over the ring `B` of values of `n`. -/
theorem ConjugatesBy.mapValue_mul_mapDomain (h : π.ConjugatesBy n w) (φ : B →ₐ[R] A)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    AlgHom.mapValue φ n * π.mapDomain t = π.mapDomain (pointsMap w t) * AlgHom.mapValue φ n :=
  mapValue_mul_mapDomain_of_groupLikePoint (conjugatesBy_iff_groupLikePoint.mp h) φ t

/-- If `n` acts on `D(X)` through `w`, then `n t = w(t) n` for all points `t` with values in the
same ring as `n`. -/
theorem ConjugatesBy.mul_mapDomain (h : π.ConjugatesBy n w)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] B)) :
    n * π.mapDomain t = π.mapDomain (pointsMap w t) * n := by
  simpa only [AlgHom.mapValue_id, MonoidHom.id_apply] using
    h.mapValue_mul_mapDomain (AlgHom.id R B) t

/-- If `n` acts on `D(X)` through an automorphism `w`, then `t n = n w⁻¹(t)` for all points `t` with
values in the same ring as `n`. -/
theorem ConjugatesBy.mapDomain_mul {w : X ≃* X} (h : π.ConjugatesBy n w.toMonoidHom)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] B)) :
    π.mapDomain t * n = n * π.mapDomain (pointsMap w.symm.toMonoidHom t) := by
  rw [h.mul_mapDomain, pointsMap_pointsMap_symm]

/-- If `n` acts on `D(X)` through `w`, then so does its image under any homomorphism of rings of
values. -/
theorem ConjugatesBy.mapValue (h : π.ConjugatesBy n w) (φ : B →ₐ[R] A) :
    π.ConjugatesBy (AlgHom.mapValue φ n) w :=
  (conjugatesBy_iff _).mpr fun t ↦ by
    rw [AlgHom.mapValue_mapValue]
    exact h.mapValue_mul_mapDomain _ t

/-- An injective homomorphism `φ : B → A` of `R`-algebras preserves and reflects the action: the
image of `n` under `φ` acts on `D(X)` through `w` if and only if `n` does. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem conjugatesBy_mapValue_iff {φ : B →ₐ[R] A} (hφ : Function.Injective φ) :
    π.ConjugatesBy (AlgHom.mapValue φ n) w ↔ π.ConjugatesBy n w := by
  refine ⟨fun h ↦ conjugatesBy_iff_groupLikePoint.mpr ?_, fun h ↦ h.mapValue φ⟩
  have hφX : Function.Injective (MonoidAlgebra.mapAlgHom X φ) :=
    MonoidAlgebra.map_injective φ.toRingHom.toAddMonoidHom hφ
  have hcomp : (MonoidAlgebra.mapAlgHom X φ).comp
      (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) =
      (IsScalarTower.toAlgHom R A (MonoidAlgebra A X)).comp φ := by
    ext b
    simp
  apply AlgHom.mapValue_injective hφX
  rw [map_mul, map_mul, AlgHom.mapValue_mapValue, hcomp, ← AlgHom.mapValue_mapValue,
    ← mapDomain_mapValue_apply, ← mapDomain_mapValue_apply, mapValue_mapAlgHom_groupLikePoint,
    mapValue_mapAlgHom_groupLikePoint, conjugatesBy_iff_groupLikePoint.mp h]

/-- The unit point acts trivially. -/
@[simp]
theorem conjugatesBy_one : π.ConjugatesBy (1 : WithConv (H →ₐ[R] B)) (.id X) :=
  (conjugatesBy_iff _).mpr fun t ↦ by
    rw [map_one, one_mul, mul_one, pointsMap_id, MonoidHom.id_apply]

/-- The points of the commutative group `D(X)` act trivially on it. -/
-- Not `@[simp]`: `BialgHom.mapDomain_apply` already simplifies the left-hand side.
theorem conjugatesBy_mapDomain (t : WithConv (MonoidAlgebra R X →ₐ[R] B)) :
    π.ConjugatesBy (π.mapDomain t) (.id X) :=
  (conjugatesBy_iff _).mpr fun s ↦ by
    rw [← mapDomain_mapValue_apply, ← map_mul, mul_comm, map_mul, pointsMap_id, MonoidHom.id_apply]

/-- If `n` and `m` act on `D(X)` through `w` and `w'`, then `n m` acts through `w' ∘ w`. -/
theorem ConjugatesBy.mul {m : WithConv (H →ₐ[R] B)} {w' : X →* X} (hn : π.ConjugatesBy n w)
    (hm : π.ConjugatesBy m w') : π.ConjugatesBy (n * m) (w'.comp w) :=
  (conjugatesBy_iff _).mpr fun t ↦ by
    rw [map_mul, mul_assoc, hm.mapValue_mul_mapDomain, ← mul_assoc, hn.mapValue_mul_mapDomain,
      mul_assoc, pointsMap_comp, MonoidHom.comp_apply]

/-- The composite `D(X') → D(X) → G` maps a point of `D(X')` to the image in `G` of its image in
`D(X)`. -/
private theorem mapDomain_mapDomainBialgHom_comp {X' : Type*} [CommGroup X'] (q : X →* X')
    (t : WithConv (MonoidAlgebra R X' →ₐ[R] A)) :
    ((MonoidAlgebra.mapDomainBialgHom R q).comp π).mapDomain t = π.mapDomain (pointsMap q t) := by
  rw [mapDomain_comp, MonoidHom.comp_apply, pointsMap]

/-- Let `f : D(X') → G` be the composite of the map induced by `q : X → X'` with `D(X) → G`.
If `n` acts through `w` along `D(X) → G` and `q ∘ w = w' ∘ q`, then `n f(t) = f(w'(t)) n`
for all points `t` of `D(X')` over commutative `B`-algebras. -/
theorem ConjugatesBy.mapDomainBialgHom_comp {X' : Type*} [CommGroup X'] (h : π.ConjugatesBy n w)
    (q : X →* X') {w' : X' →* X'} (hq : q.comp w = w'.comp q) :
    ((MonoidAlgebra.mapDomainBialgHom R q).comp π).ConjugatesBy n w' := by
  refine (conjugatesBy_iff _).mpr fun t ↦ ?_
  have hqt : pointsMap w (pointsMap q t) = pointsMap q (pointsMap w' t) := by
    simpa only [pointsMap_comp, MonoidHom.comp_apply] using congrArg (pointsMap · t) hq
  rw [mapDomain_mapDomainBialgHom_comp, mapDomain_mapDomainBialgHom_comp, h.mapValue_mul_mapDomain,
    hqt]

/-- **The action on a diagonalizable group can be tested on one which maps onto it.** Let
`q : X → X'` be an injective homomorphism of character groups with `q ∘ w = w' ∘ q`. A point acts
through `w` along `D(X) → G` exactly when it acts through `w'` along the composite
`D(X') → D(X) → G`. -/
theorem conjugatesBy_mapDomainBialgHom_comp_iff {X' : Type*} [CommGroup X'] {q : X →* X'}
    (hq : Function.Injective q) {w' : X' →* X'} (h : q.comp w = w'.comp q) :
    ((MonoidAlgebra.mapDomainBialgHom R q).comp π).ConjugatesBy n w' ↔ π.ConjugatesBy n w := by
  refine ⟨fun hn ↦ conjugatesBy_iff_groupLikePoint.mpr ?_, fun hn ↦ hn.mapDomainBialgHom_comp q h⟩
  let φ := (MonoidAlgebra.mapDomainAlgHom B B q).restrictScalars R
  have hφ : Function.Injective φ := MonoidAlgebra.mapDomain_injective hq
  have hcomp : φ.comp (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) =
      IsScalarTower.toAlgHom R B (MonoidAlgebra B X') :=
    AlgHom.ext fun b ↦ (MonoidAlgebra.mapDomainAlgHom B B q).commutes b
  have hpt (f : X →* X) :
      AlgHom.mapValue φ (groupLikePoint R B f) = groupLikePoint R B (q.comp f) := by
    refine WithConv.ofConv_injective ?_
    ext g
    simp [φ]
  have hn' := conjugatesBy_iff_groupLikePoint.mp hn
  apply AlgHom.mapValue_injective hφ
  rw [map_mul, map_mul, AlgHom.mapValue_mapValue, hcomp, ← mapDomain_mapValue_apply,
    ← mapDomain_mapValue_apply, hpt, hpt, h]
  simpa only [mapDomain_mapDomainBialgHom_comp, pointsMap_groupLikePoint, MonoidHom.id_comp,
    MonoidHom.comp_id] using hn'

section Comp

variable {H' : Type*} [Semiring H'] [Bialgebra R H'] {π' : H' →ₐc[R] MonoidAlgebra R X}
  {n' : WithConv (H' →ₐ[R] B)}

/-- A homomorphism `G' → G` preserves the action on `D(X)`: if a point of `G'` acts on `D(X)`
through `w`, then so does its image in `G`. -/
theorem ConjugatesBy.comp (h : π'.ConjugatesBy n' w) (f : H →ₐc[R] H') :
    (π'.comp f).ConjugatesBy (f.mapDomain n') w :=
  (conjugatesBy_iff _).mpr fun t ↦ by
    rw [← mapDomain_mapValue_apply, mapDomain_comp, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ← map_mul, ← map_mul, h.mapValue_mul_mapDomain]

/-- If `G'` is closed in `G`, then the action of a point of `G'` on `D(X)` can be computed in
`G`. -/
theorem conjugatesBy_comp_iff {f : H →ₐc[R] H'} (hf : Function.Surjective f) :
    (π'.comp f).ConjugatesBy (f.mapDomain n') w ↔ π'.ConjugatesBy n' w := by
  refine ⟨fun h ↦ (conjugatesBy_iff _).mpr fun t ↦ mapDomain_injective_of_surjective f hf ?_,
    fun h ↦ h.comp f⟩
  have h' := (conjugatesBy_iff _).mp h t
  rwa [← mapDomain_mapValue_apply, mapDomain_comp, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← map_mul, ← map_mul] at h'

end Comp

/-- Let `πS` be the base change of `π` to `S`. A point of the base change of `G` with values in an
`S`-algebra acts on the base change of `D(X)` through `w` if and only if the corresponding point of
`G` acts on `D(X)` through `w`. -/
theorem conjugatesBy_baseChangePointsMulEquiv_iff {S : Type*} [CommSemiring S] [Algebra R S]
    [Algebra S B] [IsScalarTower R S B] {πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S X}
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom X (Algebra.ofId R S) (π h)) :
    πS.ConjugatesBy (AlgHom.baseChangePointsMulEquiv (K := S) n) w ↔ π.ConjugatesBy n w := by
  let Φ := AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := MonoidAlgebra B X)
  have hmap (f : X →* X) :
      πS.mapDomain (groupLikePoint S B f) = Φ (π.mapDomain (groupLikePoint R B f)) := by
    refine Φ.symm.injective (WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_))
    rw [Φ.symm_apply_apply, AlgHom.baseChangePointsMulEquiv_symm_apply, mapDomain_apply_apply,
      mapDomain_apply_apply, hπ, groupLikePoint_ofConv_mapAlgHom]
  rw [conjugatesBy_iff_groupLikePoint, conjugatesBy_iff_groupLikePoint,
    AlgHom.mapValue_baseChangePointsMulEquiv, IsScalarTower.restrictScalars_toAlgHom]
  rw [hmap, hmap, ← map_mul, ← map_mul, Φ.injective.eq_iff]

end Bialgebra

section HopfAlgebra

variable {R H X : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X}
variable {B : Type*} [CommSemiring B] [Algebra R B] {n : WithConv (H →ₐ[R] B)}

/-- If `G` is a group and `n` acts on `D(X)` through an automorphism `w`, then `n⁻¹` acts through
`w⁻¹`. -/
theorem ConjugatesBy.inv {w : X ≃* X} (h : π.ConjugatesBy n w.toMonoidHom) :
    π.ConjugatesBy n⁻¹ w.symm.toMonoidHom :=
  (conjugatesBy_iff _).mpr fun t ↦ by
    rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h.mapValue_mul_mapDomain,
      pointsMap_pointsMap_symm, mul_assoc, mul_inv_cancel, mul_one]

/-- If `D(X)` is a closed subgroup of a group `G`, then a point of `G` with values in a nonzero ring
acts on it through at most one endomorphism of the characters. -/
theorem ConjugatesBy.unique [Nontrivial B] (hπ : Function.Surjective π) {w w' : X →* X}
    (h : π.ConjugatesBy n w) (h' : π.ConjugatesBy n w') : w = w' :=
  groupLikePoint_injective R B <| mapDomain_injective_of_surjective π hπ <| mul_right_cancel <|
    (conjugatesBy_iff_groupLikePoint.mp h).symm.trans (conjugatesBy_iff_groupLikePoint.mp h')

/-- Let `σ : G' → G` be a homomorphism to a group `G` that restricts to `D(X') → D(X)` as the
homomorphism given by `f : X → X'`, where `D(X)` is a closed subgroup of `G`. If the algebra `B` is
nonzero and the `B`-points `n` and `σ(n)` act on `D(X')` and `D(X)` through `w` and `w'`, then
`w ∘ f = f ∘ w'`. In particular, for an endomorphism `σ` of `G` and `w = w'`, the endomorphism `w`
commutes with `f`. -/
theorem ConjugatesBy.comp_eq_comp_of_mapDomain [Nontrivial B] (hπ : Function.Surjective π)
    {H' X' : Type*} [Semiring H'] [Bialgebra R H'] [CommGroup X']
    {π' : H' →ₐc[R] MonoidAlgebra R X'} {n : WithConv (H' →ₐ[R] B)} {σ : H →ₐc[R] H'} {f : X →* X'}
    {w : X' →* X'} {w' : X →* X}
    (hσ : π'.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) (h : π'.ConjugatesBy n w)
    (h' : π.ConjugatesBy (σ.mapDomain n) w') : w.comp f = f.comp w' := by
  -- On the points of `D(X')` the homomorphism `σ` is `pointsMap f`.
  have hf (s : WithConv (MonoidAlgebra R X' →ₐ[R] MonoidAlgebra B X')) :
      (π'.comp σ).mapDomain s = π.mapDomain (pointsMap f s) := by
    rw [hσ, mapDomain_comp, MonoidHom.comp_apply, pointsMap]
  -- Compare the image under `σ` of `n t = w(t) n` with `σ(n) σ(t) = w'(σ(t)) σ(n)`.
  have h₁ := conjugatesBy_iff_groupLikePoint.mp (h.comp σ)
  rw [hf, hf, h'.mapValue_mul_mapDomain] at h₁
  have h₂ := mapDomain_injective_of_surjective π hπ (mul_right_cancel h₁)
  rw [pointsMap_groupLikePoint, pointsMap_groupLikePoint, pointsMap_groupLikePoint,
    MonoidHom.id_comp] at h₂
  exact (groupLikePoint_injective R B h₂).symm

/-- Let the endomorphism `σ` of `G` act on `D(X)` through `f`, and let the point `n` of `G` be fixed
by `σ` and act on `D(X)` through `w`. Then the twisted conjugation `x ↦ g x σ(g)⁻¹` by the product
`g = π(u) * n`, where `π(u)` is the image in `G` of the point `u` of `D(X)`, takes the point `χ` of
`D(X)` to `(u / u ∘ f) * (χ ∘ w)`. -/
theorem ConjugatesBy.mul_mul_mapDomain_mul_inv {σ : H →ₐc[R] H} {f w : X →* X}
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) (hw : π.ConjugatesBy n w)
    (hn : σ.mapDomain n = n) (u χ : X →* Bˣ) :
    π.mapDomain (pointsMulEquiv.symm u) * n * π.mapDomain (pointsMulEquiv.symm χ) *
        (σ.mapDomain (π.mapDomain (pointsMulEquiv.symm u) * n))⁻¹ =
      π.mapDomain (pointsMulEquiv.symm (u / u.comp f * χ.comp w)) := by
  have hσu : σ.mapDomain (π.mapDomain (pointsMulEquiv.symm u)) =
      π.mapDomain (pointsMulEquiv.symm (u.comp f)) := by
    rw [← MonoidHom.comp_apply, ← mapDomain_comp, hσ, mapDomain_comp, MonoidHom.comp_apply,
      ← pointsMap, pointsMap_pointsMulEquiv_symm_apply]
  have hχ : n * π.mapDomain (pointsMulEquiv.symm χ) =
      π.mapDomain (pointsMulEquiv.symm (χ.comp w)) * n := by
    rw [hw.mul_mapDomain, pointsMap_pointsMulEquiv_symm_apply]
  have hc : u * χ.comp w = u / u.comp f * χ.comp w * u.comp f :=
    MonoidHom.ext fun x ↦ by simp [mul_right_comm]
  rw [mul_inv_eq_iff_eq_mul, map_mul σ.mapDomain, hn, hσu, mul_assoc _ n, hχ,
    ← mul_assoc, ← mul_assoc]
  simp only [← map_mul, hc]

end HopfAlgebra

section PointConjugation

variable {R H X : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X}

/-- A rational point `g` of a group `G` acts on `D(X)` through `w` if and only if conjugation by `g`
restricts to `D(X)` as the homomorphism induced by `w`. -/
theorem conjugatesBy_iff_comp_pointConjugationAlgHom {g : WithConv (H →ₐ[R] R)} {w : X →* X} :
    π.ConjugatesBy g w ↔ π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) =
      (MonoidAlgebra.mapDomainAlgHom R R w).comp π.toAlgHom := by
  have h := HopfAlgebra.comp_pointConjugationAlgHom g (toConv π.toAlgHom)
  rw [ofConv_toConv] at h
  rw [conjugatesBy_iff_groupLikePoint, groupLikePoint_id,
    Subsingleton.elim (IsScalarTower.toAlgHom R R _) (Algebra.ofId R _), ← mul_inv_eq_iff_eq_mul]
  rw [mapDomain_apply, mapDomain_apply, groupLikePoint_self, ofConv_toConv, ofConv_toConv,
    AlgHom.id_comp]
  rw [← h, WithConv.toConv_injective.eq_iff]

/-- A rational point `g` of a group `G` acts on `D(X)` through an automorphism `w` of the characters
if and only if conjugation by `g` restricts to `D(X)` as the automorphism induced by `w`. -/
theorem conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom {g : WithConv (H →ₐ[R] R)}
    {w : X ≃* X} :
    π.ConjugatesBy g w.toMonoidHom ↔ π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom := by
  rw [conjugatesBy_iff_comp_pointConjugationAlgHom, MulEquiv.toMonoidHom_eq_coe,
    MonoidAlgebra.domCongr_toAlgHom]

end PointConjugation

end BialgHom
