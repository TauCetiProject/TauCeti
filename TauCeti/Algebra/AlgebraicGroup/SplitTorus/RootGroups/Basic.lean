/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-!
# Root groups of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `P` be a root datum whose weight lattice is the character lattice of `T`. A *system of root
groups* consists of a closed immersion `x_i : 𝔾ₐ → G` for every root `α_i` of `P`, such that

* `t x_i(a) t⁻¹ = x_i(α_i(t) a)`,
* `Lie G` is the sum of `Lie T` and the images of the differentials of the `x_i`, and
* `x_i(a) x_{-i}(b) = x_{-i}(b / (1 + ab)) α_i^∨(1 + ab) x_i(a / (1 + ab))` if `1 + ab` is a unit.

The definition does not ask that `G` is smooth, reductive or connected. For a split reductive group
scheme in the sense of [SGA 3, Exposé XXII, Définition 1.13] and its root datum, the `x_i` are the
exponential maps of a choice of paired generators of the root spaces of `α_i` and `-α_i`, by
[SGA 3, Exposé XXII, Théorème 1.1 and Notations 1.3]. That theorem is not proved here.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups`: a system of root groups.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints`: the homomorphism `x_i` on points.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_injective`: `x_i` is injective on points.
* `TauCeti.SplitMaximalTorus.RootGroups.pointsHom_cocharacter_mul_rootPoints`: the cocharacter of a
  coweight acts on a root group through the pairing of the root with the coweight.
* `TauCeti.SplitMaximalTorus.RootGroups.corootPoints_mul_rootPoints`: the case of a coroot.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mul_opposite`: the relation between opposite root
  groups, for algebras in any universe.
* `TauCeti.SplitMaximalTorus.RootGroups.opposite_mul_rootPoints`: the same relation in the other
  order.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 2.1 (the relation
  between opposite root groups), and Exposé XXII, Théorème 1.1 and Notations 1.3.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.4 (the root groups) and Theorem 4.2.6 (the same
  relation).
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]

/-- A system of root groups for a split maximal torus `T` and a root datum on its character
lattice: a closed immersion `x_i : 𝔾ₐ → G` for every root, on which `T` acts through the root,
such that `Lie G` is the sum of `Lie T` and the images of the differentials of the `x_i`, and
opposite root groups satisfy the relation of `SL₂`. -/
@[ext]
structure RootGroups (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) where
  /-- The root group `x_i : 𝔾ₐ → G`, on coordinate rings. -/
  rootHom : ι → (H ⟶ AdditiveGroup.coordinateHopfAlgebra R)
  /-- Every root group is a closed subgroup. -/
  rootHom_surjective : ∀ i, Function.Surjective (rootHom i).hom
  /-- The torus acts on a root group through the root: `t x_i(a) t⁻¹ = x_i(α_i(t) a)`. -/
  hasConjugationWeight : ∀ i,
    (rootHom i).hom.HasConjugationWeight T.coordinateMap.hom (.ofAdd (P.root i))
  /-- `Lie G` is the sum of `Lie T` and the images of the differentials of the root groups. -/
  range_sup_iSup_range_eq_top : LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
    ⨆ i, LinearMap.range (Derivation.dualCotangentMap (rootHom i).hom) = ⊤
  /-- The relation between opposite root groups. Use `RootGroups.rootPoints_mul_opposite`. -/
  mapDomain_mul_opposite : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A] (a b : A) (c : Aˣ),
    (c : A) = 1 + a * b →
    (rootHom i).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) *
        (rootHom (P.reflectionPerm i i)).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) =
      (rootHom (P.reflectionPerm i i)).hom.mapDomain
          (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * b))) *
        T.corootPoints P i c *
        (rootHom i).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * a)))

namespace RootGroups

variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The root group `x_i : 𝔾ₐ → G` on `A`-points. -/
noncomputable def rootPoints (i : ι) : Multiplicative A →* WithConv (H →ₐ[R] A) :=
  (D.rootHom i).hom.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom

/-- The point `x_i(a)` is the image of the point `a` of `𝔾ₐ`. -/
theorem rootPoints_ofAdd (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) =
      (D.rootHom i).hom.mapDomain ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) :=
  (rfl)

/-- A root group is injective on `A`-points. -/
theorem rootPoints_injective (i : ι) : Function.Injective (D.rootPoints (A := A) i) := by
  rw [rootPoints, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (BialgHom.mapDomain_injective_of_surjective _ (D.rootHom_surjective i)).comp
    (gaPointsMulEquiv (R := R)).symm.injective

/-- The torus acts on a root group through the root: `t x_i(a) = x_i(α_i(t) a) t`. -/
theorem mapDomain_mul_rootPoints (i : ι)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) (a : A) :
    T.coordinateMap.hom.mapDomain t * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (t.ofConv (MonoidAlgebra.single (.ofAdd (P.root i)) 1) * a)) *
        T.coordinateMap.hom.mapDomain t := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).mapDomain_mul_mapDomain t a

/-- The cocharacter `λ_y` of a coweight `y` acts on a root group through the pairing:
`λ_y(c) x_i(a) = x_i(c ^ ⟨α_i, y⟩ a) λ_y(c)`. -/
theorem pointsHom_cocharacter_mul_rootPoints (i : ι) (y : Y) (c : Aˣ) (a : A) :
    Cocharacter.pointsHom A (T.cocharacter P y) c * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (↑(c ^ P.toLinearMap (P.root i) y) * a)) *
        Cocharacter.pointsHom A (T.cocharacter P y) c := by
  have h := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i)) y
  rw [toAdd_ofAdd] at h
  rw [cocharacter_def, rootPoints_ofAdd, rootPoints_ofAdd, ← h]
  exact (D.hasConjugationWeight i).pointsHom_mul_mapDomain _ c a

/-- A coroot acts on a root group through the pairing:
`α_j^∨(c) x_i(a) = x_i(c ^ ⟨α_i, α_j^∨⟩ a) α_j^∨(c)`. -/
theorem corootPoints_mul_rootPoints (i j : ι) (c : Aˣ) (a : A) :
    T.corootPoints P j c * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (↑(c ^ P.pairing i j) * a)) * T.corootPoints P j c := by
  rw [corootPoints_def, pointsHom_cocharacter_mul_rootPoints, P.root_coroot_eq_pairing]

/-- The root groups are natural in the ring of values. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_rootPoints {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (i : ι)
    (a : A) :
    AlgHom.mapValue φ (D.rootPoints i (.ofAdd a)) = D.rootPoints i (.ofAdd (φ a)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← BialgHom.mapDomain_mapValue_apply,
    mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd]

/-- **Opposite root groups.** If `1 + ab` is a unit `c`, then
`x_i(a) x_{-i}(b) = x_{-i}(b / c) α_i^∨(c) x_i(a / c)`. -/
theorem rootPoints_mul_opposite (i : ι) (a b : A) (c : Aˣ) (hc : (c : A) = 1 + a * b) :
    D.rootPoints i (.ofAdd a) * D.rootPoints (P.reflectionPerm i i) (.ofAdd b) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (↑c⁻¹ * b)) * T.corootPoints P i c *
        D.rootPoints i (.ofAdd (↑c⁻¹ * a)) := by
  -- The field of `RootGroups` concerns algebras in the universe of `R`. Apply it to the universal
  -- ring `R[X, Y][(1 + XY)⁻¹]` and specialize `(X, Y)` to `(a, b)`.
  let s : MvPolynomial (Fin 2) R := 1 + .X 0 * .X 1
  have he : MvPolynomial.aeval ![a, b] s = (c : A) := by simp [s, hc]
  have hs : IsUnit (MvPolynomial.aeval ![a, b] s) := he ▸ c.isUnit
  let φ : Localization.Away s →ₐ[R] A :=
    IsLocalization.Away.liftAlgHom s (f := MvPolynomial.aeval ![a, b]) hs
  have hφ (p : MvPolynomial (Fin 2) R) :
      φ (algebraMap _ (Localization.Away s) p) = MvPolynomial.aeval ![a, b] p := by
    simp only [φ, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let u : (Localization.Away s)ˣ := (IsLocalization.Away.algebraMap_isUnit s).unit
  have hu : Units.map φ.toMonoidHom u = c := by
    ext
    simp only [Units.coe_map, u, IsUnit.unit_spec]
    exact (hφ s).trans he
  have hinv : φ ↑u⁻¹ = ↑c⁻¹ := by
    rw [← hu]
    exact (Units.coe_map_inv φ.toMonoidHom u).symm
  have h := congrArg (AlgHom.mapValue φ) <|
    D.mapDomain_mul_opposite i (Localization.Away s)
      (algebraMap _ _ (.X 0 : MvPolynomial (Fin 2) R))
      (algebraMap _ _ (.X 1 : MvPolynomial (Fin 2) R)) u (by simp [u, s])
  have hx (j : ι) (z : Localization.Away s) :
      AlgHom.mapValue φ ((D.rootHom j).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd z))) =
        D.rootPoints j (.ofAdd (φ z)) := by
    rw [← rootPoints_ofAdd, mapValue_rootPoints]
  simpa only [map_mul, hx, mapValue_corootPoints, hφ, hu, hinv,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- **Opposite root groups, in the other order.** If `1 + ab` is a unit `c`, then
`x_{-i}(b) x_i(a) = x_i(a / c) α_i^∨(c)⁻¹ x_{-i}(b / c)`. -/
theorem opposite_mul_rootPoints (i : ι) (a b : A) (c : Aˣ) (hc : (c : A) = 1 + a * b) :
    D.rootPoints (P.reflectionPerm i i) (.ofAdd b) * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (↑c⁻¹ * a)) * (T.corootPoints P i c)⁻¹ *
        D.rootPoints (P.reflectionPerm i i) (.ofAdd (↑c⁻¹ * b)) := by
  have h := congrArg (·⁻¹) <| D.rootPoints_mul_opposite i (-a) (-b) c (by rw [hc]; ring)
  simpa only [mul_inv_rev, ← map_inv, ← ofAdd_neg, neg_neg, mul_neg, mul_assoc] using h

end RootGroups

end TauCeti.SplitMaximalTorus
