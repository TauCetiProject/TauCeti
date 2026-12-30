/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points

/-!
# The coroots of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `P` be a root datum whose weight lattice is the character lattice of `T`. A coweight `y` of
`P` gives the cocharacter `χ ↦ ⟨χ, y⟩` of `T`, and hence a homomorphism `𝔾ₘ → T ⊆ G`. For the
coroots of `P` these are the homomorphisms `α_i^∨ : 𝔾ₘ → G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.cocharacter`: the cocharacter of `T` given by a coweight of `P`.
* `TauCeti.SplitMaximalTorus.corootPoints`: the coroot `α_i^∨` on points.

## Main results

* `TauCeti.SplitMaximalTorus.pointsHom_cocharacter_add` and
  `TauCeti.SplitMaximalTorus.cocharacter_zsmul`: the cocharacters of sums and integer multiples.
* `TauCeti.SplitMaximalTorus.cocharacter_injective`: if `R` is nontrivial, then distinct coweights
  give distinct cocharacters.
* `TauCeti.SplitMaximalTorus.cocharacter_apply_eq_zero_of_mem_definingIdeal`: these cocharacters
  take values in `T`.
* `TauCeti.SplitMaximalTorus.pointsHom_cocharacter_sub_zsmul_coroot`: the cocharacter of
  `y - n α_i^∨` in terms of the cocharacter of `y` and the coroot.
* `TauCeti.SplitMaximalTorus.corootPoints_reflectionPerm_self`: the coroot of `-α_i` is the inverse
  of the coroot of `α_i`.
* `TauCeti.SplitMaximalTorus.mapValue_corootPoints`: the coroots are natural in the ring of values.
* `TauCeti.SplitMaximalTorus.cocharacter_baseChange` and
  `TauCeti.SplitMaximalTorus.baseChangePointsMulEquiv_corootPoints`: the cocharacters and coroots
  of the base change of `T` are the base changes of those of `T`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 (ii) and
  Notations 1.3 (the coroot of a root), and Définition 1.13 (split reductive groups).
-/

public section

open CategoryTheory WithConv

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]

/-- The cocharacter `𝔾ₘ → T ⊆ G` of a split maximal torus given by a coweight `y` of a root datum on
its character lattice. As a cocharacter of `T` it is the homomorphism `χ ↦ ⟨χ, y⟩` on characters. -/
noncomputable def cocharacter (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (y : Y) : H →ₐc[R] LaurentPolynomial R :=
  T.coordinateMap.hom.cocharacter (P.toLinearMap.coweightCocharacter y)

/-- The cocharacter of a coweight `y` is the cocharacter of the homomorphism `χ ↦ ⟨χ, y⟩`. -/
theorem cocharacter_def (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (y : Y) :
    T.cocharacter P y =
      T.coordinateMap.hom.cocharacter (P.toLinearMap.coweightCocharacter y) :=
  (rfl)

/-- The cocharacter of `-y` is opposite to the cocharacter of `y`. -/
@[simp]
theorem cocharacter_neg (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (y : Y) :
    T.cocharacter P (-y) = (T.cocharacter P y).oppositeCocharacter := by
  rw [cocharacter_def, cocharacter_def, LinearMap.coweightCocharacter_neg,
    BialgHom.cocharacter_inv]

/-- The cocharacter of `n • y` is the `n`-th power `t ↦ λ(tⁿ)` of the cocharacter `λ` of `y`. -/
@[simp]
theorem cocharacter_zsmul (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (n : ℤ) (y : Y) :
    T.cocharacter P (n • y) = (T.cocharacter P y).powCocharacter n := by
  rw [cocharacter_def, cocharacter_def, LinearMap.coweightCocharacter_zsmul,
    BialgHom.cocharacter_pow]

/-- Over a nontrivial ring, distinct coweights give distinct cocharacters. -/
theorem cocharacter_injective [Nontrivial R] (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) : Function.Injective (T.cocharacter P) :=
  (BialgHom.cocharacter_injective T.surjective).comp
    (P.toLinearMap.coweightCocharacter_injective_iff.mpr
      (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective)

/-- The cocharacters of a split maximal torus vanish on its defining ideal, so they take values in
the torus. -/
theorem cocharacter_apply_eq_zero_of_mem_definingIdeal (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (y : Y) {h : H} (hh : h ∈ T.definingIdeal) :
    T.cocharacter P y h = 0 := by
  rw [cocharacter_def]
  exact BialgHom.mem_ker_toAlgHom_toRingHom.mp
    (T.coordinateMap.hom.ker_le_ker_cocharacter _
      (BialgHom.mem_ker_toAlgHom_toRingHom.mpr ((T.mem_definingIdeal h).mp hh)))

section Points

variable (T : SplitMaximalTorus R H r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The cocharacter of the coweight `0` is trivial on points. -/
@[simp]
theorem pointsHom_cocharacter_zero (c : Aˣ) :
    Cocharacter.pointsHom A (T.cocharacter P 0) c = 1 := by
  rw [cocharacter_def, LinearMap.coweightCocharacter_zero, BialgHom.pointsHom_cocharacter_one]

/-- The cocharacter of a sum of coweights is the product of their cocharacters on points. -/
@[simp]
theorem pointsHom_cocharacter_add (y y' : Y) (c : Aˣ) :
    Cocharacter.pointsHom A (T.cocharacter P (y + y')) c =
      Cocharacter.pointsHom A (T.cocharacter P y) c *
        Cocharacter.pointsHom A (T.cocharacter P y') c := by
  rw [cocharacter_def, LinearMap.coweightCocharacter_add, BialgHom.pointsHom_cocharacter_mul,
    ← cocharacter_def, ← cocharacter_def]

/-- The coroot `α_i^∨ : 𝔾ₘ → T ⊆ G` on `A`-points. -/
noncomputable def corootPoints (i : ι) : Aˣ →* WithConv (H →ₐ[R] A) :=
  Cocharacter.pointsHom A (T.cocharacter P (P.coroot i))

/-- The coroot on points is the cocharacter of the coroot. -/
theorem corootPoints_def (i : ι) :
    T.corootPoints P i = Cocharacter.pointsHom A (T.cocharacter P (P.coroot i)) :=
  (rfl)

/-- Subtracting `n` times the coroot `α_i^∨` from a coweight divides its cocharacter, on points, by
`α_i^∨(cⁿ)`. -/
theorem pointsHom_cocharacter_sub_zsmul_coroot (y : Y) (n : ℤ) (i : ι) (c : Aˣ) :
    Cocharacter.pointsHom A (T.cocharacter P (y - n • P.coroot i)) c =
      Cocharacter.pointsHom A (T.cocharacter P y) c * (T.corootPoints P i (c ^ n))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, corootPoints_def, ← BialgHom.pointsHom_powCocharacter,
    ← cocharacter_zsmul, ← pointsHom_cocharacter_add, sub_add_cancel]

/-- The coroot of the opposite root on points is the inverse of the coroot. -/
@[simp]
theorem corootPoints_reflectionPerm_self (i : ι) (c : Aˣ) :
    T.corootPoints P (P.reflectionPerm i i) c = (T.corootPoints P i c)⁻¹ := by
  rw [corootPoints_def, corootPoints_def, RootPairing.coroot_reflectionPerm,
    RootPairing.coreflection_apply_self, cocharacter_neg,
    Cocharacter.pointsHom_oppositeCocharacter, map_inv]

/-- The coroots are natural in the ring of values. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_corootPoints {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (i : ι)
    (c : Aˣ) :
    AlgHom.mapValue φ (T.corootPoints P i c) = T.corootPoints P i (Units.map φ.toMonoidHom c) := by
  rw [corootPoints_def, corootPoints_def, Cocharacter.mapValue_pointsHom]

end Points

section BaseChange

open scoped TensorProduct

variable (S : Type u) [CommRing S] [Algebra R S]
variable (T : SplitMaximalTorus R H r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)

/-- **The cocharacters of the base change of a split maximal torus** are the base changes of its
cocharacters. -/
theorem cocharacter_baseChange (y : Y) :
    (T.baseChange S).cocharacter P y = (T.cocharacter P y).baseChangeCocharacter S := by
  -- Extension of scalars and the cocharacter of a homomorphism of characters commute on group
  -- algebras, where it suffices to compare them on characters.
  have key : (((BialgHom.id S (MonoidAlgebra S _)).cocharacter
        (P.toLinearMap.coweightCocharacter y)).toAlgHom.restrictScalars R).comp
          (MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S)) =
      (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S)).comp
        ((BialgHom.id R (MonoidAlgebra R _)).cocharacter
          (P.toLinearMap.coweightCocharacter y)).toAlgHom := by
    ext χ : 2
    simp
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  rw [cocharacter_def, cocharacter_def, ← BialgHom.cocharacter_id_comp,
    ← BialgHom.cocharacter_id_comp T.coordinateMap.hom, hom_baseChange_coordinateMap]
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom,
    BialgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    BialgHom.monoidAlgebraBaseChange_tmul, BialgHom.baseChangeCocharacter_tmul, one_smul] using
      DFunLike.congr_fun key (T.coordinateMap.hom h)

/-- **The coroots of the base change of a split maximal torus** are the base changes of its coroots,
on points with values in an algebra over the new base. -/
theorem baseChangePointsMulEquiv_corootPoints {A : Type*} [CommRing A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (i : ι) (c : Aˣ) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (T.corootPoints P i c) =
      (T.baseChange S).corootPoints P i c := by
  rw [corootPoints_def, corootPoints_def, cocharacter_baseChange,
    Cocharacter.baseChangePointsMulEquiv_pointsHom]

end BaseChange

end TauCeti.SplitMaximalTorus
