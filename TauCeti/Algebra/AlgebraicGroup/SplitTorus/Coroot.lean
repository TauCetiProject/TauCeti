/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

/-!
# The coroots of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `P` be a root datum whose weight lattice is the character lattice of `T`. A coweight `y` of
`P` gives the cocharacter `χ ↦ ⟨χ, y⟩` of `T`, and hence a homomorphism `𝔾ₘ → T ⊆ G`. For the
coroots of `P` these are the homomorphisms `α_i^∨ : 𝔾ₘ → G`. The image of the unit tangent vector of
`𝔾ₘ` under the differential of `α_i^∨` is the *coroot vector* `H_i ∈ Lie G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.cocharacter`: the cocharacter of `T` given by a coweight of `P`.
* `TauCeti.SplitMaximalTorus.corootPoints`: the coroot `α_i^∨` on points.
* `TauCeti.SplitMaximalTorus.corootVector`: the coroot vector `H_i`.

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
  `TauCeti.SplitMaximalTorus.baseChangePointsMulEquiv_corootPoints`: the cocharacter of a fixed
  coweight of `P` commutes with base change of `T`, and so does each coroot.
* `TauCeti.SplitMaximalTorus.cocharacter_comp_of_comp_eq_reindex` and
  `TauCeti.SplitMaximalTorus.cocharacter_coroot_comp_of_comp_eq_reindex`: a homomorphism which
  restricts on the tori to the isomorphism given by an equivalence `e` of root data matches the
  cocharacters of coweights, and in particular the coroots, along `e`.
* `TauCeti.SplitMaximalTorus.derivationComp_cocharacter_coroot_tangentLinearEquiv_symm`: the
  differential of a coroot takes the tangent vector of `𝔾ₘ` with parameter `a` to `a H_i`.
* `TauCeti.SplitMaximalTorus.corootPoints_dualNumberUnit`: the differential of a coroot on
  dual-number points, `α_i^∨(1 + ε a) = 1 + ε a H_i`.
* `TauCeti.SplitMaximalTorus.corootVector_eq_derivationComp_coordinateMap`: the coroot vector is the
  image of a tangent vector of `T`.
* `TauCeti.SplitMaximalTorus.cotangentLinearEquiv_symm_corootVector`: `H_i` differentiates a
  character `χ` of `T` to `⟨χ, α_i^∨⟩`.
* `TauCeti.SplitMaximalTorus.isSl2Triple_corootVector`: vectors of the root spaces of `α_i` and
  `-α_i` with bracket `H_i` form an `sl₂`-triple with `H_i`, if `2 ≠ 0` in the base ring.
* `TauCeti.SplitMaximalTorus.adDerivation_mapDomain_mapValue_corootVector`: the torus `T` acts
  trivially on `H_i`.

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

/-- **The cocharacter of a coweight `y` of `P` commutes with base change**: the cocharacter that `y`
gives for the base-changed torus is the base change of the one it gives for `T`. -/
theorem cocharacter_baseChange (y : Y) :
    (T.baseChange S).cocharacter P y = (T.cocharacter P y).baseChangeCocharacter S := by
  rw [cocharacter_def, cocharacter_def, hom_baseChange_coordinateMap,
    BialgHom.cocharacter_monoidAlgebraBaseChange]

/-- **The coroots of the base change of a split maximal torus** are the base changes of its coroots,
on points with values in an algebra over the new base. -/
theorem baseChangePointsMulEquiv_corootPoints {A : Type*} [CommRing A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (i : ι) (c : Aˣ) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (T.corootPoints P i c) =
      (T.baseChange S).corootPoints P i c := by
  rw [corootPoints_def, corootPoints_def, cocharacter_baseChange,
    Cocharacter.baseChangePointsMulEquiv_pointsHom]

end BaseChange

section Equiv

variable {ι' Y' : Type*} [AddCommGroup Y'] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} (e : P.Equiv Q) {L : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R L] {T : SplitMaximalTorus R H r} {T' : SplitMaximalTorus R L r}
  {f : H →ₐc[R] L}
  (hT : T'.coordinateMap.hom.comp f = (T.reindex e.weightEquiv.toAddEquiv).coordinateMap.hom)

include hT

/-- Let `φ : G' → G` be a homomorphism which restricts on split maximal tori to the isomorphism
`T' ≅ T` given by an equivalence `e` of root data. Then `φ` sends the cocharacter of a coweight `y`
to the cocharacter of the corresponding coweight `e.coweightEquiv y`. -/
theorem cocharacter_comp_of_comp_eq_reindex (y : Y') :
    (T'.cocharacter Q y).comp f = T.cocharacter P (e.coweightEquiv y) := by
  rw [hom_reindex_coordinateMap] at hT
  rw [cocharacter_def, cocharacter_def, BialgHom.cocharacter_comp_of_comp_eq _ hT]
  congr 1
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, LinearMap.coweightCocharacter_apply,
    LinearMap.coweightCocharacter_apply]
  simpa using e.toLinearMap_weightEquiv x.toAdd y

/-- Let `φ : G' → G` be a homomorphism which restricts on split maximal tori to the isomorphism
`T' ≅ T` given by an equivalence `e` of root data. Then `φ` sends the coroot of `e(i)` to the coroot
of `i`. -/
theorem cocharacter_coroot_comp_of_comp_eq_reindex (i : ι) :
    (T'.cocharacter Q (Q.coroot (e.indexEquiv i))).comp f = T.cocharacter P (P.coroot i) := by
  rw [cocharacter_comp_of_comp_eq_reindex e hT]
  simp [RootPairing.Hom.coroot_coweightMap_apply]

end Equiv

section CorootVector

variable (T : SplitMaximalTorus R H r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)

/-- **The coroot vector `H_i`** of a split maximal torus: the image of the unit tangent vector of
`𝔾ₘ` under the differential of the coroot `α_i^∨`. -/
noncomputable def corootVector (i : ι) : Derivation R H (Bialgebra.CounitAlgebra R H R) :=
  derivationComp (T.cocharacter P (P.coroot i)) (MultiplicativeGroup.tangentLinearEquiv.symm 1)

/-- The coroot vector is the image of the unit tangent vector of `𝔾ₘ`. -/
theorem corootVector_def (i : ι) :
    T.corootVector P i = derivationComp (T.cocharacter P (P.coroot i))
      (MultiplicativeGroup.tangentLinearEquiv.symm 1) :=
  (rfl)

/-- **The differential of a coroot** takes the tangent vector of `𝔾ₘ` with parameter `a` to
`a H_i`. -/
theorem derivationComp_cocharacter_coroot_tangentLinearEquiv_symm {A : Type*} [Ring A] [Algebra R A]
    (i : ι) (a : A) :
    derivationComp (T.cocharacter P (P.coroot i)) (MultiplicativeGroup.tangentLinearEquiv.symm a) =
      a • Derivation.mapValue (Algebra.ofId R A) (T.corootVector P i) := by
  rw [MultiplicativeGroup.derivationComp_eq_smul, LinearEquiv.apply_symm_apply, corootVector_def,
    MultiplicativeGroup.mapValue_derivationComp_tangentLinearEquiv_symm_one]

/-- **The differential of a coroot on dual-number points**: `α_i^∨(1 + ε a) = 1 + ε a H_i`. -/
theorem corootPoints_dualNumberUnit {A : Type*} [CommRing A] [Algebra R A] (i : ι) (a : A) :
    T.corootPoints P i (dualNumberUnit a) =
      (a • Derivation.mapValue (Algebra.ofId R A) (T.corootVector P i)).dualNumberPoint := by
  rw [corootPoints_def, ← BialgHom.dualNumberPoint_derivationComp_tangentLinearEquiv_symm,
    derivationComp_cocharacter_coroot_tangentLinearEquiv_symm]

/-- The dual-number point `1 + ε H_i` of the coroot vector is the value `α_i^∨(1 + ε)`. -/
theorem dualNumberPoint_corootVector (i : ι) :
    (T.corootVector P i).dualNumberPoint = T.corootPoints P i (dualNumberUnit 1) := by
  -- Stated for a general `A`: for `A = R` there are two actions of `R` on the tangent vectors.
  have hA (A : Type u) [CommRing A] [Algebra R A] :
      T.corootPoints P i (dualNumberUnit (1 : A)) =
        (Derivation.mapValue (Algebra.ofId R A) (T.corootVector P i)).dualNumberPoint := by
    rw [corootPoints_dualNumberUnit, one_smul]
  rw [hA, Algebra.ofId_self, Derivation.mapValue_id, LinearMap.id_apply]

/-- The coroot vector of the opposite root is `-H_i`. -/
@[simp]
theorem corootVector_reflectionPerm_self (i : ι) :
    T.corootVector P (P.reflectionPerm i i) = -T.corootVector P i := by
  refine Derivation.dualNumberPoint_injective ?_
  rw [dualNumberPoint_corootVector, corootPoints_reflectionPerm_self,
    ← dualNumberPoint_corootVector, ← zero_sub, Derivation.dualNumberPoint_sub,
    Derivation.dualNumberPoint_zero, one_mul]

/-- The coroot vector `H_i` is the image of a tangent vector of `T`: the image of the unit tangent
vector of `𝔾ₘ` under the differential of the coroot, as a cocharacter of `T`. -/
theorem corootVector_eq_derivationComp_coordinateMap (i : ι) :
    T.corootVector P i = derivationComp T.coordinateMap.hom
      (derivationComp ((BialgHom.id R _).cocharacter
          (P.toLinearMap.coweightCocharacter (P.coroot i)))
        (MultiplicativeGroup.tangentLinearEquiv.symm 1)) := by
  rw [corootVector_def, cocharacter_def, ← BialgHom.cocharacter_id_comp, derivationComp_comp,
    LinearMap.comp_apply]

/-- **The coroot vector `H_i` differentiates a character `χ` to `⟨χ, α_i^∨⟩`**: it is the tangent
vector of `T` given by the coroot, as an additive function on the characters. -/
theorem cotangentLinearEquiv_symm_corootVector (i : ι) :
    Derivation.cotangentLinearEquiv.symm (T.corootVector P i) =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
        (Algebra.linearMap ℤ R ∘ₗ P.coroot' i) := by
  have h : P.toLinearMap.coweightCocharacter (P.coroot i) =
      (P.coroot' i).toAddMonoidHom.toMultiplicative := by
    ext χ
    simp
  rw [corootVector_def, cocharacter_def, h]
  exact BialgHom.cotangentLinearEquiv_symm_derivationComp_cocharacter
    (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom _

/-- The coroot vector is nonzero if `2 ≠ 0` in the base ring. -/
theorem corootVector_ne_zero (h2 : (2 : R) ≠ 0) (i : ι) : T.corootVector P i ≠ 0 := fun h ↦ h2 <| by
  have h' := T.cotangentLinearEquiv_symm_corootVector P i
  rw [h, map_zero, eq_comm, ← map_zero (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)
    T.coordinateMap.hom)] at h'
  have h₀ : (Algebra.linearMap ℤ R ∘ₗ P.coroot' i) (P.root i) = 0 := by
    rw [BialgHom.tangentVector_injective (X := ULift.{u} (Fin r) →₀ ℤ) _ T.surjective h',
      LinearMap.zero_apply]
  simpa only [LinearMap.comp_apply, RootPairing.root_coroot'_eq_pairing, P.pairing_same,
    Algebra.linearMap_apply, map_ofNat] using h₀

/-- The coroot vector `H_i` acts on the weight space of a character `χ` by `⟨χ, α_i^∨⟩`, if the
cotangent space of `G` at the identity is projective. -/
theorem lie_corootVector [Module.Projective R (Bialgebra.CotangentSpace R H)] (i : ι)
    {χ : ULift.{u} (Fin r) →₀ ℤ} {X : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hX : Derivation.cotangentLinearEquiv.symm X ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd χ)) :
    ⁅T.corootVector P i, X⁆ = P.coroot' i χ • X := by
  have h := BialgHom.lie_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
    (Algebra.linearMap ℤ R ∘ₗ P.coroot' i) hX
  rw [← cotangentLinearEquiv_symm_corootVector] at h
  have h' := congrArg (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)) h
  rw [Derivation.cotangentLinearEquiv_bracket, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at h'
  simp [h', Int.cast_smul_eq_zsmul]

/-- **Opposite root vectors whose bracket is the coroot vector form an `sl₂`-triple** with it, if
`2 ≠ 0` in the base ring. -/
theorem isSl2Triple_corootVector [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (h2 : (2 : R) ≠ 0) {i : ι} {X Y : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hX : Derivation.cotangentLinearEquiv.symm X ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)))
    (hY : Derivation.cotangentLinearEquiv.symm Y ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (-P.root i)))
    (h : ⁅X, Y⁆ = T.corootVector P i) : IsSl2Triple (T.corootVector P i) X Y where
  h_ne_zero := T.corootVector_ne_zero P h2 i
  lie_e_f := h
  lie_h_e_nsmul := by
    rw [T.lie_corootVector P i hX, RootPairing.root_coroot'_eq_pairing, P.pairing_same,
      ofNat_smul_eq_nsmul]
  lie_h_f_nsmul := by
    rw [T.lie_corootVector P i hY, map_neg, RootPairing.root_coroot'_eq_pairing, P.pairing_same,
      neg_smul, ofNat_smul_eq_nsmul]

/-- **The torus acts trivially on the coroot vector**: `Ad(t) H_i = H_i` for the points `t` of `T`
with values in every `R`-algebra `A`. -/
theorem adDerivation_mapDomain_mapValue_corootVector {A : Type*} [CommRing A] [Algebra R A] (i : ι)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
    Derivation.adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R H A).symm
        (T.coordinateMap.hom.mapDomain t))
        (Derivation.mapValue (Algebra.ofId R A) (T.corootVector P i)) =
      Derivation.mapValue (Algebra.ofId R A) (T.corootVector P i) := by
  rw [corootVector_eq_derivationComp_coordinateMap, Derivation.mapValue_derivationComp,
    ← Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply,
    Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm]

/-- The coroot vector `H_i` has weight `1` for the adjoint action of `T`, if the cotangent space of
`G` at the identity is projective. -/
theorem cotangentLinearEquiv_symm_corootVector_mem_adjointWeightSpace_one
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (i : ι) :
    Derivation.cotangentLinearEquiv.symm (T.corootVector P i) ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
  have h := T.coordinateMap.hom.range_dualCotangentMap_le_adjointWeightSpace_one (.id R _)
  rw [BialgHom.id_comp] at h
  rw [corootVector_eq_derivationComp_coordinateMap,
    ← Derivation.dualCotangentMap_cotangentLinearEquiv_symm]
  exact h (LinearMap.mem_range_self _ _)

end CorootVector

end TauCeti.SplitMaximalTorus
