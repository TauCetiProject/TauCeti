/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tangent coordinates of a split torus

Differentiation of monomials and pairing with cocharacters work for any commutative monoid
of exponents. The tangent space at the counit consists of additive functions on the exponents.
For a character lattice with any basis, evaluation on the coordinate monomials
identifies the tangent space of the split torus with a power of the coefficient algebra.
The coordinate vectors are the differentials of its coordinate cocharacters.

## Main declarations

* `characterDifferential`: differentiation of characters in the dual of the tangent space.
* `characterDifferential_cocharacter`: the pairing of the two differentials.
* `tangentAddHomEquiv`: the description by additive functions over any coefficient semiring.
* `derivation_ext`: coordinate monomials determine tangent derivations, even in infinite rank.
* `tangentLinearEquiv`: the coordinate equivalence over any ring of coefficients.
* `tangentBasis_apply`: the basis vectors are the coordinate-cocharacter differentials.
* `algEquivSelf_tangentBasis_single`: a basis vector differentiates a character to its exponent.
* `exists_derivation_ne_zero` and `Set.Finite.exists_splitTorus_derivation_injOn`: in
  characteristic zero some tangent vector does not kill a given nontrivial character, or separates
  a given finite set of characters.
* `tangentLinearEquiv_symm_apply`: the finite coordinate decomposition.
* `range_derivationCompLieHom`: the tangent image is spanned by the cocharacter differentials.
* `linearIndependent_derivationCompLieHom_cocharacter`: independence under injective differentials.
-/

public section

namespace TauCeti.SplitTorus

open TauCeti.Bialgebra

noncomputable section

variable {R B I : Type*}

section

variable {X : Type*} [CommMonoid X] [CommSemiring R] [Semiring B] [Algebra R B]

local notation "A" => MonoidAlgebra R X
local notation "C" => CounitAlgebra R A B

private def monomialDerivative (d : Derivation R A C) : Additive X →+ C where
  toFun m := d (MonoidAlgebra.single m.toMul 1)
  map_zero' := by
    simpa only [toMul_zero, ← MonoidAlgebra.one_def] using d.map_one_eq_zero
  map_add' m n := by
    rw [toMul_add, ← mul_one (1 : R), ← MonoidAlgebra.single_mul_single,
      Derivation.leibniz]
    simp only [Algebra.smul_def, CounitAlgebra.algebraMap_apply,
      MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one, map_one]
    -- The counit calculation leaves `1 : B`, while derivation values lie in the synonym `C`.
    -- Display its identical multiplication on `C` so that `one_mul` applies.
    change (1 : C) * d _ + (1 : C) * d _ = d _ + d _
    simp only [one_mul, add_comm]

private theorem monomialDerivative_apply (d : Derivation R A C) (m : Additive X) :
    monomialDerivative d m = d (MonoidAlgebra.single m.toMul 1) :=
  rfl

variable (R B) in
/-- Differentiation at the identity takes a monomial to a linear functional on the tangent space.
Multiplication of monomials becomes addition of functionals. -/
def characterDifferential : Additive X →+ Module.Dual B (Derivation R A C) where
  toFun m :=
    { toFun := fun d ↦ CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single m.toMul 1))
      map_add' := fun _ _ ↦ (CounitAlgebra.algEquivSelf R A B).map_add _ _
      map_smul' := fun b d ↦ algEquivSelf_derivation_smul_apply b d _ }
  map_zero' := by
    apply LinearMap.ext
    intro d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [← monomialDerivative_apply, map_zero, map_zero]
  map_add' m n := by
    apply LinearMap.ext
    intro d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← monomialDerivative_apply, map_add, map_add, monomialDerivative_apply,
      monomialDerivative_apply]

@[simp]
theorem characterDifferential_apply (m : Additive X) (d : Derivation R A C) :
    characterDifferential R B m d = CounitAlgebra.algEquivSelf R A B
      (d (MonoidAlgebra.single m.toMul 1)) := by
  simp only [characterDifferential, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]

private def monomialValues : Derivation R A C →ₗ[B] (Additive X →+ B) where
  toFun d := (LinearMap.evalAddMonoidHom d).comp (characterDifferential R B)
  map_add' d e := by
    apply AddMonoidHom.ext
    intro m
    simp only [add_apply, AddMonoidHom.comp_apply, LinearMap.evalAddMonoidHom_apply,
      map_add]
  map_smul' b d := by
    apply AddMonoidHom.ext
    intro m
    simp only [AddMonoidHom.comp_apply, LinearMap.evalAddMonoidHom_apply, AddMonoidHom.smul_apply,
      map_smul, RingHom.id_apply]

private theorem monomialValues_apply (d : Derivation R A C) (m : Additive X) :
    monomialValues d m = characterDifferential R B m d := by
  simp only [monomialValues, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply,
    LinearMap.evalAddMonoidHom_apply]

private theorem monomialValues_injective :
    Function.Injective (monomialValues (R := R) (B := B) (X := X)) := by
  intro d e h
  apply Derivation.ext
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    have hm : d (MonoidAlgebra.single m 1) = e (MonoidAlgebra.single m 1) := by
      apply (CounitAlgebra.algEquivSelf R A B).injective
      simpa only [monomialValues_apply, characterDifferential_apply, toMul_ofMul] using
        DFunLike.congr_fun h (Additive.ofMul m)
    have hs : MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, Derivation.map_smul, Derivation.map_smul, hm]

open TrivSqZeroExt in
private theorem monomialValues_surjective :
    Function.Surjective (monomialValues (R := R) (B := B) (X := X)) := by
  intro f
  let c := (CounitAlgebra.algEquivSelf R A B).symm
  -- The lift only needs a monoid map, so neither negatives nor units are needed.
  let v : X →* DualNumber C :=
    { toFun := fun m ↦ 1 + inr (c (f (Additive.ofMul m)))
      map_one' := by rw [ofMul_one, map_zero, map_zero, inr_zero, add_zero]
      map_mul' := by
        intro m n
        rw [ofMul_mul, map_add, map_add, inr_add, add_mul, one_mul, mul_add, mul_one,
          inr_mul_inr, add_zero, add_assoc,
          add_comm (inr (c (f (Additive.ofMul n))) : DualNumber C)] }
  let q : A →ₐ[R] DualNumber C := MonoidAlgebra.lift R _ _ v
  have hq : (fstHom R C C).comp q = IsScalarTower.toAlgHom R A C := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      simp only [q, AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul, v, MonoidHom.coe_mk,
        OneHom.coe_mk, fstHom_apply, fst_add, fst_one, fst_inr, add_zero,
        IsScalarTower.toAlgHom_apply, CounitAlgebra.algebraMap_apply,
        MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one,
        ← CounitAlgebra.algebraMap_base R A B, map_one]
    · ext
  refine ⟨(derivationToTrivSqZeroExtEquivLift R A C).symm ⟨q, hq⟩, ?_⟩
  apply AddMonoidHom.ext
  intro m
  rw [monomialValues_apply, characterDifferential_apply,
    derivationToTrivSqZeroExtEquivLift_symm_apply]
  simp only [q, MonoidAlgebra.lift_single, one_smul, v, MonoidHom.coe_mk, OneHom.coe_mk,
    snd_add, snd_one, snd_inr, zero_add, ofMul_toMul, c, AlgEquiv.apply_symm_apply]

/-- At the counit of a monoid algebra, a tangent derivation is the same as an additive
function on the exponents. This applies to commutative monoids with no chosen generators. -/
def tangentAddHomEquiv : Derivation R A C ≃ₗ[B] (Additive X →+ B) :=
  LinearEquiv.ofBijective monomialValues ⟨monomialValues_injective, monomialValues_surjective⟩

/-- The additive function takes each exponent to the derivative of its monomial. -/
@[simp]
theorem tangentAddHomEquiv_apply (d : Derivation R A C) (m : Additive X) :
    tangentAddHomEquiv d m = characterDifferential R B m d := by
  exact monomialValues_apply d m

end

section

variable {X : Type*} [CommMonoid X]

local notation "A" => MonoidAlgebra R X

variable (R B) in
/-- Pairing a character differential with a cocharacter differential gives the integral
character–cocharacter pairing in the coefficient algebra. -/
@[simp↓]
theorem characterDifferential_cocharacter [CommSemiring R] [Ring B] [Algebra R B]
    (m : Additive X) (ψ : X →* Multiplicative ℤ) :
    characterDifferential R B m (derivationComp
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)) =
        ((ψ m.toMul).toAdd : B) := by
  rw [characterDifferential_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    BialgHom.cocharacter_id_single, ← LaurentPolynomial.T,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]
  simp

variable (R B) in
/-- Evaluate the pairing before simplification descends into the Lie algebra homomorphism.
Otherwise the simplifier expands the character differential first and loses the pairing. -/
@[simp↓]
theorem characterDifferential_derivationCompLieHom_cocharacter
    [CommRing R] [CommRing B] [Algebra R B] (m : Additive X) (ψ : X →* Multiplicative ℤ) :
    characterDifferential R B m (derivationCompLieHom
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)) =
        ((ψ m.toMul).toAdd : B) := by
  rw [derivationCompLieHom_apply, characterDifferential_cocharacter]

end

-- Keep the covering argument independent of the algebra presenting the torus. In particular,
-- the character monoid needs injective positive multiples, while coefficients may have torsion.
private theorem exists_separating_vector {X V : Type*} [AddMonoid X] [HasUniqueDiv X]
    [Ring B] [AddCommMonoid V] [Module B V] (ev : X →+ Module.Dual B V) (he : Function.Injective ev)
    {s : Set X} (hs : s.Finite) : ∃ v : V, s.InjOn fun x ↦ ev x v := by
  classical
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup B
  let P := {p : s × s // p.1 ≠ p.2}
  let H (p : P) := LinearMap.ker (ev p.val.1 - ev p.val.2)
  let := hs.to_subtype
  let := Fintype.ofFinite P
  by_contra h
  -- If each derivation identifies two characters, the kernels of the pairwise differences
  -- cover the tangent space. By Neumann's lemma one of these kernels has finite index.
  have hcover : ⋃ p ∈ Finset.univ, SetLike.coe (H p) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro d
    have hd := not_exists.mp h d
    unfold Set.InjOn at hd
    push Not at hd
    obtain ⟨x, hx, y, hy, he, hne⟩ := hd
    let p : P := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hne (congrArg Subtype.val h)⟩
    refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, LinearMap.mem_ker.mpr ?_⟩
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact he
  obtain ⟨p, -, hp⟩ := Submodule.exists_finiteIndex_of_cover hcover
  -- Its index annihilates the difference, which is impossible in the character lattice.
  let L := (H p).toAddSubgroup
  apply p.prop
  apply Subtype.ext
  apply nsmul_right_injective hp.index_ne_zero
  apply he
  rw [map_nsmul, map_nsmul]
  apply LinearMap.ext
  intro d
  have hd : L.index • d ∈ H p := L.nsmul_index_mem d
  dsimp only [H] at hd
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, map_nsmul, map_nsmul] at hd
  simpa only [LinearMap.smul_apply] using hd

section

variable {X : Type*} [CommGroup X] [Module.Free ℤ (Additive X)]

local notation "A" => MonoidAlgebra R X
local notation "C" => CounitAlgebra R A B

section

variable [CommSemiring R] [Ring B] [Algebra R B]

variable (R B) in
/-- In characteristic zero, differentiation at the identity detects every character
of a split torus, even in infinite rank. -/
theorem characterDifferential_injective [CharZero B] :
    Function.Injective (characterDifferential R B (X := X)) := by
  intro m n h
  let b := Module.Free.chooseBasis ℤ (Additive X)
  apply b.ext_elem_iff.mpr
  intro i
  let l := (Int.castAddHom B).comp (b.coord i).toAddMonoidHom
  obtain ⟨d, hd⟩ := (tangentAddHomEquiv (R := R) (X := X) (B := B)).surjective l
  have he := DFunLike.congr_fun h d
  rw [← tangentAddHomEquiv_apply d m, ← tangentAddHomEquiv_apply d n, hd] at he
  simpa only [l, AddMonoidHom.comp_apply, Int.coe_castAddHom, LinearMap.toAddMonoidHom_coe,
    Module.Basis.coord_apply, Int.cast_inj] using he

/-- Every nontrivial character of a split torus has nonzero differential on some tangent vector,
when the coefficients have characteristic zero. -/
theorem exists_derivation_ne_zero [CharZero B] {x : X} (hx : x ≠ 1) :
    ∃ d : Derivation R A C,
      CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single x 1)) ≠ 0 := by
  have hx' : Additive.ofMul x ≠ 0 := fun h ↦ hx (Additive.ofMul.injective h)
  have hd := (characterDifferential_injective R B).ne hx'
  rw [map_zero] at hd
  obtain ⟨d, hd⟩ := DFunLike.ne_iff.mp hd
  exact ⟨d, by simpa only [characterDifferential_apply, toMul_ofMul, LinearMap.zero_apply] using hd⟩

end

/-- **Some tangent vector of a split torus separates any finite set of characters** in
characteristic zero. -/
theorem _root_.Set.Finite.exists_splitTorus_derivation_injOn
    [CommSemiring R] [Ring B] [Algebra R B] [CharZero B]
    {s : Set X} (hs : s.Finite) :
    ∃ d : Derivation R A C,
      s.InjOn fun x ↦ CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single x 1)) := by
  have : HasUniqueDiv (Additive X) := .of_isTorsionFree ℤ _
  obtain ⟨d, hd⟩ := exists_separating_vector (B := B) (V := Derivation R A C)
    (characterDifferential R B (X := X))
    (characterDifferential_injective R B) (hs.image Additive.ofMul)
  refine ⟨d, fun x hx y hy h ↦ Additive.ofMul.injective (hd ?_ ?_ ?_)⟩
  · exact Set.mem_image_of_mem Additive.ofMul hx
  · exact Set.mem_image_of_mem Additive.ofMul hy
  · simpa only [characterDifferential_apply, toMul_ofMul] using h

end

local notation "A" => MonoidAlgebra R (Multiplicative (I →₀ ℤ))
local notation "C" => CounitAlgebra R A B

section

variable [CommSemiring R] [Semiring B] [Algebra R B]

private def basisValues : ((I →₀ ℤ) →+ B) →ₗ[B] (I → B) where
  toFun f i := f (Finsupp.single i 1)
  map_add' f g := funext fun _ ↦ add_apply f g _
  map_smul' b f := funext fun _ ↦ AddMonoidHom.smul_apply b f _

private theorem basisValues_apply (f : (I →₀ ℤ) →+ B) (i : I) :
    basisValues f i = f (Finsupp.single i 1) :=
  rfl

private theorem basisValues_injective :
    Function.Injective (basisValues (I := I) (B := B)) := by
  intro f g h
  apply Finsupp.addHom_ext'
  intro i
  apply AddMonoidHom.ext_int
  exact congrFun h i

/-- A tangent derivation of a split torus is determined by its coordinate monomials.
The index type need not be finite for this generator test. -/
@[ext]
theorem derivation_ext {d e : Derivation R A C}
    (h : ∀ i, d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) =
      e (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) : d = e := by
  apply tangentAddHomEquiv.injective
  -- The character lattice of this torus is the free additive group with two type tags.
  apply basisValues_injective (I := I)
  funext i
  let m := Additive.ofMul (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)))
  change tangentAddHomEquiv d m = tangentAddHomEquiv e m
  dsimp only [m]
  simpa only [tangentAddHomEquiv_apply, characterDifferential_apply, toMul_ofMul] using
    congrArg (CounitAlgebra.algEquivSelf R A B) (h i)

end

section

variable [CommSemiring R] [Ring B] [Algebra R B]

private theorem basisValues_surjective :
    Function.Surjective (basisValues (I := I) (B := B)) := by
  intro b
  refine ⟨(Finsupp.linearCombination ℤ b).toAddMonoidHom, funext fun i ↦ ?_⟩
  rw [basisValues_apply, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    one_smul]

/-- Evaluation on the coordinate monomials identifies the tangent space of a split
torus with the corresponding power of any coefficient ring. -/
def tangentLinearEquiv : Derivation R A C ≃ₗ[B] (I → B) :=
  tangentAddHomEquiv.trans (LinearEquiv.ofBijective basisValues
    ⟨basisValues_injective, basisValues_surjective⟩)

/-- The tangent coordinates are the values on the standard character monomials. -/
@[simp]
theorem tangentLinearEquiv_apply (d : Derivation R A C) (i : I) :
    tangentLinearEquiv d i =
      CounitAlgebra.algEquivSelf R A B
        (d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := by
  exact (tangentAddHomEquiv_apply d
    (Additive.ofMul (Multiplicative.ofAdd (Finsupp.single i 1)))).trans
      (characterDifferential_apply _ d)

private def coordinateDerivation (i : I) : Derivation R A C :=
  derivationComp
    ((BialgHom.id R A).cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
    ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)

private theorem algEquivSelf_coordinateDerivation_single (i : I) (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      (coordinateDerivation (R := R) (B := B) i (MonoidAlgebra.single x 1)) = (x.toAdd i : B) := by
  simpa only [coordinateDerivation, characterDifferential_apply,
    toMul_ofMul, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
    FunLike.evalAddMonoidHom_apply] using characterDifferential_cocharacter R B
      (Additive.ofMul x) (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative

private theorem tangentLinearEquiv_coordinateDerivation [DecidableEq I] (i j : I) :
    tangentLinearEquiv (coordinateDerivation (R := R) (B := B) i) j =
      if i = j then 1 else 0 := by
  rw [tangentLinearEquiv_apply, algEquivSelf_coordinateDerivation_single, toAdd_ofAdd,
    Finsupp.single_apply]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- The tangent basis of a split torus, indexed by its coordinate cocharacters. -/
def tangentBasis [Finite I] : Module.Basis I B (Derivation R A C) :=
  Module.Basis.ofEquivFun tangentLinearEquiv

/-- The tangent basis has the coordinate equivalence as its function-valued representation. -/
@[simp]
theorem tangentBasis_equivFun [Finite I] :
    (tangentBasis (R := R) (B := B) (I := I)).equivFun = tangentLinearEquiv :=
  Module.Basis.equivFun_ofEquivFun _

/-- A tangent basis coefficient is the value on the corresponding character monomial. -/
@[simp]
theorem tangentBasis_repr_apply [Finite I] (d : Derivation R A C) (i : I) :
    (tangentBasis (R := R) (B := B)).repr d i =
      CounitAlgebra.algEquivSelf R A B
        (d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := by
  rw [← Module.Basis.equivFun_apply, tangentBasis_equivFun, tangentLinearEquiv_apply]

/-- The tangent basis vector of index `i` is the differential of the corresponding
coordinate cocharacter, evaluated on the Laurent tangent vector with value one on `T`. -/
theorem tangentBasis_apply [Finite I] (i : I) :
    tangentBasis (R := R) (B := B) i =
      derivationComp
        ((BialgHom.id R A).cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1) := by
  classical
  apply (tangentLinearEquiv (R := R) (B := B) (I := I)).injective
  simp only [tangentBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  ext j
  rw [tangentLinearEquiv_apply]
  simpa only [coordinateDerivation, tangentLinearEquiv_apply, Pi.single_apply, eq_comm] using
    (tangentLinearEquiv_coordinateDerivation (R := R) (B := B) i j).symm

/-- The tangent basis vector of index `i` of a split torus differentiates the character `x` to its
`i`-th exponent. -/
@[simp↓]
theorem algEquivSelf_tangentBasis_single [Finite I] (i : I) (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      (tangentBasis (R := R) (B := B) i (MonoidAlgebra.single x 1)) = (x.toAdd i : B) := by
  rw [tangentBasis_apply]
  exact algEquivSelf_coordinateDerivation_single i x

/-- Every tangent vector is the sum of its coordinate values times the coordinate
cocharacter differentials. -/
theorem tangentLinearEquiv_symm_apply [Fintype I] (b : I → B) :
    (tangentLinearEquiv (R := R) (B := B)).symm b =
      ∑ i, b i • tangentBasis (R := R) (B := B) i := by
  simpa only [tangentBasis_equivFun] using
    (tangentBasis (R := R) (B := B) (I := I)).equivFun_symm_apply b

end

variable [CommRing R] [CommRing B] [Algebra R B]
  {H : Type*} [CommRing H] [Bialgebra R H]

/-- A split-torus differential sends a coordinate derivation to the differential of the
corresponding cocharacter of its target. -/
private theorem derivationCompLieHom_coordinateDerivation (π : H →ₐc[R] A) (i : I) :
    derivationCompLieHom (B := B) π (coordinateDerivation (R := R) (B := B) i) =
      derivationCompLieHom (π.cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1) := by
  rw [coordinateDerivation, ← derivationCompLieHom_apply, ← LieHom.comp_apply,
    ← derivationCompLieHom_comp, BialgHom.cocharacter_id_comp]

/-- A split-torus differential sends a coordinate tangent vector to the differential of
the corresponding cocharacter of its target. -/
theorem derivationCompLieHom_tangentBasis [Finite I] (π : H →ₐc[R] A) (i : I) :
    derivationCompLieHom (B := B) π
        (tangentBasis (R := R) (B := B) i) =
      derivationCompLieHom (π.cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1) := by
  rw [tangentBasis_apply]
  exact derivationCompLieHom_coordinateDerivation π i

/-- The tangent image of a finite split torus is the span of the differentials of its
coordinate cocharacters. The map from the torus need not be an immersion. -/
theorem range_derivationCompLieHom [Finite I] (π : H →ₐc[R] A) :
    LinearMap.range (derivationCompLieHom (B := B) π).toLinearMap =
      Submodule.span B (Set.range fun i : I ↦
        derivationCompLieHom (π.cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)) := by
  have h := congrArg (Submodule.map (derivationCompLieHom (B := B) π).toLinearMap)
    (tangentBasis (R := R) (B := B) (I := I)).span_eq
  rw [Submodule.map_span, Submodule.map_top] at h
  rw [← h, ← Set.range_comp']
  simp only [LieHom.coe_toLinearMap, derivationCompLieHom_tangentBasis]

/-- The coordinate-cocharacter differentials are independent whenever the torus differential
is injective. The index type need not be finite. -/
theorem linearIndependent_derivationCompLieHom_cocharacter (π : H →ₐc[R] A)
    (hπ : Function.Injective (derivationCompLieHom (B := B) π)) :
    LinearIndependent B (fun i : I ↦
      derivationCompLieHom (π.cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)) := by
  classical
  have hw : LinearIndependent B (fun i : I ↦ coordinateDerivation (R := R) (B := B) i) := by
    refine LinearIndependent.of_comp
      (tangentLinearEquiv (R := R) (B := B) (I := I)).toLinearMap ?_
    convert Pi.linearIndependent_single_one I B using 1
    ext i j
    change tangentLinearEquiv (coordinateDerivation (R := R) (B := B) i) j = _
    simp only [tangentLinearEquiv_coordinateDerivation, Pi.single_apply, eq_comm]
  simpa only [Function.comp_def, LieHom.coe_toLinearMap,
    derivationCompLieHom_coordinateDerivation] using
    hw.map' (derivationCompLieHom (B := B) π).toLinearMap (LinearMap.ker_eq_bot.mpr hπ)

end

end TauCeti.SplitTorus
