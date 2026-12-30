/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.Algebra.Module.Submodule.Union

/-!
# Tangent coordinates of a split torus

For the standard character lattice `I →₀ ℤ` of any rank and a coefficient ring B,
evaluation on coordinate monomials identifies the tangent space with `I → B`.
The coordinate vectors are the differentials of the coordinate cocharacters.
The injectivity and separation results hold for any free character lattice.

## Main declarations

* `derivation_ext`: coordinate monomials determine tangent derivations, even in infinite rank.
* `tangentLinearEquiv`: the coordinate equivalence over any ring of coefficients.
* `tangentBasis_apply`: the basis vectors are the coordinate-cocharacter differentials.
* `algEquivSelf_tangentBasis_single`: a basis vector differentiates a character to its exponent.
* `algEquivSelf_apply_single`: the value of a tangent vector on a character in coordinates.
* `exists_derivation_ne_zero` and `Set.Finite.exists_splitTorus_derivation_injOn`: in
  characteristic zero some tangent vector does not kill a given nontrivial character, or separates
  a given finite set of characters.
* `tangentLinearEquiv_symm_apply`: the finite coordinate decomposition.
* `algEquivSelf_tangentLinearEquiv_symm_single`: the value on a character of the tangent vector with
  given coordinates.
* `range_derivationCompLieHom`: the tangent image is spanned by the cocharacter differentials.
* `linearIndependent_derivationCompLieHom_cocharacter`: independence under injective differentials.
-/

public section

namespace TauCeti.SplitTorus

open TauCeti.Bialgebra TauCeti.DiagonalizableGroup

noncomputable section

variable {R B I : Type*}

section

variable {X : Type*} [CommGroup X] [Module.Free ℤ (Additive X)]

local notation "A" => MonoidAlgebra R X
local notation "C" => CounitAlgebra R A B

section

variable [CommSemiring R] [Ring B] [Algebra R B]

variable (R B) in
/-- In characteristic zero, differentiation at the identity detects every character
of a split torus, even in infinite rank. -/
theorem characterToTangentDual_injective [CharZero B] :
    Function.Injective (characterToTangentDual R B (X := X)) := by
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
  have hd := (characterToTangentDual_injective R B).ne hx'
  rw [map_zero] at hd
  obtain ⟨d, hd⟩ := DFunLike.ne_iff.mp hd
  refine ⟨d, ?_⟩
  simpa only [characterToTangentDual_apply, toMul_ofMul, LinearMap.zero_apply] using hd

end

/-- **Some tangent vector of a split torus separates any finite set of characters** in
characteristic zero. -/
theorem _root_.Set.Finite.exists_splitTorus_derivation_injOn
    [CommSemiring R] [Ring B] [Algebra R B] [CharZero B]
    {s : Set X} (hs : s.Finite) :
    ∃ d : Derivation R A C,
      s.InjOn fun x ↦ CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single x 1)) := by
  have : HasUniqueDiv (Additive X) := .of_isTorsionFree ℤ _
  obtain ⟨d, hd⟩ := (hs.image Additive.ofMul).exists_injOn_apply_of_injective
    (characterToTangentDual R B (X := X)) (characterToTangentDual_injective R B)
  refine ⟨d, fun x hx y hy h ↦ Additive.ofMul.injective (hd ?_ ?_ ?_)⟩
  · exact Set.mem_image_of_mem Additive.ofMul hx
  · exact Set.mem_image_of_mem Additive.ofMul hy
  · simpa only [characterToTangentDual_apply, toMul_ofMul] using h

end

local notation "A" => MonoidAlgebra R (Multiplicative (I →₀ ℤ))
local notation "C" => CounitAlgebra R A B

-- A character of the standard torus is written multiplicatively, but its
-- exponent is a vector in an additive lattice. Precompose to remove both tags.
private def exponentHomEquiv {X : Type*} [AddMonoid X] [Semiring B] :
    (Additive (Multiplicative X) →+ B) ≃ₗ[B] (X →+ B) :=
  ((AddEquiv.additiveMultiplicative X).addMonoidHomCongrLeft (N := B)).toLinearEquiv
    fun _ _ ↦ rfl

private theorem exponentHomEquiv_apply {X : Type*} [AddMonoid X] [Semiring B]
    (f : Additive (Multiplicative X) →+ B) (x : X) :
    exponentHomEquiv f x = f (.ofMul (.ofAdd x)) := rfl

private theorem exponentHomEquiv_symm_apply {X : Type*} [AddMonoid X] [Semiring B]
    (f : X →+ B) (x : Multiplicative X) :
    exponentHomEquiv.symm f (.ofMul x) = f x.toAdd := rfl

section

variable [CommSemiring R] [Semiring B] [Algebra R B]

/-- A tangent derivation of a split torus is determined by its coordinate monomials.
The index type need not be finite for this generator test. -/
@[ext]
theorem derivation_ext {d e : Derivation R A C}
    (h : ∀ i, d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) =
      e (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) : d = e := by
  apply tangentAddHomEquiv.injective
  apply (exponentHomEquiv (X := I →₀ ℤ) (B := B)).injective
  apply Finsupp.addHom_ext'
  intro i
  apply AddMonoidHom.ext_int
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, exponentHomEquiv_apply,
    tangentAddHomEquiv_apply, characterToTangentDual_apply, toMul_ofMul, h i]

end

section

variable [CommSemiring R] [Ring B] [Algebra R B]

/-- Evaluation on the coordinate monomials identifies the tangent space of a split
torus with the corresponding power of any coefficient ring. -/
def tangentLinearEquiv : Derivation R A C ≃ₗ[B] (I → B) :=
  tangentAddHomEquiv.trans <| exponentHomEquiv.trans <|
    (addMonoidHomLequivInt B).trans (Finsupp.llift B ℤ B I).symm

/-- The tangent coordinates are the values on the standard character monomials. -/
@[simp]
theorem tangentLinearEquiv_apply (d : Derivation R A C) (i : I) :
    tangentLinearEquiv d i =
      CounitAlgebra.algEquivSelf R A B
        (d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := by
  simp only [tangentLinearEquiv, LinearEquiv.trans_apply, Finsupp.llift_symm_apply,
    addMonoidHomLequivInt_apply, AddMonoidHom.coe_toIntLinearMap, exponentHomEquiv_apply,
    tangentAddHomEquiv_apply, characterToTangentDual_apply, toMul_ofMul]

/-- The tangent vector of a split torus with coordinates `v` takes the character `x` to
`∑ᵢ xᵢ vᵢ`. -/
@[simp↓]
theorem algEquivSelf_tangentLinearEquiv_symm_single (v : I → B)
    (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      ((tangentLinearEquiv (R := R) (B := B)).symm v (MonoidAlgebra.single x 1)) =
        x.toAdd.sum fun i c ↦ c • v i := by
  simp only [tangentLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    tangentAddHomEquiv_symm_apply_single, exponentHomEquiv_symm_apply,
    addMonoidHomLequivInt_symm_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.symm_symm, Finsupp.llift_apply, Finsupp.lift_apply]

/-- A tangent vector of a split torus differentiates the character `x` to the combination of its
coordinates whose coefficients are the exponents of `x`. -/
theorem algEquivSelf_apply_single [Fintype I] (d : Derivation R A C)
    (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single x 1)) =
      ∑ i, (x.toAdd i : B) * tangentLinearEquiv d i := by
  have h := algEquivSelf_tangentLinearEquiv_symm_single (R := R) (tangentLinearEquiv d) x
  rw [LinearEquiv.symm_apply_apply, Finsupp.sum_fintype] at h
  · simpa only [zsmul_eq_mul] using h
  · exact fun i ↦ zero_smul ℤ _

private def coordinateDerivation (i : I) : Derivation R A C :=
  derivationComp
    ((BialgHom.id R A).cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
    ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)

private theorem algEquivSelf_coordinateDerivation_single (i : I) (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      (coordinateDerivation (R := R) (B := B) i (MonoidAlgebra.single x 1)) = (x.toAdd i : B) := by
  simpa only [coordinateDerivation, characterToTangentDual_apply,
    toMul_ofMul, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
    FunLike.evalAddMonoidHom_apply] using characterToTangentDual_cocharacter R B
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
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap,
      tangentLinearEquiv_coordinateDerivation, Pi.single_apply, eq_comm]
  simpa only [Function.comp_def, LieHom.coe_toLinearMap,
    derivationCompLieHom_coordinateDerivation] using
    hw.map' (derivationCompLieHom (B := B) π).toLinearMap (LinearMap.ker_eq_bot.mpr hπ)

end

end TauCeti.SplitTorus
