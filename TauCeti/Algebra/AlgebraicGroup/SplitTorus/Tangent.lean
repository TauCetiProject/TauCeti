/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Tangent coordinates of a split torus

For a free character lattice of any rank, evaluation on the coordinate monomials identifies the
tangent space of the split torus with the corresponding power `I → B` of the coefficient algebra
`B`, which need not be commutative. If the rank is finite, the coordinate vectors form a basis of
the tangent space. For commutative `B`, the coordinate vectors are the differentials of the
coordinate cocharacters, and they are linearly independent for every rank. In finite rank their
images span the image of the tangent space under a homomorphism. In infinite rank they span only
the vectors with finitely many nonzero coordinates.

## Main declarations

* `derivation_ext`: coordinate monomials determine tangent derivations, even in infinite rank.
* `tangentLinearEquiv`: the coordinate equivalence over any coefficient algebra, in any rank.
* `tangentBasis_apply`: in finite rank, the basis vectors are the coordinate-cocharacter
  differentials.
* `algEquivSelf_tangentBasis_single`: a basis vector differentiates a character to its exponent.
* `algEquivSelf_apply_single`: the value of a tangent vector on a character in coordinates.
* `exists_derivation_ne_zero` and `Set.Finite.exists_splitTorus_derivation_injOn`: in
  characteristic zero some tangent vector does not kill a given nontrivial character, or separates
  a given finite set of characters.
* `tangentLinearEquiv_symm_apply`: the finite coordinate decomposition.
* `algEquivSelf_tangentLinearEquiv_symm_single`: the value on a character of the tangent vector with
  given coordinates.
* `range_derivationCompLieHom`: in finite rank, the tangent image is spanned by the cocharacter
  differentials.
* `linearIndependent_derivationCompLieHom_cocharacter`: independence under injective differentials,
  in any rank.
* `dualCotangentSpaceEquiv`: the coordinates on the Lie algebra, written as the dual of the
  cotangent space.
* `dualCotangentSpaceEquiv_symm_apply_cotangentMap_single`: the value on a character of the vector
  with given coordinates.
* `finrank_dual_cotangentSpace`: the rank of the Lie algebra is that of the torus.
-/

public section

namespace TauCeti.SplitTorus

open TauCeti.Bialgebra

noncomputable section

variable {R B I : Type*} [CommRing R]

local notation "A" => MonoidAlgebra R (Multiplicative (I →₀ ℤ))
local notation "C" => CounitAlgebra R A B

section Coordinates

variable [Ring B] [Algebra R B]

/-- Evaluation on the coordinate monomials identifies the tangent space of a split torus with the
corresponding power of any coefficient algebra. This is
`TauCeti.DiagonalizableGroup.tangentLinearEquiv` followed by evaluation of the additive maps on the
standard basis of the characters, so the index type need not be finite. -/
def tangentLinearEquiv : Derivation R A C ≃ₗ[B] (I → B) :=
  DiagonalizableGroup.tangentLinearEquiv R (I →₀ ℤ) B ≪≫ₗ (Finsupp.llift B ℤ B I).symm

/-- The tangent coordinates are the values on the standard character monomials. -/
@[simp]
theorem tangentLinearEquiv_apply (d : Derivation R A C) (i : I) :
    tangentLinearEquiv d i =
      CounitAlgebra.algEquivSelf R A B
        (d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := by
  rw [tangentLinearEquiv, LinearEquiv.trans_apply, Finsupp.llift_symm_apply,
    DiagonalizableGroup.tangentLinearEquiv_apply]

/-- A tangent derivation of a split torus is determined by its coordinate monomials.
The index type need not be finite for this generator test. -/
@[ext]
theorem derivation_ext {d e : Derivation R A C}
    (h : ∀ i, d (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) =
      e (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) : d = e :=
  tangentLinearEquiv.injective <| funext fun i ↦ by
    rw [tangentLinearEquiv_apply, tangentLinearEquiv_apply, h i]

/-- The tangent vector of a split torus with coordinates `v` takes the character `x` to
`∑ᵢ xᵢ vᵢ`. -/
@[simp↓]
theorem algEquivSelf_tangentLinearEquiv_symm_single (v : I → B)
    (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      ((tangentLinearEquiv (R := R) (B := B)).symm v (MonoidAlgebra.single x 1)) =
        x.toAdd.sum fun i c ↦ c • v i := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  have h : (tangentLinearEquiv (R := R) (B := B)).symm v =
      (DiagonalizableGroup.tangentLinearEquiv R (I →₀ ℤ) B).symm (Finsupp.llift B ℤ B I v) := by
    simp [tangentLinearEquiv]
  -- `simp` alone would unfold `CounitAlgebra.algEquivSelf` before it finds this value.
  rw [h, DiagonalizableGroup.algEquivSelf_tangentLinearEquiv_symm_single]
  simp [Finsupp.lift_apply]

/-- The tangent vector of a split torus whose only nonzero coordinate is `1` at `i` differentiates
the character `x` to its `i`-th exponent. -/
private theorem algEquivSelf_tangentLinearEquiv_symm_piSingle [DecidableEq I] (i : I)
    (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      ((tangentLinearEquiv (R := R) (B := B)).symm (Pi.single i 1) (MonoidAlgebra.single x 1)) =
        (x.toAdd i : B) := by
  rw [algEquivSelf_tangentLinearEquiv_symm_single,
    Finsupp.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- The tangent basis of a split torus of finite rank, over any coefficient algebra: the vector of
index `i` has the coordinate `1` at `i` and all other coordinates `0`. -/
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

/-- The tangent basis vector of index `i` of a split torus differentiates the character `x` to its
`i`-th exponent. -/
@[simp↓]
theorem algEquivSelf_tangentBasis_single [Finite I] (i : I) (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      (tangentBasis (R := R) (B := B) i (MonoidAlgebra.single x 1)) = (x.toAdd i : B) := by
  classical
  rw [tangentBasis, Module.Basis.coe_ofEquivFun, algEquivSelf_tangentLinearEquiv_symm_piSingle]

/-- The tangent vector with coordinates `b` is the sum of the vectors of the tangent basis with the
coefficients `b i`. -/
theorem tangentLinearEquiv_symm_apply [Fintype I] (b : I → B) :
    (tangentLinearEquiv (R := R) (B := B)).symm b =
      ∑ i, b i • tangentBasis (R := R) (B := B) i := by
  simpa only [tangentBasis_equivFun] using
    (tangentBasis (R := R) (B := B) (I := I)).equivFun_symm_apply b

/-- A tangent vector of a split torus differentiates the character `x` to the combination of its
coordinates whose coefficients are the exponents of `x`. -/
theorem algEquivSelf_apply_single [Fintype I] (d : Derivation R A C)
    (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single x 1)) =
      ∑ i, (x.toAdd i : B) * tangentLinearEquiv d i := by
  conv_lhs => rw [← tangentLinearEquiv.symm_apply_apply d]
  rw [algEquivSelf_tangentLinearEquiv_symm_single,
    Finsupp.sum_fintype _ _ fun i ↦ zero_smul ℤ (tangentLinearEquiv d i)]
  simp only [zsmul_eq_mul]

/-- Coordinates on the Lie algebra of a split torus, written as the dual of its cotangent space.
This is `tangentLinearEquiv` under `Derivation.cotangentLinearEquiv`. -/
def dualCotangentSpaceEquiv : Module.Dual R (CotangentSpace R A) ≃ₗ[R] (I → R) :=
  Derivation.cotangentLinearEquiv (B := R) ≪≫ₗ tangentLinearEquiv

/-- The coordinates are the values on the cotangent classes of the standard characters. -/
@[simp]
theorem dualCotangentSpaceEquiv_apply (f : Module.Dual R (CotangentSpace R A)) (i : I) :
    dualCotangentSpaceEquiv f i =
      f (cotangentMap R A (MonoidAlgebra.single (.ofAdd (Finsupp.single i 1)) 1)) := by
  rw [dualCotangentSpaceEquiv, LinearEquiv.trans_apply, tangentLinearEquiv_apply,
    Derivation.algEquivSelf_cotangentLinearEquiv_apply]

/-- The tangent vector of a split torus with coordinates `v` takes the cotangent class of the
character `x` to `∑ᵢ xᵢ vᵢ`. -/
@[simp]
theorem dualCotangentSpaceEquiv_symm_apply_cotangentMap_single (v : I → R)
    (x : Multiplicative (I →₀ ℤ)) :
    (dualCotangentSpaceEquiv (R := R)).symm v (cotangentMap R A (MonoidAlgebra.single x 1)) =
      x.toAdd.sum fun i c ↦ c • v i := by
  rw [dualCotangentSpaceEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    ← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    algEquivSelf_tangentLinearEquiv_symm_single]

/-- The Lie algebra of a split torus of finite rank is a finite module. -/
instance finite_dual_cotangentSpace [Finite I] :
    Module.Finite R (Module.Dual R (CotangentSpace R A)) :=
  .equiv dualCotangentSpaceEquiv.symm

/-- The Lie algebra of a split torus of finite rank is a free module. -/
instance free_dual_cotangentSpace [Finite I] :
    Module.Free R (Module.Dual R (CotangentSpace R A)) :=
  .of_equiv dualCotangentSpaceEquiv.symm

variable (R I) in
/-- **The Lie algebra of a split torus has the rank of the torus.** In infinite rank both sides are
zero, by the conventions for `Module.finrank` and `Nat.card`. -/
theorem finrank_dual_cotangentSpace [Nontrivial R] :
    Module.finrank R (Module.Dual R (CotangentSpace R A)) = Nat.card I := by
  rw [dualCotangentSpaceEquiv.finrank_eq, Module.finrank_fun_eq_nat_card]

/-- Every nontrivial character of a split torus has nonzero differential on some tangent vector,
when the coefficients have characteristic zero. -/
theorem exists_derivation_ne_zero [CharZero B] {x : Multiplicative (I →₀ ℤ)} (hx : x ≠ 1) :
    ∃ d : Derivation R A C,
      CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single x 1)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp fun h : x.toAdd = 0 ↦ hx (Multiplicative.toAdd.injective h)
  refine ⟨tangentLinearEquiv.symm (Pi.single i 1), ?_⟩
  rwa [algEquivSelf_tangentLinearEquiv_symm_piSingle, Int.cast_ne_zero]

end Coordinates

variable [CommRing B] [Algebra R B]

private def coordinateDerivation (i : I) : Derivation R A C :=
  derivationCompLieHom
    ((BialgHom.id R A).cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
    ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)

private theorem algEquivSelf_coordinateDerivation_single (i : I) (x : Multiplicative (I →₀ ℤ)) :
    CounitAlgebra.algEquivSelf R A B
      (coordinateDerivation (R := R) (B := B) i (MonoidAlgebra.single x 1)) = (x.toAdd i : B) := by
  rw [coordinateDerivation, derivationCompLieHom_apply,
    BialgHom.algEquivSelf_derivationComp_cocharacter _ _ _ (BialgHom.id_apply R _ _),
    DiagonalizableGroup.pairing_def, zsmul_one]
  simp only [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
    FunLike.evalAddMonoidHom_apply]

private theorem tangentLinearEquiv_coordinateDerivation [DecidableEq I] (i j : I) :
    tangentLinearEquiv (coordinateDerivation (R := R) (B := B) i) j =
      if i = j then 1 else 0 := by
  rw [tangentLinearEquiv_apply, algEquivSelf_coordinateDerivation_single, toAdd_ofAdd,
    Finsupp.single_apply]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- The tangent basis vector of index `i` is the differential of the corresponding
coordinate cocharacter, evaluated on the Laurent tangent vector with value one on `T`. -/
theorem tangentBasis_apply [Finite I] (i : I) :
    tangentBasis (R := R) (B := B) i =
      derivationCompLieHom
        ((BialgHom.id R A).cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1) := by
  classical
  apply (tangentLinearEquiv (R := R) (B := B) (I := I)).injective
  simp only [tangentBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  ext j
  rw [tangentLinearEquiv_apply]
  simpa only [coordinateDerivation, tangentLinearEquiv_apply, Pi.single_apply, eq_comm] using
    (tangentLinearEquiv_coordinateDerivation (R := R) (B := B) i j).symm

/-- **Some tangent vector of a split torus separates any finite set of characters** in
characteristic zero. -/
theorem _root_.Set.Finite.exists_splitTorus_derivation_injOn {K I : Type*} [Field K] [CharZero K]
    {s : Set (Multiplicative (I →₀ ℤ))} (hs : s.Finite) :
    ∃ d : Derivation K (MonoidAlgebra K (Multiplicative (I →₀ ℤ)))
        (CounitAlgebra K (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) K),
      s.InjOn fun x ↦ CounitAlgebra.algEquivSelf K
        (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) K (d (MonoidAlgebra.single x 1)) := by
  let ev (x : Multiplicative (I →₀ ℤ)) :
      Module.Dual K (Derivation K (MonoidAlgebra K (Multiplicative (I →₀ ℤ)))
        (CounitAlgebra K (MonoidAlgebra K (Multiplicative (I →₀ ℤ))) K)) :=
    { toFun d := CounitAlgebra.algEquivSelf K _ K (d (MonoidAlgebra.single x 1))
      map_add' _ _ := map_add _ _ _
      map_smul' c d := algEquivSelf_derivation_smul_apply c d _ }
  have := hs.to_subtype
  obtain ⟨d, hd⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : s × s // p.1 ≠ p.2} ↦ ev p.val.1 - ev p.val.2) fun ⟨⟨x, y⟩, hxy⟩ ↦ by
      obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp fun h ↦
        hxy (Subtype.ext (Multiplicative.toAdd.injective h))
      refine ⟨coordinateDerivation i, ?_⟩
      rw [LinearMap.sub_apply, sub_ne_zero]
      refine fun h ↦ hi (Int.cast_injective (α := K) ?_)
      exact (algEquivSelf_coordinateDerivation_single i x.val).symm.trans
        (h.trans (algEquivSelf_coordinateDerivation_single i y.val))
  refine ⟨d, fun x hx y hy hxy ↦ by_contra fun hne ↦ ?_⟩
  exact hd ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hne (congrArg Subtype.val h)⟩ (sub_eq_zero.mpr hxy)

variable {H : Type*} [CommRing H] [Bialgebra R H]

/-- A split-torus differential sends a coordinate derivation to the differential of the
corresponding cocharacter of its target. -/
private theorem derivationCompLieHom_coordinateDerivation (π : H →ₐc[R] A) (i : I) :
    derivationCompLieHom (B := B) π (coordinateDerivation (R := R) (B := B) i) =
      derivationCompLieHom (π.cocharacter (FunLike.evalAddMonoidHom (I →₀ ℤ) i).toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1) := by
  rw [coordinateDerivation, ← LieHom.comp_apply, ← derivationCompLieHom_comp,
    BialgHom.cocharacter_id_comp]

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
    refine LinearIndependent.of_comp (tangentLinearEquiv (R := R) (B := B) (I := I)).toLinearMap ?_
    convert Pi.linearIndependent_single_one I B using 1
    ext i j
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap,
      tangentLinearEquiv_coordinateDerivation, Pi.single_apply, eq_comm]
  simpa only [Function.comp_def, LieHom.coe_toLinearMap,
    derivationCompLieHom_coordinateDerivation] using
    hw.map' (derivationCompLieHom (B := B) π).toLinearMap (LinearMap.ker_eq_bot.mpr hπ)

end

end TauCeti.SplitTorus
