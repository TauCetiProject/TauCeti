/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.EndIndecomposable
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Indecomposable

/-!
# The unit group of a division algebra is anisotropic modulo its centre

Let `D` be a finite-dimensional division algebra over a field `R`, of any characteristic, and let
`G = GL₁(D)` be its affine group of units. We show that every split torus of `G`, and more generally
every homomorphism from a diagonalizable group to `G`, is central: `G` is anisotropic modulo its
centre.

The proofs use only that `D` has no zero divisors and is finite free as a module over `R`, and `R`
may be any commutative ring. So the results also apply to an order in a division algebra that is
free over its base ring.

Right multiplications by elements of `D` are endomorphisms of the standard representation of `G` on
`D`, so a submodule which is stable under all endomorphisms is a right ideal of `D`. If `a` and `b`
are nonzero elements of `D`, then some multiple `b * c` is a nonzero scalar multiple of `a`. So any
two nonzero right ideals meet, and `D` is not the direct sum of two of them
(`TauCeti.UnitGroup.isEndIndecomposable_standardComodule`). Hence every homomorphism `D(X) → G` from
a diagonalizable group has only one weight on `D` (`TauCeti.UnitGroup.exists_weightSpace_eq_top`).
So `D(X)` acts by scalars, and it is central because the representation is faithful.

In particular every cocharacter `λ` of `G` is of the form `t ↦ tⁿ`, so its dynamic parabolic
subgroup `P(λ)` and its dynamic Levi subgroup `Z(λ)` are both the whole of `G`. By the theorem of
Borel and Tits the parabolic subgroups of a connected reductive group over a field are the groups
`P(λ)`, and their Levi subgroups are the groups `Z(λ)`; so when `R` is a field and `G` is reductive,
`G` has no proper Levi subgroup over `R`.

## Main results

* `TauCeti.UnitGroup.isEndIndecomposable_standardComodule`: `D` is not the direct sum of two nonzero
  submodules which are stable under all endomorphisms of the standard representation.
* `TauCeti.UnitGroup.exists_weightSpace_eq_top`: a diagonalizable group acts on `D` through one
  character.
* `TauCeti.UnitGroup.isCentralPoint_of_bialgHom`: every homomorphism from a diagonalizable group to
  `GL₁(D)` is central.
* `TauCeti.UnitGroup.exists_pointsMulEquiv_pointsHom_eq`: every cocharacter of `GL₁(D)` is
  `t ↦ tⁿ`.
* `TauCeti.UnitGroup.leviDefiningHopfIdeal_eq_bot`,
  `TauCeti.UnitGroup.parabolicDefiningHopfIdeal_eq_bot`: `Z(λ) = P(λ) = GL₁(D)` for every
  cocharacter `λ`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§20–21 and §23.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13 and §25.a.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

variable {R D : Type u} [CommRing R] [Ring D] [IsDomain D] [Algebra R D] [Module.Finite R D]
  [Module.Free R D]

section Weight

attribute [local instance] standardComodule

variable (R D) in
/-- **The standard representation of the unit group of a division algebra is indecomposable under
its endomorphisms**, because any two nonzero right ideals of `D` meet. -/
theorem isEndIndecomposable_standardComodule :
    Comodule.IsEndIndecomposable R (coordinateHopfAlgebra R D) D := by
  have hinj := FaithfulSMul.algebraMap_injective R D
  have : Nontrivial R := Module.nontrivial R D
  refine Comodule.isEndIndecomposable_iff.2 fun W W' hWW' _ hW' ↦
    or_iff_not_imp_left.2 fun hne ↦ ?_
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  suffices W' = ⊥ from eq_top_of_isCompl_bot (this ▸ hWW')
  refine (Submodule.eq_bot_iff _).2 fun b hb ↦ by_contra fun hb0 ↦ ?_
  -- Two nonzero elements of `D` have a common nonzero right multiple up to a scalar.
  obtain ⟨c, d, hd, hcd⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a hb0
  have hda : d • a ≠ 0 := by
    rw [Algebra.smul_def]
    exact mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hd) ha0
  have hbc : b * c ∈ W' := by simpa using hW' (mulRightHom R c) hb
  exact hda (Submodule.disjoint_def.1 hWW'.disjoint _ (W.smul_mem d ha) (hcd ▸ hbc))

/-- **A diagonalizable group acts on a division algebra through one character.** For a homomorphism
from a diagonalizable group to the unit group of `D`, one weight space of the standard
representation is all of `D`. -/
theorem exists_weightSpace_eq_top {X : Type*}
    (π : coordinateHopfAlgebra R D →ₗc[R] MonoidAlgebra R X) :
    ∃ x, DiagonalizableGroup.weightSpace D π x = ⊤ :=
  have : Nonempty X := (DiagonalizableGroup.exists_weightSpace_ne_bot D π).nonempty
  (isEndIndecomposable_standardComodule R D).exists_weightSpace_eq_top π

/-- A cocharacter of the unit group of a division algebra `D` has only one weight on the standard
representation. -/
theorem exists_cocharacterWeightSpace_eq_top
    (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    ∃ n : ℤ, l.cocharacterWeightSpace D n = ⊤ := by
  obtain ⟨n, hn⟩ := exists_weightSpace_eq_top
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
  exact ⟨n.toAdd, by rw [BialgHom.cocharacterWeightSpace_def, ofAdd_toAdd, hn]⟩

/-- **The unit group of a division algebra is anisotropic modulo its centre.** Every homomorphism
from a diagonalizable group, for instance a split torus, to the unit group of `D` is central. -/
theorem isCentralPoint_of_bialgHom {X : Type*} [CommMonoid X]
    (π : coordinateHopfAlgebra R D →ₐc[R] MonoidAlgebra R X) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  obtain ⟨x, hx⟩ := exists_weightSpace_eq_top π.toCoalgHom
  exact (isFaithful_standardComodule R D).isCentralPoint_of_weightSpace_eq_top hx

/-- **Every cocharacter of the unit group of a division algebra is `t ↦ tⁿ`** for some integer
`n`, where the unit `t` of a commutative algebra `S` is regarded as the scalar `1 ⊗ t` of
`D ⊗[R] S`. -/
theorem exists_pointsMulEquiv_pointsHom_eq
    (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    ∃ n : ℤ, ∀ (S : Type u) [CommRing S] [Algebra R S] (t : Sˣ),
      (pointsMulEquiv R D S (Cocharacter.pointsHom S l t) : D ⊗[R] S) = 1 ⊗ₜ[R] ↑(t ^ n) := by
  obtain ⟨n, hn⟩ := exists_cocharacterWeightSpace_eq_top l
  refine ⟨n, fun S _ _ t ↦ (Algebra.TensorProduct.comm R D S).injective ?_⟩
  -- Compare the actions of the point `l(t)` on `1`.
  have h := l.endOfPoint_tmul_of_mem_cocharacterWeightSpace (laurentEval (R := R) t) 1
    (hn ▸ Submodule.mem_top : (1 : D) ∈ l.cocharacterWeightSpace D n)
  rw [endOfPoint_standardComodule, ← Algebra.TensorProduct.one_def, mul_one, one_mul] at h
  rw [Cocharacter.pointsHom_apply]
  simpa using h

end Weight

/-- **The unit group of a division algebra is its only dynamic Levi subgroup**: for every
cocharacter `λ`, the centralizer `Z(λ)` is the whole group. -/
theorem leviDefiningHopfIdeal_eq_bot (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    Cocharacter.leviDefiningHopfIdeal l = ⊥ :=
  l.leviDefiningHopfIdeal_eq_centralizerHopfIdeal.trans <|
    (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint _).mpr (isCentralPoint_of_bialgHom _)

/-- Every cocharacter of the unit group of a division algebra is central. -/
theorem isCentralPoint_of_cocharacter (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) :=
  l.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint.mp (leviDefiningHopfIdeal_eq_bot l)

/-- **The unit group of a division algebra is its only dynamic parabolic subgroup**: for every
cocharacter `λ`, the subgroup `P(λ)` is the whole group. -/
theorem parabolicDefiningHopfIdeal_eq_bot
    (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    Cocharacter.parabolicDefiningHopfIdeal l = ⊥ :=
  le_bot_iff.mp <| (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l).trans_eq
    (leviDefiningHopfIdeal_eq_bot l)

end TauCeti.UnitGroup
