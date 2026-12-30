/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.RegularComodule
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.CentralPoint

/-!
# The unit group of a division algebra is anisotropic modulo its centre

Let `D` be a finite-dimensional division algebra over a field `R`, of any characteristic, and let
`G = GL₁(D)` be its affine group of units. We show that every split torus of `G`, and more generally
every homomorphism from a diagonalizable group to `G`, is central: `G` is anisotropic modulo its
centre.

The proofs use only that `D` has no zero divisors and is finite free as a module over `R`, and `R`
may be any commutative ring. So the results also apply to an order in a division algebra that is
free over its base ring.

Let `D(X) → G` be a homomorphism from a diagonalizable group, and decompose the left regular
representation of `G` on `D` into weight spaces for `D(X)`. Right multiplications by elements of `D`
commute with `G`, so each weight space is a right ideal of `D`
(`TauCeti.UnitGroup.mul_mem_weightSpace`). If `a` and `b` are nonzero elements of `D`, then some
multiple `b * c` is a nonzero scalar multiple of `a`. So any two nonzero weight spaces meet, and
there is only one weight (`TauCeti.UnitGroup.exists_weightSpace_eq_top`). Hence `D(X)` acts by
scalars, and it is central because the representation is faithful.

In particular every cocharacter `λ` of `G` is of the form `t ↦ tⁿ`, so its dynamic parabolic
subgroup `P(λ)` and its dynamic Levi subgroup `Z(λ)` are both the whole of `G`. By the theorem of
Borel and Tits the parabolic subgroups of a connected reductive group over a field are the groups
`P(λ)`, and their Levi subgroups are the groups `Z(λ)`; so when `R` is a field and `G` is reductive,
`G` has no proper Levi subgroup over `R`.

## Main results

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

section Weight

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

attribute [local instance] regularComodule

/-- The weight spaces of the left regular representation of the unit group of `A` are right ideals
of `A`. -/
theorem mul_mem_weightSpace {X : Type*} {π : coordinateHopfAlgebra R A →ₗc[R] MonoidAlgebra R X}
    {x : X} {a : A} (ha : a ∈ DiagonalizableGroup.weightSpace A π x) (b : A) :
    a * b ∈ DiagonalizableGroup.weightSpace A π x := by
  simpa only [mulRightHom_apply] using
    DiagonalizableGroup.map_mem_weightSpace π (mulRightHom R b) ha

end Weight

variable {R D : Type u} [CommRing R] [Ring D] [IsDomain D] [Algebra R D] [Module.Finite R D]
  [Module.Free R D]

section Weight

attribute [local instance] regularComodule

/-- **A diagonalizable group acts on a division algebra through one character.** For a homomorphism
from a diagonalizable group to the unit group of `D`, one weight space of the left regular
representation is all of `D`. -/
theorem exists_weightSpace_eq_top {X : Type*}
    (π : coordinateHopfAlgebra R D →ₗc[R] MonoidAlgebra R X) :
    ∃ x, DiagonalizableGroup.weightSpace D π x = ⊤ := by
  have hinj := FaithfulSMul.algebraMap_injective R D
  have : Nontrivial R := Module.nontrivial R D
  obtain ⟨x, hx⟩ := DiagonalizableGroup.exists_weightSpace_ne_bot D π
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  let := Classical.decEq X
  have h := DiagonalizableGroup.isInternal_weightSpace D π
  refine ⟨x, eq_top_iff.mpr (h.submodule_iSup_eq_top.ge.trans (iSup_le fun y ↦ ?_))⟩
  by_cases hxy : x = y
  · rw [hxy]
  -- Two nonzero elements of `D` have a common nonzero right multiple up to a scalar.
  intro b hb
  by_contra hb'
  have hb0 : b ≠ 0 := fun hb0 ↦ hb' (hb0 ▸ zero_mem _)
  obtain ⟨c, d, hd, hcd⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a hb0
  have hmem : d • a ∈ DiagonalizableGroup.weightSpace D π y := hcd ▸ mul_mem_weightSpace hb c
  have h0 := Submodule.disjoint_def.mp (h.submodule_iSupIndep.pairwiseDisjoint hxy) _
    (Submodule.smul_mem _ d ha) hmem
  rw [Algebra.smul_def, mul_eq_zero, or_iff_left ha0, map_eq_zero_iff _ hinj] at h0
  exact hd h0

/-- A cocharacter of the unit group of a division algebra `D` has only one weight on the left
regular representation. -/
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
  exact HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul (isFaithful_regularComodule R D)
    fun v ↦ (DiagonalizableGroup.mem_weightSpace_iff_endOfPoint _ _ _ v).mp
      (hx ▸ Submodule.mem_top)

/-- Every cocharacter of the unit group of a division algebra is central. -/
theorem isCentralPoint_of_cocharacter (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  obtain ⟨n, hn⟩ := exists_cocharacterWeightSpace_eq_top l
  exact HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul (isFaithful_regularComodule R D)
    fun v ↦ l.mem_cocharacterWeightSpace_iff_endOfPoint.mp (hn ▸ Submodule.mem_top)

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
  rw [endOfPoint_regularComodule, ← Algebra.TensorProduct.one_def, mul_one, one_mul] at h
  rw [Cocharacter.pointsHom_apply]
  simpa using h

end Weight

/-- **The unit group of a division algebra is its only dynamic Levi subgroup**: for every
cocharacter `λ`, the centralizer `Z(λ)` is the whole group. -/
theorem leviDefiningHopfIdeal_eq_bot (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    Cocharacter.leviDefiningHopfIdeal l = ⊥ :=
  l.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint.mpr (isCentralPoint_of_cocharacter l)

/-- **The unit group of a division algebra is its only dynamic parabolic subgroup**: for every
cocharacter `λ`, the subgroup `P(λ)` is the whole group. -/
theorem parabolicDefiningHopfIdeal_eq_bot
    (l : coordinateHopfAlgebra R D →ₐc[R] LaurentPolynomial R) :
    Cocharacter.parabolicDefiningHopfIdeal l = ⊥ :=
  le_bot_iff.mp <| (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l).trans_eq
    (leviDefiningHopfIdeal_eq_bot l)

end TauCeti.UnitGroup
