/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Algebra.BrauerGroup.Basic
public import TauCeti.RingTheory.MilnorK.Basic
import Mathlib.FieldTheory.KummerExtension
import TauCeti.Algebra.BrauerGroup.Index
import TauCeti.Algebra.CrossedProduct.Cyclic.Norm
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.FieldTheory.MilnorK.Brauer
import TauCeti.FieldTheory.MilnorK.FinitelyGenerated
import TauCeti.FieldTheory.MilnorK.Hilbert90
import TauCeti.FieldTheory.PrimeToClosure
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
import TauCeti.RingTheory.MilnorK.Divisible

/-!
# `K₂` and the Brauer group of fields whose finite extensions have `p`-power degree

Let `p` be a prime number and `F` a field in which `p` is invertible, all of whose finite extensions
have degree a power of `p`. Every field has an algebraic extension that satisfies the condition on
degrees, a prime-to-`p` closure
(`TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`), and `p` is invertible in
it if the characteristic is not `p`. This file proves that `K₂(F)` is `p`-divisible if and only if
the Brauer group of `F` is trivial, and that divisibility passes to all algebraic extensions of `F`.

Such a field `F` contains the `p`-th roots of unity
(`TauCeti.exists_isPrimitiveRoot_of_forall_finrank_eq_pow`), so its extensions of degree `p` that
are normal are the `F(ᵖ√b)`. The two properties are compared through the norms from these
extensions.

* If `K₂(F)` is `p`-divisible, every unit of `F` is a norm from `F(ᵖ√b)`
  (`IsPrimitiveRoot.normGroup_eq_top_of_surjective_nsmul`).
* When the norm from a cyclic extension `M / F` of degree `p` is onto, Hilbert's Theorem 90 for
  `K₂` holds for `M / F`, and it follows that `K₂(M)` is again `p`-divisible
  (`Nat.Prime.surjective_finrank_nsmul_degree_of_normUnits_surjective`). Moreover
  `Br(F) → Br(M)` is injective (`TauCeti.BrauerGroup.baseChange_injective_iff_normGroup_eq_top`).
* Every finite extension of `F` is a tower of normal extensions of degree `p`. So `K₂(E)` is
  `p`-divisible for every finite `E / F`, and a Brauer class of `F` that is split by `E` is trivial.
  Divisibility passes on to every algebraic extension, whose Milnor K-groups are the unions of the
  images of those of its finite subextensions.
* Conversely, if `Br(F) = 0` then `b` is a norm from `F(ᵖ√a)`, and `{a, b}` is divisible by `p` by
  the projection formula
  (`IsPrimitiveRoot.surjective_nsmul_degree_two_of_forall_nsmul_eq_zero_imp_eq_zero`).

If `p` is not prime, the condition on the degrees says that `F` is algebraically closed, and the
statements remain true.

## Main results

* `TauCeti.MilnorK.surjective_nsmul_degree_two_of_isAlgebraic`: over `F` as above, if `K₂(F)` is
  `p`-divisible, so is `K₂(E)` for every algebraic extension `E / F`.
* `TauCeti.MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup`: over `F` as above,
  `K₂(F)` is `p`-divisible if and only if `Br(F) = 0`.

## References

* A. S. Merkurjev, A. A. Suslin, *K-cohomology of Severi–Brauer varieties and the norm residue
  homomorphism*, Math. USSR Izvestiya 21 (1983), 307–340.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), Chapter 8.
-/

public section

open IntermediateField Module Polynomial TauCeti.ClassFieldTheory

universe u

namespace TauCeti

variable {F : Type u} [Field F]

variable {p : ℕ}
  (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)

include hF

/-- **The step of the induction on the degree.** If `K₂(F)` is `p`-divisible, every nontrivial
finite extension `E / F` contains a nontrivial cyclic extension `M / F` whose norm is onto and for
which `K₂(M)` is again `p`-divisible. The degree of `E / M` is less than that of `E / F`. -/
private theorem exists_cyclic_normGroup_eq_top (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : MilnorK.degree F 2 ↦ p • x)
    {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E] (h : finrank F E ≠ 1) :
    ∃ M : IntermediateField F E, finrank M E < finrank F E ∧ IsGalois F M ∧
      IsCyclic Gal(M/F) ∧ normGroup F M = ⊤ ∧
      Function.Surjective fun x : MilnorK.degree M 2 ↦ p • x := by
  have hp := prime_of_forall_finrank_eq_pow hF h
  obtain ⟨M, _, hM⟩ := exists_normal_finrank_eq_of_forall_finrank_eq_pow hF h
  have : Algebra.IsSeparable F M :=
    Algebra.isSeparable_of_cast_finrank_ne_zero (by rw [hM]; exact hpF.ne_zero)
  have : IsGalois F M := {}
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpM : (finrank F M).Prime := hM ▸ hp
  have : IsCyclic Gal(M/F) := isCyclic_aut_of_prime_finrank hpM
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_forall_finrank_eq_pow hF hpF
  -- `M` is generated by a `p`-th root of some `b ∈ Fˣ`
  obtain ⟨s, ⟨b, hb⟩, hs⟩ := exists_root_adjoin_eq_top_of_isCyclic F M
    ⟨ζ, (mem_primitiveRoots finrank_pos).2 (hM ▸ hζ)⟩
  have hb0 : b ≠ 0 := ne_zero_of_irreducible_X_pow_sub_C' hpM.ne_one
    (irreducible_X_pow_sub_C_of_root_adjoin_eq_top hb.symm hs)
  rw [hM] at hb
  have hN : normGroup F M = ⊤ :=
    hζ.normGroup_eq_top_of_surjective_nsmul hK (b := Units.mk0 b hb0) hb.symm hs
  refine ⟨M, ?_, inferInstance, inferInstance, hN, ?_⟩
  · rw [← finrank_mul_finrank F M E, hM]
    exact lt_mul_of_one_lt_left finrank_pos hp.one_lt
  · have := hpM.surjective_finrank_nsmul_degree_of_normUnits_surjective
      (fun f hf ↦ .of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow
        (fun _ ↦ exists_natDegree_eq_pow_of_forall_finrank_eq_pow hF) (hM ▸ hf))
      (normGroup_eq_top_iff.1 hN) (hM.symm ▸ hK)
    rwa [hM] at this

/-- The finite case of `MilnorK.surjective_nsmul_degree_two_of_isAlgebraic`, by induction on the
degree. -/
private theorem MilnorK.surjective_nsmul_degree_two_of_finiteDimensional (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : degree F 2 ↦ p • x)
    (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] :
    Function.Surjective fun x : degree E 2 ↦ p • x := by
  induction hd : finrank F E using Nat.strong_induction_on generalizing F with
  | _ d ih =>
    subst hd
    by_cases h : finrank F E = 1
    · -- `E` is isomorphic to `F`
      exact surjective_nsmul_degree_of_comp_eq_id (RingEquiv.comp_symm <|
        RingEquiv.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)) hK
    · obtain ⟨M, hlt, -, -, -, hKM⟩ := exists_cyclic_normGroup_eq_top hF hpF hK h
      exact ih _ hlt (exists_finrank_eq_pow_of_forall_finrank_eq_pow hF)
        (by simpa using hpF.map (algebraMap F M)) hKM rfl

/-- **Divisibility of `K₂` passes to algebraic extensions.** Let `p` be invertible in `F`, and
suppose that every finite extension of `F` has degree a power of `p`. If `K₂(F)` is `p`-divisible,
then so is `K₂(E)` for every algebraic extension `E / F`. -/
theorem MilnorK.surjective_nsmul_degree_two_of_isAlgebraic (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : degree F 2 ↦ p • x)
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] :
    Function.Surjective fun x : degree E 2 ↦ p • x := by
  -- `E` is isomorphic to a subextension of the algebraic closure, in the universe of `F`
  let φ : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let e : E ≃ₐ[F] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have : Algebra.IsAlgebraic F φ.fieldRange := e.isAlgebraic
  refine surjective_nsmul_degree_of_comp_eq_id (RingEquiv.symm_comp e.toRingEquiv) fun x ↦ ?_
  -- the class `x` comes from a finite subextension `N`, where it can be divided
  obtain ⟨N, _, y, hy, hyx⟩ := exists_finiteDimensional_map_algebraMap_eq F x.property
  obtain ⟨z, hz⟩ := surjective_nsmul_degree_two_of_finiteDimensional hF hpF hK N ⟨y, hy⟩
  refine ⟨degreeMap (algebraMap N φ.fieldRange) 2 z, ?_⟩
  dsimp only at hz ⊢
  rw [← map_nsmul, hz]
  exact Subtype.ext (by rw [coe_degreeMap, hyx])

/-- A Brauer class of `F` split by a finite extension is trivial, if `K₂(F)` is `p`-divisible. -/
private theorem eq_one_of_baseChange_eq_one (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : MilnorK.degree F 2 ↦ p • x)
    {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E] {x : BrauerGroup.{u, u} F}
    (hx : BrauerGroup.baseChange F E x = 1) : x = 1 := by
  induction hd : finrank F E using Nat.strong_induction_on generalizing F with
  | _ d ih =>
    subst hd
    by_cases h : finrank F E = 1
    · exact BrauerGroup.index_eq_one_iff.1 <|
        Nat.dvd_one.1 (h ▸ BrauerGroup.index_dvd_finrank_of_baseChange_eq_one hx)
    · obtain ⟨M, hlt, _, _, hN, hKM⟩ := exists_cyclic_normGroup_eq_top hF hpF hK h
      refine (injective_iff_map_eq_one _).1
        (BrauerGroup.baseChange_injective_iff_normGroup_eq_top.2 hN) x ?_
      refine ih _ hlt (exists_finrank_eq_pow_of_forall_finrank_eq_pow hF)
        (by simpa using hpF.map (algebraMap F M)) hKM ?_ rfl
      rw [← MonoidHom.comp_apply, BrauerGroup.baseChange_comp, hx]

/-- **`K₂(F)` is `p`-divisible if and only if the Brauer group of `F` is trivial**, for a field `F`
in which `p` is invertible and all of whose finite extensions have degree a power of `p`. -/
theorem MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup (hpF : IsUnit (p : F)) :
    (Function.Surjective fun x : degree F 2 ↦ p • x) ↔ Subsingleton (BrauerGroup.{u, u} F) := by
  refine ⟨fun hK ↦ subsingleton_of_forall_eq 1 fun x ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨E, _, _, _, -, -, hx⟩ := BrauerGroup.exists_finrank_eq_index_and_baseChange_eq_one x
    exact eq_one_of_baseChange_eq_one hF hpF hK hx
  · have : NeZero p := ⟨by rintro rfl; simp at hpF⟩
    have := (brauerGroupEquivBr F).symm.toEquiv.subsingleton
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_forall_finrank_eq_pow hF hpF
    exact hζ.surjective_nsmul_degree_two_of_forall_nsmul_eq_zero_imp_eq_zero fun _ _ ↦
      Subsingleton.elim _ _

end TauCeti
