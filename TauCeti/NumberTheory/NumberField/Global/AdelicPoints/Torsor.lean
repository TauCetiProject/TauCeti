/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Torsor
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torsor.SpreadingOut
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Torsors under reductive groups are trivial at almost all places

Let `R` be a Dedekind domain with finite residue fields and fraction field `K`, for instance the
ring of integers of a number field, and let `G = Spec H` be an affine group over `K`. This file
shows that if `G` is a connected reductive group and `K` has characteristic zero, then every torsor
under `G` over `K` has a point over the completion `K_v` for all but finitely many places `v` of
`R`. Equivalently, the restriction of a class in `H¹(K, G)` to `H¹(K_v, G)` is trivial for all but
finitely many `v`.

The group `G` has a smooth model `𝓗` with connected fibres over the `S`-integers, for a finite set
`S` of places. After enlarging `S`, the torsor extends to a torsor under `𝓗`. Its reduction at a
place `v ∉ S` has a point over the residue field by Lang's theorem, and this point lifts to `𝒪_v` by
Hensel's lemma.

Connectedness of the fibres cannot be omitted. The torsor `x² = a` under `μ₂` over `ℚ` has no point
over `ℚ_p` for infinitely many `p` when `a` is not a square.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.finite_setOf_isEmpty_algHom_adicCompletion` and
  `TauCeti.IntegralModel.SIntegerModel.finite_setOf_baseChange_adicCompletion_ne_one`: the
  statements for torsors and for classes in Galois cohomology, for a group with a smooth model with
  connected fibres away from finitely many places. Here `K` may have positive characteristic.
* `TauCeti.reductiveCommHopfAlgProperty.finite_setOf_isEmpty_algHom_adicCompletion`: torsors under
  a connected reductive group in characteristic zero.
* `TauCeti.reductiveCommHopfAlgProperty.finite_setOf_baseChange_adicCompletion_ne_one`: classes in
  Galois cohomology of a connected reductive group in characteristic zero.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), Chapter 6.
-/

public section

open IsDedekindDomain TensorProduct ValuativeRel

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] {K : Type u}
  [Field K] [Algebra R K] [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

namespace IntegralModel.SIntegerModel

variable {S : Set (HeightOneSpectrum R)}

/-- **Torsors are trivial at almost all places.** Suppose that `G = Spec H` has an integral model
away from a finite set `S` of places which is smooth with connected fibres. Then every torsor under
`G` over `K` has a point over `K_v` for all but finitely many places `v`. -/
theorem finite_setOf_isEmpty_algHom_adicCompletion (M : SIntegerModel R K H S) (hS : S.Finite)
    [Algebra.Smooth (S.integer K) M.coord]
    (hM : ∀ p : PrimeSpectrum (S.integer K),
      ConnectedSpace (PrimeSpectrum (p.asIdeal.Fiber M.coord)))
    {A : Type u} [CommRing A] [Algebra K A] [ComoduleAlgebra K H A]
    (hA : ComoduleAlgebra.IsTorsor K H K A) :
    {v : HeightOneSpectrum R | IsEmpty (A →ₐ[K] v.adicCompletion K)}.Finite := by
  obtain ⟨f, hf, h⟩ := hA.exists_mem_forall_nonempty_algHom (nonZeroDivisors (S.integer K))
    M.genericFiberEquiv hM
  have hf₀ : (f : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hf
  -- Away from `S` and the places dividing `f`, the element `f` is a unit in the henselian `𝒪_v`.
  refine (hS.union (HeightOneSpectrum.Support.finite R (f : K)⁻¹)).subset fun v hv ↦ ?_
  by_contra hvS
  rw [Set.mem_union, not_or] at hvS
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hmem (x : K) (hx : v.valuation K x ≤ 1) :
      algebraMap K (v.adicCompletion K) x ∈ 𝒪[v.adicCompletion K] := by
    rw [v.integer_eq_adicCompletionIntegers]
    exact (v.algebraMap_mem_adicCompletionIntegers_iff x).2 hx
  let φ : S.integer K →+* 𝒪[v.adicCompletion K] :=
    (algebraMap (S.integer K) (v.adicCompletion K)).codRestrict _
      fun x ↦ hmem x (x.property v hvS.1)
  let _ : Algebra (S.integer K) 𝒪[v.adicCompletion K] := φ.toAlgebra
  have : IsScalarTower (S.integer K) 𝒪[v.adicCompletion K] (v.adicCompletion K) :=
    .of_algebraMap_eq fun _ ↦ rfl
  refine hv.false (h 𝒪[v.adicCompletion K] (v.adicCompletion K) ?_).some
  have hinv : algebraMap K (v.adicCompletion K) f * algebraMap K _ (f : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hf₀, map_one]
  exact .of_mul_eq_one ⟨algebraMap K _ (f : K)⁻¹, hmem _ (not_lt.1 hvS.2)⟩ (Subtype.ext hinv)

/-- **Galois cohomology classes are trivial at almost all places.** Suppose that `G = Spec H` has an
integral model away from a finite set `S` of places which is smooth with connected fibres. Then the
restriction of a class in `H¹(K, G)` to `H¹(K_v, G)` is trivial for all but finitely many places
`v`. -/
theorem finite_setOf_baseChange_adicCompletion_ne_one (M : SIntegerModel R K H S) (hS : S.Finite)
    [Algebra.Smooth (S.integer K) M.coord]
    (hM : ∀ p : PrimeSpectrum (S.integer K),
      ConnectedSpace (PrimeSpectrum (p.asIdeal.Fiber M.coord))) (x : GaloisH1 K H) :
    {v : HeightOneSpectrum R | GaloisH1.baseChange K H (v.adicCompletion K) x ≠ 1}.Finite := by
  induction x using NonabelianH1.induction_on with | _ c
  simp only [ne_eq, GaloisH1.baseChange_mk_eq_one_iff, not_nonempty_iff]
  exact M.finite_setOf_isEmpty_algHom_adicCompletion hS hM c.isTorsor_torsorAlgebra

end IntegralModel.SIntegerModel

namespace reductiveCommHopfAlgProperty

variable [CharZero K] [Algebra.FiniteType K H]
  (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
include hH

variable (R) in
/-- **Torsors under a connected reductive group are trivial at almost all places.** Let `K` be the
fraction field, of characteristic zero, of a Dedekind domain `R` with finite residue fields, for
instance a number field. Every torsor under a connected reductive group over `K` has a point over
`K_v` for all but finitely many places `v` of `R`. -/
theorem finite_setOf_isEmpty_algHom_adicCompletion {A : Type u} [CommRing A] [Algebra K A]
    [ComoduleAlgebra K H A] (hA : ComoduleAlgebra.IsTorsor K H K A) :
    {v : HeightOneSpectrum R | IsEmpty (A →ₐ[K] v.adicCompletion K)}.Finite := by
  obtain ⟨T, hT⟩ := IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨M, hM⟩ := hT T subset_rfl
  have := (M.isReductive_iff.1 hM).1
  exact M.finite_setOf_isEmpty_algHom_adicCompletion T.finite_toSet
    hM.connectedSpace_primeSpectrum_fiber hA

variable (R) in
/-- **Galois cohomology classes of a connected reductive group are trivial at almost all places.**
Let `K` be the fraction field, of characteristic zero, of a Dedekind domain `R` with finite residue
fields, for instance a number field, and let `G` be a connected reductive group over `K`. The
restriction of a class in `H¹(K, G)` to `H¹(K_v, G)` is trivial for all but finitely many places `v`
of `R`. -/
theorem finite_setOf_baseChange_adicCompletion_ne_one (x : GaloisH1 K H) :
    {v : HeightOneSpectrum R | GaloisH1.baseChange K H (v.adicCompletion K) x ≠ 1}.Finite := by
  obtain ⟨T, hT⟩ := IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨M, hM⟩ := hT T subset_rfl
  have := (M.isReductive_iff.1 hM).1
  exact M.finite_setOf_baseChange_adicCompletion_ne_one T.finite_toSet
    hM.connectedSpace_primeSpectrum_fiber x

end reductiveCommHopfAlgProperty

end TauCeti
