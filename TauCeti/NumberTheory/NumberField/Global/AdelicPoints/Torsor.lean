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
  -- The `S`-integers act on `𝒪[K_v]` through the canonical ring of integers of `K_v`.
  let e := (v.integerEquivAdicCompletionIntegers (K := K)).symm
  let φ : S.integer K →+* v.adicCompletionIntegers K :=
    (algebraMap (S.integer K) (v.adicCompletion K)).codRestrict _ fun x ↦
      (v.mem_adicCompletionIntegersSubalgebra K hvS.1).1 (Subalgebra.algebraMap_mem _ x)
  let _ : Algebra (S.integer K) 𝒪[v.adicCompletion K] := (e.toRingHom.comp φ).toAlgebra
  have : IsScalarTower (S.integer K) 𝒪[v.adicCompletion K] (v.adicCompletion K) :=
    .of_algebraMap_eq fun x ↦ (v.coe_integerEquivAdicCompletionIntegers_symm (φ x)).symm
  refine hv.false (h 𝒪[v.adicCompletion K] (v.adicCompletion K) ?_).some
  have hfv : v.valuation K (f : K) = 1 := by
    refine le_antisymm (f.property v hvS.1) ?_
    have hinv : v.valuation K (f : K)⁻¹ ≤ 1 := not_lt.1 hvS.2
    rwa [map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using hf₀)] at hinv
  obtain ⟨u, hu, huf⟩ := v.exists_isUnit_adicCompletionIntegers_of_valuation_eq_one hfv
  have hφ : φ f = u := Subtype.ext huf.symm
  exact (hφ ▸ hu).map e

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
omit [Ring.HasFiniteQuotients R] in
/-- A connected reductive group in characteristic zero has a smooth model with connected fibres
away from a finite set of places. -/
private theorem exists_smooth_connected_model :
    ∃ S : Set (HeightOneSpectrum R), S.Finite ∧ ∃ M : IntegralModel.SIntegerModel R K H S,
      Algebra.Smooth (S.integer K) M.coord ∧ ∀ p : PrimeSpectrum (S.integer K),
        ConnectedSpace (PrimeSpectrum (p.asIdeal.Fiber M.coord)) := by
  obtain ⟨T, hT⟩ := IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨M, hM⟩ := hT T subset_rfl
  refine ⟨T, T.finite_toSet, M, (M.isReductive_iff.1 hM).1, fun p ↦ ?_⟩
  rw [← M.finiteTypeCoord_obj]
  exact (M.isReductive_def.1 hM).connectedSpace_baseChange p.asIdeal.ResidueField

variable (R) in
/-- **Torsors under a connected reductive group are trivial at almost all places.** Let `K` be the
fraction field, of characteristic zero, of a Dedekind domain `R` with finite residue fields, for
instance a number field. Every torsor under a connected reductive group over `K` has a point over
`K_v` for all but finitely many places `v` of `R`. -/
theorem finite_setOf_isEmpty_algHom_adicCompletion {A : Type u} [CommRing A] [Algebra K A]
    [ComoduleAlgebra K H A] (hA : ComoduleAlgebra.IsTorsor K H K A) :
    {v : HeightOneSpectrum R | IsEmpty (A →ₐ[K] v.adicCompletion K)}.Finite := by
  obtain ⟨S, hS, M, _, hM⟩ := exists_smooth_connected_model R hH
  exact M.finite_setOf_isEmpty_algHom_adicCompletion hS hM hA

variable (R) in
/-- **Galois cohomology classes of a connected reductive group are trivial at almost all places.**
Let `K` be the fraction field, of characteristic zero, of a Dedekind domain `R` with finite residue
fields, for instance a number field, and let `G` be a connected reductive group over `K`. The
restriction of a class in `H¹(K, G)` to `H¹(K_v, G)` is trivial for all but finitely many places `v`
of `R`. -/
theorem finite_setOf_baseChange_adicCompletion_ne_one (x : GaloisH1 K H) :
    {v : HeightOneSpectrum R | GaloisH1.baseChange K H (v.adicCompletion K) x ≠ 1}.Finite := by
  obtain ⟨S, hS, M, _, hM⟩ := exists_smooth_connected_model R hH
  exact M.finite_setOf_baseChange_adicCompletion_ne_one hS hM x

end reductiveCommHopfAlgProperty

end TauCeti
