/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
import TauCeti.RepresentationTheory.GKModule.CommutingAction.SphericalCharacter
import TauCeti.RepresentationTheory.HeckeAlgebra.Comap
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Spherical characters at almost all finite places

Let `R` be a Dedekind domain with fraction field `F` whose completed local rings `𝒪_v` are compact,
for instance the ring of integers of a number field, and let `G` be an affine group of finite type
over `F`. Let `N` be a `(𝔤, K)`-module over an algebraically closed field `k` of characteristic zero
with a commuting action of the group `G(𝔸_f)` of finite adelic points, irreducible and admissible
for the three actions together. An irreducible automorphic representation of `G` is of this form.

Suppose that for almost all finite places `v` the Hecke algebra of `G(F_v)` with respect to the
integral points of a model of `G` is commutative. Then at almost all `v` this algebra acts on the
vectors of `N` fixed by the integral points, which are not all zero, through a unique character. For
`G = GL_n` the Hecke algebras are commutative by Gelfand's trick, and the hypothesis is not needed.

These characters are the unramified local data of an automorphic representation. They are found here
without splitting off an archimedean factor of `N` or decomposing `N` as a tensor product.

## Main results

The following are in the namespace `TauCeti.GKModule.CommutingAction`.

* `IsIrreducible.eventually_existsUnique_hasSphericalCharacter_level`:
  the characters for an affine group with an integral model.
* `IsIrreducible.eventually_existsUnique_hasSphericalCharacter_generalLinearGroup`:
  the characters for `GL_n`.

The commutativity of the Hecke algebras of `GL_n`, in terms of the standard model, is
`TauCeti.IntegralModel.SIntegerModel.isMulCommutative_level_generalLinear`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
* A. Borel, *Automorphic L-functions*, in the same volume, Part 2, 27–61.
-/

public section

open Filter IsDedekindDomain Representation TauCeti.AdelicPoints TauCeti.IntegralModel Topology
open scoped RestrictedProduct

universe u

/-- **The unramified Hecke algebras of `GL_n` are commutative.** At a place `v ∉ S`, the algebra of
Hecke functions of `GL_n(F_v)` with respect to the integral points of the standard model of `GL_n`
over the `S`-integers is commutative. -/
theorem TauCeti.IntegralModel.SIntegerModel.isMulCommutative_level_generalLinear {R : Type*}
    [CommRing R] [IsDedekindDomain R] {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {n : ℕ} {S : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R} (hv : v ∉ S) (A : Type*)
    [CommSemiring A] :
    IsMulCommutative (((generalLinear F n S).level v).HeckeFunctionAlgebra A) := by
  refine (Subgroup.HeckeFunctionAlgebra.isMulCommutative_iff_of_comap_eq A
    (φ := (GeneralLinear.pointsMulEquiv (R := F) (A := v.adicCompletion F) n).toMonoidHom)
    (K := (Matrix.GeneralLinearGroup.map (n := Fin n) (v.adicCompletionIntegers F).subtype).range)
    (GeneralLinear.pointsMulEquiv n).surjective (Subgroup.ext fun g ↦ ?_)).2 ?_
  · rw [level_of_notMem _ hv]
    exact (mem_localPoints_generalLinear_iff hv).symm
  · rw [← ValuationSubring.map_algebraMap_eq_map_subtype]
    exact ⟨⟨mul_comm⟩⟩

namespace TauCeti.GKModule.CommutingAction

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type u} [Field F] [Algebra R F]
  [IsFractionRing R F] [DecidableEq (HeightOneSpectrum R)]
  [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers F)]
  {k 𝔤 K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {N : GKModule Ad V}

/-- **Spherical characters exist at almost all finite places.** Let the completed local rings `𝒪_v`
be compact and let `k` be algebraically closed of characteristic zero. Let `G = Spec H` be an affine
group of finite type over `F` with an integral model `M` away from a finite set `S` of places, and
let `N` be irreducible and admissible for the joint action of `𝔤`, `K` and `G(𝔸_f)`. If the Hecke
algebra of `(G(F_v), M.level v)` is commutative for almost all `v`, then for almost all `v` it acts
on the vectors of `N` fixed by `M.level v`, which are not all zero, through a unique character.

An element of `G(F_v)` acts as the finite adelic point with trivial components away from `v`; see
`TauCeti.IntegralModel.SIntegerModel.restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff`. -/
theorem IsIrreducible.eventually_existsUnique_hasSphericalCharacter_level
    {H : Type u} [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H]
    {A : CommutingAction N (FiniteAdelicPoints R F H)} (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R F H S)
    (hS : S.Finite)
    (hcomm : ∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra k)) :
    ∀ᶠ v in cofinite, ∃! χ : (M.level v).HeckeFunctionAlgebra k →ₐ[k] k,
      (A.comp (((M.restrictedProductContinuousMulEquiv hS).symm :
        (Πʳ v, [LocalPoints R F H v, M.level v]) →* FiniteAdelicPoints R F H).comp
          (RestrictedProduct.mulSingleMonoidHom M.level v))).ρ.HasSphericalCharacter
            (M.level v) χ := by
  obtain ⟨M'⟩ := SIntegerModel.nonempty (R := R) (K := F) (H := H) ∅
  have hc : ∀ᶠ v in cofinite, CompactSpace (M.level v) := hS.eventually_cofinite_notMem.mono
    fun v hv ↦ isCompact_iff_compactSpace.1 (M.isCompact_level v hv)
  exact hA.eventually_existsUnique_hasSphericalCharacter hadm
    ⟨⟨productLevel M'.level, M'.isOpen_productLevel M'.isOpen_level
      (.of_forall fun _ ↦ le_rfl)⟩, M'.isCompact_productLevel Set.finite_empty
      (fun v ↦ M'.isCompact_level v (Set.notMem_empty v)) (.of_forall fun _ ↦ le_rfl)⟩
    _ (.of_forall M.isOpen_level) hc (hc.mono fun v _ ↦ hasUnitProOrder_of_algebra ℚ) hcomm

/-- **Spherical characters for `GL_n` exist at almost all finite places.** Let the completed local
rings `𝒪_v` be compact and let `k` be algebraically closed of characteristic zero. If `N` is
irreducible and admissible for the joint action of `𝔤`, `K` and `GL_n(𝔸_f)`, then for almost all `v`
the Hecke algebra of `(GL_n(F_v), GL_n(𝒪_v))` acts on the `GL_n(𝒪_v)`-fixed vectors of `N`, which
are not all zero, through a unique character. An element of `GL_n(F_v)` acts as the matrix over
`𝔸_f` with component `1` at every other place. -/
theorem IsIrreducible.eventually_existsUnique_hasSphericalCharacter_generalLinearGroup
    {n : Type*} [Fintype n] [DecidableEq n] {A : CommutingAction N (GL n (FiniteAdeleRing R F))}
    (hA : A.IsIrreducible) (hadm : A.IsAdmissible) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite,
      ∃! χ : (Matrix.GeneralLinearGroup.map (n := n)
          (v.adicCompletionIntegers F).subtype).range.HeckeFunctionAlgebra k →ₐ[k] k,
        (A.comp (((FiniteAdeleRing.generalLinearGroupContinuousMulEquiv R F n).symm :
          RestrictedProductGL R F n →* GL n (FiniteAdeleRing R F)).comp
            (RestrictedProduct.mulSingleMonoidHom _ v))).ρ.HasSphericalCharacter _ χ := by
  -- `𝒪_v` is by definition the valuation subring of the valued field `F_v`.
  have he (v : HeightOneSpectrum R) : IsOpenEmbedding
      (Matrix.GeneralLinearGroup.map (n := n) (v.adicCompletionIntegers F).subtype) :=
    Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring n
  have hc (v : HeightOneSpectrum R) : CompactSpace (Matrix.GeneralLinearGroup.map (n := n)
      (v.adicCompletionIntegers F).subtype).range :=
    isCompact_iff_compactSpace.1 (isCompact_range (he v).continuous)
  have hcomm (v : HeightOneSpectrum R) : IsMulCommutative
      ((Matrix.GeneralLinearGroup.map (n := n)
        (v.adicCompletionIntegers F).subtype).range.HeckeFunctionAlgebra k) := by
    rw [← ValuationSubring.map_algebraMap_eq_map_subtype]
    exact ⟨⟨mul_comm⟩⟩
  exact hA.eventually_existsUnique_hasSphericalCharacter hadm
    ⟨⟨_, FiniteAdeleRing.isOpen_range_integralGL F n⟩,
      FiniteAdeleRing.isCompact_range_integralGL F n⟩ _
    (.of_forall fun v ↦ (he v).isOpen_range) (.of_forall hc)
    (.of_forall fun _ ↦ hasUnitProOrder_of_algebra ℚ) (.of_forall hcomm)

end TauCeti.GKModule.CommutingAction
