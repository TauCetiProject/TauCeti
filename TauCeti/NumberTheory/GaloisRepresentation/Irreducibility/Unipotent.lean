/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Unipotent
import Mathlib.RingTheory.Flat.Basic

/-!
# Restriction of ramified representations with unipotent inertia

An irreducible two-dimensional representation ramified at a place with unipotent inertia
stays absolutely irreducible over a finite normal extension of degree invertible in the
coefficient field. In particular this applies to quadratic extensions in odd characteristic,
whether or not the place ramifies in the quadratic extension.

For a stable lattice, one can check unipotence over the fraction field, but must check
ramification on the actual reduction. A nonidentity unipotent can reduce to the identity.
The result for scalar extension to a field applies in particular to raw residue field reduction.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math.
  191 (2020), Lemma 2.8.1.
-/

public section

open NumberField IsDedekindDomain Module
open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {F L k : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [Normal F L] [Field k] {v : HeightOneSpectrum (𝓞 F)}
  {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- Restriction to the absolute Galois group of a finite normal extension of degree
invertible in the coefficients is absolutely irreducible if the original plane representation
is irreducible and ramified at a place where inertia acts unipotently. It suffices to check
unipotence at one prime above the place. -/
theorem isAbsolutelyIrreducible_comp_absoluteGaloisGroupExtend_of_ramified
    {V : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V] [PerfectField F]
    (ρ : ContinuousRep (Field.absoluteGaloisGroup F) k V)
    (ι : L →ₐ[F] SeparableClosure F) (hd : (finrank F L : k) ≠ 0)
    (hV : finrank k V = 2) (hirr : ρ.toRepresentation.IsIrreducible)
    (hram : ¬ρ.IsUnramifiedAt v) (hQ : Q.IsMaximal) (hv : Q.under (𝓞 F) = v.asIdeal)
    (hu : ∀ g ∈ GaloisRep.inertiaGroup F Q, IsNilpotent (ρ g - 1)) :
    Representation.IsAbsolutelyIrreducible
      (ρ.toRepresentation.comp (absoluteGaloisGroupExtend F L ι)) := by
  have hn : (absoluteGaloisGroupExtend F L ι).range.Normal := by
    apply Subgroup.Normal.of_map_injective
      (φ := (absoluteGaloisGroupRestrictEquiv F :
        Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F))
      (absoluteGaloisGroupRestrictEquiv F).injective
    rw [map_range_absoluteGaloisGroupExtend]
    infer_instance
  rw [isUnramifiedAt_iff_of_isMaximal hQ hv] at hram
  obtain ⟨g, hg, hne⟩ := Set.not_subset.mp hram
  refine hirr.isAbsolutelyIrreducible_comp_of_isNilpotent_sub_one hV (hu g hg) hne
    ((absoluteGaloisGroupExtend F L ι).range.pow_index_mem g) ?_
  rwa [index_range_absoluteGaloisGroupExtend]

/-- For an irreducible ramified specialization of a rank-two lattice, unipotence of inertia
can be checked after any injective extension of the coefficient ring, for example on the
generic fibre. The specialization map to the field `k` need not be injective. -/
theorem isAbsolutelyIrreducible_baseChange_comp_absoluteGaloisGroupExtend_of_ramified
    {A M B : Type*} [CommRing A] [TopologicalSpace A] [AddCommGroup M] [Module A M]
    [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M] [Module.Free A M]
    [Ring B] [Algebra A B] [FaithfulSMul A B] [Algebra A k] [TopologicalSpace k]
    [IsTopologicalRing k] [ContinuousSMul A k] [TopologicalSpace (k ⊗[A] M)]
    [IsModuleTopology k (k ⊗[A] M)] [PerfectField F]
    (ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M)
    (ι : L →ₐ[F] SeparableClosure F) (hd : (finrank F L : k) ≠ 0)
    (hM : finrank A M = 2) (hirr : (ρ.baseChange k).toRepresentation.IsIrreducible)
    (hram : ¬(ρ.baseChange k).IsUnramifiedAt v) (hQ : Q.IsMaximal)
    (hv : Q.under (𝓞 F) = v.asIdeal)
    (hu : ∀ g ∈ GaloisRep.inertiaGroup F Q, IsNilpotent ((ρ g).baseChange B - 1)) :
    Representation.IsAbsolutelyIrreducible
      ((ρ.baseChange k).toRepresentation.comp (absoluteGaloisGroupExtend F L ι)) := by
  have : Nontrivial A := (algebraMap A k).domain_nontrivial
  refine (ρ.baseChange k).isAbsolutelyIrreducible_comp_absoluteGaloisGroupExtend_of_ramified
    ι hd (by rw [finrank_baseChange, hM]) hirr hram hQ hv fun g hg ↦ ?_
  have hinj : Function.Injective (End.baseChangeHom A B M) :=
    LinearMap.baseChangeHom_injective A M B
  have hlattice : IsNilpotent (ρ g - 1) := by
    rw [← IsNilpotent.map_iff hinj, map_sub, map_one]
    exact hu g hg
  rw [baseChange_apply]
  -- The endomorphism algebra map acts by linear base change on each operator.
  have hspecial := hlattice.map (End.baseChangeHom A k M)
  rw [map_sub, map_one] at hspecial
  exact hspecial

end TauCeti.ContinuousRep
