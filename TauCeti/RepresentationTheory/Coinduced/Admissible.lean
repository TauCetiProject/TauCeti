/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Admissibility of smooth coinduced representations

Let `φ : H →* G` be a group homomorphism into a topological group `G`, and let `ρ` be a
representation of `H` on a finitely generated module `V` over a noetherian commutative ring `A`.
At any subgroup `K ≤ G` with finite double coset quotient `φ(H) \ G / K`, evaluation on double
coset representatives embeds the `χ`-weight space of `coind φ ρ` into `φ(H) \ G / K → V`, so
the character weight spaces and `K`-invariants of both `coind φ ρ` and its smooth subrepresentation
`(coind φ ρ).smoothVectors` are finitely generated over `A`
(`Representation.finite_weightSpace_coind`, `Representation.finite_invariants_coind`,
`Representation.finite_weightSpace_smoothVectors_coind`,
`Representation.finite_invariants_smoothVectors_coind`).

When `G ⧸ φ(H)` is compact, every open subgroup `U ≤ G` has finite double coset quotient
`φ(H) \ G / U`, so `(coind φ ρ).smoothVectors.toRepresentation` is admissible
(`Representation.isAdmissible_smoothVectors_coind`). By the converse compactness criterion for a
single compact subgroup `K` with finite `φ(H) \ G / K`, the same holds whenever such a compact
level exists (`Representation.isAdmissible_smoothVectors_coind_of_finite_doubleCoset`).

## Main results

* `Representation.finite_weightSpace_coind`: over a noetherian commutative ring `A`, a character
  weight space of `coind φ ρ` at level `K` is finitely generated when `φ(H) \ G / K` is finite and
  `V` is finitely generated.
* `Representation.finite_invariants_coind`: the `K`-invariants of `coind φ ρ` are finitely
  generated under the same hypotheses.
* `Representation.finite_weightSpace_smoothVectors_coind`: a character weight space of
  `(coind φ ρ).smoothVectors` at level `K` is finitely generated under the same hypotheses.
* `Representation.finite_invariants_smoothVectors_coind`: the `K`-invariants of
  `(coind φ ρ).smoothVectors` are finitely generated under the same hypotheses.
* `Representation.isAdmissible_smoothVectors_coind`: when `G ⧸ φ(H)` is compact,
  `(coind φ ρ).smoothVectors.toRepresentation` is admissible.
* `Representation.isAdmissible_smoothVectors_coind_of_finite_doubleCoset`: when some compact
  subgroup `K` has finite double coset quotient `φ(H) \ G / K`,
  `(coind φ ρ).smoothVectors.toRepresentation` is admissible.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
* [ShortProof]: grh-lean, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` (`New.finite_levelSpace_smoothFormRep`)
  and `grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean` (`New.Patching.localFormRep`).
  Adapted and generalized from algebraic modular forms over `ℂ` to smooth coinduced
  representations over arbitrary noetherian commutative rings.
-/

public section

namespace Representation

section FiniteLevel

variable {A H G V : Type*} [CommRing A] [IsNoetherianRing A] [Group H] [Group G]
  [AddCommGroup V] [Module A V] (ρ : Representation A H V) (φ : H →* G)

/-- Over a noetherian commutative ring, a character weight space of `coind φ ρ` at level `K` is
finitely generated whenever `φ(H) \ G / K` is finite and `V` is finitely generated. -/
instance finite_weightSpace_coind (K : Subgroup G) (χ : K →* A)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [Module.Finite A V] :
    Module.Finite A (weightSpace ((coind φ ρ).comp K.subtype) χ) := by
  classical
  have : Fintype (DoubleCoset.Quotient (φ.range : Set G) K) := Fintype.ofFinite _
  exact Module.Finite.of_injective
    (weightSpaceCoindEval ρ φ χ (fun q ↦ q.out))
    (weightSpaceCoindEval_injective ρ φ χ (fun q ↦ q.out) DoubleCoset.out_eq')

/-- Over a noetherian commutative ring, the `K`-invariants of `coind φ ρ` are finitely generated
whenever `φ(H) \ G / K` is finite and `V` is finitely generated. -/
instance finite_invariants_coind (K : Subgroup G)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [Module.Finite A V] :
    Module.Finite A (invariants ((coind φ ρ).comp K.subtype)) := by
  rw [← weightSpace_one]
  infer_instance

end FiniteLevel

section Admissible

variable {A H G V : Type*} [CommRing A] [IsNoetherianRing A] [Group H] [Group G]
  [TopologicalSpace G] [AddCommGroup V] [Module A V] (ρ : Representation A H V) (φ : H →* G)

/-- Over a noetherian commutative ring, a character weight space of `(coind φ ρ).smoothVectors` at
level `K` is finitely generated whenever `φ(H) \ G / K` is finite and `V` is finitely generated. -/
instance finite_weightSpace_smoothVectors_coind [SeparatelyContinuousMul G]
    (K : Subgroup G) (χ : K →* A)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [Module.Finite A V] :
    Module.Finite A
      (weightSpace ((coind φ ρ).smoothVectors.toRepresentation.comp K.subtype) χ) := by
  classical
  have : Fintype (DoubleCoset.Quotient (φ.range : Set G) K) := Fintype.ofFinite _
  let inc : weightSpace ((coind φ ρ).smoothVectors.toRepresentation.comp K.subtype) χ →ₗ[A]
      weightSpace ((coind φ ρ).comp K.subtype) χ :=
    { toFun := fun v ↦
        ⟨v.val.val, mem_weightSpace.mpr fun k ↦
          congrArg Subtype.val (mem_weightSpace.mp v.property k)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinc : Function.Injective inc := fun _ _ h ↦
    Subtype.ext (Subtype.ext (by simpa [inc] using congrArg Subtype.val h))
  exact Module.Finite.of_injective
    ((weightSpaceCoindEval ρ φ χ (fun q ↦ q.out)).comp inc)
    ((weightSpaceCoindEval_injective ρ φ χ (fun q ↦ q.out) DoubleCoset.out_eq').comp hinc)

/-- Over a noetherian commutative ring, the `K`-invariants of `(coind φ ρ).smoothVectors` are
finitely generated whenever `φ(H) \ G / K` is finite and `V` is finitely generated. -/
instance finite_invariants_smoothVectors_coind [SeparatelyContinuousMul G] (K : Subgroup G)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [Module.Finite A V] :
    Module.Finite A
      (invariants (V := (coind φ ρ).smoothVectors.toSubmodule)
        ((coind φ ρ).smoothVectors.toRepresentation.comp K.subtype)) := by
  rw [← weightSpace_one]
  infer_instance

/-- If `G ⧸ φ(H)` is compact and `V` is a finitely generated module over a noetherian commutative
ring, then the smooth coinduced representation `(coind φ ρ).smoothVectors.toRepresentation` is
admissible. -/
instance isAdmissible_smoothVectors_coind [IsTopologicalGroup G] [CompactSpace (G ⧸ φ.range)]
    [Module.Finite A V] :
    IsAdmissible (V := (coind φ ρ).smoothVectors.toSubmodule)
      (coind φ ρ).smoothVectors.toRepresentation where
  finite_invariants U _ := by
    have := φ.range.finite_doubleCoset_of_compactSpace_quotient U U.isOpen
    infer_instance

/-- If some compact subgroup `K` has finite double coset quotient `φ(H) \ G / K` and `V` is a
finitely generated module over a noetherian commutative ring, then the smooth coinduced
representation `(coind φ ρ).smoothVectors.toRepresentation` is admissible. -/
theorem isAdmissible_smoothVectors_coind_of_finite_doubleCoset [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [Module.Finite A V] :
    IsAdmissible (V := (coind φ ρ).smoothVectors.toSubmodule)
      (coind φ ρ).smoothVectors.toRepresentation := by
  have := φ.range.compactSpace_quotient_of_finite_doubleCoset K hK
  infer_instance

end Admissible

end Representation
