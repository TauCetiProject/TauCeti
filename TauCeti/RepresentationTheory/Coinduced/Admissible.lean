/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.FiniteLevel
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Admissibility of smooth coinduced representations

Let `φ : H →* G` be a group homomorphism into a topological group `G`, and let `ρ` be a
representation of `H` on a noetherian module `V` over a commutative ring `A` (in particular, a
finitely generated module over a noetherian commutative ring).

When `G ⧸ φ(H)` is compact, every open subgroup `U ≤ G` has finite double coset quotient
`φ(H) \ G / U`, so by `Representation.isNoetherian_invariants_coind` and
`Subrepresentation.isNoetherian_invariants_toRepresentation`, the `U`-invariants of
`(coind φ ρ).smoothVectors` are noetherian (hence finitely generated), making
`(coind φ ρ).smoothVectors.toRepresentation` admissible
(`Representation.isAdmissible_smoothVectors_coind`). By the converse compactness criterion for a
single compact subgroup `K` with finite `φ(H) \ G / K`, the same holds whenever such a compact
level exists (`Representation.isAdmissible_smoothVectors_coind_of_finite_doubleCoset`).

## Main results

* `Representation.isAdmissible_smoothVectors_coind`: when `G ⧸ φ(H)` is compact and `V` is a
  noetherian `A`-module, `(coind φ ρ).smoothVectors.toRepresentation` is admissible.
* `Representation.isAdmissible_smoothVectors_coind_of_finite_doubleCoset`: when some compact
  subgroup `K` has finite double coset quotient `φ(H) \ G / K` and `V` is a noetherian `A`-module,
  `(coind φ ρ).smoothVectors.toRepresentation` is admissible.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
* [ShortProof]: grh-lean, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` (`New.finite_levelSpace_smoothFormRep`)
  and `grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean` (`New.Patching.localFormRep`).
  Adapted and generalized from algebraic modular forms over `ℂ` to smooth coinduced
  representations over arbitrary commutative rings with noetherian coefficient modules.
-/

public section

namespace Representation

section Admissible

variable {A H G V : Type*} [CommRing A] [Group H] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] (ρ : Representation A H V) (φ : H →* G)

/-- If `G ⧸ φ(H)` is compact and `V` is a noetherian `A`-module, then the smooth coinduced
representation `(coind φ ρ).smoothVectors.toRepresentation` is admissible. -/
instance isAdmissible_smoothVectors_coind [IsTopologicalGroup G] [CompactSpace (G ⧸ φ.range)]
    [IsNoetherian A V] :
    IsAdmissible (V := (coind φ ρ).smoothVectors.toSubmodule)
      (coind φ ρ).smoothVectors.toRepresentation where
  finite_invariants U _ := by
    have := φ.range.finite_doubleCoset_of_compactSpace_quotient U U.isOpen
    infer_instance

/-- If some compact subgroup `K` has finite double coset quotient `φ(H) \ G / K` and `V` is a
noetherian `A`-module, then the smooth coinduced representation
`(coind φ ρ).smoothVectors.toRepresentation` is admissible. -/
theorem isAdmissible_smoothVectors_coind_of_finite_doubleCoset [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [IsNoetherian A V] :
    IsAdmissible (V := (coind φ ρ).smoothVectors.toSubmodule)
      (coind φ ρ).smoothVectors.toRepresentation := by
  have := φ.range.compactSpace_quotient_of_finite_doubleCoset K hK
  infer_instance

end Admissible

end Representation
