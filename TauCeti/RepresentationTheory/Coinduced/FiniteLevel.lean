/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite character levels in coinduced representations

Let `φ : H →* G` and let `ρ` be a representation of `H` on `V`. A coinduced function satisfies
`f (φ h * g) = ρ h (f g)`. In the character weight space for a subgroup `K` it also satisfies
`f (g * k) = χ k • f g`. Thus its values at representatives of `φ(H) \ G / K` determine it.
Evaluation gives a linear injection into one copy of `V` for each double coset. When the class
set is finite and `V` is a noetherian module over a commutative ring `A`, the character weight
space and `K`-invariants are noetherian (and hence finitely generated) over `A`. Over a field
with finite-dimensional `V`, the dimension is at most the number of classes times `dim V`.

No topology, finiteness of stabilizers, or injectivity of `φ` is required. In particular the
result applies before imposing smoothness on coinduced functions, and hence to spaces of smooth
algebraic modular forms of character level.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
* [ShortProof]: grh-lean, https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`,
  `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`
  (`New.finite_levelSpace_smoothFormRep`). The finiteness statement follows this source;
  the proof here uses Mathlib's coinduction and the existing character weight spaces.
-/

public section

namespace Representation

section Noetherian

variable {A H G V : Type*} [CommRing A] [Group H] [Group G] [AddCommGroup V] [Module A V]
  (ρ : Representation A H V) (φ : H →* G)

/-- A character weight space of `coind φ ρ` at level `K` is noetherian (hence finitely generated)
whenever `φ(H) \ G / K` is finite and `V` is a noetherian `A`-module. -/
instance isNoetherian_weightSpace_coind (K : Subgroup G) (χ : K →* A)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [IsNoetherian A V] :
    IsNoetherian A (weightSpace ((coind φ ρ).comp K.subtype) χ) := by
  classical
  have : Fintype (DoubleCoset.Quotient (φ.range : Set G) K) := Fintype.ofFinite _
  exact isNoetherian_of_injective
    (weightSpaceCoindEval ρ φ χ (fun q ↦ q.out))
    (weightSpaceCoindEval_injective ρ φ χ (fun q ↦ q.out) DoubleCoset.out_eq')

/-- The `K`-invariants of `coind φ ρ` are noetherian (hence finitely generated) whenever
`φ(H) \ G / K` is finite and `V` is a noetherian `A`-module. -/
instance isNoetherian_invariants_coind (K : Subgroup G)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [IsNoetherian A V] :
    IsNoetherian A (invariants ((coind φ ρ).comp K.subtype)) := by
  rw [← weightSpace_one]
  infer_instance

end Noetherian

section Dimension

variable {k H G V : Type*} [Field k] [Group H] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k H V) (φ : H →* G) (K : Subgroup G) (χ : K →* k)
  [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [FiniteDimensional k V]

/-- The dimension of a character level is at most the number of double cosets times the
coefficient dimension. -/
theorem finrank_weightSpace_coind_le :
    Module.finrank k (weightSpace ((coind φ ρ).comp K.subtype) χ) ≤
      Nat.card (DoubleCoset.Quotient (φ.range : Set G) K) * Module.finrank k V := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (φ.range : Set G) K)
  have h := LinearMap.finrank_le_finrank_of_injective
    (weightSpaceCoindEval_injective ρ φ χ (fun q ↦ q.out) DoubleCoset.out_eq')
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card] using h

end Dimension

end Representation
