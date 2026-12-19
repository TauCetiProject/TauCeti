/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn

/-!
# Pairings of linear combinations of roots

For a root pairing over `R` whose pairings take values in a subring `S`, the `S`-valued pairing
`RootPairing.pairingIn` is linear in the root. Mathlib records this for a sum of two roots
(`RootPairing.pairingIn_eq_add_of_root_eq_add`) and for a combination of two roots
(`RootPairing.pairingIn_eq_add_of_root_eq_smul_add_smul`). This file records it for any finite
`S`-linear combination of roots. For `S = ℤ` it reads the Cartan integers of an integral
combination of roots, such as the expansion of a root in the simple roots of a base, off those of
its summands.

## Main results

* `RootPairing.pairingIn_eq_sum_of_root_eq_sum`: if `αᵢ = ∑ₖ fₖ α_{e k}` with coefficients in `S`,
  then `⟨αᵢ, αₗ^∨⟩ = ∑ₖ fₖ ⟨α_{e k}, αₗ^∨⟩` in `S`.
-/

public section

namespace RootPairing

/-- **The pairings of a linear combination of roots** are the matching combination of pairings:
if `αᵢ = ∑ₖ fₖ α_{e k}` with coefficients in a ring `S ⊆ R` containing every pairing, then
`⟨αᵢ, αₗ^∨⟩ = ∑ₖ fₖ ⟨α_{e k}, αₗ^∨⟩` in `S`. The summands are indexed by any type `κ`, so an
expansion over a subtype of the root indices, such as the simple roots of a base, applies directly.
For `S = ℤ` these are the Cartan integers of an integral combination of roots.

This generalizes the computation that Mathlib carries out inline for integral expansions in the
simple roots, in `RootPairing.Base.injective_pairingIn` and
`RootPairing.Base.IsPos.exists_mem_support_pos_pairingIn`: apply the coroot to the expansion and
use that `algebraMap S R` is injective. -/
theorem pairingIn_eq_sum_of_root_eq_sum {ι R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra S R] [FaithfulSMul S R] [AddCommGroup M] [Module R M] [SMul S M]
    [IsScalarTower S R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsValuedIn S] {κ : Type*} {s : Finset κ} {e : κ → ι} {f : κ → S} {i : ι}
    (h : P.root i = ∑ k ∈ s, f k • P.root (e k)) (l : ι) :
    P.pairingIn S i l = ∑ k ∈ s, f k * P.pairingIn S (e k) l :=
  FaithfulSMul.algebraMap_injective S R <| by
    simpa [Algebra.smul_def] using congrArg (P.coroot' l) h

end RootPairing
