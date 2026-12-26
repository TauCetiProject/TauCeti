/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

/-!
# Dedekind zeta functions under isomorphisms of number fields

An isomorphism of number fields gives a norm-preserving equivalence of their
integral ideals. The equality of the counting functions identifies the Dirichlet
series and therefore their canonical continuations. In particular, one may compute
the zeta function of an embedded number field in its image field.
-/

public section

open Ideal NumberField

namespace TauCeti

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]

/-- A field isomorphism preserves the number of integral ideals of each absolute norm. -/
theorem dedekindZetaCoeff_eq_of_ringEquiv (e : K ≃+* F) (n : ℕ) :
    dedekindZetaCoeff K n = dedekindZetaCoeff F n := by
  rw [dedekindZetaCoeff_eq_ncard, dedekindZetaCoeff_eq_ncard, Set.ncard_ofPred, Set.ncard_ofPred]
  let f := RingOfIntegers.mapRingEquiv e
  refine Nat.card_congr (Equiv.subtypeEquiv f.idealComapOrderIso.symm.toEquiv ?_)
  intro I
  change absNorm I = n ↔ absNorm (Ideal.map (f : 𝓞 K →+* 𝓞 F) I) = n
  rw [Ideal.absNorm_map_of_ringEquiv]

/-- Isomorphic number fields have identical Dedekind zeta series. -/
theorem dedekindZeta_eq_of_ringEquiv (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  funext s
  simp only [dedekindZeta_eq_LSeries_dedekindZetaCoeff, dedekindZetaCoeff_eq_of_ringEquiv e]

/-- The equality persists under canonical meromorphic continuation, including at one. -/
theorem LFunctions.dedekindZetaC_eq_of_ringEquiv (e : K ≃+* F) :
    LFunctions.dedekindZetaC K = LFunctions.dedekindZetaC F := by
  rw [LFunctions.dedekindZetaC_def, LFunctions.dedekindZetaC_def, dedekindZeta_eq_of_ringEquiv e]

end TauCeti
