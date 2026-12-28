/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.AdicCompletion
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Congruence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Cuspidal types over completed rings of integers

Let `R` be a Dedekind domain with fraction field `K` and `w` a height one prime of `R` with finite
residue field, such as a finite place of a number field. The principal congruence subgroup
`1 + ϖ M_n(𝒪_w)` of `GL_n(𝒪_w)`
(`IsDedekindDomain.HeightOneSpectrum.localCongruenceSubgroup`) has a cuspidal type
(`TauCeti.IsCuspidalType`) that is trivial on its elements in some open subgroup of `GL_n(K_w)`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_isCuspidalType_localCongruenceSubgroup`: a cuspidal
  type at `w` trivial near the identity.

## Provenance

The cuspidal type is adapted from the choice of `ϑ` in `New.GaloisRep.sphericalCompat_of_split` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace IsDedekindDomain.HeightOneSpectrum

/-- **A cuspidal type trivial near the identity.** At a height one prime `w` with finite residue
field, the principal congruence subgroup `1 + ϖ M_n(𝒪_w)` has a cuspidal type `ϑ` relative to `K_w`
that is trivial on its elements in some open subgroup of `GL_n(K_w)`. -/
theorem exists_isCuspidalType_localCongruenceSubgroup {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (w : HeightOneSpectrum R)
    [Finite (R ⧸ w.asIdeal)] (n : ℕ) :
    ∃ ϑ : localCongruenceSubgroup K w (Fin n) →* ℂˣ,
      TauCeti.IsCuspidalType (w.adicCompletion K) ϑ ∧
        ∃ V : Subgroup (GL (Fin n) (w.adicCompletion K)),
          IsOpen (V : Set (GL (Fin n) (w.adicCompletion K))) ∧
            ∀ j : localCongruenceSubgroup K w (Fin n),
              GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype j.val ∈ V → ϑ j = 1 := by
  let 𝔪 := IsLocalRing.maximalIdeal (w.adicCompletionIntegers K)
  have hlt : 𝔪 ^ 2 < 𝔪 := Ideal.pow_lt_self 𝔪
    (IsDiscreteValuationRing.not_a_field _) (Ideal.IsMaximal.ne_top inferInstance) 2 le_rfl
  -- `ϑ` is a character of the kernel of reduction by `Ideal.Quotient.mk 𝔪`. This is
  -- `localCongruenceSubgroup K w (Fin n)`, as `IsLocalRing.residue` is by definition that quotient
  -- map.
  obtain ⟨ϑ, hϑ, hϑ₂⟩ := (w.adicCompletionIntegers K).exists_isCuspidalType hlt n
  -- The openness lemma is about ideals of the valuation subring of `Valued.v` on `K_w`. It applies
  -- to `𝔪 ^ 2` because `w.adicCompletionIntegers K` is by definition that valuation subring.
  exact ⟨ϑ, hϑ, _,
    (w.isOpen_maximalIdeal_pow_adicCompletionIntegers 2).generalLinearGroup_map_ker_quotientMk,
    fun j hj ↦ hϑ₂ j <| (Subgroup.mem_map_iff_mem
      (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))).1 hj⟩

end IsDedekindDomain.HeightOneSpectrum
