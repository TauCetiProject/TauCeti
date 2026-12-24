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
# Cuspidal types at a finite place of a number field

Let `w` be a finite place of a number field `E`. The principal congruence subgroup
`1 + ϖ M_n(𝒪_w)` of `GL_n(𝒪_w)`
(`IsDedekindDomain.HeightOneSpectrum.localCongruenceSubgroup`) has a cuspidal type
(`TauCeti.IsCuspidalType`) that is trivial on its elements in some open subgroup of `GL_n(E_w)`.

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

noncomputable section

open Matrix NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E]

/-- **A cuspidal type trivial near the identity.** At a finite place `w`, the principal congruence
subgroup `1 + ϖ M_n(𝒪_w)` has a cuspidal type `ϑ` relative to `E_w` that is trivial on its
elements in some open subgroup of `GL_n(E_w)`. -/
theorem exists_isCuspidalType_localCongruenceSubgroup (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    ∃ ϑ : localCongruenceSubgroup w (Fin n) →* ℂˣ,
      TauCeti.IsCuspidalType (w.adicCompletion E) ϑ ∧
        ∃ V : Subgroup (GL (Fin n) (w.adicCompletion E)),
          IsOpen (V : Set (GL (Fin n) (w.adicCompletion E))) ∧
            ∀ j : localCongruenceSubgroup w (Fin n),
              GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype j.val ∈ V → ϑ j = 1 := by
  let 𝔪 := IsLocalRing.maximalIdeal (w.adicCompletionIntegers E)
  have hlt : 𝔪 ^ 2 < 𝔪 := Ideal.pow_lt_self 𝔪
    (IsDiscreteValuationRing.not_a_field _) (Ideal.IsMaximal.ne_top inferInstance) 2 le_rfl
  -- `ϑ` is a character of the kernel of reduction by `Ideal.Quotient.mk 𝔪`. This is
  -- `localCongruenceSubgroup w (Fin n)`, as `IsLocalRing.residue` is by definition that quotient
  -- map.
  obtain ⟨ϑ, hϑ, hϑ₂⟩ := (w.adicCompletionIntegers E).exists_isCuspidalType hlt n
  exact ⟨ϑ, hϑ, _,
    (w.isOpen_maximalIdeal_pow_adicCompletionIntegers 2).generalLinearGroup_map_ker_quotientMk,
    fun j hj ↦ hϑ₂ j <| (Subgroup.mem_map_iff_mem
      (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))).1 hj⟩

end IsDedekindDomain.HeightOneSpectrum
