/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Congruence
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Cuspidal types at a finite place of a number field

Let `w` be a finite place of a number field `E`. The principal congruence subgroup
`1 + ϖ M_n(𝒪_w)` of `GL_n(𝒪_w)` is open in `GL_n(E_w)`, and it has a cuspidal type
(`TauCeti.IsCuspidalType`) that is trivial on its elements in some open subgroup of `GL_n(E_w)`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.localCongruenceSubgroup w n`: the principal congruence
  subgroup of `GL_n(𝒪_w)`.
* `IsDedekindDomain.HeightOneSpectrum.localCongruenceSubgroupMap w n`: its image in `GL_n(E_w)`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isOpen_localCongruenceSubgroupMap`: the principal congruence
  subgroup is open in `GL_n(E_w)`.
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

/-- The principal congruence subgroup `1 + ϖ M_n(𝒪_w)` of `GL n 𝒪_w` at a finite place `w`. -/
abbrev localCongruenceSubgroup (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    Subgroup (GL (Fin n) (Valued.v (R := w.adicCompletion E)).valuationSubring) :=
  (Matrix.GeneralLinearGroup.map (n := Fin n)
    (IsLocalRing.residue (Valued.v (R := w.adicCompletion E)).valuationSubring)).ker

/-- The principal congruence subgroup at `w`, read in `GL n E_w`: the image of
`localCongruenceSubgroup w n`. -/
abbrev localCongruenceSubgroupMap (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    Subgroup (GL (Fin n) (w.adicCompletion E)) :=
  (localCongruenceSubgroup w n).map
    (Matrix.GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)))

/-- The principal congruence subgroup at `w` is open in `GL n E_w`. -/
theorem isOpen_localCongruenceSubgroupMap (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    IsOpen (localCongruenceSubgroupMap w n : Set (GL (Fin n) (w.adicCompletion E))) :=
  TauCeti.isOpen_map_ker_residue

/-- **A cuspidal type trivial near the identity.** At a finite place `w`, the principal congruence
subgroup `1 + ϖ M_n(𝒪_w)` has a cuspidal type `ϑ` relative to `E_w` that is trivial on its
elements in some open subgroup of `GL_n(E_w)`. -/
theorem exists_isCuspidalType_localCongruenceSubgroup (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    ∃ ϑ : localCongruenceSubgroup w n →* ℂˣ, TauCeti.IsCuspidalType (w.adicCompletion E) ϑ ∧
      ∃ V : Subgroup (GL (Fin n) (w.adicCompletion E)),
        IsOpen (V : Set (GL (Fin n) (w.adicCompletion E))) ∧ ∀ j : localCongruenceSubgroup w n,
          Matrix.GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) j.val ∈ V →
            ϑ j = 1 := by
  let O := (Valued.v (R := w.adicCompletion E)).valuationSubring
  have : IsDiscreteValuationRing O :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers E))
  have : CompactSpace O := inferInstanceAs (CompactSpace (w.adicCompletionIntegers E))
  have : IsTopologicalRing O := Subring.instIsTopologicalRing O.toSubring
  let 𝔪 := IsLocalRing.maximalIdeal O
  have hopen : IsOpen ((𝔪 ^ 2 : Ideal O) : Set O) :=
    w.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := E) 2
  have : Finite (O ⧸ 𝔪 ^ 2) :=
    AddSubgroup.quotient_finite_of_isOpen (𝔪 ^ 2).toAddSubgroup hopen
  have hlt : 𝔪 ^ 2 < 𝔪 := Ideal.pow_lt_self 𝔪
    (IsDiscreteValuationRing.not_a_field O) (Ideal.IsMaximal.ne_top inferInstance) 2 le_rfl
  -- `ϑ` is a character of the kernel of reduction by `Ideal.Quotient.mk 𝔪`. This is
  -- `localCongruenceSubgroup w n`, as `IsLocalRing.residue O` is by definition that quotient map.
  obtain ⟨ϑ, hϑ, hϑ₂⟩ := ValuationSubring.exists_isCuspidalType O hlt n
  exact ⟨ϑ, hϑ, _, TauCeti.isOpen_map_ker_quotient (m := Fin n) hopen, fun j hj ↦ hϑ₂ j <|
    (Subgroup.mem_map_iff_mem
      (Matrix.GeneralLinearGroup.map_injective Subtype.val_injective)).1 hj⟩

end IsDedekindDomain.HeightOneSpectrum
