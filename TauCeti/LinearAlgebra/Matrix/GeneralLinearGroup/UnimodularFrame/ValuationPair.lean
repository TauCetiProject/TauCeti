/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Coset
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive

/-!
# Normalizing cosets of frames over a valuation pair

Let `R ⊆ A` be a valuation pair. A matrix `Z` over `A` with a left inverse becomes primitive, the
image of a unimodular frame over `R`, after right multiplication by some `u ∈ GL_p(A)`
(`Subring.IsValuationPair.exists_blockTriangular_mul_eq_map`), and the changes of basis that do so
form the coset `u GL_p(R)` (`TauCeti.exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk`). With
representatives `r` of `GL_p(A) ⧸ GL_p(R)` whose inverses represent every coset once, as symmetric
representatives do (`Subring.IsValuationPair.exists_isSymm_cosetRep_bijective_inv`), exactly one
coset `q` makes `Z * (r q)⁻¹` primitive
(`TauCeti.existsUnique_mul_inv_mem_image_map_unimodularFrames`). This is the valuation-pair
counterpart of `TauCeti.existsUnique_unimodularFrames_coset`.

## Formalization source

The uniqueness is used by `New.exists_isCommonCosetRep` in `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6`, `src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends
from `lsernau/grh-lean`.
-/

public section

open Matrix

namespace TauCeti

variable {A n p : Type*} [CommRing A] [Fintype n] [Fintype p] [DecidableEq p]

/-- Let `O ⊆ A` be a valuation pair and let the representatives `r` of `GL p A ⧸ GL p O` have
inverses that again represent every left coset exactly once. Then for every `n × p` matrix `Z`
with a left inverse over `A`, exactly one coset `q` makes `Z * (r q)⁻¹` primitive, the image of a
unimodular frame over `O`. -/
theorem existsUnique_mul_inv_mem_image_map_unimodularFrames {O : Subring A}
    (hR : O.IsValuationPair)
    {r : GL p A ⧸ (GeneralLinearGroup.map (n := p) O.subtype).range → GL p A}
    (hr_inv : Function.Bijective fun q ↦
      (QuotientGroup.mk (r q)⁻¹ : GL p A ⧸ (GeneralLinearGroup.map (n := p) O.subtype).range))
    {Z : Matrix n p A} (hZ : Z ∈ unimodularFrames A n p) :
    ∃! q, Z * (r q)⁻¹.val ∈ (fun U : Matrix n p O ↦ U.map O.subtype) '' unimodularFrames O n p := by
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hZ
  obtain ⟨u, -, Y, N, hNY, hu⟩ := hR.exists_blockTriangular_mul_eq_map (fun _ : p ↦ (0 : ℕ)) hL
  have hY : Y ∈ unimodularFrames O n p := mem_unimodularFrames_iff.mpr ⟨N, hNY⟩
  -- `Z g` is primitive exactly for `g` in the coset of `u`.
  have key (g : GL p A) : Z * g.val ∈ (fun U : Matrix n p O ↦ U.map O.subtype) ''
      unimodularFrames O n p ↔
        (g : GL p A ⧸ (GeneralLinearGroup.map (n := p) O.subtype).range) = u := by
    rw [← exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk O.subtype_injective hY hu]
    simp only [Set.mem_image]
    exact ⟨fun ⟨B, hB, h⟩ ↦ ⟨B, hB, h.symm⟩, fun ⟨B, hB, h⟩ ↦ ⟨B, hB, h.symm⟩⟩
  obtain ⟨q, hq⟩ := hr_inv.2 u
  exact ⟨q, (key _).mpr hq, fun q' hq' ↦ hr_inv.1 (((key _).mp hq').trans hq.symm)⟩

end TauCeti
