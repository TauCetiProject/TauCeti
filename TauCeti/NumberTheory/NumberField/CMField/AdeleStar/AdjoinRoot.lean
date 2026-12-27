/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdjoinRoot
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Conjugation and the finite adeles of a CM field obtained by adjoining a root

When `E` and `E[X]/(P)` are CM fields, the presentation of the finite adeles of `E[X]/(P)` from
`Global.Adeles.AdjoinRoot` respects complex conjugation
(`AdjoinRoot.aeval_finiteAdele_map_star_comp`). Consequently, if `q` divides a power of
`X * N'(v) - N`, where `v` represents the conjugate of the root and `N'` conjugates the
coefficients of `N`, then `N = root · star N` at the adelic root of `q`
(`TauCeti.NumberField.IsCMField.root_mul_star_aeval_eq_of_dvd_pow`).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/General/NumberTheory/CMFields.lean`:
`New.aeval_root_finAdele_map_conj_comp`.

-/

public section

open Polynomial NumberField NumberField.IsCMField IsDedekindDomain
open scoped NumberField.AdeleRing FiniteAdeleExtension

namespace AdjoinRoot

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

/-- **The presentation of the finite adeles of `E[X]/(P)` is compatible with conjugation.** Let
`E[X]/(P)` be CM and let `c` represent the conjugate of the root of `P`. Conjugating the
coefficients of a polynomial `q` over the finite adeles of `E` and substituting `c` for `X`
conjugates the value of `q` at the diagonal image of the root. -/
@[simp]
theorem aeval_finiteAdele_map_star_comp [IsCMField E] [IsCMField (AdjoinRoot P)] {c : E[X]}
    (hc : mk P c = star (root P)) (q : 𝔸ᶠ[E][X]) :
    aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P))
        ((q.map (starRingEnd 𝔸ᶠ[E])).comp (c.map (algebraMap E 𝔸ᶠ[E]))) =
      star (aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q) := by
  rw [aeval_comp, aeval_finiteAdele_map, hc, star_eq_complexConj,
    FiniteAdeleRing.algebraMap_complexConj]
  have h : (algebraMap 𝔸ᶠ[E] 𝔸ᶠ[AdjoinRoot P]).comp (starRingEnd 𝔸ᶠ[E]) =
      (starRingEnd 𝔸ᶠ[AdjoinRoot P]).comp (algebraMap 𝔸ᶠ[E] 𝔸ᶠ[AdjoinRoot P]) := by
    apply RingHom.ext
    intro a
    simpa only [RingHom.comp_apply, starRingEnd_apply,
      algebraMap_finiteAdeleExtensionAlgebra] using finiteAdeleExtension_star E (AdjoinRoot P) a
  exact (Polynomial.map_aeval_eq_aeval_map h q _).symm

end AdjoinRoot

namespace TauCeti.NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {q : E[X]} [Fact (Irreducible q)]
  [IsCMField (AdjoinRoot q)]

/-- If `v` represents the conjugate of the root of `q` and `q` divides a power of
`X * N'(v) - N`, where `N'` conjugates the coefficients of `N`, then at the root of `q` in the
finite adeles of `E[X]/(q)` the value of `N` is the root times the conjugate of that value. -/
theorem root_mul_star_aeval_eq_of_dvd_pow {v : E[X]}
    (hv : AdjoinRoot.mk q v = star (AdjoinRoot.root q)) {N : 𝔸ᶠ[E][X]} {m : ℕ}
    (h : q.map (algebraMap E 𝔸ᶠ[E]) ∣
      (X * (N.map (starRingEnd 𝔸ᶠ[E])).comp (v.map (algebraMap E 𝔸ᶠ[E])) - N) ^ m) :
    algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q) *
        star (aeval (algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q)) N) =
      aeval (algebraMap (AdjoinRoot q) 𝔸ᶠ[AdjoinRoot q] (AdjoinRoot.root q)) N := by
  rw [← AdjoinRoot.aeval_finiteAdele_eq_zero_iff, map_pow] at h
  have h0 := eq_zero_of_pow_eq_zero h
  rwa [map_sub, map_mul, aeval_X, AdjoinRoot.aeval_finiteAdele_map_star_comp hv, sub_eq_zero] at h0

end TauCeti.NumberField.IsCMField
