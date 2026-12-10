/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Comparison
public import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Basic

/-!
# Shimura's generator `T(p, …, p)` in the local Hecke ring of `GL_n`

The Laurent presentation `HeckeRing.GLn.laurentPolynomialRingEquiv` of the `p`-local rational
Hecke ring of `GL_n` inverts the last of Shimura's generators `HeckeRing.GLn.heckeGen` of the
`p`-local subring `R_p`, the operator `T(p, …, p)`. The comparison
`HeckeRing.GLn.pLocalSubringPadicEquiv` of `R_p` with the integral local Hecke ring
`H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` sends it to the central coset `[K (p I) K]`
(`HeckeRing.GLn.padicScalarElem`), which becomes the unit `HeckeRing.GLn.padicScalarUnit` of the
rational local Hecke ring. This module links the two presentations and so imports both.

## Main results

* `HeckeRing.GLn.pLocalSubringPadicEquiv_heckeGen_rev_zero`: the comparison sends `T(p, …, p)` to
  `[K (p I) K]`.

## References

* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.1.
-/

public section

open TauCeti

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

/-- `pLocalSubringPadicEquiv` sends the last Shimura generator `T(p, …, p)`, the element that the
Laurent presentation `laurentPolynomialRingEquiv` inverts, to the central coset `[K (p I) K]`,
whose image in the rational local Hecke ring is the unit `padicScalarUnit`. -/
theorem pLocalSubringPadicEquiv_heckeGen_rev_zero [NeZero n] :
    pLocalSubringPadicEquiv n p ⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩ =
      padicScalarElem n p ℤ := by
  have hT : (⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩ : pLocalSubring n p) =
      ⟨diagElem (primePowDiag n p fun _ ↦ 1),
        diagElem_primePowDiag_mem_pLocalSubring n p _⟩ :=
    Subtype.ext ((heckeGen_rev_zero n p).trans (congrArg diagElem (primePowDiag_one n p).symm))
  rw [hT, pLocalSubringPadicEquiv_diagElem, padicScalarElem_def]
  exact congrArg (HeckeCosetModule.single ℤ · 1) (HeckeCoset.mk_congr_val (Units.ext (by
    rw [diagGL_coe, coe_padicScalar, Matrix.scalar_apply, pow_one, coe_padicPrimeUnit])))

end HeckeRing.GLn
