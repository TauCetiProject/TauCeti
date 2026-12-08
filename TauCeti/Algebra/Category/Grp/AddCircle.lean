/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The short exact sequence `0 → ℤ → 𝕜 → AddCircle p → 0`

For an abelian group `𝕜` and `p : 𝕜`, the map `n ↦ n • p` from `ℤ` to `𝕜` followed by the
quotient map `𝕜 → AddCircle p = 𝕜 ⧸ pℤ` is a short complex of abelian groups,
`AddCommGrpCat.addCircleShortComplex p`. When `𝕜` is torsion-free and `p ≠ 0` it is short exact
(`AddCommGrpCat.addCircleShortComplex_shortExact`). For `𝕜 = ℝ` and `p = 1` this is the sequence
`0 → ℤ → ℝ → ℝ/ℤ → 0` whose constant sheaves on a space give the Bockstein connecting maps
`Hⁿ(X; ℝ/ℤ) → Hⁿ⁺¹(X; ℤ)`.

## Main definitions

* `AddCommGrpCat.addCircleShortComplex p`: the short complex `ℤ → 𝕜 → AddCircle p`.

## Main results

* `AddCommGrpCat.addCircleShortComplex_shortExact`: it is short exact when `𝕜` is torsion-free
  and `p ≠ 0`.
-/

public noncomputable section

open CategoryTheory

namespace AddCommGrpCat

variable {𝕜 : Type} [AddCommGroup 𝕜] (p : 𝕜)

/-- The short complex `ℤ → 𝕜 → AddCircle p` of abelian groups: the map `n ↦ n • p` followed by
the quotient map modulo `pℤ`. -/
@[expose, simps]
def addCircleShortComplex : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom (zmultiplesHom 𝕜 p))
    (ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)))
    (by ext; simp)

/-- **The sequence `0 → ℤ → 𝕜 → AddCircle p → 0` is short exact** when `𝕜` is torsion-free and
`p ≠ 0`. -/
theorem addCircleShortComplex_shortExact [IsAddTorsionFree 𝕜] {p : 𝕜} (hp : p ≠ 0) :
    (addCircleShortComplex p).ShortExact where
  exact := (ShortComplex.ab_exact_iff _).2 fun x hx ↦
    AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff x).1 hx)
  mono_f := (mono_iff_injective _).2 (IsAddTorsionFree.zsmul_left_injective (G := 𝕜) hp)
  epi_g := (epi_iff_surjective _).2 QuotientAddGroup.mk_surjective

end AddCommGrpCat
