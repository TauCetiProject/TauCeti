/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Defect.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Rank.WeilRestriction
import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.WeilRestriction

/-!
# The defect of a `σ`-conjugacy class of an unramified Weil restriction

Let `E'/E` be an unramified extension of nonarchimedean local fields, let `G₀` be an affine group
over `E'` and let `Res G₀` be its Weil restriction to `E`. The bijection `B(Res G₀) ≃ B(G₀)`
(`TauCeti.MaxUnramifiedCompletion.kottwitzSetWeilRestrictionEquiv`) preserves the defect

`def_G(b) = rank_E G - rank_E J_b`.

Both terms are preserved. The split rank of a Weil restriction over `E` is the split rank of the
group over `E'`, and `J_b` for a point `b` of `Res G₀` is the Weil restriction of `J_c`, where `c`
is the point of `G₀` that corresponds to `b`.

## Main results

In the namespace `TauCeti.MaxUnramifiedCompletion`:

* `splitRank_sigmaCentralizer_weilRestriction`: `rank_E J_b = rank_E' J_c`.
* `KottwitzSet.defect_kottwitzSetWeilRestrictionEquiv`: the bijection preserves the defect.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), Section 2.2.
-/

public section

open WithConv
open AlgHom (mapValue)
open TauCeti.Algebra (WeilRestriction)
open TauCeti.Algebra.WeilRestriction (evalPoints)

universe u

namespace TauCeti.MaxUnramifiedCompletion

variable {E E' H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra E E'] [ValuativeExtension E E'] [IsUnramified E E']
  [Module.Finite E E'] [CommRing H] [HopfAlgebra E' H]
  {ψ : Breve E ≃ₐ[E] Breve E'} (hψ : Continuous ψ)

include hψ in
/-- Let `b` be a point of `Res G₀` over `Breve E`, and let `c` be the evaluation of the norm
`b * σ b * ⋯ * σ ^ (d - 1) b`, a point of `G₀` over `Breve E'`. The split rank of `J_b` over `E` is
the split rank of `J_c` over `E'`. -/
theorem splitRank_sigmaCentralizer_weilRestriction
    (b : WithConv (WeilRestriction E E' H →ₐ[E] Breve E)) :
    splitRank E (sigmaCentralizer b) =
      splitRank E' (sigmaCentralizer (evalPoints H (ψ : Breve E →ₐ[E] Breve E')
        ((mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm (inertiaDegree E E') b))) :=
  (_root_.CommHopfAlgCat.ofIso
    (sigmaCentralizerWeilRestrictionIso hψ b)).splitRank_congr.trans
      (splitRank_weilRestriction E E' _)

/-- **The defect and unramified Weil restriction.** The bijection `B(Res G₀) ≃ B(G₀)` for an
unramified extension `E'/E` of nonarchimedean local fields preserves the defect. -/
@[simp]
theorem KottwitzSet.defect_kottwitzSetWeilRestrictionEquiv
    (c : KottwitzSet E (WeilRestriction E E' H)) :
    defect (kottwitzSetWeilRestrictionEquiv H hψ c) = defect c := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [kottwitzSetWeilRestrictionEquiv_mk, defect_mk, defect_mk, splitRank_weilRestriction,
    splitRank_sigmaCentralizer_weilRestriction hψ]

end TauCeti.MaxUnramifiedCompletion
