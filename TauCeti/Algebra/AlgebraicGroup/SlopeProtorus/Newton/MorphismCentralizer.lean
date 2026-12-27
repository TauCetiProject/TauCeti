/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass

/-!
# The centralizer of the Newton morphism

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `G` an affine group over `E`. This file defines the centralizer `M_b` in
`G_{Breve E}` of the Newton morphism `ν_b` of a point `b ∈ G(Breve E)`. The class of `b` is basic if
and only if `M_b` is all of `G_{Breve E}`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonHomCentralizer`: the group `M_b`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_iff_centralizerHopfIdeal_eq_bot`: the
  class of `b` is basic if and only if the ideal of `M_b` is zero.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–5.
-/

public section

open ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u v

variable {E : Type u} {H : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]

/-- **The centralizer `M_b` of the Newton morphism** `ν_b` of a point `b ∈ G(Breve E)`, as an affine
group over `Breve E`. -/
noncomputable abbrev newtonHomCentralizer (b : WithConv (H →ₐ[E] Breve E)) :
    _root_.CommHopfAlgCat.{max u v} (Breve E) :=
  _root_.CommHopfAlgCat.quotient (.of (Breve E) (Breve E ⊗[E] H))
    (BialgHom.centralizerHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H) (newtonHom b))

/-- The class of `b` is basic if and only if the centralizer of the Newton morphism `ν_b` is all of
`G_{Breve E}`, that is, its ideal is zero. -/
theorem KottwitzSet.isBasic_mk_iff_centralizerHopfIdeal_eq_bot {b : WithConv (H →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E H) ↔
      BialgHom.centralizerHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H) (newtonHom b) = ⊥ :=
  isBasic_mk_iff.trans
    (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint (R := Breve E)
      (H := Breve E ⊗[E] H) _).symm

end TauCeti.MaxUnramifiedCompletion
