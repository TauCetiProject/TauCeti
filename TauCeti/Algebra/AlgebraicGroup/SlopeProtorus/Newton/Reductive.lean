/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.MorphismCentralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Centralizer

/-!
# The centralizer of the Newton morphism of a reductive group

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `G` an affine group of finite type over `E`. This file studies the centralizer `M_b`
in `G_{Breve E}` of the Newton morphism `ν_b` of a point `b ∈ G(Breve E)`
(`TauCeti.MaxUnramifiedCompletion.newtonHomCentralizer`).

The source of `ν_b` is the slope protorus, so `M_b` is reductive if `G` is reductive and `E` has
characteristic zero. If the class of `b` is basic, then `M_b` is all of `G_{Breve E}`, and in every
characteristic `M_b` is reductive if and only if `G` is.

## Main results

* `TauCeti.MaxUnramifiedCompletion.reductive_newtonHomCentralizer`: `M_b` is reductive if `G` is and
  `E` has characteristic zero.
* `TauCeti.MaxUnramifiedCompletion.reductive_newtonHomCentralizer_iff_of_isBasic`: for basic `b`,
  `M_b` is reductive if and only if `G` is.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–5.
-/

public section

open CategoryTheory ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]

/-- **The centralizer of the Newton morphism of a reductive group is reductive**, for a local field
`E` of characteristic zero. The point `b` need not be decent. -/
theorem reductive_newtonHomCentralizer [CharZero E]
    (hG : reductiveCommHopfAlgProperty E (.of E H)) (b : WithConv (H →ₐ[E] Breve E)) :
    reductiveCommHopfAlgProperty (Breve E) (.of (Breve E) (newtonHomCentralizer b)) :=
  have := charZero_of_injective_algebraMap (algebraMap E (Breve E)).injective
  SlopeProtorus.reductive_quotient_centralizerHopfIdeal (hG.baseChange (K := Breve E)) _

/-- If the class of `b` is basic, then the centralizer of the Newton morphism `ν_b` is reductive if
and only if `G` is reductive. -/
theorem reductive_newtonHomCentralizer_iff_of_isBasic {b : WithConv (H →ₐ[E] Breve E)}
    (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H)) :
    reductiveCommHopfAlgProperty (Breve E) (.of (Breve E) (newtonHomCentralizer b)) ↔
      reductiveCommHopfAlgProperty E (.of E H) := by
  rw [← reductiveCommHopfAlgProperty.baseChange_iff (K := Breve E) (.of E H)]
  refine (reductiveCommHopfAlgProperty (Breve E)).prop_iff_of_iso (InducedCategory.isoMk ?_)
  exact (eqToIso <| congrArg (_root_.CommHopfAlgCat.quotient _)
    (KottwitzSet.isBasic_mk_iff_centralizerHopfIdeal_eq_bot.1 hb)) ≪≫
      _root_.CommHopfAlgCat.quotientBotIso _

end TauCeti.MaxUnramifiedCompletion
