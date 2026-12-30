/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Reductive
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Centralizer
import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Newton

/-!
# The algebraic `σ`-centralizer is reductive

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius and `G` an affine group of finite type over `E`. Let `b ∈ G(Breve E)`.
The functor

`J_b : A ↦ {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`

is represented by an affine group over `E`, the `σ`-centralizer
`TauCeti.MaxUnramifiedCompletion.sigmaCentralizer`. Over `Breve E` it becomes isomorphic to the
centralizer `M_b` of the Newton morphism `ν_b`
(`TauCeti.MaxUnramifiedCompletion.sigmaCentralizerBaseChangeIso`).
So `J_b` is reductive if and only if `M_b` is.

If `E` has characteristic zero and `G` is reductive, then `M_b` is reductive
(`TauCeti.MaxUnramifiedCompletion.reductive_newtonHomCentralizer`). Hence `J_b` is a reductive group
over `E`. If `b` is basic, then `M_b` is all of `G_{Breve E}`, and in every characteristic `J_b` is
reductive if and only if `G` is.

## Main results

* `TauCeti.MaxUnramifiedCompletion.geometricallyConnected_sigmaCentralizer`: `J_b` is geometrically
  connected if `G` is smooth and geometrically connected.
* `TauCeti.MaxUnramifiedCompletion.reductive_sigmaCentralizer_iff`: `J_b` is reductive if and only
  if `M_b` is.
* `TauCeti.MaxUnramifiedCompletion.reductive_sigmaCentralizer`: `J_b` is reductive if `G` is and
  `E` has characteristic zero.
* `TauCeti.MaxUnramifiedCompletion.reductive_sigmaCentralizer_iff_of_isBasic`: for basic `b`, `J_b`
  is reductive if and only if `G` is.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), 1.12–1.16.
-/

public section

open CategoryTheory ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]

variable (b : WithConv (H →ₐ[E] Breve E))

omit [Algebra.FiniteType E H] in
/-- **`J_b` is connected if `G` is.** If `G` is smooth and geometrically connected, then the
`σ`-centralizer of every `b ∈ G(Breve E)` is geometrically connected. -/
theorem geometricallyConnected_sigmaCentralizer [Algebra.Smooth E H]
    (hG : geometricallyConnectedCommHopfAlgProperty E (.of E H)) :
    geometricallyConnectedCommHopfAlgProperty E (sigmaCentralizer b) := by
  refine .of_baseChange E (Breve E) _ ?_
  refine (geometricallyConnectedCommHopfAlgProperty (Breve E)).prop_of_iso
    (sigmaCentralizerBaseChangeIso b).symm ?_
  have : Algebra.Smooth (Breve E) (FiniteTypeCommHopfAlgCat.of (Breve E) (Breve E ⊗[E] H)) :=
    inferInstanceAs (Algebra.Smooth (Breve E) (Breve E ⊗[E] H))
  exact SlopeProtorus.geometricallyConnected_quotient_centralizerHopfIdeal
    (G := .of (Breve E) (Breve E ⊗[E] H)) (hG.baseChange E (Breve E) _) _

/-- **`J_b` is reductive if and only if the centralizer of `ν_b` is.** The `σ`-centralizer of
`b ∈ G(Breve E)` is a reductive group over `E` if and only if the centralizer of the Newton morphism
`ν_b` is a reductive group over `Breve E`. -/
theorem reductive_sigmaCentralizer_iff :
    reductiveCommHopfAlgProperty E (.of E (sigmaCentralizer b)) ↔
      reductiveCommHopfAlgProperty (Breve E) (.of (Breve E) (newtonHomCentralizer b)) := by
  rw [← reductiveCommHopfAlgProperty.baseChange_iff (K := Breve E)]
  exact (reductiveCommHopfAlgProperty (Breve E)).prop_iff_of_iso
    (InducedCategory.isoMk (sigmaCentralizerBaseChangeIso b))

/-- **The algebraic `σ`-centralizer of a point of a reductive group is reductive.** Let `E` have
characteristic zero and let `b ∈ G(Breve E)`. If `G` is reductive, then so is `J_b`, the affine
group over `E` whose points over an `E`-algebra `A` are the `g ∈ G(A ⊗[E] Breve E)` with
`g b = b σ(g)` (`sigmaCentralizerPointsMulEquiv`). -/
theorem reductive_sigmaCentralizer [CharZero E]
    (hG : reductiveCommHopfAlgProperty E (.of E H)) :
    reductiveCommHopfAlgProperty E (.of E (sigmaCentralizer b)) :=
  (reductive_sigmaCentralizer_iff b).2 (reductive_newtonHomCentralizer hG b)

variable {b} in
/-- **For basic `b`, the group `J_b` is reductive if and only if `G` is**, in every
characteristic. -/
theorem reductive_sigmaCentralizer_iff_of_isBasic
    (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H)) :
    reductiveCommHopfAlgProperty E (.of E (sigmaCentralizer b)) ↔
      reductiveCommHopfAlgProperty E (.of E H) :=
  (reductive_sigmaCentralizer_iff b).trans (reductive_newtonHomCentralizer_iff_of_isBasic hb)

end TauCeti.MaxUnramifiedCompletion
