/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Borel
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Parabolic.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

/-!
# Nagata's theorem: smooth connected linearly reductive groups in characteristic `p` are tori

Over a field of characteristic `p > 0`, a smooth geometrically connected affine group of finite
type is linearly reductive if and only if it is a torus
(`TauCeti.linearlyReductiveCommHopfAlgProperty_iff_torus`). Tori are linearly reductive in every
characteristic; the content is the converse, which fails in characteristic zero, where every
reductive group, for instance `SL₂`, is linearly reductive.

Both conditions can be tested after extension to an algebraic closure, so let `G` be a smooth
connected linearly reductive group over an algebraically closed field of characteristic `p`. In
characteristic `p` every point of `G` is semisimple, so a Borel subgroup `B` of `G` is a torus.
In particular `B` is linearly reductive, so the quotient `G/B` is affine; it is also proper, and
`G` is connected. Hence `B = G`
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`), and `G` is a
torus.

## Main declarations

* `TauCeti.linearlyReductiveCommHopfAlgProperty.torus_of_smooth_of_geometricallyConnected`: in
  characteristic `p`, a smooth geometrically connected linearly reductive affine group of finite
  type is a torus.
* `TauCeti.linearlyReductiveCommHopfAlgProperty_iff_torus`: in characteristic `p`, a smooth
  geometrically connected affine group of finite type is linearly reductive exactly when it is a
  torus.

## References

* M. Nagata, *Complete reducibility of rational representations of a matric group*,
  J. Math. Kyoto Univ. 1 (1961), 87--99.
* M. Kohls, *A user friendly proof of Nagata's characterization of linearly reductive groups in
  positive characteristics*, Linear Multilinear Algebra 59 (2011), 271--278.
* J. S. Milne, *Algebraic Groups* (2017), Remark 12.56.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Nagata's theorem.** Over a field of characteristic `p > 0`, a smooth geometrically
connected linearly reductive affine group of finite type is a torus. The torus need not split
over the ground field.

Smoothness is needed: `μ_p` is connected and linearly reductive but not a torus. Geometric
connectedness is needed: the constant group `ℤ/ℓ` for a prime `ℓ ≠ p` is smooth and linearly
reductive but not a torus. -/
theorem linearlyReductiveCommHopfAlgProperty.torus_of_smooth_of_geometricallyConnected
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) (hsm : Algebra.Smooth k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj) :
    torusCommHopfAlgProperty k H := by
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  have hG : linearlyReductiveCommHopfAlgProperty K G.obj := hH.baseChange K
  let _ : Algebra.Smooth K G := @Algebra.Smooth.baseChange k _ H K _ _ _ _ hsm
  let _ : IsReduced G := isReduced_of_smooth K G
  let _ : ConnectedSpace (PrimeSpectrum G) := hconn.connectedSpace_algebraicClosureBaseChange
  -- A Borel subgroup of the geometric fibre is a torus, hence linearly reductive, hence
  -- everything.
  obtain ⟨B, hB⟩ := HopfIdeal.exists_geometricBorel H
  have hT := ((HopfIdeal.isBorelOverAlgClosed_iff K G B).mp hB).2.prop.torus_of_isLinearlyReductive
    p hG
  have hbot : B = ⊥ := hB.eq_bot_of_le_of_isLinearlyReductive le_rfl
    ((linearlyReductiveCommHopfAlgProperty_iff K _).mp hT.linearlyReductive)
  rw [hbot] at hT
  have hGT : torusCommHopfAlgProperty K G :=
    (torusCommHopfAlgProperty K).prop_of_iso (FiniteTypeCommHopfAlgCat.quotientBotIso G) hT
  exact (torusCommHopfAlgProperty_iff k H).mpr
    ((splitTorusCommHopfAlgProperty_iff K G).mp (hGT.split K G))

/-- **Nagata's theorem.** Over a field of characteristic `p > 0`, a smooth geometrically
connected affine group of finite type is linearly reductive if and only if it is a torus, that
is, becomes a split torus over an algebraic closure. -/
theorem linearlyReductiveCommHopfAlgProperty_iff_torus (p : ℕ) [Fact p.Prime] [CharP k p]
    (hsm : Algebra.Smooth k H) (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj) :
    linearlyReductiveCommHopfAlgProperty k H.obj ↔ torusCommHopfAlgProperty k H :=
  ⟨fun hH ↦ hH.torus_of_smooth_of_geometricallyConnected p hsm hconn,
    torusCommHopfAlgProperty.linearlyReductive⟩

end TauCeti
