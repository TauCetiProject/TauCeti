/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.NumberTheory.LocalField.Unramified.Completion

/-!
# Kottwitz's set `B(G)`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension with its arithmetic Frobenius `σ`, and `G` an affine group over `E` with coordinate
ring `H`. **Kottwitz's set** `B(G)`, here `TauCeti.MaxUnramifiedCompletion.KottwitzSet E H`, is
the set of `σ`-conjugacy classes of `G(Breve E)`: the quotient by `b ∼ g * b * σ(g)⁻¹`. The
groupoid `TauCeti.MaxUnramifiedCompletion.KottwitzGroupoid E H` keeps the elements `g` as arrows,
so that the automorphism group of `b` is the group `J_b(E)` of the `g` with `b * σ(g) * b⁻¹ = g`.

Both are the constructions `AlgHom.TwistedConjClasses` and `AlgHom.TwistedConjGroupoid` for `σ`,
as abbreviations, so their API applies. In particular `B(G)` is functorial in `G`
(`AlgHom.TwistedConjClasses.mapDomain`), its elements are the isomorphism classes of the groupoid
(`MonoidHom.TwistedConjGroupoid.isomorphismClassesEquiv`), and for `G = 𝔾ₘ` and `G = GL_n` it is
the set of `σ`-conjugacy classes of units and of invertible matrices over `Breve E`
(`TauCeti.MultiplicativeGroup.twistedConjClassesEquiv`,
`TauCeti.GeneralLinear.twistedConjClassesEquiv`). For a product of groups it is the product of the
sets (`AlgHom.TwistedConjClasses.tensorProductEquiv`).

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1.
-/

public section

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] (H : Type*) [Semiring H] [HopfAlgebra E H]

/-- **Kottwitz's set `B(G)`** of an affine group `G` over a nonarchimedean local field `E` with
coordinate ring `H`: the Frobenius-twisted conjugacy classes of the points of `G` in the completed
maximal unramified extension of `E`. -/
abbrev KottwitzSet : Type _ :=
  (frobenius E : Breve E →ₐ[E] Breve E).TwistedConjClasses H

/-- **The groupoid of representatives of `B(G)`** for an affine group `G` over a nonarchimedean
local field `E` with coordinate ring `H`: the objects are the points `b` of `G` in the completed
maximal unramified extension of `E`, and an arrow `b ⟶ c` is a point `g` with
`g * b * σ(g)⁻¹ = c`, for the arithmetic Frobenius `σ`. -/
abbrev KottwitzGroupoid : Type _ :=
  (frobenius E : Breve E →ₐ[E] Breve E).TwistedConjGroupoid H

end TauCeti.MaxUnramifiedCompletion
