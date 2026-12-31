/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.Along

/-!
# The Frobenius twist on the stack of `𝒢`-bundles

Let `k` be a finite field with `q` elements, let `X` and `S` be schemes over `k`, and let `𝒢` be a
group scheme affine over `X`; in the code it is written `G`. The stack `bunGOver G f S` over `S`
classifies `𝒢`-bundles on `T ×_k X`, for `T` over `S`. This file defines its endomorphism
`bunGOver.frobenius`, which sends a `𝒢`-bundle `P` to its Frobenius twist `(Frob_T × id_X)^* P`.
The twist is again a `𝒢`-bundle, and not a bundle under a twist of `𝒢`, because `Frob_T × id_X` lies
over `X`. It does not lie over `S`, but it is natural in `T`, and this is all that is needed.

## Main declarations

* `TauCeti.GroupScheme.bunGOver.frobenius`: the Frobenius twist of `𝒢`-bundles;
* `TauCeti.GroupScheme.bunGOver.frobeniusTrivialIso`: it preserves the trivial `𝒢`-bundle.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.GroupScheme.bunGOver

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (G : Grp (Over X)) [IsAffineHom G.X.hom] (f : X ⟶ Spec (.of k))
  (S : Over (Spec (.of k))) (ha : Nat.card k = p ^ a)

/-- The **Frobenius twist** on the stack of `𝒢`-bundles over `S`. Over `T ⟶ S` it sends a
`𝒢`-bundle `P` on `T ×_k X` to its pullback `(Frob_T × id_X)^* P`, for the `q`-power Frobenius of
`T`, where `q = p ^ a` is the number of elements of `k`. It is an abbreviation, so that the lemmas
about `torsorStackAlong.pullback` apply. -/
abbrev frobenius : bunGOver G f S ⟶ bunGOver G f S :=
  torsorStackAlong.pullback G (fiberProductOverFrobenius f S ha)

/-- The Frobenius twist of the trivial `𝒢`-bundle is the trivial `𝒢`-bundle. By
`torsorStackAlong.pullback_app_map_comp_pullbackTrivialIso_hom_eq_iff` it twists the automorphism
given by a section `s` of `𝒢` to the one given by `(Frob_T × id_X) ≫ s`. -/
abbrev frobeniusTrivialIso (T : Over S.left) :
    ((frobenius G f S ha).app (.mk (op T))).toFunctor.obj
        (torsorStackAlong.trivial G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) T) ≅
      torsorStackAlong.trivial G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) T :=
  torsorStackAlong.pullbackTrivialIso G (fiberProductOverFrobenius f S ha) T

end

end TauCeti.GroupScheme.bunGOver
