/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Bialgebra.Coconnected

/-!
# Unipotent groups have coconnected coordinate algebras

An affine group `G` over a field `k` is unipotent, in the comodule sense
`TauCeti.unipotentCommHopfAlgProperty`, exactly when its coordinate Hopf algebra `H` is
coconnected: `H` has an increasing exhaustive filtration starting at the scalars and respected by
the comultiplication (`TauCeti.unipotentCommHopfAlgProperty_iff_isCoconnected`; Milne,
*Algebraic Groups*, Theorem 14.5, (a) ⇔ (c)). Neither smoothness nor finite type is assumed.

A closed subgroup of `G` is represented by a surjective morphism of Hopf algebras `H → A`, and
coconnectedness passes to the image of a surjective coalgebra map preserving `1`. So **closed
subgroups of unipotent groups are unipotent**
(`TauCeti.unipotentCommHopfAlgProperty.of_surjective`; Milne, Corollary 14.7), with no reducedness
assumption on the group or the subgroup. Quotients are treated in
`TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism`.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.isCoconnected`: the coordinate Hopf algebra of a unipotent
  group is coconnected.
* `TauCeti.unipotentCommHopfAlgProperty_of_isCoconnected`: a commutative Hopf algebra that is
  coconnected is unipotent.
* `TauCeti.unipotentCommHopfAlgProperty_iff_isCoconnected`: the equivalence.
* `TauCeti.unipotentCommHopfAlgProperty.of_coalgHom_surjective`: unipotence passes to the image of
  a surjective coalgebra map preserving `1`.
* `TauCeti.unipotentCommHopfAlgProperty.of_surjective`: a closed subgroup of a unipotent group is
  unipotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 14.5, p. 281, and Corollary 14.7, p. 282.
-/

public section

namespace TauCeti

universe u v w

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The coordinate Hopf algebra of a unipotent group is coconnected** (Milne, Theorem 14.5,
(a) ⇒ (c)). -/
theorem unipotentCommHopfAlgProperty.isCoconnected
    (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H)) : Bialgebra.IsCoconnected k H :=
  Bialgebra.isCoconnected_of_forall_hasNonzeroFixedVector fun _ _ _ _ _ _ ↦
    hH.hasNonzeroFixedVector

/-- **A group with coconnected coordinate Hopf algebra is unipotent** (Milne, Theorem 14.5,
(c) ⇒ (a)). -/
theorem unipotentCommHopfAlgProperty_of_isCoconnected (hH : Bialgebra.IsCoconnected k H) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  (unipotentCommHopfAlgProperty_iff k _).mpr fun _ _ _ _ _ _ ↦ hH.hasNonzeroFixedVector

/-- **Unipotence is coconnectedness of the coordinate Hopf algebra** (Milne, Theorem 14.5,
(a) ⇔ (c)): an affine group over a field is unipotent exactly when its coordinate Hopf algebra is
coconnected. -/
theorem unipotentCommHopfAlgProperty_iff_isCoconnected :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) ↔ Bialgebra.IsCoconnected k H :=
  ⟨unipotentCommHopfAlgProperty.isCoconnected, unipotentCommHopfAlgProperty_of_isCoconnected⟩

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **Unipotence passes to the image of a surjective unital coalgebra map.** If `f : H → A` is a
surjective morphism of coalgebras with `f 1 = 1` between commutative Hopf algebras, and `H` is
unipotent, then so is `A`. The map need not be multiplicative. -/
theorem of_coalgHom_surjective {A : Type w} [CommRing A] [HopfAlgebra k A] (f : H →ₗc[k] A)
    (hf : Function.Surjective f) (h1 : f 1 = 1) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k A) :=
  unipotentCommHopfAlgProperty_of_isCoconnected (hH.isCoconnected.of_surjective f hf h1)

/-- **A closed subgroup of a unipotent group is unipotent** (Milne, Corollary 14.7). If
`f : H → A` is a surjective morphism of Hopf algebras, representing a closed subgroup of the group
of `H`, and `H` is unipotent, then so is `A`. No reducedness is assumed. -/
theorem of_surjective {A : Type w} [CommRing A] [HopfAlgebra k A] (f : H →ₐc[k] A)
    (hf : Function.Surjective f) : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k A) :=
  hH.of_coalgHom_surjective f.toCoalgHom hf (map_one f)

end unipotentCommHopfAlgProperty

end TauCeti
