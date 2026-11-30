/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# Finite Galois algebras over a field

`TauCeti.Algebra.IsGaloisAlgebra` is the field specialization of
`TauCeti.Algebra.IsFiniteEtaleTorsor`. The criterion `TauCeti.Algebra.IsGaloisAlgebra.iff` uses
the restriction of scalars of `TauCeti.MulSemiringAction.tensorToPi` to the base field.
The action on the algebra is on the left, so precomposition acts on its geometric points on
the right. The algebra need not be a field, and the characteristic may divide the group order.
-/

public section

namespace TauCeti.Algebra

variable (H K A : Type*) [Group H] [Finite H] [Field K] [CommRing A] [Algebra K A]
  [MulSemiringAction H A] [SMulCommClass H K A]

/-- An `H`-Galois algebra over a field `K` is a finite étale `H`-torsor over `K`, with
`H` acting on the algebra `A` by `K`-algebra automorphisms. See Merkurjev–Scavia,
arXiv:2410.12560, §1.2. -/
abbrev IsGaloisAlgebra : Prop := IsFiniteEtaleTorsor H K A

-- Not a simp rule: expanding the torsor condition into four conjuncts would hide the
-- shared class predicate.
/-- An algebra with an action of a finite group `H` over a field `K` is `H`-Galois exactly
when it is nonzero, finite and étale and its Galois map `a ⊗ b ↦ (h ↦ a * h • b)` is
bijective. See `IsFiniteEtaleTorsor.iff_field` and Stacks Project, Tag 00HQ. -/
theorem IsGaloisAlgebra.iff :
    IsGaloisAlgebra H K A ↔ Nontrivial A ∧ Module.Finite K A ∧ Algebra.Etale K A ∧
      Function.Bijective ((MulSemiringAction.tensorToPi K A H).restrictScalars K) := by
  exact IsFiniteEtaleTorsor.iff_field K

end TauCeti.Algebra
