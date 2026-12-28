/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.BaseChange

/-!
# Checks for the base change of the Nash blowup

* The Nash blowup commutes with every extension of the ground field, which need not be finite,
  algebraic or separable, for every scheme locally of finite type.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NashBlowupExample

-- **Check.** The Nash blowup commutes with every extension of the ground field.
example {k K : Type u} [Field k] [Field K] [Algebra k K] {X' X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X'.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X' ↘ Spec (.of K))] {g : X' ⟶ X}
    (H : IsPullback g (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (d : ℕ) :
    Nonempty (nashBlowup K X' d ≅ pullback (nashBlowup k X d ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  ⟨nashBlowupBaseChangeIso H d⟩

end TauCeti.NashBlowupExample
