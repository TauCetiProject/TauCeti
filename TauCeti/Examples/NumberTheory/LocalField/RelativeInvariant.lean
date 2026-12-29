/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.StronglyRegular
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.RelativeInvariant

/-!
# Examples of relative invariants

These examples check `WithConv.IsStronglyRegular` and
`WithConv.IsStronglyRegular.relativeInvariantEquiv`:

* the bijection applies with stable conjugacy over an algebraic closure of `Breve E`, and it is
  surjective onto the fibre;
* for `b = 1` the relative invariant of `g` is the trivial class;
* a diagonal matrix in `GL_n(E)` with distinct entries is strongly regular, so an element of
  `GL_n(Breve E)` that is conjugate to it over the algebraic closure is conjugate to it over
  `Breve E`.
-/

open TauCeti TauCeti.HopfIdeal TauCeti.MaxUnramifiedCompletion WithConv

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]
  {g : WithConv (H →ₐ[E] E)}

-- Every class of `B(T)` over the class of `b` is the relative invariant of an element that is
-- conjugate to `g` over the algebraic closure of `Breve E`.
example (hg : WithConv.IsStronglyRegular g) (b : WithConv (H →ₐ[E] Breve E))
    (c : KottwitzSet E (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g})))
    (hc : AlgHom.TwistedConjClasses.mapDomain _ (mkPointCentralizer {g}) c = .mk _ b) :
    ∃ q, (hg.relativeInvariantEquiv (AlgebraicClosure (Breve E)) b q).val = c :=
  ⟨(hg.relativeInvariantEquiv _ b).symm ⟨c, hc⟩, by rw [Equiv.apply_symm_apply]⟩

-- The relative invariant of `g` for `b = 1` is trivial.
example (x : AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E)
      (1 : WithConv (H →ₐ[E] Breve E)))
    (hx : (x : WithConv (H →ₐ[E] Breve E)) = AlgHom.mapValue (Algebra.ofId E (Breve E)) g)
    (h : IsConj (AlgHom.mapValue (Algebra.ofId E (Breve E)) g) x) :
    AlgHom.relativeInvariant x h = .mk _
      (1 : WithConv (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g}) →ₐ[E] Breve E)) :=
  AlgHom.relativeInvariant_eq_mk_one h hx

-- Diagonal matrices with distinct entries.
example {n : ℕ} {t : Fin n → Eˣ} (ht : Function.Injective t)
    {x : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}
    (hx : IsConj
      (AlgHom.mapValue (Algebra.ofId E (AlgebraicClosure (Breve E)))
        ((GeneralLinear.pointsMulEquiv n).symm (Matrix.GeneralLinearGroup.diagonal t)))
      (AlgHom.mapValue (IsScalarTower.toAlgHom E (Breve E) (AlgebraicClosure (Breve E))) x)) :
    IsConj (AlgHom.mapValue (Algebra.ofId E (Breve E))
      ((GeneralLinear.pointsMulEquiv n).symm (Matrix.GeneralLinearGroup.diagonal t))) x :=
  ((GeneralLinear.isStronglyRegular_diagonal ht).isConj_mapValue_breve_iff _).1 hx
