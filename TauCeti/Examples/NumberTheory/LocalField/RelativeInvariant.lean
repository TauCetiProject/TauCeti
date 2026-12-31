/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.StronglyRegular
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hilbert90
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.RelativeInvariant
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Torus.RelativeInvariant

/-!
# Examples of relative invariants

These examples check `WithConv.IsStronglyRegular`,
`WithConv.IsStronglyRegular.relativeInvariantEquiv`, `TauCeti.GaloisPoints.conjInvariant` and
`TauCeti.MaxUnramifiedCompletion.galoisH1ToKottwitzSet`:

* the bijection applies with stable conjugacy over an algebraic closure of `Breve E`, and it is
  surjective onto the fibre;
* for `b = 1` the relative invariant of `g` is the trivial class;
* a diagonal matrix in `GL_n(E)` with distinct entries is strongly regular, so an element of
  `GL_n(Breve E)` that is conjugate to it over the algebraic closure is conjugate to it over
  `Breve E`;
* for a strongly regular element `g` of `SL_n(E)` with centralizer `T`, every torsion class of
  `B(T)` is the image of the invariant `inv(g, g')` of some `g'` in `SL_n(E)` under the map
  `H¹(E, T) → B(T)`.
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
        (GeneralLinear.diagonalPoint t))
      (AlgHom.mapValue (IsScalarTower.toAlgHom E (Breve E) (AlgebraicClosure (Breve E))) x)) :
    IsConj (AlgHom.mapValue (Algebra.ofId E (Breve E)) (GeneralLinear.diagonalPoint t)) x :=
  ((GeneralLinear.isStronglyRegular_diagonal ht).isConj_mapValue_breve_iff _).1 hx

-- In `SL_n(E)` every torsion class of `B(T)` comes from a rational class in the stable class. The
-- coordinate ring of `hg.centralizerTorus` is by definition the one of the centralizer of `g`.
example {n : ℕ} {g : WithConv (SpecialLinear.coordinateHopfAlgebra E n →ₐ[E] E)}
    (hg : IsStronglyRegular g) {c : KottwitzSet E hg.centralizerTorus.obj}
    (hc : c ∈ CommGroup.torsion (KottwitzSet E hg.centralizerTorus.obj)) :
    ∃ g' h, galoisH1ToKottwitzSet hg.centralizerTorus
      (GaloisPoints.conjInvariant (L := SeparableClosure E) g g' h) = c := by
  rw [← range_galoisH1ToKottwitzSet_eq_torsion] at hc
  obtain ⟨z, rfl⟩ := hc
  obtain ⟨g', h, hz⟩ := GaloisPoints.exists_conjInvariant_eq (g := g) (z := z)
    (Subsingleton.elim _ _)
  exact ⟨g', h, congrArg _ hz⟩
