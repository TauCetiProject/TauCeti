/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Faithful flatness of injective morphisms of commutative Hopf algebras

An injective morphism `f : H ⟶ K` of commutative Hopf algebras over a field is the coordinate
map of a quotient map of affine groups, and one expects it to be faithfully flat. This file
removes every finiteness hypothesis from that statement in the cases where the finite-type case
is available.

Every finite subset of a commutative Hopf algebra lies in a finitely generated Hopf subalgebra,
so `f` is approximated by morphisms between finitely generated Hopf subalgebras of `H` and `K`.
Faithful flatness of all these finite-type approximations implies faithful flatness of `f`
(`TauCeti.CommHopfAlgCat.faithfullyFlat_of_forall_finiteType`): a relation in `K` with
coefficients from `H`, or an equation `1 = ∑ bᵢ f(mᵢ)` with `mᵢ` in a maximal ideal of `H`,
involves only finitely many elements.

The finite-type case is known when the target `H` of the quotient map is geometrically
reduced. Hence an injective morphism of commutative Hopf algebras with geometrically reduced
source is faithfully flat, with no finite-type hypothesis on either algebra; this covers reduced
`H` over a perfect field. In characteristic zero every finite-type commutative Hopf algebra is
smooth by Cartier's theorem, so every injective morphism of commutative Hopf algebras over a
field of characteristic zero is faithfully flat.

## Main declarations

* `TauCeti.CommHopfAlgCat.faithfullyFlat_of_forall_finiteType`: faithful flatness is detected on
  finite-type approximations.
* `TauCeti.CommHopfAlgCat.faithfullyFlat_of_injective_of_isGeometricallyReduced`: an injective
  morphism with geometrically reduced source is faithfully flat.
* `TauCeti.CommHopfAlgCat.faithfullyFlat_of_injective_of_charZero`: over a field of
  characteristic zero, every injective morphism is faithfully flat.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§3.3 and 14.1.
* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 3.1.
* J. S. Milne, *Algebraic Groups, Lie Groups, and their Arithmetic Subgroups* (version 3.00,
  2011), Theorem 6.43 and Corollary 8.25.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}

/-- **Faithful flatness is detected on finite-type approximations.** A morphism `f : H ⟶ K` of
commutative Hopf algebras over a field is faithfully flat if, for every commutative square
`g ≫ j = i ≫ f` in which `i : P ⟶ H` and `j : Q ⟶ K` are injective and `P`, `Q` are of finite
type, the morphism `g : P ⟶ Q` is faithfully flat. -/
theorem faithfullyFlat_of_forall_finiteType (f : H ⟶ K)
    (h : ∀ (P Q : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k P]
      [Algebra.FiniteType k Q] (i : P ⟶ H) (j : Q ⟶ K) (g : P ⟶ Q),
      Function.Injective i.hom → Function.Injective j.hom → g ≫ j = i ≫ f →
        g.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.of_forall_finite_exists_restrict (σA := Subalgebra k H)
    (σB := Subalgebra k K) fun s hs t ht ↦ ?_
  obtain ⟨A, B, hA, hB, hAfg, hBfg, hsA, htB, hAB⟩ :=
    CommHopfAlgCat.exists_isHopfSubalgebra_fg_map_le f hs ht
  have hmem : ∀ x ∈ A, f.hom.toAlgHom.toRingHom x ∈ B := fun x hx ↦ hAB ⟨x, hx, rfl⟩
  refine ⟨A, B, hmem, hsA, htB, ?_⟩
  have : Algebra.FiniteType k (ofHopfSubalgebra hA) := (Subalgebra.fg_iff_finiteType A).mp hAfg
  have : Algebra.FiniteType k (ofHopfSubalgebra hB) := (Subalgebra.fg_iff_finiteType B).mp hBfg
  -- The restriction of `f` is the corestriction of `A ↪ H → K` to the Hopf subalgebra `B`.
  let g := liftHopfSubalgebra hB (hopfSubalgebraι hA ≫ f) fun x ↦ hmem _ x.property
  have hg : g.hom.toAlgHom.toRingHom = f.hom.toAlgHom.toRingHom.restrict A B hmem :=
    RingHom.ext fun x ↦ Subtype.ext (coe_liftHopfSubalgebra_apply hB _ _ x)
  exact hg ▸ h _ _ (hopfSubalgebraι hA) (hopfSubalgebraι hB) g (hopfSubalgebraι_injective hA)
    (hopfSubalgebraι_injective hB) (liftHopfSubalgebra_comp_hopfSubalgebraι _ _ _)

/-- In a commutative square `g ≫ j = i ≫ f` with `f` and `i` injective, `g` is injective. -/
private theorem injective_of_comp_eq {P Q : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ K}
    {i : P ⟶ H} {j : Q ⟶ K} {g : P ⟶ Q} (hf : Function.Injective f.hom)
    (hi : Function.Injective i.hom) (hg : g ≫ j = i ≫ f) : Function.Injective g.hom := by
  have hcomp : Function.Injective (g ≫ j).hom := hg ▸ hf.comp hi
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at hcomp
  exact hcomp.of_comp

/-- **An injective morphism of commutative Hopf algebras with geometrically reduced source is
faithfully flat.** Neither algebra needs to be of finite type. Geometrically, a homomorphism of
affine groups over a field whose target is geometrically reduced and whose coordinate map is
injective is faithfully flat. Over a perfect field, reducedness of `H` suffices. -/
theorem faithfullyFlat_of_injective_of_isGeometricallyReduced
    [Algebra.IsGeometricallyReduced k H] (f : H ⟶ K) (hf : Function.Injective f.hom) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_forall_finiteType f fun _ _ _ _ i _ g hi _ hg ↦
    have := Algebra.IsGeometricallyReduced.of_injective i.hom.toAlgHom hi
    (faithfullyFlat_iff_injective_of_isGeometricallyReduced g).mpr
      (injective_of_comp_eq hf hi hg)

/-- **Over a field of characteristic zero, every injective morphism of commutative Hopf algebras
is faithfully flat.** Neither algebra needs to be of finite type. -/
theorem faithfullyFlat_of_injective_of_charZero [CharZero k] (f : H ⟶ K)
    (hf : Function.Injective f.hom) : f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_forall_finiteType f fun P _ _ _ _ _ g hi _ hg ↦
    -- Each finite-type approximation has smooth, hence geometrically reduced, source (Cartier).
    have : Algebra.Smooth k P :=
      (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k P)
    (faithfullyFlat_iff_injective_of_isGeometricallyReduced g).mpr
      (injective_of_comp_eq hf hi hg)

end TauCeti.CommHopfAlgCat
