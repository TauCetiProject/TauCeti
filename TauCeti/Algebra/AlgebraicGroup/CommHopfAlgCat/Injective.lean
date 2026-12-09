/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.AlgebraicGroup.Frobenius.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness of injective morphisms of commutative Hopf algebras

An injective morphism `f : H ⟶ K` of commutative Hopf algebras over a field is faithfully flat.
Equivalently, a commutative Hopf algebra over a field is faithfully flat over each of its Hopf
subalgebras, and a homomorphism of affine groups whose coordinate map is injective is a faithfully
flat quotient map. No reducedness or finiteness hypothesis is needed: the statement covers
nonreduced `H` in characteristic `p`, such as the inclusion of `k[x ^ p] ⧸ (x ^ p ^ 2)` in
`k[x] ⧸ (x ^ p ^ 2)`. This is the coordinate map of the quotient map from `α_{p²}` onto the image
of its relative Frobenius `α_{p²} → α_{p²}⁽ᵖ⁾`, `x ↦ x ^ p`. Since `α_{p²}` is defined over `𝔽_p`,
its Frobenius twist is `α_{p²}` again, and the image is the subgroup `α_p`.

The proof has four steps.

* Every finite subset of a commutative Hopf algebra lies in a finitely generated Hopf subalgebra,
  so `f` is approximated by morphisms between finitely generated Hopf subalgebras of `H` and `K`.
  Faithful flatness of all these finite-type approximations implies faithful flatness of `f`
  (`TauCeti.CommHopfAlgCat.faithfullyFlat_of_forall_finiteType`): a relation in `K` with
  coefficients from `H`, or an equation `1 = ∑ bᵢ f(mᵢ)` with `mᵢ` in a maximal ideal of `H`,
  involves only finitely many elements.
* Faithful flatness descends from an algebraic closure
  (`CommHopfAlgCat.Hom.faithfullyFlat_of_faithfullyFlat_baseChangeMap`), so the base field may be
  taken algebraically closed.
* If `H` is reduced and of finite type over an algebraically closed field, then `f` is faithfully
  flat by generic freeness and translation (`TauCeti.CommHopfAlgCat.faithfullyFlat_of_dominant`).
  In characteristic zero `H` is always reduced, by Cartier's theorem.
* In characteristic `p`, let `H₀` be the Hopf subalgebra of `p ^ n`-th powers of `H`
  (`TauCeti.iterateFrobeniusRange`), which is reduced for large `n`. The composite `H₀ → H → K`
  is faithfully flat by the previous step. The quotient `H ⧸ H₀⁺H` has nilpotent augmentation
  ideal, so `K ⧸ H₀⁺K` is free over it
  (`CommHopfAlgCat.Hom.free_of_injective_of_isNilpotent_augmentation`). These two facts give
  faithful flatness of `f` (`CommHopfAlgCat.Hom.faithfullyFlat_of_comp_of_kernelCompositeMap`).

## Main declarations

* `TauCeti.CommHopfAlgCat.faithfullyFlat_of_forall_finiteType`: faithful flatness is detected on
  finite-type approximations.
* `CommHopfAlgCat.Hom.faithfullyFlat_of_injective`: an injective morphism of commutative Hopf
  algebras over a field is faithfully flat.
* `CommHopfAlgCat.Hom.faithfullyFlat_iff_injective`: a morphism of commutative Hopf algebras over
  a field is faithfully flat exactly when it is injective.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§3.3 and 14.1–14.2.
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

/-- Over an algebraically closed field, an injective morphism `f : H ⟶ K` of finite-type
commutative Hopf algebras is faithfully flat as soon as the Hopf subalgebra of `p ^ n`-th powers
of `H` is reduced. The composite of `f` with the inclusion of that subalgebra is faithfully flat
because its source is reduced, and the restriction of `f` to the kernels of the two quotient maps
is faithfully flat because its source is infinitesimal. -/
private theorem faithfullyFlat_of_injective_of_isReduced_iterateFrobeniusRange [IsAlgClosed k]
    [Algebra.FiniteType k H] [Algebra.FiniteType k K] (p n : ℕ) [ExpChar k p] [PerfectRing k p]
    [ExpChar H p] [IsReduced (iterateFrobeniusRange k H p n)] (f : H ⟶ K)
    (hf : Function.Injective f.hom) : f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hA : (iterateFrobeniusRange k H p n).IsHopfSubalgebra :=
    isHopfSubalgebra_iterateFrobeniusRange k H p n
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have hιf : (hopfSubalgebraι hA ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat :=
    faithfullyFlat_of_dominant _ (RingHom.denseRange_comap_of_injective _
      (hf.comp (hopfSubalgebraι_injective hA)))
  -- The restriction of `f` to kernels is injective with infinitesimal source.
  have hker : (kernelCompositeMap (hopfSubalgebraι hA) f).hom.toAlgHom.toRingHom.FaithfullyFlat :=
    _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective_of_isNilpotent_augmentation _
      ((hopfSubalgebraι hA).kernelCompositeMap_injective f hιf.flat hf)
      (isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι hA
        (IsNoetherian.noetherian _) fun x _ ↦
          ⟨p ^ n, (pow_pos (expChar_pos k p) n).ne', pow_mem_iterateFrobeniusRange k n x⟩)
  exact f.faithfullyFlat_of_comp_of_kernelCompositeMap (hopfSubalgebraι hA) hιf hker

/-- An injective morphism of finite-type commutative Hopf algebras over an algebraically closed
field is faithfully flat. In characteristic zero the source is reduced by Cartier's theorem; in
characteristic `p` the Hopf subalgebra of `p ^ n`-th powers of the source is reduced for large
`n`. -/
private theorem faithfullyFlat_of_injective_of_isAlgClosed [IsAlgClosed k]
    [Algebra.FiniteType k H] [Algebra.FiniteType k K] (f : H ⟶ K)
    (hf : Function.Injective f.hom) : f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : Nontrivial H := Bialgebra.nontrivial k
  have : ExpChar H p := expChar_of_injective_algebraMap (algebraMap k H).injective p
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨n, hn⟩ : ∃ n, IsReduced (iterateFrobeniusRange k H p n) := by
    have hp' := hp
    rcases hp' with _ | ⟨hprime⟩
    · have : IsReduced H := HopfAlgebra.isReduced_of_charZero k H
      exact ⟨0, isReduced_of_injective (iterateFrobeniusRange k H 1 0).val Subtype.val_injective⟩
    · exact exists_isReduced_iterateFrobeniusRange k H p hprime.one_lt
  exact faithfullyFlat_of_injective_of_isReduced_iterateFrobeniusRange p n f hf

/-- An injective morphism of finite-type commutative Hopf algebras over a field is faithfully
flat, by descent from an algebraic closure. -/
private theorem faithfullyFlat_of_injective_of_finiteType [Algebra.FiniteType k H]
    [Algebra.FiniteType k K] (f : H ⟶ K) (hf : Function.Injective f.hom) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  f.faithfullyFlat_of_faithfullyFlat_baseChangeMap <|
    faithfullyFlat_of_injective_of_isAlgClosed (baseChangeMap (K := AlgebraicClosure k) f)
      (baseChangeMap_injective f hf)

/-- **An injective morphism of commutative Hopf algebras over a field is faithfully flat.** In
particular a commutative Hopf algebra over a field is faithfully flat over each of its Hopf
subalgebras. Neither algebra needs to be reduced or of finite type. Geometrically, a homomorphism
of affine groups over a field whose coordinate map is injective is faithfully flat. -/
theorem _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective (f : H ⟶ K)
    (hf : Function.Injective f.hom) : f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_forall_finiteType f fun _ _ _ _ _ _ g hi _ hg ↦
    faithfullyFlat_of_injective_of_finiteType g (injective_hom_of_comp_eq hg hf hi)

/-- A morphism of commutative Hopf algebras over a field is faithfully flat exactly when it is
injective. -/
theorem _root_.CommHopfAlgCat.Hom.faithfullyFlat_iff_injective (f : H ⟶ K) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat ↔ Function.Injective f.hom :=
  ⟨fun h ↦ h.injective, f.faithfullyFlat_of_injective⟩

end TauCeti.CommHopfAlgCat
