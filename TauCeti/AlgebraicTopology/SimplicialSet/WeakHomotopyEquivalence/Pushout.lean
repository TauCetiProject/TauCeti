/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback
import TauCeti.CategoryTheory.Monoidal.Closed.Pushout

/-!
# The gluing lemma for weak homotopy equivalences of simplicial sets

Weak homotopy equivalences are tested here by mapping into Kan complexes
(`SSet.IsWeakHomotopyEquivalence`), and the results of this file use neither geometric realization
nor any finiteness or Kan condition on the simplicial sets which are glued.

* `SSet.isWeakHomotopyEquivalence_of_isPushout_of_isPushout`, the **gluing lemma**: a map of spans
  `B ⟵ A ⟶ C`, in which the legs `A ⟶ B` are monomorphisms, whose three components are weak
  homotopy equivalences induces a weak homotopy equivalence of the pushouts.
  `SSet.isWeakHomotopyEquivalence_pre_app_of_isPushout_of_isPushout` is the same statement for the
  maps into one fixed Kan complex.
* `SSet.isWeakHomotopyEquivalence_inl_of_isPushout`, **left properness**: weak homotopy
  equivalences are stable under cobase change along monomorphisms.
* `SSet.isWeakHomotopyEquivalence_of_sup_eq_top`: let a map send two subcomplexes `A` and `B`
  covering the source into two subcomplexes `A'` and `B'` covering the target. If its restrictions
  `A ⟶ A'`, `B ⟶ B'` and `A ⊓ B ⟶ A' ⊓ B'` are weak homotopy equivalences, then so is the map.
  This is the form used in inductions over the simplices of a simplicial set.
* `SSet.isWeaklyContractible_of_sup_eq_top`: a simplicial set covered by two weakly contractible
  subcomplexes with weakly contractible intersection is weakly contractible.

The gluing lemma fails without the assumption that the leg `A' ⟶ B'` of the target span is a
monomorphism. Indeed, the three components of the map from the span `Δ[1] ⟵ ∂Δ[1] ⟶ Δ[0]` to the
span `Δ[0] ⟵ ∂Δ[1] ⟶ Δ[0]` are weak homotopy equivalences, but the pushout of the first span is the
simplicial circle, which is not weakly contractible
(`SSet.not_isWeaklyContractible_of_isPushout_boundary_one`), and that of the second is `Δ[0]`.

For a Kan complex `Z`, the functor `Fun(-, Z)` sends pushout squares to pullback squares,
monomorphisms to Kan fibrations and weak homotopy equivalences to weak homotopy equivalences
(`SSet.isWeakHomotopyEquivalence_pre_app`). So the gluing lemma follows from the invariance under
weak homotopy equivalence of pullbacks along Kan fibrations,
`SSet.isWeakHomotopyEquivalence_of_isPullback_of_isPullback`.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section II.8.
* J. Lurie, *Kerodon*, Section 3.4.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  MorphismProperty

open scoped Simplicial

namespace SSet

variable {X Y : SSet.{u}}

/-- The gluing lemma for maps into a fixed Kan complex `Z`. Consider a map from the span
`B ⟵ A ⟶ C` to the span `B' ⟵ A' ⟶ C'`, where `A ⟶ B` and `A' ⟶ B'` are monomorphisms. If
restriction of maps into `Z` along each of its three components is a weak homotopy equivalence, then
so is restriction along the induced map of the pushouts. The compatibility `g ≫ c = a ≫ g'` of the
map of spans is not assumed, since it follows from the others: `C' ⟶ P'` is a monomorphism. -/
theorem isWeakHomotopyEquivalence_pre_app_of_isPushout_of_isPushout
    {A B C P A' B' C' P' : SSet.{u}} {i : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    {i' : A' ⟶ B'} {g' : A' ⟶ C'} {l' : B' ⟶ P'} {r' : C' ⟶ P'} [Mono i] [Mono i']
    (sq : IsPushout i g l r) (sq' : IsPushout i' g' l' r')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f : P ⟶ P'} (Z : SSet.{u}) [KanComplex Z]
    [IsWeakHomotopyEquivalence ((pre a).app Z)] [IsWeakHomotopyEquivalence ((pre b).app Z)]
    [IsWeakHomotopyEquivalence ((pre c).app Z)]
    (hi : i ≫ b = a ≫ i') (hl : l ≫ f = b ≫ l') (hr : r ≫ f = c ≫ r') :
    IsWeakHomotopyEquivalence ((pre f).app Z) := by
  have : Mono r' :=
    (monomorphisms SSet.{u}).of_isPushout sq'.flip (monomorphisms.infer_property i')
  have hg : g ≫ c = a ≫ g' := by
    rw [← cancel_mono r', Category.assoc, ← hr, ← sq.w_assoc, hl, reassoc_of% hi, sq'.w,
      Category.assoc]
  have hZ {U V V' W : SSet.{u}} {s : U ⟶ V} {t : V ⟶ W} {s' : U ⟶ V'} {t' : V' ⟶ W}
      (h : s ≫ t = s' ≫ t') :
      (pre t).app Z ≫ (pre s).app Z = (pre t').app Z ≫ (pre s').app Z := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]
  exact isWeakHomotopyEquivalence_of_isPullback_of_isPullback
    (sq'.isPullback_pre_app Z) (sq.isPullback_pre_app Z) (e := (pre b).app Z)
    (x := (pre a).app Z) (y := (pre c).app Z) (f := (pre f).app Z)
    (hZ hi) (hZ hg) (hZ hl) (hZ hr)

/-- **The gluing lemma.** Consider a map from the span `B ⟵ A ⟶ C` to the span `B' ⟵ A' ⟶ C'`,
where `A ⟶ B` and `A' ⟶ B'` are monomorphisms. If its three components are weak homotopy
equivalences, then so is the induced map of the pushouts. -/
theorem isWeakHomotopyEquivalence_of_isPushout_of_isPushout {A B C P A' B' C' P' : SSet.{u}}
    {i : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    {i' : A' ⟶ B'} {g' : A' ⟶ C'} {l' : B' ⟶ P'} {r' : C' ⟶ P'} [Mono i] [Mono i']
    (sq : IsPushout i g l r) (sq' : IsPushout i' g' l' r')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f : P ⟶ P'}
    [IsWeakHomotopyEquivalence a] [IsWeakHomotopyEquivalence b] [IsWeakHomotopyEquivalence c]
    (hi : i ≫ b = a ≫ i') (hl : l ≫ f = b ≫ l') (hr : r ≫ f = c ≫ r') :
    IsWeakHomotopyEquivalence f where
  bijective_mapπ₀_pre_app Z _ :=
    have := isWeakHomotopyEquivalence_pre_app_of_isPushout_of_isPushout sq sq' Z hi hl hr
    IsWeakHomotopyEquivalence.bijective_mapπ₀ _

/-- **Left properness**: the cobase change of a weak homotopy equivalence `g : A ⟶ C` along a
monomorphism `A ⟶ B` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_inl_of_isPushout {A B C P : SSet.{u}} {i : A ⟶ B} {g : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} [Mono i] (sq : IsPushout i g l r) [IsWeakHomotopyEquivalence g] :
    IsWeakHomotopyEquivalence l :=
  isWeakHomotopyEquivalence_of_isPushout_of_isPushout (.of_id_snd (f := i)) sq (a := 𝟙 A)
    (b := 𝟙 B) (c := g) (by simp) rfl sq.w

section Subcomplex

/-- **The gluing lemma for subcomplexes.** Let `f : X ⟶ Y` map the subcomplexes `A` and `B`, which
cover `X`, to the subcomplexes `A'` and `B'`, which cover `Y`. If the restrictions `A ⟶ A'`,
`B ⟶ B'` and `A ⊓ B ⟶ A' ⊓ B'` of `f` are weak homotopy equivalences, then so is `f`. -/
theorem isWeakHomotopyEquivalence_of_sup_eq_top {f : X ⟶ Y} {A B : X.Subcomplex}
    {A' B' : Y.Subcomplex} (h : A ⊔ B = ⊤) (h' : A' ⊔ B' = ⊤)
    {a : (A : SSet) ⟶ A'} {b : (B : SSet) ⟶ B'}
    {c : ((A ⊓ B : X.Subcomplex) : SSet) ⟶ (A' ⊓ B' : Y.Subcomplex)}
    [IsWeakHomotopyEquivalence a] [IsWeakHomotopyEquivalence b] [IsWeakHomotopyEquivalence c]
    (ha : a ≫ A'.ι = A.ι ≫ f) (hb : b ≫ B'.ι = B.ι ≫ f)
    (hc : c ≫ (A' ⊓ B').ι = (A ⊓ B).ι ≫ f) : IsWeakHomotopyEquivalence f :=
  isWeakHomotopyEquivalence_of_isPushout_of_isPushout (Subcomplex.isPushout_of_sup_eq_top h)
    (Subcomplex.isPushout_of_sup_eq_top h') (a := c) (b := a) (c := b)
    (by rw [← cancel_mono A'.ι]; simp [ha, hc]) ha.symm hb.symm

/-- A simplicial set covered by two weakly contractible subcomplexes with weakly contractible
intersection is weakly contractible. -/
theorem isWeaklyContractible_of_sup_eq_top {A B : X.Subcomplex} (h : A ⊔ B = ⊤)
    [IsWeaklyContractible A] [IsWeaklyContractible B]
    [IsWeaklyContractible (A ⊓ B : X.Subcomplex)] : IsWeaklyContractible X := by
  let t (K : SSet.{u}) : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  rw [isWeaklyContractible_iff_isWeakHomotopyEquivalence (t X)]
  exact isWeakHomotopyEquivalence_of_isPushout_of_isPushout (Subcomplex.isPushout_of_sup_eq_top h)
    (.of_id_fst (f := 𝟙 Δ[0])) (a := t _) (b := t _) (c := t _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

end Subcomplex

end SSet
