/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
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
* `SSet.isWeakHomotopyEquivalence_inl_of_isPushout`, **left properness**: weak homotopy
  equivalences are stable under cobase change along monomorphisms.
* `SSet.isWeakHomotopyEquivalence_of_sup_eq_top`: a map is a weak homotopy equivalence when its
  restrictions to two subcomplexes covering the source, and to their intersection, are. This is the
  form used in inductions over the simplices of a simplicial set.
* `SSet.isWeaklyContractible_of_sup_eq_top`: a simplicial set covered by two weakly contractible
  subcomplexes with weakly contractible intersection is weakly contractible.
* `SSet.not_isWeakHomotopyEquivalence_of_isPushout_boundary_one`: the simplicial circle is not
  weakly contractible, so that the gluing lemma fails without the monomorphisms.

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

/-- **The gluing lemma.** Consider a map from the span `B ⟵ A ⟶ C` to the span `B' ⟵ A' ⟶ C'`,
where `A ⟶ B` and `A' ⟶ B'` are monomorphisms. If its three components are weak homotopy
equivalences, then so is the induced map of the pushouts. The compatibility `g ≫ c = a ≫ g'` of the
map of spans is not assumed, since it follows from the others: `C' ⟶ P'` is a monomorphism. -/
theorem isWeakHomotopyEquivalence_of_isPushout_of_isPushout {A B C P A' B' C' P' : SSet.{u}}
    {i : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    {i' : A' ⟶ B'} {g' : A' ⟶ C'} {l' : B' ⟶ P'} {r' : C' ⟶ P'} [Mono i] [Mono i']
    (sq : IsPushout i g l r) (sq' : IsPushout i' g' l' r')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f : P ⟶ P'}
    [IsWeakHomotopyEquivalence a] [IsWeakHomotopyEquivalence b] [IsWeakHomotopyEquivalence c]
    (hi : i ≫ b = a ≫ i') (hl : l ≫ f = b ≫ l') (hr : r ≫ f = c ≫ r') :
    IsWeakHomotopyEquivalence f where
  bijective_mapπ₀_pre_app Z _ := by
    have : Mono r' :=
      (monomorphisms SSet.{u}).of_isPushout sq'.flip (monomorphisms.infer_property i')
    have hg : g ≫ c = a ≫ g' := by
      rw [← cancel_mono r', Category.assoc, ← hr, ← sq.w_assoc, hl, reassoc_of% hi, sq'.w,
        Category.assoc]
    have hZ {U V V' W : SSet.{u}} {s : U ⟶ V} {t : V ⟶ W} {s' : U ⟶ V'} {t' : V' ⟶ W}
        (h : s ≫ t = s' ≫ t') :
        (pre t).app Z ≫ (pre s).app Z = (pre t').app Z ≫ (pre s').app Z := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]
    have := isWeakHomotopyEquivalence_of_isPullback_of_isPullback
      (sq'.isPullback_pre_app Z) (sq.isPullback_pre_app Z) (e := (pre b).app Z)
      (x := (pre a).app Z) (y := (pre c).app Z) (f := (pre f).app Z)
      (hZ hi) (hZ hg) (hZ hl) (hZ hr)
    exact IsWeakHomotopyEquivalence.bijective_mapπ₀ _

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

/-- The simplicial circle, which is the pushout `S` of `Δ[1] ⟵ ∂Δ[1] ⟶ Δ[0]`, is not weakly
contractible: the map to the nerve of the group `ℤ` sending its edge to `1` is not homotopic to a
constant map.

So the gluing lemma `SSet.isWeakHomotopyEquivalence_of_isPushout_of_isPushout` fails without the
assumption that `A' ⟶ B'` is a monomorphism. The proof adapts that of
`SSet.not_isWeaklyContractible_boundary_two`. Indeed, the three components of the map from the span
`Δ[1] ⟵ ∂Δ[1] ⟶ Δ[0]` to the span `Δ[0] ⟵ ∂Δ[1] ⟶ Δ[0]`, whose pushout is `Δ[0]`, are weak
homotopy equivalences. -/
theorem not_isWeakHomotopyEquivalence_of_isPushout_boundary_one {S : SSet.{u}} {l : Δ[1] ⟶ S}
    {r : Δ[0] ⟶ S} {t : (∂Δ[1] : SSet.{u}) ⟶ Δ[0]} (sq : IsPushout ∂Δ[1].ι t l r) (p : S ⟶ Δ[0]) :
    ¬ IsWeakHomotopyEquivalence p := by
  rw [← isWeaklyContractible_iff_isWeakHomotopyEquivalence]
  intro _
  let G := Multiplicative (ULift.{u} ℤ)
  let g : G := Multiplicative.ofAdd (ULift.up 1)
  let N : SSet.{u} := nerve (SingleObj G)
  have hN (x y : N _⦋0⦌) : x = y := ComposableArrows.ext₀ (Subsingleton.elim _ _)
  let γ : N _⦋1⦌ := (nerve.edgeMk (C := SingleObj G) (x := SingleObj.star G)
    (y := SingleObj.star G) g).edge
  -- The map from `S` sending its edge to `g`.
  let φ : S ⟶ N := sq.desc (yonedaEquiv.symm γ) (const (N.δ 0 γ))
    (boundary.hom_ext fun _ ↦ yonedaEquiv.injective (hN _ _))
  obtain ⟨z, ⟨H⟩⟩ := IsWeaklyContractible.exists_homotopy_const φ
  -- Both ends of the edge of `S` are its vertex, so a homotopy forces its value `g` to be `1`.
  have hδ (i : Fin 2) : S.δ i (yonedaEquiv l) = yonedaEquiv r := by
    have ht : boundary.ι i ≫ t = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.w]
    simp [reassoc_of% ht]
  have hφ : φ.app _ (yonedaEquiv l) = γ := by
    rw [← yonedaEquiv_comp, sq.inl_desc, Equiv.apply_symm_apply]
  have h := nerve.edgeElem_homotopy H (yonedaEquiv l)
  rw [hδ, hδ, nerve.edgeElem_const_app, mul_one, hφ] at h
  exact absurd (mul_eq_right.1 h.symm : g = 1) (by decide)

end SSet
