/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Groupoid.Basic
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic

import Mathlib.Algebra.BigOperators.Field
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Masses of homotopy fibres and the mass Fubini formula

For a functor `F : C ⥤ D` and an object `d : D`, the category `CostructuredArrow F d` has as
objects the pairs `(x, φ : F.obj x ⟶ d)`, and as morphisms `(x, φ) ⟶ (x', φ')` the arrows
`a : x ⟶ x'` with `F.map a ≫ φ' = φ`. When `C` and `D` are groupoids every `φ` is an isomorphism,
and this is the homotopy fibre of `F` over `d`; its projection to `C` forgetting `φ` is
`CategoryTheory.CostructuredArrow.proj`. Mathlib already shows that it is invariant under
equivalences of the source (`CategoryTheory.CostructuredArrow.isEquivalence_pre`), fully faithful
functors on the target (`CategoryTheory.CostructuredArrow.isEquivalence_post`) and isomorphisms of
the base point (`CategoryTheory.CostructuredArrow.mapIso`), so by
`CategoryTheory.Equivalence.groupoidMass_eq` all of these preserve its mass.

Two pairs with the same first component `x` are isomorphic exactly when the arrows lie in one orbit
of the automorphism group `Aut x` acting on `F.obj x ⟶ d` by precomposition, and the automorphisms
of `(x, φ)` form the stabilizer of `φ`. Orbit–stabilizer then computes the mass of the fibre as

  `mass (CostructuredArrow F d) = ∑_{[x]} #(F.obj x ⟶ d) / #Aut x`

(`CategoryTheory.Functor.groupoidMass_costructuredArrow`). If `D` is a groupoid, `F.obj x ⟶ d`
is empty unless `F.obj x ≅ d`, in which case it has `#Aut d` elements. Summing over the isomorphism
classes of `D` gives the **mass Fubini formula**
(`CategoryTheory.Functor.groupoidMass_eq_finsum_groupoidMass_costructuredArrow`)

  `mass C = ∑_{[d]} mass (CostructuredArrow F d) / #Aut d`.

Counting a groupoid of points by first counting the fibres of a map to another groupoid is how
the masses of moduli groupoids are decomposed: for instance, sheaves with a nilpotent endomorphism
are counted by summing the fibres of the functor forgetting the endomorphism, and flags of
sheaves by summing the fibres of the functor taking the associated graded object.

For a homomorphism `f : G →* H` into a finite group the objects of the homotopy fibre of the induced
functor `SingleObj G ⥤ SingleObj H` are the elements of `H`, permuted by `G` through `f`, and its
mass is `#H / #G` (`MonoidHom.groupoidMass_costructuredArrow_mapHom`).

The mass of a fibre is an instance of a general orbit–stabilizer count
(`TauCeti.groupoidMass_eq_finsum_of_orbits`): if the isomorphism classes of a category are indexed
by the orbits of groups `G i` on finite types `X i`, with automorphism groups the stabilizers, its
mass is `∑_i #X i / #G i`.

## Main results

* `TauCeti.groupoidMass_eq_finsum_of_orbits`: the mass of a category whose isomorphism classes
  are orbits, with the stabilizers as automorphism groups, is `∑_i #X i / #G i`.
* `CategoryTheory.Functor.groupoidMass_costructuredArrow`: the mass of a fibre is
  `∑_{[x]} #(F.obj x ⟶ d) / #Aut x`.
* `CategoryTheory.Functor.groupoidMass_eq_finsum_groupoidMass_costructuredArrow`: the mass
  Fubini formula for a functor into a groupoid.
* `MonoidHom.groupoidMass_costructuredArrow_mapHom`: the homotopy fibre of a homomorphism
  `G →* H` into a finite group has mass `#H / #G`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §§2.1–2.2 and §§3.2–3.3, for this use of fibre masses.
* J. C. Baez, J. Dolan, *From finite sets to Feynman diagrams*, in Mathematics Unlimited — 2001
  and Beyond, Springer (2001), for groupoid cardinality.
-/

public section

open CategoryTheory Function MulAction

universe v₁ v₂ u₁ u₂

namespace TauCeti

section Fibre

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (d : D)

/-- The automorphisms of `x` act on the arrows `F.obj x ⟶ d` by precomposition with the image of
the inverse. Two objects of `CostructuredArrow F d` over `x` are isomorphic exactly when their
arrows lie in one orbit. -/
@[instance_reducible]
private def precompMulAction (x : C) : MulAction (Aut x) (F.obj x ⟶ d) where
  smul a φ := F.map a.asIso.inv ≫ φ
  -- The ascriptions unfold the `smul` just defined.
  one_smul φ := (by simp : F.map (1 : Aut x).asIso.inv ≫ φ = φ)
  mul_smul a b φ :=
    (by simp : F.map (a * b).asIso.inv ≫ φ = F.map a.asIso.inv ≫ F.map b.asIso.inv ≫ φ)

attribute [local instance] precompMulAction

private theorem precomp_smul_def {x : C} (a : Aut x) (φ : F.obj x ⟶ d) :
    a • φ = F.map a.asIso.inv ≫ φ := (rfl)

/-- The automorphisms of `(x, φ)` in `CostructuredArrow F d` are the stabilizer of `φ` in
`Aut x`. -/
private def autMkEquivStabilizer {x : C} (φ : F.obj x ⟶ d) :
    Aut (CostructuredArrow.mk φ) ≃ stabilizer (Aut x) φ where
  toFun e := ⟨.of ((CostructuredArrow.proj F d).mapIso e.asIso.symm), by
    rw [mem_stabilizer_iff, precomp_smul_def]
    simpa using CostructuredArrow.w e.asIso.hom⟩
  invFun a := .of (CostructuredArrow.isoMk a.val.asIso.symm
    (by simpa [precomp_smul_def] using mem_stabilizer_iff.mp a.property))
  left_inv e := by
    ext
    simp
  right_inv a := by
    ext
    simp

end Fibre

/-- **Masses from orbits.** Suppose that the isomorphism classes of a category `D` are the objects
`s (i, ω)`, each met once, for `i` in a finite type and `ω` an orbit of a group `G i` acting on a
finite type `X i`, and that `s (i, ω)` has as many automorphisms as a point of `ω` has stabilizing
elements. Then by orbit–stabilizer the mass of `D` is `∑_i #X i / #G i`. -/
theorem groupoidMass_eq_finsum_of_orbits {D : Type u₂} [Category.{v₂} D] {ι : Type*} [Finite ι]
    {G X : ι → Type*} [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)] [∀ i, Finite (X i)]
    (s : (Σ i, orbitRel.Quotient (G i) (X i)) → D)
    (hs : Bijective fun j => (⟦s j⟧ : _root_.Quotient (isIsomorphicSetoid D)))
    (haut : ∀ i (ω : orbitRel.Quotient (G i) (X i)),
      Nat.card (Aut (s ⟨i, ω⟩)) = Nat.card (stabilizer (G i) ω.out)) :
    groupoidMass D = ∑ᶠ i, (Nat.card (X i) : ℚ) / Nat.card (G i) := by
  rw [groupoidMass_eq_finsum s hs]
  have := Fintype.ofFinite ι
  have (i : ι) : Fintype (X i) := Fintype.ofFinite _
  have (i : ι) : Fintype (orbitRel.Quotient (G i) (X i)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Orbit–stabilizer: `∑_{orbits} 1 / #Stab = #X i / #G i`.
  have h := inv_natCard_mul_sum_eq_sum_quotient (G := G i) (X := X i) (K := ℚ) (fun _ => 1)
    fun _ _ => rfl
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [div_eq_inv_mul, Nat.card_eq_fintype_card (α := X i), h]
  exact Finset.sum_congr rfl fun ω _ => by rw [haut]

/-- In a groupoid, an arrow `a ⟶ h.out` into the representative of an isomorphism class `h`
forces `a` to lie in `h`, so there are no such arrows when it does not. -/
private theorem isEmpty_hom_out {D : Type u₂} [Groupoid.{v₂} D] {a : D}
    {h : _root_.Quotient (isIsomorphicSetoid D)} (hh : h ≠ ⟦a⟧) : IsEmpty (a ⟶ h.out) :=
  ⟨fun f => hh (by rw [← h.out_eq]; exact Quotient.sound ⟨(asIso f).symm⟩)⟩

/-- In a groupoid with finite automorphism groups, the arrows from `a` to the representatives of
the isomorphism classes, each weighted by the inverse order of the automorphism group of its
target, have total weight one: only the class of `a` contributes, and there the arrows form a
torsor under the automorphisms of the target. -/
private theorem finsum_natCard_hom_div_natCard_aut {D : Type u₂} [Groupoid.{v₂} D]
    [∀ y : D, Finite (Aut y)] (a : D) :
    ∑ᶠ h : _root_.Quotient (isIsomorphicSetoid D),
      (Nat.card (a ⟶ h.out) : ℚ) / Nat.card (Aut h.out) = 1 := by
  rw [finsum_eq_single _ ⟦a⟧]
  · rw [Groupoid.natCard_hom_eq_natCard_aut
      (Quotient.mk_out (s := isIsomorphicSetoid D) a).some.inv]
    exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · intro h hh
    have := isEmpty_hom_out hh
    simp

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

section Fibre

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (d : D)

attribute [local instance] precompMulAction

/-- **The mass of a homotopy fibre.** For a functor `F : C ⥤ D` and `d : D`, the category of pairs
`(x, φ : F.obj x ⟶ d)` has mass `∑_{[x]} #(F.obj x ⟶ d) / #Aut x`, the sum running over the
isomorphism classes of `C`. An object `x` with infinitely many automorphisms contributes `0` to
both sides. -/
theorem groupoidMass_costructuredArrow [Finite (_root_.Quotient (isIsomorphicSetoid C))]
    [∀ x : C, Finite (F.obj x ⟶ d)] :
    groupoidMass (CostructuredArrow F d) =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card (F.obj c.out ⟶ d) : ℚ) / Nat.card (Aut c.out) := by
  -- Each isomorphism class of the fibre lies over one class `c` of `C`, and the classes over `c`
  -- are the orbits of `Aut c.out` on `F.obj c.out ⟶ d`.
  let s : (Σ c : _root_.Quotient (isIsomorphicSetoid C),
      orbitRel.Quotient (Aut c.out) (F.obj c.out ⟶ d)) → CostructuredArrow F d :=
    fun i => CostructuredArrow.mk i.2.out
  have hs : Bijective fun i =>
      (⟦s i⟧ : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow F d))) := by
    refine ⟨fun ⟨c, ω⟩ ⟨c', ω'⟩ h => ?_, fun q => ?_⟩
    · obtain ⟨e⟩ := _root_.Quotient.exact h
      obtain rfl : c = c' :=
        _root_.Quotient.out_equiv_out.mp ⟨(CostructuredArrow.proj F d).mapIso e⟩
      have hω : ω = ω' := by
        refine _root_.Quotient.out_equiv_out.mp (orbitRel_apply.mpr (mem_orbit_iff.mpr
          ⟨.of ((CostructuredArrow.proj F d).mapIso e).symm, ?_⟩))
        rw [precomp_smul_def]
        exact CostructuredArrow.w e.hom
      rw [hω]
    · induction q using _root_.Quotient.inductionOn with
      | h e =>
        let i : (⟦e.left⟧ : _root_.Quotient (isIsomorphicSetoid C)).out ≅ e.left :=
          (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) e.left).some
        let φ : F.obj (⟦e.left⟧ : _root_.Quotient (isIsomorphicSetoid C)).out ⟶ d :=
          F.map i.hom ≫ e.hom
        obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
          (_root_.Quotient.exact (_root_.Quotient.out_eq (⟦φ⟧ : orbitRel.Quotient
            (Aut (⟦e.left⟧ : _root_.Quotient (isIsomorphicSetoid C)).out) _))))
        refine ⟨⟨⟦e.left⟧, ⟦φ⟧⟩, _root_.Quotient.sound ⟨CostructuredArrow.isoMk
          (a.asIso.symm ≪≫ i) ?_⟩⟩
        refine Eq.trans ?_ ha
        rw [precomp_smul_def]
        simp [φ]
  exact groupoidMass_eq_finsum_of_orbits s hs fun c ω =>
    Nat.card_congr (autMkEquivStabilizer F d ω.out)

end Fibre

section Groupoid

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Groupoid.{v₂} D]

/-- **Mass Fubini.** For a functor `F` from a category `C` with finitely many isomorphism classes
to a groupoid `D` with finite automorphism groups,

  `mass C = ∑_{[d]} mass (CostructuredArrow F d) / #Aut d`,

the sum running over the isomorphism classes of `D`. Only the finitely many classes met by `F`
contribute. An object of `C` with infinitely many automorphisms contributes `0` to both sides. -/
theorem groupoidMass_eq_finsum_groupoidMass_costructuredArrow (F : C ⥤ D)
    [Finite (_root_.Quotient (isIsomorphicSetoid C))] [∀ y : D, Finite (Aut y)] :
    groupoidMass C = ∑ᶠ h : _root_.Quotient (isIsomorphicSetoid D),
      groupoidMass (CostructuredArrow F h.out) / Nat.card (Aut h.out) := by
  have := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid C))
  rw [finsum_congr fun h => by
    rw [groupoidMass_costructuredArrow F h.out, finsum_eq_sum_of_fintype, Finset.sum_div]]
  rw [groupoidMass_eq_finsum_out, finsum_eq_sum_of_fintype, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun c _ => ?_
    -- Only the class of `F.obj c.out` contributes, with weight `1 / #Aut c.out`.
    simp_rw [div_right_comm _ (Nat.card (Aut c.out) : ℚ),
      div_eq_mul_inv _ (Nat.card (Aut c.out) : ℚ)]
    rw [← finsum_mul, finsum_natCard_hom_div_natCard_aut, one_mul]
  · intro c _
    refine (Set.finite_singleton (⟦F.obj c.out⟧ : _root_.Quotient (isIsomorphicSetoid D))).subset
      fun h hh => ?_
    by_contra hne
    have := isEmpty_hom_out (a := F.obj c.out) hne
    simp at hh

end Groupoid

end CategoryTheory.Functor

namespace MonoidHom

open TauCeti

/-- The homotopy fibre of the functor `SingleObj G ⥤ SingleObj H` induced by a homomorphism
`f : G →* H` into a finite group has mass `#H / #G`: its objects are the elements of `H`, permuted
by `G` through `f`. For instance the fibre of the identity of a finite group has mass one, the
fibre of the inclusion of a subgroup has mass its index, and the fibre of a surjection with kernel
`K` has mass `1 / #K`. -/
theorem groupoidMass_costructuredArrow_mapHom {G : Type u₁} {H : Type u₂} [Group G] [Group H]
    [Finite H] (f : G →* H) :
    groupoidMass (CostructuredArrow (SingleObj.mapHom G H f) (SingleObj.star H)) =
      Nat.card H / Nat.card G := by
  have : Unique (_root_.Quotient (isIsomorphicSetoid (SingleObj G))) :=
    ⟨⟨⟦SingleObj.star G⟧⟩, fun c => Quotient.inductionOn c fun _ => rfl⟩
  have hG (x : SingleObj G) : Nat.card (Aut x) = Nat.card G :=
    Nat.card_congr ((Units.toAut G).toEquiv.symm.trans toUnits.toEquiv.symm)
  -- The arrows `F.obj x ⟶ SingleObj.star H` are the elements of `H`.
  have hH (x : SingleObj G) :
      Nat.card ((SingleObj.mapHom G H f).obj x ⟶ SingleObj.star H) = Nat.card H :=
    Nat.card_congr ((End.homEquiv (X := SingleObj.star H)).symm.trans
      (SingleObj.toEnd H).toEquiv.symm)
  have (x : SingleObj G) : Finite ((SingleObj.mapHom G H f).obj x ⟶ SingleObj.star H) :=
    Nat.finite_of_card_ne_zero (by rw [hH]; exact Nat.card_pos.ne')
  rw [Functor.groupoidMass_costructuredArrow, finsum_unique, hG, hH]

end MonoidHom
