/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Connecting
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Map
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Normal levels in the tower of quotients by a free action

Let `X` be a sheaf of sets on a site with a free action of a sheaf of groups `G`, and let `N ≤ K` be
subsheaves of groups of `G`, the levels, such that `N` is normal in `K`. Normality is expressed by
an exact sequence `1 → N → K → Q → 1` of sheaves of groups, so that `Q` is the quotient sheaf
`K / N`.
This file shows that `Q` acts on the sheaf `X / N` of `N`-lattices in `X`, by
`(k N) • (N · p) = N · (k • p)`, and that the transition map `X / N ⟶ X / K` is the quotient by this
action:

* the action is free;
* two sections of `X / N` have the same image in `X / K` if and only if they differ by a section
  of `Q`.

As the transition map is locally surjective (`isLocallySurjective_levelTower_map`), this says that
`X / N` is a torsor under `K / N` over `X / K`. In particular, `X / K` is the quotient of `X / N` by
`K / N`.

A section of `Q` need not lift to `K`, but it does so locally. So the translate of a lattice `L` by
a section `q` of `Q` is defined by its sections: they are locally the `k • p` for sections `p` of
`L` and lifts `k` of `q`. The action is compatible with the maps `latticeMap` on lattices, and so
with `G`-equivariant morphisms `X ⟶ Y`, with the transition maps between normal levels, with
translations and with extension of the structure group.

## Main definitions

* `CategoryTheory.Sheaf.MulActionSheaf.Lattice.quotientSMul hE q L`: the translate of an `N`-lattice
  `L` by a section `q` of `K / N`.
* `CategoryTheory.Sheaf.MulActionSheaf.levelTowerQuotientAction X hE`: the sheaf `X / N` with the
  action of `K / N`.
* `CategoryTheory.Sheaf.MulActionSheaf.levelTowerQuotientIso X hE`: the isomorphism between the
  quotient of `X / N` by `K / N` and `X / K`.
* `CategoryTheory.Sheaf.MulActionSheaf.levelTowerQuotientActionMap hE a`: the `K / N`-equivariant
  morphism `X / N ⟶ Y / N` induced by a `G`-equivariant morphism `a : X ⟶ Y`.

## Main results

* `CategoryTheory.Sheaf.MulActionSheaf.isCancelSMul_levelTowerQuotientAction`: the action of `K / N`
  on `X / N` is free.
* `CategoryTheory.Sheaf.MulActionSheaf.levelTower_map_hom_app_eq_iff_exists_smul_eq`: the fibres of
  the transition map `X / N ⟶ X / K` are the orbits of `K / N`.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeMap_hom_app_quotientSMul` and
  `CategoryTheory.Sheaf.MulActionSheaf.levelTower_map_hom_app_quotientSMul`: the maps on lattices,
  and in particular the transition maps between normal levels, are equivariant.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), §23.3, for the tower of moduli spaces of shtukas, which has this shape.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Lattice

variable {G Q : Sheaf J GrpCat.{w}} {N K : MonoOver G} {κ : N ⟶ K} {π : K.obj.left ⟶ Q}
  {X : MulActionSheaf G} {U V : C}

/-- Membership of `k⁻¹ • p` in an `N`-lattice, for a section `k` of `K`, depends only on the image
of `k` in `Q = K / N`. -/
private lemma inv_smul_mem_carrier_iff (hE : IsGroupExtension κ.hom.left π)
    (L : Lattice N.arrow X U) {f : V ⟶ U} {k k' : K.obj.left.obj.obj (op V)}
    (hk : π.hom.app (op V) k = π.hom.app (op V) k') {p : X.sheaf.obj.obj (op V)} :
    (K.arrow.hom.app (op V) k)⁻¹ • p ∈ L.carrier f ↔
      (K.arrow.hom.app (op V) k')⁻¹ • p ∈ L.carrier f := by
  obtain ⟨n, hn⟩ := hE.exists_app_eq (b := k⁻¹ * k') (by simp [hk])
  have hn' : N.arrow.hom.app (op V) n =
      (K.arrow.hom.app (op V) k)⁻¹ * K.arrow.hom.app (op V) k' := by
    rw [← MonoOver.w κ, comp_hom_app_apply, hn, map_mul, map_inv]
  rw [← L.smul_mem_carrier_iff n (p := (K.arrow.hom.app (op V) k')⁻¹ • p), hn', mul_smul,
    smul_inv_smul]

/-- The translate of an `N`-lattice `L` by a section `q` of `Q = K / N`: its sections are locally
the `k • p` for sections `p` of `L` and lifts `k` of `q` to `K`. -/
def quotientSMul (hE : IsGroupExtension κ.hom.left π) (q : Q.obj.obj (op U))
    (L : Lattice N.arrow X U) [∀ U, IsCancelSMul (G.obj.obj U) (X.sheaf.obj.obj U)] :
    Lattice N.arrow X U where
  carrier V f := {p | ∀ ⦃W : C⦄ (g : W ⟶ V) (k : K.obj.left.obj.obj (op W)),
    π.hom.app (op W) k = Q.obj.map (g ≫ f).op q →
      (K.arrow.hom.app (op W) k)⁻¹ • X.sheaf.obj.map g.op p ∈ L.carrier (g ≫ f)}
  map_mem V W f g p hp W' h k hk := by simpa using hp (h ≫ g) k (by simpa using hk)
  smul_mem V f n p hp W g k hk := by
    -- `k⁻¹ n = (n⁻¹ k)⁻¹`, and `n⁻¹ k` is also a lift of `q`.
    have h := hp g ((κ.hom.left.hom.app (op W) (N.obj.left.obj.map g.op n))⁻¹ * k) (by
      rw [map_mul, map_inv, hE.app_app_eq_one, inv_one, one_mul, hk])
    rw [X.map_smul, ← NatTrans.naturality_apply N.arrow.hom, ← mul_smul]
    rwa [map_mul, map_inv, ← comp_hom_app_apply, MonoOver.w, mul_inv_rev, inv_inv] at h
  exists_smul_eq V f p p' hp hp' := by
    have := hE.isLocallySurjective
    refine X.exists_smul_eq_of_locally N.arrow
      (Presheaf.imageSieve_mem J π.hom (Q.obj.map f.op q)) fun W g ⟨k, hk⟩ ↦ ?_
    replace hk : π.hom.app (op W) k = Q.obj.map (g ≫ f).op q := by simpa using hk
    obtain ⟨n, hn⟩ := L.exists_smul_eq (g ≫ f) (hp g k hk) (hp' g k hk)
    -- `k n k⁻¹` takes `p` to `p'` over `W`, and belongs to `N`.
    obtain ⟨n', hn'⟩ := hE.exists_app_eq (b := k * κ.hom.left.hom.app (op W) n * k⁻¹) (by simp [hE])
    refine ⟨n', ?_⟩
    rw [← MonoOver.w κ, comp_hom_app_apply, hn', map_mul, map_mul, map_inv, ← comp_hom_app_apply,
      MonoOver.w, mul_smul, mul_smul, hn, smul_inv_smul]
  exists_mem_nonempty := by
    have := hE.isLocallySurjective
    obtain ⟨S, hS, hne⟩ := L.exists_mem_nonempty
    refine ⟨_, J.intersection_covering hS (Presheaf.imageSieve_mem J π.hom q), ?_⟩
    rintro V f ⟨hf, k, hk⟩
    obtain ⟨p, hp⟩ := hne f hf
    refine ⟨K.arrow.hom.app (op V) k • p, fun W g k' hk' ↦ ?_⟩
    rw [inv_smul_mem_carrier_iff hE L (k' := K.obj.left.obj.map g.op k), X.map_smul,
      ← NatTrans.naturality_apply K.arrow.hom, inv_smul_smul]
    · exact L.map_mem f g hp
    · rw [hk', NatTrans.naturality_apply, hk]
      simp
  mem_of_locally V f p S hS hp W g k hk := by
    refine L.mem_of_locally (g ≫ f) (J.pullback_stable g hS) fun W' h hh ↦ ?_
    have := hp (h ≫ g) hh (𝟙 W') (K.obj.left.obj.map h.op k) (by
      rw [NatTrans.naturality_apply, hk]; simp)
    simpa [X.map_smul, NatTrans.naturality_apply] using this

section QuotientSMul

variable (hE : IsGroupExtension κ.hom.left π) [∀ U, IsCancelSMul (G.obj.obj U) (X.sheaf.obj.obj U)]

/-- If a section `k` of `K` lifts `q`, then the sections of `quotientSMul hE q L` are the `p` such
that `k⁻¹ • p` is a section of `L`. -/
lemma mem_quotientSMul_carrier_iff {q : Q.obj.obj (op U)} {L : Lattice N.arrow X U} {f : V ⟶ U}
    {k : K.obj.left.obj.obj (op V)} (hk : π.hom.app (op V) k = Q.obj.map f.op q)
    {p : X.sheaf.obj.obj (op V)} :
    p ∈ (quotientSMul hE q L).carrier f ↔ (K.arrow.hom.app (op V) k)⁻¹ • p ∈ L.carrier f := by
  refine ⟨fun hp ↦ by simpa using hp (𝟙 V) k (by simpa using hk), fun hp W g k' hk' ↦ ?_⟩
  rw [inv_smul_mem_carrier_iff hE L (k' := K.obj.left.obj.map g.op k),
    NatTrans.naturality_apply K.arrow.hom, ← map_inv, ← X.map_smul]
  · exact L.map_mem f g hp
  · rw [hk', NatTrans.naturality_apply, hk]
    simp

/-- If a section `k` of `K` lifts `q`, then `k • p` is a section of `quotientSMul hE q L` if and
only if `p` is a section of `L`. -/
lemma smul_mem_quotientSMul_carrier_iff {q : Q.obj.obj (op U)} {L : Lattice N.arrow X U}
    {f : V ⟶ U} {k : K.obj.left.obj.obj (op V)} (hk : π.hom.app (op V) k = Q.obj.map f.op q)
    {p : X.sheaf.obj.obj (op V)} :
    K.arrow.hom.app (op V) k • p ∈ (quotientSMul hE q L).carrier f ↔ p ∈ L.carrier f := by
  rw [mem_quotientSMul_carrier_iff hE hk, inv_smul_smul]

/-- The translate by the image of a section `k` of `K` of the lattice generated by `p` is the
lattice generated by `k • p`. -/
@[simp]
lemma quotientSMul_ofSection (k : K.obj.left.obj.obj (op U)) (p : X.sheaf.obj.obj (op U)) :
    quotientSMul hE (π.hom.app (op U) k) (ofSection N.arrow p) =
      ofSection N.arrow (K.arrow.hom.app (op U) k • p) := by
  rw [eq_comm, ofSection_eq_iff, smul_mem_quotientSMul_carrier_iff hE (by simp),
    ← ofSection_eq_iff]

/-- Translation of lattices by sections of `Q` commutes with restriction. -/
@[simp]
lemma restrict_quotientSMul (q : Q.obj.obj (op U)) (L : Lattice N.arrow X U) (a : V ⟶ U) :
    (quotientSMul hE q L).restrict a = quotientSMul hE (Q.obj.map a.op q) (L.restrict a) := by
  ext W f p
  simp [quotientSMul]

/-- Translation by the unit section of `Q` is the identity on lattices. -/
@[simp]
lemma one_quotientSMul (L : Lattice N.arrow X U) : quotientSMul hE (1 : Q.obj.obj (op U)) L = L :=
  eq_of_forall_carrier_subset fun V f p hp ↦ by
    simpa using (mem_quotientSMul_carrier_iff hE (k := 1) (by simp)).1 hp

/-- Translation by a product of sections of `Q` is the composite of the translations. -/
lemma mul_quotientSMul (q q' : Q.obj.obj (op U)) (L : Lattice N.arrow X U) :
    quotientSMul hE (q * q') L = quotientSMul hE q (quotientSMul hE q' L) := by
  have := hE.isLocallySurjective
  refine eq_of_forall_carrier_subset fun V f p hp ↦ mem_of_locally _ f
    (J.intersection_covering (Presheaf.imageSieve_mem J π.hom (Q.obj.map f.op q))
      (Presheaf.imageSieve_mem J π.hom (Q.obj.map f.op q'))) ?_
  rintro W g ⟨⟨k, hk⟩, k', hk'⟩
  replace hk : π.hom.app (op W) k = Q.obj.map (g ≫ f).op q := by simpa using hk
  replace hk' : π.hom.app (op W) k' = Q.obj.map (g ≫ f).op q' := by simpa using hk'
  rw [mem_quotientSMul_carrier_iff hE hk, mem_quotientSMul_carrier_iff hE hk', ← mul_smul,
    ← mul_inv_rev, ← map_mul, ← mem_quotientSMul_carrier_iff hE (q := q * q') (by simp [hk, hk'])]
  exact map_mem _ f g hp

/-- Translation of lattices is compatible with a morphism `u : X ⟶ Y`, where a sheaf of groups `G'`
acts freely on `Y`, and with a change of levels from `N ≤ K` to `N' ≤ K'`. Suppose that `u` is
equivariant along `l : K ⟶ K'`, which induces `ρ : K / N ⟶ K' / N'`. If `u` maps an `N`-lattice `L`
in `X` to an `N'`-lattice `L'` in `Y`, then it maps the translate of `L` by `q` to that of `L'` by
`ρ q`. -/
lemma mapsTo_quotientSMul_carrier {G' Q' : Sheaf J GrpCat.{w}} {Y : MulActionSheaf G'}
    [∀ U, IsCancelSMul (G'.obj.obj U) (Y.sheaf.obj.obj U)] {N' K' : MonoOver G'} {κ' : N' ⟶ K'}
    {π' : K'.obj.left ⟶ Q'} (hE' : IsGroupExtension κ'.hom.left π') (u : X.sheaf ⟶ Y.sheaf)
    (l : K.obj.left ⟶ K'.obj.left)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.left.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.app U (K.arrow.hom.app U k • p) =
        K'.arrow.hom.app U (l.hom.app U k) • u.hom.app U p)
    (ρ : Q ⟶ Q') (hρ : π ≫ ρ = l ≫ π') {L : Lattice N.arrow X U} {L' : Lattice N'.arrow Y U}
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo (u.hom.app (op V)) (L.carrier f) (L'.carrier f))
    (q : Q.obj.obj (op U)) (f : V ⟶ U) :
    Set.MapsTo (u.hom.app (op V)) ((quotientSMul hE q L).carrier f)
      ((quotientSMul hE' (ρ.hom.app (op U) q) L').carrier f) := by
  have := hE.isLocallySurjective
  refine fun p hp ↦ mem_of_locally _ f (Presheaf.imageSieve_mem J π.hom (Q.obj.map f.op q)) ?_
  rintro W g ⟨k, hk⟩
  replace hk : π.hom.app (op W) k = Q.obj.map (g ≫ f).op q := by simpa using hk
  have hk' : π'.hom.app (op W) (l.hom.app (op W) k) =
      Q'.obj.map (g ≫ f).op (ρ.hom.app (op U) q) := by
    rw [← comp_hom_app_apply, ← hρ, comp_hom_app_apply, hk, NatTrans.naturality_apply]
  rw [mem_quotientSMul_carrier_iff hE' hk', ← map_inv, ← map_inv, ← NatTrans.naturality_apply, ← hu,
    map_inv]
  exact h _ ((mem_quotientSMul_carrier_iff hE hk).1 (map_mem _ f g hp))

end QuotientSMul

end Lattice

section LevelTowerAction

variable {G Q : Sheaf J GrpCat.{max u v w}} {N K : MonoOver G} {κ : N ⟶ K} {π : K.obj.left ⟶ Q}
  (X : MulActionSheaf G) [∀ U, IsCancelSMul (G.obj.obj U) (X.sheaf.obj.obj U)]
  (hE : IsGroupExtension κ.hom.left π)

/-- **The action of `K / N` on `X / N`.** Let `N ≤ K` be levels such that `N` is the kernel of a
locally surjective morphism `π : K ⟶ Q` of sheaves of groups. Then `Q` acts on the sheaf of
`N`-lattices in `X`: the image of a section `k` of `K` sends `N · p` to `N · (k • p)`.

The body is exposed because the sections of `levelTowerQuotientAction X hE` are, by definition,
lattices; use `levelTowerQuotientAction_smul` rather than unfolding the action. -/
@[expose, simps sheaf]
def levelTowerQuotientAction : MulActionSheaf Q where
  sheaf := latticeSheaf N.arrow X
  mulAction _ :=
    { smul q L := Lattice.quotientSMul hE q L
      one_smul L := Lattice.one_quotientSMul hE L
      mul_smul q q' L := Lattice.mul_quotientSMul hE q q' L }
  -- The restriction maps of `latticeSheaf` are, by its exposed definition, `Lattice.restrict`.
  map_smul _ _ a q L := Lattice.restrict_quotientSMul hE q L a.unop

variable {X}

/-- The sections of `Q` act on lattices by `Lattice.quotientSMul`. -/
lemma levelTowerQuotientAction_smul {U : Cᵒᵖ} (q : Q.obj.obj U)
    (L : Lattice N.arrow X U.unop) :
    @HSMul.hSMul _ ((levelTowerQuotientAction X hE).sheaf.obj.obj U) _ _ q L =
      Lattice.quotientSMul hE q L :=
  (rfl)

/-- The image of a section `k` of `K` sends the lattice `N · p` to `N · (k • p)`. -/
@[simp]
lemma levelTowerQuotientAction_smul_ofSection {U : Cᵒᵖ} (k : K.obj.left.obj.obj U)
    (p : X.sheaf.obj.obj U) :
    @HSMul.hSMul _ ((levelTowerQuotientAction X hE).sheaf.obj.obj U) _ _ (π.hom.app U k)
        (Lattice.ofSection N.arrow p) =
      Lattice.ofSection N.arrow (K.arrow.hom.app U k • p) :=
  Lattice.quotientSMul_ofSection hE k p

/-- The action of `K / N` on `X / N` is free. -/
instance isCancelSMul_levelTowerQuotientAction (U : Cᵒᵖ) :
    IsCancelSMul (Q.obj.obj U) ((levelTowerQuotientAction X hE).sheaf.obj.obj U) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun q (L : Lattice N.arrow X U.unop) h ↦ ?_
  replace h : Lattice.quotientSMul hE q L = L := (levelTowerQuotientAction_smul hE q L).symm.trans h
  have := hE.isLocallySurjective
  obtain ⟨S, hS, hne⟩ := L.exists_mem_nonempty
  refine Presheaf.IsSheaf.isSeparated Q.property _ _
    (J.intersection_covering hS (Presheaf.imageSieve_mem J π.hom q)) _ _ ?_
  rintro V f ⟨hf, k, hk⟩
  -- Over `V` the lattice `L` has a section `p`, and `q` lifts to `k`. Then `k • p` is a section of
  -- `L` as well, so `k` belongs to `N` and `q` is trivial.
  obtain ⟨p, hp⟩ := hne f hf
  obtain ⟨n, hn⟩ := L.exists_smul_eq f hp <| by
    simpa only [h] using (Lattice.smul_mem_quotientSMul_carrier_iff hE hk (L := L)).2 hp
  have hkn : κ.hom.left.hom.app (op V) n = k := injective_app_of_mono K.arrow (op V) <| by
    rw [← comp_hom_app_apply, MonoOver.w]
    exact IsCancelSMul.right_cancel _ _ p hn
  rw [← hk, ← hkn, hE.app_app_eq_one, map_one]

/-- **The transition map is the quotient by `K / N`.** Two `N`-lattices are contained in the same
`K`-lattice if and only if they differ by a section of `K / N`. This section is unique because the
action is free. -/
theorem levelTower_map_hom_app_eq_iff_exists_smul_eq {U : Cᵒᵖ}
    {L L' : (levelTowerQuotientAction X hE).sheaf.obj.obj U} :
    ((levelTower.{w} X).map κ).hom.app U L = ((levelTower.{w} X).map κ).hom.app U L' ↔
      ∃ q : Q.obj.obj U, q • L = L' := by
  have := hE.isLocallySurjective
  -- The sections of the two sheaves are, by their exposed definitions, lattices.
  let M (L : Lattice N.arrow X U.unop) : Lattice K.arrow X U.unop :=
    ((levelTower.{w} X).map κ).hom.app U L
  have hM (L : Lattice N.arrow X U.unop) {V : C} (f : V ⟶ U.unop) :
      L.carrier f ⊆ (M L).carrier f := (levelTower_map_hom_app_eq_iff κ L _).1 rfl f
  constructor
  · intro h
    obtain ⟨S, hS, hne⟩ := Lattice.exists_mem_nonempty L
    obtain ⟨S', hS', hne'⟩ := Lattice.exists_mem_nonempty L'
    refine (levelTowerQuotientAction X hE).exists_smul_eq_of_locally (𝟙 Q)
      (J.intersection_covering hS hS') ?_
    rintro V f ⟨hf, hf'⟩
    -- Over `V` the lattices `L` and `L'` have sections `p` and `p'`. These belong to the same
    -- `K`-lattice, so that `p' = k • p` for a section `k` of `K`.
    obtain ⟨p, hp⟩ := hne f hf
    obtain ⟨p', hp'⟩ := hne' f hf'
    obtain ⟨k, rfl⟩ := (M L).exists_smul_eq f (hM L f hp) <| by
      simpa only [show M L = M L' from h] using hM L' f hp'
    refine ⟨π.hom.app (op V) k, ?_⟩
    -- The restrictions of `L` and `L'` to `V` are generated by `p` and `k • p`.
    have hr {L : Lattice N.arrow X U.unop} {p : X.sheaf.obj.obj (op V)} (hp : p ∈ L.carrier f) :
        (levelTowerQuotientAction X hE).sheaf.obj.map f.op L = Lattice.ofSection N.arrow p :=
      (latticeSheaf_obj_map_apply N.arrow X f.op L).trans
        (Lattice.ofSection_eq_restrict_iff.2 hp).symm
    rw [hr hp, hr hp']
    exact levelTowerQuotientAction_smul_ofSection hE k p
  · rintro ⟨q, rfl⟩
    refine Eq.trans ?_ <| congrArg (((levelTower.{w} X).map κ).hom.app U)
      (levelTowerQuotientAction_smul hE q L).symm
    refine ((levelTower_map_hom_app_eq_iff κ _ (M L)).2 fun V f p hp ↦ ?_).symm
    refine (M L).mem_of_locally f (Presheaf.imageSieve_mem J π.hom (Q.obj.map f.op q)) ?_
    rintro W g ⟨k, hk⟩
    have h := (Lattice.mem_quotientSMul_carrier_iff hE (by simpa using hk)).1
      (Lattice.map_mem _ f g hp)
    simpa using (M L).smul_mem (g ≫ f) k (hM L _ h)

/-- The transition map `X / N ⟶ X / K` is invariant under `K / N`. The objects are given explicitly
to put the left-hand side in simp normal form. -/
@[simp]
lemma levelTower_map_hom_app_smul {U : Cᵒᵖ} (q : Q.obj.obj U)
    (L : (levelTowerQuotientAction X hE).sheaf.obj.obj U) :
    (InducedCategory.Hom.hom (X := latticeSheaf N.arrow X) (Y := latticeSheaf K.arrow X)
      ((levelTower.{w} X).map κ)).app U (q • L) = ((levelTower.{w} X).map κ).hom.app U L :=
  ((levelTower_map_hom_app_eq_iff_exists_smul_eq hE).2 ⟨q, rfl⟩).symm

/-- The instance `isLocallySurjective_levelTower_map`, with the source of the transition map written
as the underlying sheaf of `levelTowerQuotientAction X hE`, for instance search. -/
private instance isLocallySurjective_levelTowerQuotientAction_map :
    IsLocallySurjective (F₁ := (levelTowerQuotientAction X hE).sheaf) ((levelTower.{w} X).map κ) :=
  isLocallySurjective_levelTower_map κ

variable (X) in
/-- **The third isomorphism theorem for the tower.** The quotient of `X / N` by `K / N` is
`X / K`. -/
def levelTowerQuotientIso :
    latticeSheaf (𝟙 Q) (levelTowerQuotientAction X hE) ≅ latticeSheaf K.arrow X :=
  latticeDescIso (X := levelTowerQuotientAction X hE) ((levelTower.{w} X).map κ) fun _ _ _ ↦
    levelTower_map_hom_app_eq_iff_exists_smul_eq hE

/-- The projection from `X / N` to its quotient by `K / N`, composed with
`levelTowerQuotientIso X hE`, is the transition map. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_levelTowerQuotientIso_hom :
    toLatticeSheaf (𝟙 Q) (levelTowerQuotientAction X hE) ≫ (levelTowerQuotientIso X hE).hom =
      (levelTower.{w} X).map κ :=
  toLatticeSheaf_latticeDescIso_hom (X := levelTowerQuotientAction X hE) _ _

/-- The transition map, composed with the inverse of `levelTowerQuotientIso X hE`, is the projection
from `X / N` to its quotient by `K / N`. -/
@[reassoc (attr := simp)]
lemma levelTower_map_levelTowerQuotientIso_inv :
    (levelTower.{w} X).map κ ≫ (levelTowerQuotientIso X hE).inv =
      toLatticeSheaf (𝟙 Q) (levelTowerQuotientAction X hE) :=
  comp_latticeDescIso_inv (X := levelTowerQuotientAction X hE) _ _

/-- The isomorphism `levelTowerQuotientIso X hE` sends the `K / N`-orbit of an `N`-lattice `L` to
the only `K`-lattice which contains `L`. -/
@[simp]
lemma levelTowerQuotientIso_hom_hom_app_ofSection {U : Cᵒᵖ}
    (L : (levelTowerQuotientAction X hE).sheaf.obj.obj U) :
    (levelTowerQuotientIso X hE).hom.hom.app U (Lattice.ofSection (𝟙 Q) L) =
      ((levelTower.{w} X).map κ).hom.app U L :=
  latticeDescIso_hom_hom_app_ofSection (X := levelTowerQuotientAction X hE) _ _ L

/-- The inverse of `levelTowerQuotientIso X hE` sends `K · p` to the `K / N`-orbit of `N · p`. -/
@[simp]
lemma levelTowerQuotientIso_inv_hom_app_ofSection {U : Cᵒᵖ} (p : X.sheaf.obj.obj U) :
    (levelTowerQuotientIso X hE).inv.hom.app U (Lattice.ofSection K.arrow p) =
      Lattice.ofSection (X := levelTowerQuotientAction X hE) (𝟙 Q)
        (Lattice.ofSection N.arrow p) := by
  rw [← levelTower_map_hom_app_ofSection κ p]
  exact latticeDescIso_inv_hom_app_apply (X := levelTowerQuotientAction X hE) _ _
    (Lattice.ofSection N.arrow p)

/-- **The actions of the quotients are compatible with the maps on lattices.** Let `N ≤ K` and
`N' ≤ K'` be normal levels of `G` and `G'`, and let `u : X ⟶ Y` be a morphism of sheaves which is
equivariant along `n : N ⟶ N'` and along `l : K ⟶ K'`. If `ρ : K / N ⟶ K' / N'` is induced by `l`,
then `X / N ⟶ Y / N'` is equivariant along `ρ`. This applies to translations and to extension of the
structure group. -/
lemma latticeMap_hom_app_quotientSMul {G' Q' : Sheaf J GrpCat.{max u v w}} {Y : MulActionSheaf G'}
    [∀ U, IsCancelSMul (G'.obj.obj U) (Y.sheaf.obj.obj U)] {N' K' : MonoOver G'} {κ' : N' ⟶ K'}
    {π' : K'.obj.left ⟶ Q'} (hE' : IsGroupExtension κ'.hom.left π') (u : X.sheaf ⟶ Y.sheaf)
    (n : N.obj.left ⟶ N'.obj.left)
    (hn : ∀ (U : Cᵒᵖ) (k : N.obj.left.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.app U (N.arrow.hom.app U k • p) =
        N'.arrow.hom.app U (n.hom.app U k) • u.hom.app U p)
    (l : K.obj.left ⟶ K'.obj.left)
    (hl : ∀ (U : Cᵒᵖ) (k : K.obj.left.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.app U (K.arrow.hom.app U k • p) =
        K'.arrow.hom.app U (l.hom.app U k) • u.hom.app U p)
    (ρ : Q ⟶ Q') (hρ : π ≫ ρ = l ≫ π') {U : C} (q : Q.obj.obj (op U)) (L : Lattice N.arrow X U) :
    (latticeMap.{w} n u hn).hom.app (op U) (Lattice.quotientSMul hE q L) =
      Lattice.quotientSMul hE' (ρ.hom.app (op U) q) ((latticeMap.{w} n u hn).hom.app (op U) L) :=
  (latticeMap_hom_app_eq_iff n u hn _ _).2 fun _ f ↦
    Lattice.mapsTo_quotientSMul_carrier hE hE' u l hl ρ hρ
      ((latticeMap_hom_app_eq_iff n u hn L _).1 rfl) q f

/-- The transition maps are equivariant for the actions of the quotients. Let `N ≤ K` and
`N' ≤ K'` be normal levels with `N ≤ N'` and `K ≤ K'`, and let `ρ : K / N ⟶ K' / N'` be the induced
morphism. Then `X / N ⟶ X / N'` is equivariant along `ρ`. -/
lemma levelTower_map_hom_app_quotientSMul {Q' : Sheaf J GrpCat.{max u v w}} {N' K' : MonoOver G}
    {κ' : N' ⟶ K'} {π' : K'.obj.left ⟶ Q'} (hE' : IsGroupExtension κ'.hom.left π') (n : N ⟶ N')
    (l : K ⟶ K') (ρ : Q ⟶ Q') (hρ : π ≫ ρ = l.hom.left ≫ π') {U : C} (q : Q.obj.obj (op U))
    (L : Lattice N.arrow X U) :
    ((levelTower.{w} X).map n).hom.app (op U) (Lattice.quotientSMul hE q L) =
      Lattice.quotientSMul hE' (ρ.hom.app (op U) q)
        (((levelTower.{w} X).map n).hom.app (op U) L) :=
  -- The transition map is, by the exposed definition of `levelTower`, a case of `latticeMap`.
  latticeMap_hom_app_quotientSMul hE hE' (𝟙 X.sheaf) n.hom.left (id_hom_app_monoOver_smul n)
    l.hom.left (id_hom_app_monoOver_smul l) ρ hρ q L

variable {Y : MulActionSheaf G} [∀ U, IsCancelSMul (G.obj.obj U) (Y.sheaf.obj.obj U)]

/-- The morphism `X / N ⟶ Y / N` induced by a `G`-equivariant morphism `a : X ⟶ Y` is equivariant
under `K / N`. In particular, the automorphisms of `X` commute with `K / N` on `X / N`. It is
functorial by `levelTowerQuotientActionMap_id` and `levelTowerQuotientActionMap_comp`. -/
@[expose, simps hom]
def levelTowerQuotientActionMap (a : X ⟶ Y) :
    levelTowerQuotientAction X hE ⟶ levelTowerQuotientAction Y hE where
  hom := latticeSheafMap N.arrow a
  map_smul U q L := by
    refine (congrArg ((latticeSheafMap N.arrow a).hom.app U)
      (levelTowerQuotientAction_smul hE q L)).trans <|
        Eq.trans ?_ (levelTowerQuotientAction_smul hE q _).symm
    rw [latticeSheafMap_eq_latticeMap]
    exact latticeMap_hom_app_quotientSMul hE hE a.hom (𝟙 _) _ (𝟙 _) (fun U _ p ↦ a.map_smul U _ p)
      (𝟙 Q) (by simp) q L

/-- The identity of `X` induces the identity of `X / N` with the action of `K / N`. -/
@[simp]
lemma levelTowerQuotientActionMap_id : levelTowerQuotientActionMap hE (𝟙 X) = 𝟙 _ :=
  hom_ext latticeSheafMap_id

/-- Composites of `G`-equivariant morphisms induce composites of `K / N`-equivariant morphisms. -/
@[reassoc, simp]
lemma levelTowerQuotientActionMap_comp {Z : MulActionSheaf G}
    [∀ U, IsCancelSMul (G.obj.obj U) (Z.sheaf.obj.obj U)] (a : X ⟶ Y) (b : Y ⟶ Z) :
    levelTowerQuotientActionMap hE (a ≫ b) =
      levelTowerQuotientActionMap hE a ≫ levelTowerQuotientActionMap hE b :=
  hom_ext (latticeSheafMap_comp a b)

end LevelTowerAction

end CategoryTheory.Sheaf.MulActionSheaf
