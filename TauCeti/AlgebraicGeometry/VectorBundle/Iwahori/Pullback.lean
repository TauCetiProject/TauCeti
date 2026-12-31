/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Twist
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Pullback

/-!
# Base change of Iwahori bundles

Let `X` be a scheme over `B`, let `Dᵢ`, `i : σ`, be closed subschemes of `X` which are flat over
`B`, and let `g : X' ⟶ X` be the base change of a morphism `B' ⟶ B`. The pullback along `g` of an
Iwahori bundle along the `Dᵢ` is an Iwahori bundle along the inverse images `g⁻¹ Dᵢ`.

The inverse images may be indexed differently: for a map `e : σ' → σ`, the inverse images
`g⁻¹ D_{e i}` are a family indexed by `σ'`, and `E` gives the Iwahori bundle

`d ↦ g^* E(e_* d)`,  where `(e_* d)_j = ∑_{e i = j} dᵢ`,

along it. If `e` is not injective, the family `g⁻¹ D_{e i}` has repetitions. The case needed for
shtukas is that `g` permutes a family of divisors, for instance if `g = Frob_S × id_X` is the base
change of the Frobenius of the base `S` and the `Dᵢ` are the graphs in `S × X` of the conjugates of
a point over a residue field.

## Main declarations

* `IsIwahoriChain.comp_pullback`: the pullback of an Iwahori chain;
* `IwahoriBundle.pullback`: the pullback of Iwahori bundles, as a functor;
* `IwahoriBundle.pullbackCompToFixedRank`: the vector bundle `(g^* E)(d)` is `g^* (E(e_* d))`;
* `IwahoriBundle.pullbackShiftIso`: pullback commutes with the fractional twists, in the form
  `g^* (E⟦e_* v⟧) ≅ (g^* E)⟦v⟧`;
* `IwahoriBundle.pullbackCompIsoOfEq`: pullback along two morphisms and along their composite.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w w' w'' u

noncomputable section

variable {X X' X'' B B' B'' : Scheme.{u}} {σ : Type w} {σ' : Type w'} {σ'' : Type w''}
  {D : σ → X.IdealSheafData} {D' : σ' → X'.IdealSheafData} {D'' : σ'' → X''.IdealSheafData}
  {n : ℕ} {g : X' ⟶ X} {π : X ⟶ B} {π' : X' ⟶ B'} {b : B' ⟶ B}

/-- **Base change of Iwahori chains.** Let `g : X' ⟶ X` be the base change of a morphism `B' ⟶ B`,
let `e : σ' → σ` be a map such that the `D_{e i}` are flat over `B`, and let `D'ᵢ = g⁻¹ D_{e i}`. If
`F` is an Iwahori chain along the `Dᵢ`, then `d ↦ g^* F(e_* d)` is one along the `D'ᵢ`. -/
theorem IsIwahoriChain.comp_pullback {e : σ' → σ} [∀ i, Flat ((D (e i)).subschemeι ≫ π)]
    {F : (σ →₀ ℤ) ⥤ X.Modules} (hF : IsIwahoriChain D n F) (H : IsPullback g π' π b)
    (hD : ∀ i, (D (e i)).comap g = D' i) :
    IsIwahoriChain D' n
      ((Finsupp.mapDomain_mono (f := e) (α := ℤ)).functor ⋙ F ⋙ Scheme.Modules.pullback g) := by
  obtain rfl : (fun i ↦ (D (e i)).comap g) = D' := funext hD
  let E (d : σ' →₀ ℤ) : FiniteLocallyFreeSheaf X := ⟨_, hF.isFiniteLocallyFree (d.mapDomain e)⟩
  -- `e_*` takes the step from `d` to `d + m·i` to the step from `e_* d` to `e_* d + m·(e i)`.
  have key {d d' : σ' →₀ ℤ} {i : σ'} {m : ℤ} (h : d' = d + Finsupp.single i m) :
      d'.mapDomain e = d.mapDomain e + Finsupp.single (e i) m := by
    rw [h, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have hE (d : σ' →₀ ℤ) :
      Scheme.Modules.isFiniteLocallyFree X' ((Scheme.Modules.pullback g).obj (E d).obj) :=
    Scheme.Modules.isFiniteLocallyFree_pullback g (E d).property
  refine ⟨hE, fun d x ↦ ?_, fun i f h ↦ ?_, fun i f h ↦ ?_⟩
  · rw [← hF.rank_eq (d.mapDomain e) (g x),
      ← FiniteLocallyFreeSheaf.rank_pullback_apply g (E d) x]
    exact congrArg (fun r ↦ r x) (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, hE d⟩)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (E d)).symm))
  · have (d : σ →₀ ℤ) := (F.obj d).isQuasicoherent_of_isFiniteLocallyFree (hF.isFiniteLocallyFree d)
    exact ((⟨hF.mono_map _, hF.exists_cokernel_iso (e i) _ (key h)⟩ :
      (F.map _).IsElementaryModification (D (e i)).subschemeι).pullback H
        ((D (e i)).isPullback_comap_subschemeι g).flip).exists_cokernel_iso
  · have hI := hF.isEffectiveCartier (e i)
    have := (D (e i)).isIso_pullbackSheafHom g hI
      ((Scheme.IdealSheafData.isRelativeEffectiveCartier_iff _ π).mpr
        ⟨hI, inferInstance⟩ |>.comap_of_isPullback H).isEffectiveCartier
    exact (hF.hasZeroIdeal_map (e i) _ (key h)).pullback_map g

namespace IwahoriBundle

section

variable (n) (H : IsPullback g π' π b) (e : σ' → σ) [∀ i, Flat ((D (e i)).subschemeι ≫ π)]
  (hD : ∀ i, (D (e i)).comap g = D' i)

/-- **Pullback of Iwahori bundles** along the base change `g : X' ⟶ X` of a morphism of base schemes
over which the divisors `D_{e i}` are flat, for a map `e : σ' → σ`. The divisors of the pullback are
`D'ᵢ = g⁻¹ D_{e i}`, and its members are `(g^* E)(d) = g^* E(e_* d)`. -/
-- The body is exposed because the lemmas below compare morphisms between members of `g^* E` with
-- pullbacks of morphisms between members of `E`; without it these statements are not type-correct.
@[expose]
protected def pullback : IwahoriBundle D n ⥤ IwahoriBundle D' n :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj
        (Finsupp.mapDomain_mono (f := e) (α := ℤ)).functor ⋙
      (Functor.whiskeringRight _ _ _).obj (Scheme.Modules.pullback g))
    fun E ↦ E.property.comp_pullback H hD

variable {n}

/-- The members of the pullback of an Iwahori bundle: `(g^* E)(d) = g^* E(e_* d)`. -/
@[simp]
theorem pullback_obj_obj_obj (E : IwahoriBundle D n) (d : σ' →₀ ℤ) :
    ((IwahoriBundle.pullback n H e hD).obj E).obj.obj d =
      (Scheme.Modules.pullback g).obj (E.obj.obj (d.mapDomain e)) :=
  (rfl)

/-- The maps of the chain `g^* E` are the pullbacks of the maps of the chain `E`. -/
theorem pullback_obj_obj_map (E : IwahoriBundle D n) {d d' : σ' →₀ ℤ} (f : d ⟶ d')
    (f' : d.mapDomain e ⟶ d'.mapDomain e) :
    ((IwahoriBundle.pullback n H e hD).obj E).obj.map f =
      (Scheme.Modules.pullback g).map (E.obj.map f') :=
  (rfl)

/-- The components of the pullback of a morphism are the pullbacks of its components. -/
@[simp]
theorem pullback_map_hom_app {E F : IwahoriBundle D n} (φ : E ⟶ F) (d : σ' →₀ ℤ) :
    ((IwahoriBundle.pullback n H e hD).map φ).hom.app d =
      (Scheme.Modules.pullback g).map (φ.hom.app (d.mapDomain e)) :=
  (rfl)

/-- The vector bundle `(g^* E)(d)` is the pullback of the vector bundle `E(e_* d)`. -/
def pullbackCompToFixedRank (d : σ' →₀ ℤ) :
    IwahoriBundle.pullback n H e hD ⋙ toFixedRank D' n d ≅
      toFixedRank D n (d.mapDomain e) ⋙ FiniteLocallyFreeSheaf.FixedRank.pullback g :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((FiniteLocallyFreeSheaf.pullbackCompιIso g).symm.app
      ((toFixedRank D n (d.mapDomain e)).obj E).obj))) fun φ ↦ by
        ext : 2
        -- The modules underlying the two sides are `g^* E(e_* d)` only by unfolding `toFixedRank`
        -- and `FixedRank.pullback`, so rewriting does not apply, and the goal is matched with the
        -- naturality square by definition.
        exact (FiniteLocallyFreeSheaf.pullbackCompιIso g).inv.naturality
          ((toFixedRank D n (d.mapDomain e)).map φ).hom

/-- On the underlying modules, the comparison of `(g^* E)(d)` with the pullback of `E(e_* d)` is the
comparison of the pullbacks of modules and of vector bundles. -/
@[simp]
theorem pullbackCompToFixedRank_hom_app_hom_hom (d : σ' →₀ ℤ) (E : IwahoriBundle D n) :
    ((pullbackCompToFixedRank H e hD d).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompιIso g).inv.app
        ((toFixedRank D n (d.mapDomain e)).obj E).obj :=
  (rfl)

/-- On the underlying modules, the inverse of the comparison of `(g^* E)(d)` with the pullback of
`E(e_* d)` is the comparison of the pullbacks of vector bundles and of modules. -/
@[simp]
theorem pullbackCompToFixedRank_inv_app_hom_hom (d : σ' →₀ ℤ) (E : IwahoriBundle D n) :
    ((pullbackCompToFixedRank H e hD d).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompιIso g).hom.app
        ((toFixedRank D n (d.mapDomain e)).obj E).obj :=
  (rfl)

/-- **Pullback commutes with fractional twists**: `(g^* E)⟦v⟧ ≅ g^* (E⟦e_* v⟧)`. Both sides have the
member `g^* E(e_* d + e_* v)` at `d`. -/
def pullbackShiftIso (v : σ' →₀ ℤ) :
    IwahoriBundle.pullback n H e hD ⋙ shiftFunctor (IwahoriBundle D' n) v ≅
      shiftFunctor (IwahoriBundle D n) (v.mapDomain e) ⋙ IwahoriBundle.pullback n H e hD :=
  let r : Shift.translation v ⋙ (Finsupp.mapDomain_mono (f := e) (α := ℤ)).functor ≅
      (Finsupp.mapDomain_mono (f := e)).functor ⋙ Shift.translation (v.mapDomain e) :=
    NatIso.ofComponents fun _ ↦ eqToIso Finsupp.mapDomain_add
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
    -- The functors underlying the two sides are the composites of the source and of the target of
    -- `r` with `E` and the pullback, by definition; on members, see `pullback_obj_obj_obj` and
    -- `shiftFunctor_obj_obj_obj`.
    (Functor.isoWhiskerRight r (E.obj ⋙ Scheme.Modules.pullback g))) fun φ ↦ by
    ext d : 3
    -- For the same reason the goal is the naturality of `φ` at a map of indices by definition.
    exact ((Functor.whiskerRight φ.hom (Scheme.Modules.pullback g)).naturality
      (eqToHom Finsupp.mapDomain_add)).symm

/-- The members of the comparison `(g^* E)⟦v⟧ ≅ g^* (E⟦e_* v⟧)` are pullbacks of maps of `E`, which
identify the indices. -/
theorem pullbackShiftIso_hom_app_hom_app (E : IwahoriBundle D n) {v d : σ' →₀ ℤ}
    (f : (d + v).mapDomain e ⟶ d.mapDomain e + v.mapDomain e) :
    ((pullbackShiftIso H e hD v).hom.app E).hom.app d =
      (Scheme.Modules.pullback g).map (E.obj.map f) := by
  -- The index category is a poset, so `f` is the identification used in the definition.
  obtain rfl : f = eqToHom Finsupp.mapDomain_add := Subsingleton.elim _ _
  rfl

/-- The members of the comparison `g^* (E⟦e_* v⟧) ≅ (g^* E)⟦v⟧` are pullbacks of maps of `E`, which
identify the indices. -/
theorem pullbackShiftIso_inv_app_hom_app (E : IwahoriBundle D n) {v d : σ' →₀ ℤ}
    (f : d.mapDomain e + v.mapDomain e ⟶ (d + v).mapDomain e) :
    ((pullbackShiftIso H e hD v).inv.app E).hom.app d =
      (Scheme.Modules.pullback g).map (E.obj.map f) := by
  -- The index category is a poset, so `f` is the identification used in the definition.
  obtain rfl : f = eqToHom Finsupp.mapDomain_add.symm := Subsingleton.elim _ _
  rfl

end

section Comp

variable {e : σ' → σ} {e' : σ'' → σ'} {e'' : σ'' → σ} [∀ i, Flat ((D (e i)).subschemeι ≫ π)]
  [∀ i, Flat ((D' (e' i)).subschemeι ≫ π')] [∀ i, Flat ((D (e'' i)).subschemeι ≫ π)]
  (H : IsPullback g π' π b) (hD : ∀ i, (D (e i)).comap g = D' i)
  {g' : X'' ⟶ X'} {π'' : X'' ⟶ B''} {b' : B'' ⟶ B'} (H' : IsPullback g' π'' π' b')
  (hD' : ∀ i, (D' (e' i)).comap g' = D'' i)
  {h : X'' ⟶ X} {c : B'' ⟶ B} (H'' : IsPullback h π'' π c)
  (hD'' : ∀ i, (D (e'' i)).comap h = D'' i)
  (hg : g' ≫ g = h) (he : e ∘ e' = e'')

/-- Pulling back an Iwahori bundle along `g` and then along `g'` is pulling it back along a morphism
equal to `g' ≫ g`, provided that the maps of index sets compose too. -/
def pullbackCompIsoOfEq :
    IwahoriBundle.pullback n H e hD ⋙ IwahoriBundle.pullback n H' e' hD' ≅
      IwahoriBundle.pullback n H'' e'' hD'' :=
  let r : (Finsupp.mapDomain_mono (f := e') (α := ℤ)).functor ⋙
      (Finsupp.mapDomain_mono (f := e)).functor ≅ (Finsupp.mapDomain_mono (f := e'')).functor :=
    NatIso.ofComponents fun _ ↦ eqToIso (he ▸ Finsupp.mapDomain_comp.symm)
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft (_ ⋙ _ ⋙ E.obj) (Scheme.Modules.pullbackCompIsoOfEq hg) ≪≫
      Functor.isoWhiskerRight r (E.obj ⋙ Scheme.Modules.pullback h))) fun φ ↦ by
    ext d : 3
    -- Both sides are composites of the comparison of pullbacks with a map of the chains. The
    -- members of the twofold pullback are `g'^* g^* E(e_* e'_* d)` only by unfolding
    -- `IwahoriBundle.pullback`, so rewriting does not apply, and the terms are matched by
    -- definition.
    exact ((Scheme.Modules.pullbackCompIsoOfEq hg).hom.naturality_assoc (φ.hom.app _) _).trans
      ((congrArg _ (((Scheme.Modules.pullback h).map_comp _ _).symm.trans
        ((congrArg _ (φ.hom.naturality _).symm).trans
          ((Scheme.Modules.pullback h).map_comp _ _)))).trans (Category.assoc _ _ _).symm)

/-- The members of the comparison `g'^* g^* E ≅ h^* E` are the comparisons of pullbacks of modules,
followed by the identification of the indices. -/
theorem pullbackCompIsoOfEq_hom_app_hom_app (E : IwahoriBundle D n) {d : σ'' →₀ ℤ}
    (f : (d.mapDomain e').mapDomain e ⟶ d.mapDomain e'') :
    ((pullbackCompIsoOfEq H hD H' hD' H'' hD'' hg he).hom.app E).hom.app d =
      (Scheme.Modules.pullbackCompIsoOfEq hg).hom.app _ ≫
        (Scheme.Modules.pullback h).map (E.obj.map f) := by
  -- The index category is a poset, so `f` is the identification used in the definition.
  obtain rfl : f = eqToHom (he ▸ Finsupp.mapDomain_comp.symm) := Subsingleton.elim _ _
  rfl

/-- The members of the comparison `h^* E ≅ g'^* g^* E`. -/
theorem pullbackCompIsoOfEq_inv_app_hom_app (E : IwahoriBundle D n) {d : σ'' →₀ ℤ}
    (f : d.mapDomain e'' ⟶ (d.mapDomain e').mapDomain e) :
    ((pullbackCompIsoOfEq H hD H' hD' H'' hD'' hg he).inv.app E).hom.app d =
      (Scheme.Modules.pullback h).map (E.obj.map f) ≫
        (Scheme.Modules.pullbackCompIsoOfEq hg).inv.app _ := by
  -- The index category is a poset, so `f` is the identification used in the definition.
  obtain rfl : f = eqToHom (he ▸ Finsupp.mapDomain_comp) := Subsingleton.elim _ _
  rfl

end Comp

end IwahoriBundle

end

end TauCeti.AlgebraicGeometry
