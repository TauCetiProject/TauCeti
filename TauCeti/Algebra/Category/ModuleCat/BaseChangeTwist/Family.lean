/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Index
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Monoidal.Action.StrongTrans

/-!
# Base change and twists of module categories as one pseudofunctor

Let `Λ` be an algebra over a commutative ring `k`, let `F` be a functor from a category `A` to
commutative `k`-algebras and `H` a functor from `A` to monoids. Suppose that each monoid `H R` acts
on `F R ⊗[k] Λ` by ring automorphisms `a R h` which fix `F R`, and that these actions are compatible
with the arrows `f : R ⟶ S` of `A`: the map `F R ⊗[k] Λ → F S ⊗[k] Λ` intertwines `a R h` with
`a S (H f h)`. For instance `F R` is a coefficient algebra `R`, `Λ` is an enveloping algebra of a
loop algebra and `H R` is a group of loops with coefficients in `R`.

The categories `ModuleCat (F R ⊗[k] Λ)` then carry two kinds of functors: the base changes
`M ↦ F S ⊗[F R] M`, and the twists by the elements of `H R`, which restrict scalars along the
inverse automorphisms. This file assembles both, with all their coherence isomorphisms, into one
pseudofunctor on the total index category `TauCeti.RelativeParameters Γ H`, for any family `Γ` of
parameter categories. An arrow `φ` of this category has a component `f : R ⟶ S` in `A` and a
component `h : H S` in the monoid, and it acts by base change along `f` followed by the twist by
`h`. The composition isomorphisms are `t ⊗ m ↦ t ⊗ (1 ⊗ m)`; they exist because base change commutes
with the twists, by `CommAlgCat.moduleCatBaseChangeLeftLinear`.

## Main definitions

* `TauCeti.twistedBaseChange a φ`: base change followed by a twist, with its elements
  `TauCeti.twistedBaseChangeTmul a φ s m`, the tensors `s ⊗ m` in the twisted module;
* `TauCeti.twistedBaseChangeIsoBaseChange`, `TauCeti.twistedBaseChangeIsoTwist`: for arrows
  with trivial component in the monoid, resp. in `A`, it is a base change, resp. a twist;
* `TauCeti.twistedBaseChangeId`, `TauCeti.twistedBaseChangeComp`: the unit and composition
  isomorphisms, with their values on tensors;
* `TauCeti.twistCommBaseChange`: the equivariance `T_h ⋙ B_f ≅ B_f ⋙ T_(H f h)` of base change,
  `s ⊗ m ↦ s ⊗ m`;
* `TauCeti.twistedBaseChangePseudofunctor`: the pseudofunctor on `RelativeParameters Γ H`.

## Main results

* `TauCeti.twistedBaseChangeId_pre_hom_app`, `TauCeti.twistedBaseChangeComp_pre_hom_app`: the unit
  and composition isomorphisms are compatible with functors `A' ⥤ A` of coefficient categories.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base, their base change and
  the loop group actions on them.
* Edward Frenkel, [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  §1.3: twisting categories of modules by automorphisms.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Bicategory CommAlgCat
open scoped TensorProduct ModuleCat.Algebra

universe w v u v₀ u₀ v₁ u₁ u₂ v₃ u₃

namespace TauCeti

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}
  {F : A ⥤ CommAlgCat.{u} k} (a : ∀ R, H.obj R →* RingAut (F.obj R ⊗[k] Λ))

section Functor

variable {X Y : RelativeParameters Γ H} (φ : X ⟶ Y)

/-- The functor `M ↦ T_h (F S ⊗[F R] M)` attached to an arrow `φ` of the total index category, with
component `f : R ⟶ S` in `A` and component `h : H S` in the monoid: base change along `F f`,
followed by the twist by `h`, which is restriction of scalars along the inverse of `a S h`. -/
-- The body is exposed so that properties of base changes and of twists apply to the values.
@[expose] noncomputable def twistedBaseChange :
    ModuleCat.{u} (F.obj X.base ⊗[k] Λ) ⥤ ModuleCat.{u} (F.obj Y.base ⊗[k] Λ) :=
  moduleCatBaseChange Λ (F.map φ.base) ⋙
    ModuleCat.restrictScalars ((a Y.base (monoidComponent φ)).symm : _ →+* F.obj Y.base ⊗[k] Λ)

instance : (twistedBaseChange (F := F) a φ).Additive :=
  inferInstanceAs (moduleCatBaseChange Λ (F.map φ.base) ⋙ ModuleCat.restrictScalars _).Additive

variable {M N : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)}

/-- The tensor `s ⊗ m`, as an element of the twist of the base change of `M`. -/
noncomputable def twistedBaseChangeTmul (s : F.obj Y.base) (m : M) :
    (twistedBaseChange a φ).obj M :=
  (a Y.base).twistElem ⟨monoidComponent φ⟩ (moduleCatBaseChangeTmul Λ (F.map φ.base) s m)

lemma twistedBaseChangeTmul_def (s : F.obj Y.base) (m : M) :
    twistedBaseChangeTmul a φ s m =
      (a Y.base).twistElem ⟨monoidComponent φ⟩ (moduleCatBaseChangeTmul Λ (F.map φ.base) s m) :=
  (rfl)

-- By definition, the value `(twistedBaseChange a φ).obj M` is the twist `⟨monoidComponent φ⟩ ⊙ₗ _`
-- of the base change of `M`, with the same addition, zero and scalar action. The lemmas on
-- `twistElem` are stated for this twist, so below they are applied as terms.

/-- Scalars of `F R` move across the tensors `s ⊗ m`. -/
lemma twistedBaseChangeTmul_smul (r : F.obj X.base) (s : F.obj Y.base) (m : M) :
    twistedBaseChangeTmul a φ ((F.map φ.base).hom r * s) m =
      twistedBaseChangeTmul a φ s (r • m) := by
  rw [twistedBaseChangeTmul_def, twistedBaseChangeTmul_def, moduleCatBaseChangeTmul_smul]

@[simp]
lemma twistedBaseChangeTmul_add_left (s s' : F.obj Y.base) (m : M) :
    twistedBaseChangeTmul a φ (s + s') m =
      twistedBaseChangeTmul a φ s m + twistedBaseChangeTmul a φ s' m :=
  (congrArg ((a Y.base).twistElem ⟨monoidComponent φ⟩)
    (moduleCatBaseChangeTmul_add_left Λ (F.map φ.base) s s' m)).trans
      ((a Y.base).twistElem_add ⟨monoidComponent φ⟩ _ _)

@[simp]
lemma twistedBaseChangeTmul_add_right (s : F.obj Y.base) (m m' : M) :
    twistedBaseChangeTmul a φ s (m + m') =
      twistedBaseChangeTmul a φ s m + twistedBaseChangeTmul a φ s m' :=
  (congrArg ((a Y.base).twistElem ⟨monoidComponent φ⟩)
    (moduleCatBaseChangeTmul_add_right Λ (F.map φ.base) s m m')).trans
      ((a Y.base).twistElem_add ⟨monoidComponent φ⟩ _ _)

@[simp]
lemma twistedBaseChangeTmul_zero_left (m : M) : twistedBaseChangeTmul a φ 0 m = 0 :=
  (congrArg ((a Y.base).twistElem ⟨monoidComponent φ⟩)
    (moduleCatBaseChangeTmul_zero_left Λ (F.map φ.base) m)).trans
      ((a Y.base).twistElem_zero ⟨monoidComponent φ⟩)

@[simp]
lemma twistedBaseChangeTmul_zero_right (s : F.obj Y.base) :
    twistedBaseChangeTmul a φ s (0 : M) = 0 :=
  (congrArg ((a Y.base).twistElem ⟨monoidComponent φ⟩)
    (moduleCatBaseChangeTmul_zero_right Λ (F.map φ.base) s)).trans
      ((a Y.base).twistElem_zero ⟨monoidComponent φ⟩)

/-- The algebra `F S ⊗[k] Λ` acts on the tensors `s ⊗ m` through the inverse of `a S h`. -/
lemma smul_twistedBaseChangeTmul_eq_twistElem (x : F.obj Y.base ⊗[k] Λ) (s : F.obj Y.base)
    (m : M) :
    x • twistedBaseChangeTmul a φ s m = (a Y.base).twistElem ⟨monoidComponent φ⟩
      ((a Y.base (monoidComponent φ)).symm x • moduleCatBaseChangeTmul Λ (F.map φ.base) s m) :=
  (a Y.base).smul_twistElem ⟨monoidComponent φ⟩ x _

variable {a φ} in
/-- Induction on elements of the twist of a base change: a property holds for all of them if it
holds for the tensors `s ⊗ m` and is closed under addition. -/
@[elab_as_elim]
lemma twistedBaseChange_obj_inductionOn {motive : (twistedBaseChange a φ).obj M → Prop}
    (x : (twistedBaseChange a φ).obj M) (tmul : ∀ s m, motive (twistedBaseChangeTmul a φ s m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨x, rfl⟩ := (a Y.base).exists_twistElem_eq ⟨monoidComponent φ⟩ x
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul s m => exact tmul s m
  | add x y hx hy => exact add _ _ hx hy

@[simp]
lemma twistedBaseChange_map_hom_tmul (g : M ⟶ N) (s : F.obj Y.base) (m : M) :
    ((twistedBaseChange a φ).map g).hom (twistedBaseChangeTmul a φ s m) =
      twistedBaseChangeTmul a φ s (g.hom m) :=
  -- The twist of a morphism is `⟨monoidComponent φ⟩ ⊴ₗ _`, by definition.
  ((a Y.base).actionHomRight_hom_twistElem ⟨monoidComponent φ⟩ _ _).trans
    (congrArg ((a Y.base).twistElem ⟨monoidComponent φ⟩)
      (moduleCatBaseChange_map_hom_tmul Λ (F.map φ.base) g s m))

variable {a φ} in
/-- A morphism out of the twist of a base change is determined by its values on tensors. -/
lemma twistedBaseChange_hom_ext {P : ModuleCat.{u} (F.obj Y.base ⊗[k] Λ)}
    {g₁ g₂ : (twistedBaseChange a φ).obj M ⟶ P}
    (h : ∀ s m, g₁.hom (twistedBaseChangeTmul a φ s m) = g₂.hom (twistedBaseChangeTmul a φ s m)) :
    g₁ = g₂ :=
  -- By definition, `(twistedBaseChange a φ).obj M` is the twist by `⟨monoidComponent φ⟩`.
  twist_moduleCatBaseChange_hom_ext ⟨monoidComponent φ⟩ h

end Functor

/-- For an arrow over `f : R ⟶ S` with trivial component in the monoid,
`TauCeti.twistedBaseChange` is isomorphic to base change along `F f`, by `s ⊗ m ↦ s ⊗ m`. -/
noncomputable def twistedBaseChangeIsoBaseChange {X Y : RelativeParameters Γ H} (φ : X ⟶ Y)
    (f : X.base ⟶ Y.base) (hf : φ.base = f) (hφ : monoidComponent φ = 1) :
    twistedBaseChange (F := F) a φ ≅ moduleCatBaseChange Λ (F.map f) :=
  Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsId' _ (by
    -- The automorphism `a Y.base 1` is the identity.
    rw [hφ, map_one]; rfl)) ≪≫ Functor.rightUnitor _ ≪≫ eqToIso (by rw [hf])

@[simp]
lemma twistedBaseChangeIsoBaseChange_hom_app_hom_tmul {X Y : RelativeParameters Γ H} (φ : X ⟶ Y)
    (f : X.base ⟶ Y.base) (hf : φ.base = f) (hφ : monoidComponent φ = 1)
    (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) (s : F.obj Y.base) (m : M) :
    ((twistedBaseChangeIsoBaseChange a φ f hf hφ).hom.app M).hom (twistedBaseChangeTmul a φ s m) =
      moduleCatBaseChangeTmul Λ (F.map f) s m := by
  subst hf
  -- Restriction of scalars along the identity is the identity on elements.
  rfl

@[simp]
lemma twistedBaseChangeIsoBaseChange_inv_app_hom_tmul {X Y : RelativeParameters Γ H} (φ : X ⟶ Y)
    (f : X.base ⟶ Y.base) (hf : φ.base = f) (hφ : monoidComponent φ = 1)
    (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) (s : F.obj Y.base) (m : M) :
    ((twistedBaseChangeIsoBaseChange a φ f hf hφ).inv.app M).hom
      (moduleCatBaseChangeTmul Λ (F.map f) s m) = twistedBaseChangeTmul a φ s m :=
  ((twistedBaseChangeIsoBaseChange a φ f hf hφ).app M).toLinearEquiv.symm_apply_eq.2
    (twistedBaseChangeIsoBaseChange_hom_app_hom_tmul a φ f hf hφ M s m).symm

section Endomorphism

variable {X : RelativeParameters Γ H} (φ : X ⟶ X) (hφ : φ.base = 𝟙 X.base) (h : H.obj X.base)
  (hh : monoidComponent φ = h)

/-- For an endomorphism with trivial component in `A` and component `h` in the monoid,
`TauCeti.twistedBaseChange` is isomorphic to the twist by `h`, by `r ⊗ m ↦ r • m`. -/
noncomputable def twistedBaseChangeIsoTwist :
    twistedBaseChange (F := F) a φ ≅ ModuleCat.restrictScalars
      ((a X.base h).symm : F.obj X.base ⊗[k] Λ →+* F.obj X.base ⊗[k] Λ) :=
  Functor.isoWhiskerRight (Cat.Hom.toNatIso ((moduleCatBaseChangePseudofunctor k Λ).mapId'
    (F.map φ.base).toLoc (by rw [hφ, F.map_id, Quiver.Hom.id_toLoc]))) _ ≪≫
      Functor.leftUnitor _ ≪≫ eqToIso (by rw [hh])

@[simp]
lemma twistedBaseChangeIsoTwist_hom_app_hom_tmul (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ))
    (r : F.obj X.base) (m : M) :
    ((twistedBaseChangeIsoTwist a φ hφ h hh).hom.app M).hom (twistedBaseChangeTmul a φ r m) =
      (a X.base).twistElem ⟨h⟩ (r • m) := by
  subst hh
  -- Whiskering with restriction of scalars and the unitor are the identity on elements, by
  -- definition, so what remains is the formula for the unit isomorphism of base change.
  exact congrArg ((a X.base).twistElem ⟨monoidComponent φ⟩)
    (moduleCatBaseChangePseudofunctor_mapId'_hom_toNatTrans_app_hom_tmul Λ (F.map φ.base).toLoc
      (by rw [hφ, F.map_id, Quiver.Hom.id_toLoc]) M r m)

@[simp]
lemma twistedBaseChangeIsoTwist_inv_app_hom_twistElem (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ))
    (m : M) :
    ((twistedBaseChangeIsoTwist a φ hφ h hh).inv.app M).hom ((a X.base).twistElem ⟨h⟩ m) =
      twistedBaseChangeTmul a φ 1 m :=
  ((twistedBaseChangeIsoTwist a φ hφ h hh).app M).toLinearEquiv.symm_apply_eq.2
    ((twistedBaseChangeIsoTwist_hom_app_hom_tmul a φ hφ h hh M 1 m).trans (by rw [one_smul])).symm

end Endomorphism

/-- The functor of an arrow `φ` equal to an identity is isomorphic to the identity, by
`r ⊗ m ↦ r • m`. The arrow need not be syntactically `𝟙 X`, so that the isomorphism applies
to the images of identities under functors. -/
noncomputable def twistedBaseChangeId {X : RelativeParameters Γ H} (φ : X ⟶ X) (hφ : φ = 𝟙 X) :
    twistedBaseChange (F := F) a φ ≅ 𝟭 _ :=
  twistedBaseChangeIsoBaseChange a φ (𝟙 X.base) (by rw [hφ, Grothendieck.id_base])
    (by rw [hφ, monoidComponent_id]) ≪≫
      Cat.Hom.toNatIso ((moduleCatBaseChangePseudofunctor k Λ).mapId' (F.map (𝟙 X.base)).toLoc
        (by rw [F.map_id, Quiver.Hom.id_toLoc]))

/-- The unit isomorphism sends `r ⊗ m` to `r • m`.

Not a simp lemma: `simp` first rewrites `(𝟭 _).obj M` to `M` in the types of the linear maps
(`Functor.id_obj`), after which the left-hand side no longer matches. -/
lemma twistedBaseChangeId_hom_app_hom_tmul {X : RelativeParameters Γ H} (φ : X ⟶ X)
    (hφ : φ = 𝟙 X) (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) (r : F.obj X.base) (m : M) :
    ((twistedBaseChangeId a φ hφ).hom.app M).hom (twistedBaseChangeTmul a φ r m) = r • m :=
  -- The components of a composite of natural isomorphisms are composites, by definition. The
  -- objects are values of functors only up to unfolding, so the formulas are applied as terms.
  (congrArg (((moduleCatBaseChangePseudofunctor k Λ).mapId' (F.map (𝟙 X.base)).toLoc
      (by rw [F.map_id, Quiver.Hom.id_toLoc])).hom.toNatTrans.app M).hom
    (twistedBaseChangeIsoBaseChange_hom_app_hom_tmul a φ (𝟙 X.base) _ _ M r m)).trans
  (moduleCatBaseChangePseudofunctor_mapId'_hom_toNatTrans_app_hom_tmul Λ
    (F.map (𝟙 X.base)).toLoc (by rw [F.map_id, Quiver.Hom.id_toLoc]) M r m)

/-- The inverse of the unit isomorphism sends `m` to `1 ⊗ m`.

Not a simp lemma, for the same reason as `TauCeti.twistedBaseChangeId_hom_app_hom_tmul`. -/
lemma twistedBaseChangeId_inv_app_hom_apply {X : RelativeParameters Γ H} (φ : X ⟶ X)
    (hφ : φ = 𝟙 X) (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) (m : M) :
    ((twistedBaseChangeId a φ hφ).inv.app M).hom m = twistedBaseChangeTmul a φ 1 m :=
  ((twistedBaseChangeId a φ hφ).app M).toLinearEquiv.symm_apply_eq.2
    ((twistedBaseChangeId_hom_app_hom_tmul a φ hφ M 1 m).trans (one_smul _ m)).symm

section Comp

variable (hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r)

include hR in
/-- Scalars of `F S` act on the first factor of the tensors `s ⊗ m`. -/
lemma smul_twistedBaseChangeTmul {X Y : RelativeParameters Γ H} (φ : X ⟶ Y)
    {M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)} (r s : F.obj Y.base) (m : M) :
    r • twistedBaseChangeTmul a φ s m = twistedBaseChangeTmul a φ (r * s) m :=
  -- As above, the value of `twistedBaseChange a φ` is by definition a twist.
  ((a Y.base).twistElem_smul (hR Y.base) ⟨monoidComponent φ⟩ r
    (moduleCatBaseChangeTmul Λ (F.map φ.base) s m)).symm.trans
    (congrArg ((a Y.base).twistElem ⟨monoidComponent φ⟩)
      (algebraMap_smul_moduleCatBaseChangeTmul Λ (F.map φ.base) r s m))

variable (ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x))

include hR ha in
/-- **Equivariance of base change.** Base change along `F f` commutes with the twists by `h` and by
its image under `H f`: the isomorphism `T_h ⋙ B_f ≅ B_f ⋙ T_(H f h)` is `s ⊗ m ↦ s ⊗ m`. -/
noncomputable def twistCommBaseChange {R S : A} (f : R ⟶ S) (h : H.obj R) :
    ModuleCat.restrictScalars ((a R h).symm : _ →+* F.obj R ⊗[k] Λ) ⋙
        moduleCatBaseChange Λ (F.map f) ≅
      moduleCatBaseChange Λ (F.map f) ⋙
        ModuleCat.restrictScalars ((a S ((H.map f).hom h)).symm : _ →+* F.obj S ⊗[k] Λ) :=
  letI := (a R).restrictScalarsMonoidalLeftAction.{u}
  letI := ((a S).comp (H.map f).hom).restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear (aS := (a S).comp (H.map f).hom) (hR R)
    (fun h ↦ hR S ((H.map f).hom h)) (ha f)
  -- By definition, the action functors of `⟨h⟩` are these restrictions of scalars.
  (moduleCatBaseChange Λ (F.map f)).commActionLeftIso (Discrete.mk h)

/-- The equivariance of base change sends `s ⊗ m`, in the base change of a twist, to `s ⊗ m`, in the
twist of the base change.

Not a simp lemma: `simp` first rewrites `(G ⋙ G').obj M` to `G'.obj (G.obj M)` in the types of the
linear maps (`Functor.comp_obj`), after which the left-hand side no longer matches. -/
lemma twistCommBaseChange_hom_app_hom_tmul {R S : A} (f : R ⟶ S) (h : H.obj R)
    (M : ModuleCat.{u} (F.obj R ⊗[k] Λ)) (s : F.obj S) (m : M) :
    ((twistCommBaseChange a hR ha f h).hom.app M).hom
        (moduleCatBaseChangeTmul Λ (F.map f) s ((a R).twistElem ⟨h⟩ m)) =
      (a S).twistElem ⟨(H.map f).hom h⟩ (moduleCatBaseChangeTmul Λ (F.map f) s m) := by
  let := (a R).restrictScalarsMonoidalLeftAction.{u}
  let := ((a S).comp (H.map f).hom).restrictScalarsMonoidalLeftAction.{u}
  let := moduleCatBaseChangeLeftLinear (aS := (a S).comp (H.map f).hom) (hR R)
    (fun h ↦ hR S ((H.map f).hom h)) (ha f)
  -- The twist by `h` for the action of `H R` through `H S` is by definition that by its image.
  exact (congrArg (fun g ↦ g.hom (moduleCatBaseChangeTmul Λ (F.map f) s ((a R).twistElem ⟨h⟩ m)))
        ((moduleCatBaseChange Λ (F.map f)).commActionLeftIso_hom_app (Discrete.mk h) M)).trans
    (moduleCatBaseChangeLeftLinear_δₗ_hom_tmul (aS := (a S).comp (H.map f).hom) (hR R)
      (fun h ↦ hR S ((H.map f).hom h)) (ha f) ⟨h⟩ M s m)

/-- The inverse of the equivariance of base change is `s ⊗ m ↦ s ⊗ m` as well.

Not a simp lemma, for the same reason as `TauCeti.twistCommBaseChange_hom_app_hom_tmul`. -/
lemma twistCommBaseChange_inv_app_hom_tmul {R S : A} (f : R ⟶ S) (h : H.obj R)
    (M : ModuleCat.{u} (F.obj R ⊗[k] Λ)) (s : F.obj S) (m : M) :
    ((twistCommBaseChange a hR ha f h).inv.app M).hom
        ((a S).twistElem ⟨(H.map f).hom h⟩ (moduleCatBaseChangeTmul Λ (F.map f) s m)) =
      moduleCatBaseChangeTmul Λ (F.map f) s ((a R).twistElem ⟨h⟩ m) := by
  let := (a R).restrictScalarsMonoidalLeftAction.{u}
  let := ((a S).comp (H.map f).hom).restrictScalarsMonoidalLeftAction.{u}
  let := moduleCatBaseChangeLeftLinear (aS := (a S).comp (H.map f).hom) (hR R)
    (fun h ↦ hR S ((H.map f).hom h)) (ha f)
  -- The twist by `h` for the action of `H R` through `H S` is by definition that by its image.
  exact (congrArg (fun g ↦ g.hom (((a S).comp (H.map f).hom).twistElem ⟨h⟩
      (moduleCatBaseChangeTmul Λ (F.map f) s m)))
        ((moduleCatBaseChange Λ (F.map f)).commActionLeftIso_inv_app (Discrete.mk h) M)).trans
    (moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem (aS := (a S).comp (H.map f).hom) (hR R)
      (fun h ↦ hR S ((H.map f).hom h)) (ha f) ⟨h⟩ M s m)

variable {X Y Z : RelativeParameters Γ H} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z) (h : φ ≫ ψ = χ)

include h in
private lemma map_base_comp_map_base : F.map φ.base ≫ F.map ψ.base = F.map χ.base := by
  rw [← h, Grothendieck.comp_base, F.map_comp]

/-- The components of `twistedBaseChangeComp`: the composition isomorphism of base change, then that
of the twists by `monoidComponent χ = monoidComponent ψ * H ψ (monoidComponent φ)`, then the
commutation of the base change along `ψ` with the twist by `monoidComponent φ`. -/
private noncomputable def twistedBaseChangeCompApp (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) :
    (twistedBaseChange a χ).obj M ≅ (twistedBaseChange a ψ).obj ((twistedBaseChange a φ).obj M) :=
  let T (g : H.obj Z.base) := ModuleCat.restrictScalars.{u}
    ((a Z.base g).symm : F.obj Z.base ⊗[k] Λ →+* F.obj Z.base ⊗[k] Λ)
  let N := (moduleCatBaseChange Λ (F.map φ.base)).obj M
  let e₁ : (twistedBaseChange a χ).obj M ≅
      (T (monoidComponent χ)).obj ((moduleCatBaseChange Λ (F.map ψ.base)).obj N) :=
    (T (monoidComponent χ)).mapIso
      ((moduleCatBaseChangeComp Λ (F.map φ.base) (F.map ψ.base) (F.map χ.base)
        (map_base_comp_map_base φ ψ χ h)).app M)
  let e₂ : (T (monoidComponent χ)).obj ((moduleCatBaseChange Λ (F.map ψ.base)).obj N) ≅
      (T (monoidComponent ψ)).obj ((T ((H.map ψ.base).hom (monoidComponent φ))).obj
        ((moduleCatBaseChange Λ (F.map ψ.base)).obj N)) :=
    ModuleCat.restrictScalarsComp'App
      ((a Z.base (monoidComponent ψ)).symm : F.obj Z.base ⊗[k] Λ →+* F.obj Z.base ⊗[k] Λ)
      ((a Z.base ((H.map ψ.base).hom (monoidComponent φ))).symm :
        F.obj Z.base ⊗[k] Λ →+* F.obj Z.base ⊗[k] Λ) _
      (RingHom.ext fun x ↦ by
        subst h; simp [RingEquiv.symm_apply_eq, RingAut.mul_apply]) _
  let e₃ : (T (monoidComponent ψ)).obj ((T ((H.map ψ.base).hom (monoidComponent φ))).obj
        ((moduleCatBaseChange Λ (F.map ψ.base)).obj N)) ≅
      (twistedBaseChange a ψ).obj ((twistedBaseChange a φ).obj M) :=
    (T (monoidComponent ψ)).mapIso
      ((twistCommBaseChange a hR ha ψ.base (monoidComponent φ)).symm.app N)
  e₁ ≪≫ e₂ ≪≫ e₃

private lemma twistedBaseChangeCompApp_hom_hom_tmul (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ))
    (t : F.obj Z.base) (m : M) :
    (twistedBaseChangeCompApp a hR ha φ ψ χ h M).hom.hom (twistedBaseChangeTmul a χ t m) =
      twistedBaseChangeTmul a ψ t (twistedBaseChangeTmul a φ 1 m) :=
  -- The first isomorphism is `t ⊗ m ↦ t ⊗ (1 ⊗ m)`, the second is the identity on elements.
  (congrArg (fun x ↦ ((twistCommBaseChange a hR ha ψ.base (monoidComponent φ)).inv.app
      ((moduleCatBaseChange Λ (F.map φ.base)).obj M)).hom
        ((a Z.base).twistElem ⟨(H.map ψ.base).hom (monoidComponent φ)⟩ x))
    (moduleCatBaseChangeComp_hom_app_hom_tmul Λ (F.map φ.base) (F.map ψ.base) (F.map χ.base)
      (map_base_comp_map_base φ ψ χ h) M t m)).trans
  (twistCommBaseChange_inv_app_hom_tmul a hR ha ψ.base (monoidComponent φ) _ t _)

/-- The functor of a composite arrow `φ ≫ ψ = χ` is isomorphic to the composite of the functors of
`φ` and `ψ`, by `t ⊗ m ↦ t ⊗ (1 ⊗ m)`. The composite is given as an arbitrary `χ`, so that the
isomorphism applies to composites which agree only propositionally. -/
noncomputable def twistedBaseChangeComp :
    twistedBaseChange a χ ≅ twistedBaseChange a φ ⋙ twistedBaseChange a ψ :=
  -- Naturality: both sides send `t ⊗ m` to `t ⊗ (1 ⊗ g m)`. The objects are values of composites
  -- of functors only up to unfolding, so the formulas on tensors are applied as terms.
  NatIso.ofComponents (twistedBaseChangeCompApp a hR ha φ ψ χ h) fun {M N} g ↦
    twistedBaseChange_hom_ext fun t m ↦
      ((congrArg (twistedBaseChangeCompApp a hR ha φ ψ χ h N).hom.hom
        (twistedBaseChange_map_hom_tmul a χ g t m)).trans
          (twistedBaseChangeCompApp_hom_hom_tmul a hR ha φ ψ χ h N t (g.hom m))).trans
      ((congrArg ((twistedBaseChange a ψ).map ((twistedBaseChange a φ).map g)).hom
        (twistedBaseChangeCompApp_hom_hom_tmul a hR ha φ ψ χ h M t m)).trans
          ((twistedBaseChange_map_hom_tmul a ψ _ t _).trans
            (congrArg (twistedBaseChangeTmul a ψ t)
              (twistedBaseChange_map_hom_tmul a φ g 1 m)))).symm

/-- The composition isomorphism sends `t ⊗ m` to `t ⊗ (1 ⊗ m)`.

Not a simp lemma: `simp` first rewrites `(G ⋙ G').obj M` to `G'.obj (G.obj M)` in the types of the
linear maps (`Functor.comp_obj`), after which the left-hand side no longer matches. -/
lemma twistedBaseChangeComp_hom_app_hom_tmul (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ))
    (t : F.obj Z.base) (m : M) :
    ((twistedBaseChangeComp a hR ha φ ψ χ h).hom.app M).hom (twistedBaseChangeTmul a χ t m) =
      twistedBaseChangeTmul a ψ t (twistedBaseChangeTmul a φ 1 m) :=
  -- The components are `twistedBaseChangeCompApp`, by definition.
  twistedBaseChangeCompApp_hom_hom_tmul a hR ha φ ψ χ h M t m

/-- The inverse of the composition isomorphism sends `t ⊗ (s ⊗ m)` to `s t ⊗ m`.

Not a simp lemma, for the same reason as `TauCeti.twistedBaseChangeComp_hom_app_hom_tmul`. -/
lemma twistedBaseChangeComp_inv_app_hom_tmul (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ))
    (t : F.obj Z.base) (s : F.obj Y.base) (m : M) :
    ((twistedBaseChangeComp a hR ha φ ψ χ h).inv.app M).hom
        (twistedBaseChangeTmul a ψ t (twistedBaseChangeTmul a φ s m)) =
      twistedBaseChangeTmul a χ ((F.map ψ.base).hom s * t) m :=
  -- The right side is sent to `s t ⊗ (1 ⊗ m) = t ⊗ (s ⊗ m)`.
  ((twistedBaseChangeComp a hR ha φ ψ χ h).app M).toLinearEquiv.symm_apply_eq.2 <| Eq.symm <|
    (twistedBaseChangeComp_hom_app_hom_tmul a hR ha φ ψ χ h M _ m).trans <| by
      rw [twistedBaseChangeTmul_smul, smul_twistedBaseChangeTmul a hR, mul_one]

/-- For two factorizations `φ ≫ ψ = χ = φ' ≫ ψ'`, the comparison of the two composites of functors
sends `t ⊗ (s ⊗ m)` to `s t ⊗ (1 ⊗ m)`. -/
lemma twistedBaseChangeComp_inv_app_comp_hom_app_hom_tmul {Y' : RelativeParameters Γ H}
    (φ' : X ⟶ Y') (ψ' : Y' ⟶ Z) (h' : φ' ≫ ψ' = χ) (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ))
    (t : F.obj Z.base) (s : F.obj Y.base) (m : M) :
    ((twistedBaseChangeComp a hR ha φ ψ χ h).inv.app M ≫
        (twistedBaseChangeComp a hR ha φ' ψ' χ h').hom.app M).hom
        (twistedBaseChangeTmul a ψ t (twistedBaseChangeTmul a φ s m)) =
      twistedBaseChangeTmul a ψ' ((F.map ψ.base).hom s * t) (twistedBaseChangeTmul a φ' 1 m) :=
  (congrArg ((twistedBaseChangeComp a hR ha φ' ψ' χ h').hom.app M).hom
    (twistedBaseChangeComp_inv_app_hom_tmul a hR ha φ ψ χ h M t s m)).trans
      (twistedBaseChangeComp_hom_app_hom_tmul a hR ha φ' ψ' χ h' M _ m)

/-- The composition isomorphisms are associative. -/
lemma twistedBaseChangeComp_assoc {W : RelativeParameters Γ H} (θ : W ⟶ X)
    (θφ : W ⟶ Y) (φψ : X ⟶ Z) (ω : W ⟶ Z) (h₁ : θ ≫ φ = θφ) (h₂ : φ ≫ ψ = φψ)
    (h₃ : θφ ≫ ψ = ω) (h₄ : θ ≫ φψ = ω) (M : ModuleCat.{u} (F.obj W.base ⊗[k] Λ)) :
    (twistedBaseChangeComp a hR ha θφ ψ ω h₃).hom.app M ≫
        (twistedBaseChange a ψ).map ((twistedBaseChangeComp a hR ha θ φ θφ h₁).hom.app M) =
      (twistedBaseChangeComp a hR ha θ φψ ω h₄).hom.app M ≫
        (twistedBaseChangeComp a hR ha φ ψ φψ h₂).hom.app ((twistedBaseChange a θ).obj M) :=
  twistedBaseChange_hom_ext fun t m ↦ by
    -- Both sides send `t ⊗ m` to `t ⊗ (1 ⊗ (1 ⊗ m))`. The objects are values of composites of
    -- functors only up to unfolding, so the formulas on tensors are applied as terms.
    refine (congrArg ((twistedBaseChange a ψ).map
      ((twistedBaseChangeComp a hR ha θ φ θφ h₁).hom.app M)).hom
        (twistedBaseChangeComp_hom_app_hom_tmul a hR ha θφ ψ ω h₃ M t m)).trans ?_
    refine Eq.trans ?_ (congrArg ((twistedBaseChangeComp a hR ha φ ψ φψ h₂).hom.app
      ((twistedBaseChange a θ).obj M)).hom
        (twistedBaseChangeComp_hom_app_hom_tmul a hR ha θ φψ ω h₄ M t m)).symm
    refine (twistedBaseChange_map_hom_tmul a ψ _ t _).trans ?_
    refine Eq.trans ?_ (twistedBaseChangeComp_hom_app_hom_tmul a hR ha φ ψ φψ h₂ _ t _).symm
    exact congrArg (twistedBaseChangeTmul a ψ t)
      (twistedBaseChangeComp_hom_app_hom_tmul a hR ha θ φ θφ h₁ M 1 m)

/-- The composition isomorphisms are unital on the left. -/
lemma twistedBaseChangeComp_id_left (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) :
    (twistedBaseChangeComp a hR ha (𝟙 X) φ φ (Category.id_comp φ)).hom.app M ≫
      (twistedBaseChange a φ).map ((twistedBaseChangeId a (𝟙 X) rfl).hom.app M) = 𝟙 _ :=
  -- `t ⊗ m ↦ t ⊗ (1 ⊗ m) ↦ t ⊗ (1 • m)`, with the formulas applied as terms, as above.
  twistedBaseChange_hom_ext fun t m ↦
    (congrArg ((twistedBaseChange a φ).map ((twistedBaseChangeId a (𝟙 X) rfl).hom.app M)).hom
      (twistedBaseChangeComp_hom_app_hom_tmul a hR ha (𝟙 X) φ φ (Category.id_comp φ) M t
        m)).trans <|
    (twistedBaseChange_map_hom_tmul a φ _ t _).trans <|
    congrArg (twistedBaseChangeTmul a φ t)
      ((twistedBaseChangeId_hom_app_hom_tmul a (𝟙 X) rfl M 1 m).trans (one_smul _ m))

/-- The composition isomorphisms are unital on the right. -/
lemma twistedBaseChangeComp_id_right (M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)) :
    (twistedBaseChangeComp a hR ha φ (𝟙 Y) φ (Category.comp_id φ)).hom.app M ≫
      (twistedBaseChangeId a (𝟙 Y) rfl).hom.app ((twistedBaseChange a φ).obj M) = 𝟙 _ :=
  -- `t ⊗ m ↦ t ⊗ (1 ⊗ m) ↦ t • (1 ⊗ m)`, with the formulas applied as terms, as above.
  twistedBaseChange_hom_ext fun t m ↦
    (congrArg ((twistedBaseChangeId a (𝟙 Y) rfl).hom.app ((twistedBaseChange a φ).obj M)).hom
      (twistedBaseChangeComp_hom_app_hom_tmul a hR ha φ (𝟙 Y) φ (Category.comp_id φ) M t
        m)).trans <|
    (twistedBaseChangeId_hom_app_hom_tmul a (𝟙 Y) rfl _ t _).trans <|
    (smul_twistedBaseChangeTmul a hR φ t 1 m).trans <|
    congrArg (twistedBaseChangeTmul a φ · m) (mul_one t)

end Comp

section Pseudofunctor

variable (Γ)
  (hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r)
  (ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x))

/-- The categories `ModuleCat (F R ⊗[k] Λ)`, with base change along the arrows of `A` and the twists
by the monoids `H R`, as one pseudofunctor on the total index category. Its value at an arrow is
`TauCeti.twistedBaseChange`. It does not depend on the components of objects and arrows in the
parameter categories `Γ R`. -/
-- The body is exposed so that the values at objects unfold to module categories, which the
-- statements about elements of the values need.
@[expose] noncomputable def twistedBaseChangePseudofunctor :
    LocallyDiscrete (RelativeParameters Γ H) ⥤ᵖ Cat.{u, max (u + 1) v} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun X : RelativeParameters Γ H ↦ Cat.of (ModuleCat.{u} (F.obj X.base ⊗[k] Λ)))
    (twistedBaseChange a) (fun X ↦ twistedBaseChangeId a (𝟙 X) rfl) (twistedBaseChangeComp a hR ha)
    (fun φ ψ χ φψ ψχ ω h₁ h₂ h₃ M ↦
      twistedBaseChangeComp_assoc a hR ha ψ χ φ φψ ψχ ω h₁ h₂ h₃ _ M)
    (twistedBaseChangeComp_id_left a hR ha) (twistedBaseChangeComp_id_right a hR ha)

@[simp]
lemma twistedBaseChangePseudofunctor_obj (X : LocallyDiscrete (RelativeParameters Γ H)) :
    (twistedBaseChangePseudofunctor Γ a hR ha).obj X =
      Cat.of (ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :=
  rfl

@[simp]
lemma twistedBaseChangePseudofunctor_map_toFunctor {X Y : LocallyDiscrete (RelativeParameters Γ H)}
    (φ : X ⟶ Y) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).map φ).toFunctor = twistedBaseChange a φ.as :=
  rfl

-- By definition, the comparisons are the isomorphisms given to `mkCatPseudofunctor`.

@[simp]
lemma twistedBaseChangePseudofunctor_mapId_hom_toNatTrans_app
    (X : LocallyDiscrete (RelativeParameters Γ H)) (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapId X).hom.toNatTrans.app M =
      (twistedBaseChangeId a (𝟙 X.as) rfl).hom.app M :=
  rfl

@[simp]
lemma twistedBaseChangePseudofunctor_mapId_inv_toNatTrans_app
    (X : LocallyDiscrete (RelativeParameters Γ H)) (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapId X).inv.toNatTrans.app M =
      (twistedBaseChangeId a (𝟙 X.as) rfl).inv.app M :=
  rfl

@[simp]
lemma twistedBaseChangePseudofunctor_mapComp_hom_toNatTrans_app
    {X Y Z : LocallyDiscrete (RelativeParameters Γ H)} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapComp φ ψ).hom.toNatTrans.app M =
      (twistedBaseChangeComp a hR ha φ.as ψ.as (φ ≫ ψ).as rfl).hom.app M :=
  rfl

@[simp]
lemma twistedBaseChangePseudofunctor_mapComp_inv_toNatTrans_app
    {X Y Z : LocallyDiscrete (RelativeParameters Γ H)} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapComp φ ψ).inv.toNatTrans.app M =
      (twistedBaseChangeComp a hR ha φ.as ψ.as (φ ≫ ψ).as rfl).inv.app M :=
  rfl

/-- The unit isomorphism at an arrow which equals an identity is that of
`TauCeti.twistedBaseChangeId`. -/
@[simp]
lemma twistedBaseChangePseudofunctor_mapId'_hom_toNatTrans_app
    {X : LocallyDiscrete (RelativeParameters Γ H)} (φ : X ⟶ X) (hφ : φ = 𝟙 X)
    (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapId' φ hφ).hom.toNatTrans.app M =
      (twistedBaseChangeId a φ.as (congrArg Discrete.as hφ)).hom.app M := by
  subst hφ
  rw [Pseudofunctor.mapId'_eq_mapId]
  -- The arrow `(𝟙 X).as` is `𝟙 X.as`, by definition.
  exact twistedBaseChangePseudofunctor_mapId_hom_toNatTrans_app ..

@[simp]
lemma twistedBaseChangePseudofunctor_mapId'_inv_toNatTrans_app
    {X : LocallyDiscrete (RelativeParameters Γ H)} (φ : X ⟶ X) (hφ : φ = 𝟙 X)
    (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapId' φ hφ).inv.toNatTrans.app M =
      (twistedBaseChangeId a φ.as (congrArg Discrete.as hφ)).inv.app M := by
  subst hφ
  rw [Pseudofunctor.mapId'_eq_mapId]
  -- The arrow `(𝟙 X).as` is `𝟙 X.as`, by definition.
  exact twistedBaseChangePseudofunctor_mapId_inv_toNatTrans_app ..

/-- The composition isomorphism at a factorization `φ ≫ ψ = χ` is that of
`TauCeti.twistedBaseChangeComp`. -/
@[simp]
lemma twistedBaseChangePseudofunctor_mapComp'_hom_toNatTrans_app
    {X Y Z : LocallyDiscrete (RelativeParameters Γ H)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapComp' φ ψ χ h).hom.toNatTrans.app M =
      (twistedBaseChangeComp a hR ha φ.as ψ.as χ.as (congrArg Discrete.as h)).hom.app M := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, twistedBaseChangePseudofunctor_mapComp_hom_toNatTrans_app]

@[simp]
lemma twistedBaseChangePseudofunctor_mapComp'_inv_toNatTrans_app
    {X Y Z : LocallyDiscrete (RelativeParameters Γ H)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (M : ModuleCat.{u} (F.obj X.as.base ⊗[k] Λ)) :
    ((twistedBaseChangePseudofunctor Γ a hR ha).mapComp' φ ψ χ h).inv.toNatTrans.app M =
      (twistedBaseChangeComp a hR ha φ.as ψ.as χ.as (congrArg Discrete.as h)).inv.app M := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, twistedBaseChangePseudofunctor_mapComp_inv_toNatTrans_app]

end Pseudofunctor

/-! ### Restriction along functors of coefficient categories -/

section Pre

-- Along a functor `K : A' ⥤ A`, an arrow `φ` over `A'` and its image over `A` have the same twisted
-- base change, by definition: its components are `K.map φ.base` and the component of `φ` in the
-- monoid. So the statements below compare elements and morphisms of the same modules.

variable {A' : Type u₃} [Category.{v₃} A'] (K : A' ⥤ A)

/-- For a functor `K` of coefficient categories, the tensors `s ⊗ m` of an arrow `φ` are those of
its image under `TauCeti.relativeParametersPre K`. -/
lemma twistedBaseChangeTmul_pre {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y)
    {M : ModuleCat.{u} (F.obj (K.obj X.base) ⊗[k] Λ)} (s : F.obj (K.obj Y.base)) (m : M) :
    twistedBaseChangeTmul (F := K ⋙ F) (fun R ↦ a (K.obj R)) φ s m =
      twistedBaseChangeTmul a ((relativeParametersPre K).map φ) s m := by
  rw [twistedBaseChangeTmul_def]
  exact (twistedBaseChangeTmul_def a ((relativeParametersPre K).map φ) s m).symm

/-- For a functor `K` of coefficient categories, the unit isomorphism at an arrow is that at its
image under `TauCeti.relativeParametersPre K`. -/
lemma twistedBaseChangeId_pre_hom_app {X : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ X)
    (hφ : φ = 𝟙 X) (M : ModuleCat.{u} (F.obj (K.obj X.base) ⊗[k] Λ)) :
    (twistedBaseChangeId (F := K ⋙ F) (fun R ↦ a (K.obj R)) φ hφ).hom.app M =
      (twistedBaseChangeId a ((relativeParametersPre K).map φ)
        ((congrArg (relativeParametersPre K).map hφ).trans
          ((relativeParametersPre K).map_id X))).hom.app M := by
  refine twistedBaseChange_hom_ext (a := a) (φ := (relativeParametersPre K).map φ) fun s m ↦ ?_
  have h₁ := twistedBaseChangeId_hom_app_hom_tmul (F := K ⋙ F) (fun R ↦ a (K.obj R)) φ hφ M s m
  -- Both sides send `s ⊗ m` to `s • m`.
  refine ((congrArg _ (twistedBaseChangeTmul_pre a K φ s m).symm).trans h₁).trans ?_
  exact (twistedBaseChangeId_hom_app_hom_tmul a ((relativeParametersPre K).map φ) _ M s m).symm

/-- For a functor `K` of coefficient categories, the composition isomorphism at a factorization is
that at its image under `TauCeti.relativeParametersPre K`. -/
lemma twistedBaseChangeComp_pre_hom_app
    (hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
      algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r)
    (ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
      Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
        a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x))
    {X Y Z : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (M : ModuleCat.{u} (F.obj (K.obj X.base) ⊗[k] Λ)) :
    (twistedBaseChangeComp (F := K ⋙ F) (fun R ↦ a (K.obj R)) (fun R ↦ hR (K.obj R))
        (fun f ↦ ha (K.map f)) φ ψ χ h).hom.app M =
      (twistedBaseChangeComp a hR ha ((relativeParametersPre K).map φ)
        ((relativeParametersPre K).map ψ) ((relativeParametersPre K).map χ)
        (((relativeParametersPre K).map_comp φ ψ).symm.trans
          (congrArg (relativeParametersPre K).map h))).hom.app M := by
  refine twistedBaseChange_hom_ext (a := a) (φ := (relativeParametersPre K).map χ) fun s m ↦ ?_
  have h₁ := twistedBaseChangeComp_hom_app_hom_tmul (F := K ⋙ F) (fun R ↦ a (K.obj R))
    (fun R ↦ hR (K.obj R)) (fun f ↦ ha (K.map f)) φ ψ χ h M s m
  have h₂ := twistedBaseChangeTmul_pre a K ψ s
    (twistedBaseChangeTmul (F := K ⋙ F) (fun R ↦ a (K.obj R)) φ 1 m)
  have h₃ := twistedBaseChangeTmul_pre a K φ 1 m
  -- Both sides send `s ⊗ m` to `s ⊗ (1 ⊗ m)`.
  refine ((congrArg _ (twistedBaseChangeTmul_pre a K χ s m).symm).trans
    (h₁.trans (h₂.trans (congrArg _ h₃)))).trans ?_
  exact (twistedBaseChangeComp_hom_app_hom_tmul a hR ha ((relativeParametersPre K).map φ)
    ((relativeParametersPre K).map ψ) ((relativeParametersPre K).map χ) _ M s m).symm

end Pre

end TauCeti
