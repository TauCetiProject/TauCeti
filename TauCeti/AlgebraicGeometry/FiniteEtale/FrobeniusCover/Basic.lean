/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Pi
public import TauCeti.CategoryTheory.Endomorphism.Power.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Etale

/-!
# Finite étale covers of a product with partial Frobenius maps

Let `k` be a finite field with `q` elements, and let `P` be a product over `k` of a family of
`k`-schemes `X i`. This file defines the category `TauCeti.FiniteEtaleScheme.FrobeniusCover` of
finite étale covers `T` of `P` with commuting partial Frobenius maps: endomorphisms `F i` of `T`,
one for each factor, such that `F i` lies over the partial Frobenius `Frob_{X i} × id` of `P`, the
`F i` commute with each other and their product is the `q`-power Frobenius of `T`. These are the
covers in Drinfeld's lemma, which describes them by finite sets with an action of the product of the
fundamental groups of the `X i`.

The definition packages the `F i` in the action `T.act` of the monoid of tuples of natural numbers
in which the tuple `n` acts by the product of the `F i ^ n i`. For finite families,
`TauCeti.FiniteEtaleScheme.FrobeniusCover.ofCommute` constructs it from the `F i`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.FrobeniusCover`: the category of finite étale covers of a product with
  partial Frobenius maps, with the forgetful functor
  `TauCeti.FiniteEtaleScheme.FrobeniusCover.forget` to finite étale covers.
* `TauCeti.FiniteEtaleScheme.FrobeniusCover.ofCommute`: the constructor from commuting partial
  Frobenius maps.
* `TauCeti.FiniteEtaleScheme.FrobeniusCover.toEquivariant`: a cover with partial Frobenius maps as a
  cover equivariant for the action of one tuple.

## Main results

* `TauCeti.FiniteEtaleScheme.FrobeniusCover.isPullback_act`: the partial Frobenius maps of a cover
  form cartesian squares with those of the product.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  (ha : Nat.card k = p ^ a) {ι : Type*} {X : ι → Over (Spec (.of k))} {c : Fan X} (hc : IsLimit c)

/-- A finite étale cover of a product of schemes `X i` over a finite field with `q` elements,
together with an action of tuples of natural numbers over their action on the product by powers of
partial Frobenius maps, such that the constant tuple `1` acts by the `q`-power Frobenius. -/
structure FrobeniusCover where
  /-- The underlying finite étale cover. -/
  cover : FiniteEtaleScheme c.pt.left
  /-- The action of tuples of natural numbers. The tuple which is `1` at `i` and `0` elsewhere acts
  by the partial Frobenius in the factor `X i`. -/
  act : (ι → Multiplicative ℕ) →* End cover.obj.left
  /-- The action lies over the action on the product. -/
  act_hom (n : ι → Multiplicative ℕ) : (act n).asHom ≫ cover.obj.hom =
    cover.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left
  /-- The constant tuple `1` acts by the `q`-power Frobenius. -/
  act_const_ofAdd_one : (act fun _ ↦ .ofAdd 1).asHom =
    Scheme.qPowerFrobenius k (cover.obj.hom ≫ c.pt.hom) a ha

namespace FrobeniusCover

attribute [reassoc (attr := simp)] act_hom
attribute [simp] act_const_ofAdd_one

variable {ha hc}

/-- Morphisms of covers with partial Frobenius maps: morphisms of covers which commute with the
actions of tuples. For finite families it suffices that they commute with the partial Frobenius maps
of the factors, see `homMk`. -/
@[ext]
structure Hom (T T' : FrobeniusCover ha hc) where
  /-- The underlying morphism of finite étale covers. -/
  hom : T.cover ⟶ T'.cover
  /-- The morphism commutes with the actions. -/
  comm (n : ι → Multiplicative ℕ) :
    (T.act n).asHom ≫ hom.hom.left = hom.hom.left ≫ (T'.act n).asHom

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
noncomputable instance : Category (FrobeniusCover ha hc) where
  Hom := Hom
  id T := { hom := 𝟙 _, comm := by simp }
  comp f g := { hom := f.hom ≫ g.hom, comm := by simp }

/-- Two morphisms of covers with partial Frobenius maps agree if the underlying morphisms do. -/
@[ext]
theorem hom_ext {T T' : FrobeniusCover ha hc} {f g : T ⟶ T'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

variable (ha hc) in
/-- The functor forgetting the partial Frobenius maps of a cover. -/
-- Exposed, since the two sides of `forget_map` have the same type only by unfolding `forget`.
@[expose, simps]
def forget : FrobeniusCover ha hc ⥤ FiniteEtaleScheme c.pt.left where
  obj T := T.cover
  map f := f.hom

instance : (forget ha hc).Faithful where
  map_injective h := hom_ext h

/-- The morphism of schemes underlying an isomorphism of covers with partial Frobenius maps is an
isomorphism. -/
instance isIso_hom_left {T T' : FrobeniusCover ha hc} (f : T ⟶ T') [IsIso f] :
    IsIso f.hom.hom.left :=
  -- `(forget ha hc).map f` is `f.hom` by definition, see `forget_map`.
  have : IsIso f.hom := inferInstanceAs (IsIso ((forget ha hc).map f))
  inferInstance

/-- An isomorphism of covers which commutes with the actions of tuples is an isomorphism of covers
with partial Frobenius maps. -/
def isoMk {T T' : FrobeniusCover ha hc} (e : T.cover ≅ T'.cover)
    (h : ∀ n, (T.act n).asHom ≫ e.hom.hom.left = e.hom.hom.left ≫ (T'.act n).asHom) : T ≅ T' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun n ↦ by
    have h₁ : e.hom.hom.left ≫ e.inv.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, e.hom_inv_id]
      simp
    have h₂ : e.inv.hom.left ≫ e.hom.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, e.inv_hom_id]
      simp
    rw [← Category.id_comp (T'.act n).asHom, ← h₂, Category.assoc, Category.assoc,
      reassoc_of% (h n).symm, h₁, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {T T' : FrobeniusCover ha hc} (e : T.cover ≅ T'.cover)
    (h : ∀ n, (T.act n).asHom ≫ e.hom.hom.left = e.hom.hom.left ≫ (T'.act n).asHom) :
    (isoMk e h).hom.hom = e.hom :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {T T' : FrobeniusCover ha hc} (e : T.cover ≅ T'.cover)
    (h : ∀ n, (T.act n).asHom ≫ e.hom.hom.left = e.hom.hom.left ≫ (T'.act n).asHom) :
    (isoMk e h).inv.hom = e.inv :=
  (rfl)

instance : (forget ha hc).ReflectsIsomorphisms where
  reflects f _ :=
    -- `(forget ha hc).map f` is `f.hom` by definition, see `forget_map`.
    have : IsIso f.hom := inferInstanceAs (IsIso ((forget ha hc).map f))
    (isoMk (asIso f.hom) f.comm).isIso_hom

/-- The constant tuple `m` acts on a cover by the `m`-th power of its `q`-power Frobenius. -/
theorem act_const (T : FrobeniusCover ha hc) (m : Multiplicative ℕ) :
    (T.act fun _ ↦ m).asHom = (End.of (Scheme.qPowerFrobeniusOver k a ha
      (Over.mk (T.cover.obj.hom ≫ c.pt.hom))) ^ m.toAdd).asHom.left := by
  have h₁ : T.act (fun _ ↦ .ofAdd 1) = (Over.forget _).mapEnd _ (End.of
      (Scheme.qPowerFrobeniusOver k a ha (Over.mk (T.cover.obj.hom ≫ c.pt.hom)))) :=
    End.ext <| T.act_const_ofAdd_one.trans
      (Scheme.qPowerFrobeniusOver_left k a ha (Over.mk (T.cover.obj.hom ≫ c.pt.hom))).symm
  have hm : (fun _ ↦ m : ι → Multiplicative ℕ) = (fun _ ↦ .ofAdd 1) ^ m.toAdd := by
    ext
    simp
  rw [hm, map_pow, h₁, ← map_pow]
  -- `rfl`: `Functor.mapEnd` of the forgetful functor takes the underlying morphism.
  rfl

section Finite

variable [Finite ι]

/-- **The partial Frobenius maps of a cover form cartesian squares** with those of the product, for
a product of finitely many schemes. The action of every tuple `n` divides a power of the `q`-power
Frobenius, which is the action of a constant tuple. -/
theorem isPullback_act (T : FrobeniusCover ha hc) (n : ι → Multiplicative ℕ) :
    IsPullback (T.act n).asHom T.cover.obj.hom T.cover.obj.hom
      (Scheme.partialFrobeniusPi ha hc n).asHom.left := by
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  obtain ⟨m, hm⟩ : ∃ m : ι → Multiplicative ℕ, m * n = fun _ ↦ N :=
    ⟨fun i ↦ .ofAdd (N.toAdd - (n i).toAdd), funext fun i ↦ Multiplicative.toAdd.injective <|
      Nat.sub_add_cancel (hN ⟨i, rfl⟩)⟩
  refine T.cover.obj.hom.isPullback_of_comp_eq_iterateFrobenius (p := p) (n := a * N.toAdd)
    (hS := Scheme.natCast_eq_zero_of_hom c.pt.hom (Scheme.natCast_spec_eq_zero (.of k))) _
    (ψ := (Scheme.partialFrobeniusPi ha hc m).asHom.left) (G := (T.act m).asHom) ?_ (T.act_hom n)
    ?_ ?_
  · rw [← Over.comp_left, ← End.mul_asHom, ← map_mul, hm, Scheme.partialFrobeniusPi_const,
      Scheme.qPowerFrobeniusOver_pow_asHom_left]
  · -- `rfl`: the two iterated Frobenius maps of `T` differ in the proof that `p = 0` on `T`.
    rw [← End.mul_asHom, ← map_mul, hm, act_const, Scheme.qPowerFrobeniusOver_pow_asHom_left]
    rfl
  · rw [← End.mul_asHom, ← map_mul, mul_comm, hm, act_const,
      Scheme.qPowerFrobeniusOver_pow_asHom_left]
    rfl

variable (ha hc) in
/-- The functor which regards a cover with partial Frobenius maps as a cover equivariant for the
action of one tuple. -/
-- Exposed, since the two sides of `toEquivariant_map_hom` have the same type only by unfolding
-- `toEquivariant`.
@[expose, simps]
noncomputable def toEquivariant (n : ι → Multiplicative ℕ) : FrobeniusCover ha hc ⥤
    Equivariant (Scheme.partialFrobeniusPi ha hc n).asHom.left where
  obj T := { cover := T.cover, act := (T.act n).asHom, isPullback := T.isPullback_act n }
  map f := { hom := f.hom, comm := f.comm n }

/-- The squares formed by a morphism of covers and the partial Frobenius maps are cartesian. -/
theorem isPullback_hom_left {T T' : FrobeniusCover ha hc} (f : T ⟶ T') (n : ι → Multiplicative ℕ) :
    IsPullback (T.act n).asHom f.hom.hom.left f.hom.hom.left (T'.act n).asHom :=
  Equivariant.isPullback_hom_left ((toEquivariant ha hc n).map f)

variable [DecidableEq ι]

/-- For a product of finitely many schemes, a morphism of covers which commutes with the partial
Frobenius map of every factor commutes with the actions of all tuples. -/
def homMk {T T' : FrobeniusCover ha hc} (f : T.cover ⟶ T'.cover)
    (h : ∀ i, (T.act (Pi.mulSingle i (.ofAdd 1))).asHom ≫ f.hom.left =
      f.hom.left ≫ (T'.act (Pi.mulSingle i (.ofAdd 1))).asHom) : T ⟶ T' where
  hom := f
  comm := End.asHom_comp_eq_comp_asHom_of_mulSingle _ _ _ h

@[simp]
theorem homMk_hom {T T' : FrobeniusCover ha hc} (f : T.cover ⟶ T'.cover)
    (h : ∀ i, (T.act (Pi.mulSingle i (.ofAdd 1))).asHom ≫ f.hom.left =
      f.hom.left ≫ (T'.act (Pi.mulSingle i (.ofAdd 1))).asHom) : (homMk f h).hom = f :=
  (rfl)

end Finite

section OfCommute

variable [Fintype ι] [DecidableEq ι] (T : FiniteEtaleScheme c.pt.left) (F : ι → End T.obj.left)
  (hF : ∀ i, (F i).asHom ≫ T.obj.hom = T.obj.hom ≫
    (Scheme.partialFrobeniusPi ha hc (Pi.mulSingle i (.ofAdd 1))).asHom.left)
  (hcomm : Pairwise fun i j ↦ Commute (F i) (F j))
  (hprod : (Finset.univ.noncommProd F (hcomm.set_pairwise _)).asHom =
    Scheme.qPowerFrobenius k (T.obj.hom ≫ c.pt.hom) a ha)

/-- **Covers from commuting partial Frobenius maps.** A finite étale cover `T` of a product of
finitely many schemes `X i` over a finite field, with pairwise commuting endomorphisms `F i` over
the partial Frobenius maps in the factors `X i` whose product is the `q`-power Frobenius of `T`. -/
-- Exposed, since the two sides of `ofCommute_act_mulSingle` have the same type only by unfolding
-- `ofCommute`.
@[expose]
noncomputable def ofCommute : FrobeniusCover ha hc where
  cover := T
  act := MonoidHom.noncommPiCoprod (fun i ↦ powersHom _ (F i)) <|
    hcomm.mono fun _ _ h x y ↦ by simpa using h.pow_pow x.toAdd y.toAdd
  act_hom := End.asHom_comp_eq_comp_asHom_of_mulSingle _
    (((Over.forget _).mapEnd _).comp (Scheme.partialFrobeniusPi ha hc)) _ fun i ↦ by
      rw [MonoidHom.noncommPiCoprod_mulSingle, powersHom_apply, toAdd_ofAdd, pow_one]
      -- `Functor.mapEnd` of the forgetful functor takes the underlying morphism, by definition.
      exact hF i
  act_const_ofAdd_one := by
    rw [MonoidHom.noncommPiCoprod_apply, ← hprod]
    simp

/-- The cover underlying `ofCommute` is the given one. -/
@[simp]
theorem ofCommute_cover : (ofCommute T F hF hcomm hprod).cover = T :=
  (rfl)

/-- The partial Frobenius maps of `ofCommute` are the given ones. -/
@[simp]
theorem ofCommute_act_mulSingle (i : ι) :
    (ofCommute T F hF hcomm hprod).act (Pi.mulSingle i (.ofAdd 1)) = F i := by
  have h : _root_.Pairwise fun i j ↦ ∀ x y, Commute (powersHom _ (F i) x) (powersHom _ (F j) y) :=
    hcomm.mono fun _ _ h x y ↦ by simpa using h.pow_pow x.toAdd y.toAdd
  -- By definition, the action is given by `MonoidHom.noncommPiCoprod`.
  exact (MonoidHom.noncommPiCoprod_mulSingle _ (hcomm := h) i _).trans (pow_one (F i))

end OfCommute

end FrobeniusCover

end TauCeti.FiniteEtaleScheme
