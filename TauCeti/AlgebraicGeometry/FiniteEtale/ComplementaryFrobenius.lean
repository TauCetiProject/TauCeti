/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Etale

/-!
# Finite étale covers equivariant for a factor of the Frobenius

Let `S` be a scheme of characteristic `p`, and let `φ` and `ψ` be endomorphisms of `S` whose
composites in both orders are the `n`-fold absolute Frobenius of `S`. The main example is a product
`S = X ×_k Y` over a finite field with `q = p ^ n` elements, with its two partial Frobenius maps
`id × Frob_Y` and `Frob_X × id`.

A finite étale `S`-scheme `T` equivariant for `φ` has an endomorphism `F` over `φ` forming a
cartesian square. The `n`-fold absolute Frobenius of `T` factors uniquely as `G ≫ F` with `G` over
`ψ` (`TauCeti.FiniteEtaleScheme.Equivariant.complementAct`). This `G` commutes with `F`
(`TauCeti.FiniteEtaleScheme.Equivariant.act_complementAct_comm`), it makes `T` equivariant for `ψ`,
and morphisms commuting with `F` commute with `G`
(`TauCeti.FiniteEtaleScheme.Equivariant.complementAct_comp_hom_left`); for morphisms to `T` from
any scheme with such a factorization of its Frobenius, the converse is
`TauCeti.FiniteEtaleScheme.Equivariant.comp_act_eq_of_comp_complementAct_eq`. Hence the finite étale
schemes equivariant for `φ` and those equivariant for `ψ` form equivalent categories
(`TauCeti.FiniteEtaleScheme.Equivariant.complementEquivalence`).

Conversely, let `T` be étale over `S`, and let `F` be an endomorphism of `T` over `φ` whose
composites in both orders with some endomorphism `G` are the `n`-fold Frobenius of `T`. Then the
square of `F` is cartesian
(`AlgebraicGeometry.Scheme.Hom.isPullback_of_comp_eq_iterateFrobenius`), so `F` makes a finite étale
`T` equivariant for `φ`. For the partial Frobenius maps of a product this is
`AlgebraicGeometry.Scheme.isPullback_partialFrobenius_of_comp_eq_qPowerFrobenius`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.Equivariant.complementAct`: the endomorphism over `ψ` of a scheme
  equivariant for `φ`.
* `TauCeti.FiniteEtaleScheme.Equivariant.complementEquivalence`: the equivalence between the
  schemes equivariant for `φ` and those equivariant for `ψ`.
* `TauCeti.FiniteEtaleScheme.partialFrobeniusFlipEquivalence`: the case of the two
  partial Frobenius maps of a product.
* `TauCeti.FiniteEtaleScheme.pullbackEquivariantSnd`: base change of finite étale `Y`-schemes to
  covers of `X ×_k Y` equivariant for `id × Frob_Y`, with its geometric fibres
  `TauCeti.FiniteEtaleScheme.pullbackEquivariantSndCompFiberIso`. The base change from `X` is
  `TauCeti.FiniteEtaleScheme.pullbackEquivariant`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0} {n : ℕ} {φ ψ : S ⟶ S}

namespace Equivariant

section Complement

variable (hψφ : ψ ≫ φ = S.iterateFrobenius p hS n) (T : Equivariant φ)

/-- The endomorphism over `ψ` of a finite étale `S`-scheme `T` equivariant for `φ`, where `ψ ≫ φ` is
the `n`-fold Frobenius of `S`: the unique endomorphism over `ψ` whose composite with that over `φ`
is the `n`-fold Frobenius of `T`. -/
noncomputable def complementAct : T.cover.obj.left ⟶ T.cover.obj.left :=
  T.isPullback.lift (T.cover.obj.left.iterateFrobenius p
    (Scheme.natCast_eq_zero_of_hom T.cover.obj.hom hS) n) (T.cover.obj.hom ≫ ψ) (by
      rw [Scheme.iterateFrobenius_naturality _ hS, Category.assoc, hψφ])

/-- The Frobenius of an equivariant scheme is the composite of its endomorphisms over `ψ` and
over `φ`. -/
@[reassoc (attr := simp)]
theorem complementAct_act : T.complementAct hψφ ≫ T.act = T.cover.obj.left.iterateFrobenius p
    (Scheme.natCast_eq_zero_of_hom T.cover.obj.hom hS) n :=
  T.isPullback.lift_fst _ _ _

/-- The endomorphism `complementAct` lies over `ψ`. -/
@[reassoc (attr := simp)]
theorem complementAct_hom : T.complementAct hψφ ≫ T.cover.obj.hom = T.cover.obj.hom ≫ ψ :=
  T.isPullback.lift_snd _ _ _

/-- An endomorphism `G` of the scheme underlying `T` is `complementAct` if and only if it lies over
`ψ` and its composite `G ≫ T.act` is the `n`-fold Frobenius of `T`. -/
theorem eq_complementAct_iff {G : T.cover.obj.left ⟶ T.cover.obj.left} :
    G = T.complementAct hψφ ↔ G ≫ T.act = T.cover.obj.left.iterateFrobenius p
      (Scheme.natCast_eq_zero_of_hom T.cover.obj.hom hS) n ∧
        G ≫ T.cover.obj.hom = T.cover.obj.hom ≫ ψ :=
  ⟨by rintro rfl; simp, fun hG ↦ T.isPullback.hom_ext (by rw [hG.1, complementAct_act])
    (by rw [hG.2, complementAct_hom])⟩

/-- The square of `complementAct` over `ψ` is cartesian. -/
theorem isPullback_complementAct :
    IsPullback (T.complementAct hψφ) T.cover.obj.hom T.cover.obj.hom ψ := by
  refine .of_right ?_ (T.complementAct_hom hψφ) T.isPullback
  rw [complementAct_act, hψφ]
  exact Scheme.Hom.isPullback_iterateFrobenius_of_etale _ p hS n

/-- If `φ ≫ ψ` is also the `n`-fold Frobenius, the endomorphisms of `T` over `φ` and over `ψ`
commute. By `complementAct_act`, their composite in either order is the `n`-fold Frobenius of
`T`. -/
@[reassoc]
theorem act_complementAct_comm (hφψ : φ ≫ ψ = S.iterateFrobenius p hS n) :
    T.act ≫ T.complementAct hψφ = T.complementAct hψφ ≫ T.act := by
  rw [complementAct_act]
  apply T.isPullback.hom_ext
  · rw [Category.assoc, complementAct_act, Scheme.iterateFrobenius_naturality]
  · rw [Category.assoc, complementAct_hom, act_hom_assoc, hφψ, Scheme.iterateFrobenius_naturality]

/-- **Commuting with one half of the Frobenius.** Let `u : Q ⟶ T` be a morphism to a scheme
equivariant for `φ`, and let `F ≫ G` be the `n`-fold Frobenius of `Q`, with `F` lying over `φ`. If
`u` commutes with the endomorphisms `G` and `complementAct` over `ψ`, it commutes with `F` and the
endomorphism over `φ`. -/
theorem comp_act_eq_of_comp_complementAct_eq {Q : Scheme.{u}} {F G : Q ⟶ Q}
    (u : Q ⟶ T.cover.obj.left) (hF : F ≫ u ≫ T.cover.obj.hom = u ≫ T.cover.obj.hom ≫ φ)
    (hG : G ≫ u = u ≫ T.complementAct hψφ) (hFG : F ≫ G = Q.iterateFrobenius p
      (Scheme.natCast_eq_zero_of_hom (u ≫ T.cover.obj.hom) hS) n) : F ≫ u = u ≫ T.act := by
  have hu : F ≫ u ≫ T.complementAct hψφ = u ≫ T.cover.obj.left.iterateFrobenius p
      (Scheme.natCast_eq_zero_of_hom T.cover.obj.hom hS) n := by
    rw [← hG, reassoc_of% hFG, Scheme.iterateFrobenius_naturality]
  -- On the image of `u` the other composite of `T.act` and `complementAct` is the Frobenius too.
  have hact : u ≫ T.act ≫ T.complementAct hψφ = F ≫ u ≫ T.complementAct hψφ := by
    apply T.isPullback.hom_ext
    · rw [hu, Category.assoc, Category.assoc, Category.assoc, complementAct_act,
        Scheme.iterateFrobenius_naturality]
    · simp only [Category.assoc, complementAct_hom, act_hom_assoc]
      rw [reassoc_of% hF]
  apply (T.isPullback_complementAct hψφ).hom_ext
  · rw [Category.assoc, Category.assoc, hact]
  · rw [Category.assoc, Category.assoc, act_hom, hF]

/-- Morphisms of schemes equivariant for `φ` commute with the endomorphisms over `ψ`. -/
@[reassoc (attr := simp)]
theorem complementAct_comp_hom_left {T T' : Equivariant φ} (α : T ⟶ T') :
    T.complementAct hψφ ≫ α.hom.hom.left = α.hom.hom.left ≫ T'.complementAct hψφ := by
  have hα : α.hom.hom.left ≫ T'.cover.obj.hom = T.cover.obj.hom := Over.w α.hom.hom
  apply T'.isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, ← Hom.comm, complementAct_act_assoc, complementAct_act,
      Scheme.iterateFrobenius_naturality]
  · rw [Category.assoc, Category.assoc, hα, complementAct_hom, complementAct_hom, reassoc_of% hα]

/-- The functor sending a finite étale scheme equivariant for `φ` to the same scheme with its
endomorphism over `ψ`, where `ψ ≫ φ` is an iterated Frobenius. -/
-- Exposed, since the two sides of `complementFunctor_map_hom` have the same type only by unfolding
-- `complementFunctor`.
@[expose, simps]
noncomputable def complementFunctor : Equivariant φ ⥤ Equivariant ψ where
  obj T :=
    { cover := T.cover
      act := T.complementAct hψφ
      isPullback := T.isPullback_complementAct hψφ }
  map α := { hom := α.hom, comm := complementAct_comp_hom_left hψφ α }

/-- Changing from `φ` to `ψ` does not change the underlying finite étale scheme. -/
theorem complementFunctor_comp_forget : complementFunctor hψφ ⋙ forget ψ = forget φ :=
  (rfl)

end Complement

variable (hφψ : φ ≫ ψ = S.iterateFrobenius p hS n) (hψφ : ψ ≫ φ = S.iterateFrobenius p hS n)

/-- Passing to the endomorphism over `ψ` and back recovers the endomorphism over `φ`. -/
@[simp]
theorem complementAct_complementFunctor_obj (T : Equivariant φ) :
    ((complementFunctor hψφ).obj T).complementAct hφψ = T.act :=
  ((eq_complementAct_iff hφψ _).mpr
    ⟨(T.act_complementAct_comm hψφ hφψ).trans (T.complementAct_act hψφ), T.act_hom⟩).symm

/-- Passing to the endomorphism over `ψ` and back is the identity functor, through the identity on
underlying schemes. -/
noncomputable def complementFunctorCompIso :
    complementFunctor hψφ ⋙ complementFunctor hφψ ≅ 𝟭 (Equivariant φ) :=
  NatIso.ofComponents
    (fun T ↦ isoMk (Iso.refl T.cover) ((Category.comp_id _).trans <|
      (complementAct_complementFunctor_obj hφψ hψφ T).trans (Category.id_comp _).symm))
    fun α ↦ hom_ext <| by
      simp only [comp_hom, Functor.comp_map, complementFunctor_map_hom, Functor.id_map]
      -- `T` and its image under the composite functor have the same underlying scheme only by
      -- unfolding `complementFunctor`, so `isoMk_hom_hom` is not found by rewriting.
      have key (T : Equivariant φ) (h) :
          (isoMk (T := (complementFunctor hψφ ⋙ complementFunctor hφψ).obj T)
            (T' := (𝟭 _).obj T) (Iso.refl T.cover) h).hom.hom = 𝟙 T.cover := isoMk_hom_hom _ _
      exact (congrArg (α.hom ≫ ·) (key _ _)).trans <| (Category.comp_id α.hom).trans <|
        (Category.id_comp α.hom).symm.trans (congrArg (· ≫ α.hom) (key _ _).symm)

/-- The components of `complementFunctorCompIso` are the identity on underlying schemes. -/
@[simp]
theorem complementFunctorCompIso_hom_app_hom (T : Equivariant φ) :
    ((complementFunctorCompIso hφψ hψφ).hom.app T).hom = 𝟙 T.cover :=
  isoMk_hom_hom ..

/-- The components of the inverse of `complementFunctorCompIso` are the identity on underlying
schemes. -/
@[simp]
theorem complementFunctorCompIso_inv_app_hom (T : Equivariant φ) :
    ((complementFunctorCompIso hφψ hψφ).inv.app T).hom = 𝟙 T.cover :=
  isoMk_inv_hom ..

/-- **The two halves of the Frobenius carry the same covers.** If `φ` and `ψ` are endomorphisms of
`S` whose composites are an iterated Frobenius, the finite étale `S`-schemes equivariant for `φ` are
equivalent to those equivariant for `ψ`, with the same underlying schemes. -/
-- Exposed, since the two sides of `complementEquivalence_unitIso` have the same type only by
-- unfolding `complementEquivalence`.
@[expose, simps]
noncomputable def complementEquivalence : Equivariant φ ≌ Equivariant ψ where
  functor := complementFunctor hψφ
  inverse := complementFunctor hφψ
  unitIso := (complementFunctorCompIso hφψ hψφ).symm
  counitIso := complementFunctorCompIso hψφ hφψ
  functor_unitIso_comp T := hom_ext <| by
    simp only [comp_hom, id_hom, complementFunctor_map_hom, Iso.symm_hom,
      complementFunctorCompIso_inv_app_hom, complementFunctorCompIso_hom_app_hom]
    -- `T` and its image under `complementFunctor` have the same underlying scheme by unfolding.
    exact Category.comp_id (𝟙 T.cover)

end Equivariant

section PartialFrobenius

variable {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
  {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} (h : IsPullback fst snd f g) {a : ℕ}
  (ha : Nat.card k = p ^ a)

/-- **The two partial Frobenius maps carry the same covers.** The finite étale covers of a product
`X ×_k Y` over a finite field equivariant for the partial Frobenius `id × Frob_Y` are equivalent to
those equivariant for `Frob_X × id`, with the same underlying covers. -/
noncomputable abbrev partialFrobeniusFlipEquivalence :
    Equivariant (Scheme.partialFrobenius h ha) ≌ Equivariant (Scheme.partialFrobenius h.flip ha) :=
  Equivariant.complementEquivalence
    ((Scheme.partialFrobenius_comp_partialFrobenius_flip h ha).trans
      (Scheme.qPowerFrobenius_eq_iterated ..))
    ((Scheme.partialFrobenius_comm h ha).symm.trans
      ((Scheme.partialFrobenius_comp_partialFrobenius_flip h ha).trans
        (Scheme.qPowerFrobenius_eq_iterated ..)))

/-- **Base change from the second factor to equivariant covers.** For a finite étale `Y`-scheme `V`,
the base change `X ×_k V` to `X ×_k Y` is equivariant for the partial Frobenius `id × Frob_Y`,
through the partial Frobenius `id × Frob_V`. -/
-- Exposed, since the types of its values in later statements match only by unfolding it.
@[expose]
noncomputable def pullbackEquivariantSnd :
    FiniteEtaleScheme Y ⥤ Equivariant (Scheme.partialFrobenius h ha) :=
  pullbackEquivariant snd (Scheme.partialFrobenius_fst h.flip ha) ⋙
    (partialFrobeniusFlipEquivalence h ha).inverse

/-- Forgetting the endomorphism, `pullbackEquivariantSnd` is base change. -/
theorem pullbackEquivariantSnd_comp_forget :
    pullbackEquivariantSnd h ha ⋙ Equivariant.forget _ = pullback snd :=
  (rfl)

/-- The finite étale scheme underlying the value of `pullbackEquivariantSnd` at `V` is the base
change of `V`. -/
@[simp]
theorem pullbackEquivariantSnd_obj_cover (V : FiniteEtaleScheme Y) :
    ((pullbackEquivariantSnd h ha).obj V).cover = (pullback snd).obj V :=
  (rfl)

/-- The finite étale morphism underlying the value of `pullbackEquivariantSnd` at `α` is the base
change of `α`. -/
@[simp]
theorem pullbackEquivariantSnd_map_hom {V V' : FiniteEtaleScheme Y} (α : V ⟶ V') :
    ((pullbackEquivariantSnd h ha).map α).hom = (pullback snd).map α :=
  (rfl)

/-- The geometric fibre at `z` of the base change of a finite étale `Y`-scheme, as an equivariant
scheme, is its geometric fibre at `z ≫ snd`. -/
noncomputable def pullbackEquivariantSndCompFiberIso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ P) :
    pullbackEquivariantSnd h ha ⋙ Equivariant.forget _ ⋙ fiber z ≅ fiber (z ≫ snd) :=
  -- By definition the left hand side is `pullback snd ⋙ fiber z`, see
  -- `pullbackEquivariantSnd_comp_forget`.
  pullbackCompFiberIso snd z

/-- The components of `pullbackEquivariantSndCompFiberIso` are those of `pullbackCompFiberIso`. -/
@[simp]
theorem pullbackEquivariantSndCompFiberIso_hom_app {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ P) (V : FiniteEtaleScheme Y) :
    (pullbackEquivariantSndCompFiberIso h ha z).hom.app V =
      (pullbackCompFiberIso snd z).hom.app V :=
  (rfl)

/-- The components of the inverse of `pullbackEquivariantSndCompFiberIso` are those of the inverse
of `pullbackCompFiberIso`. -/
@[simp]
theorem pullbackEquivariantSndCompFiberIso_inv_app {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ P) (V : FiniteEtaleScheme Y) :
    (pullbackEquivariantSndCompFiberIso h ha z).inv.app V =
      (pullbackCompFiberIso snd z).inv.app V :=
  (rfl)

/-- The endomorphism of the base change of a finite étale `Y`-scheme `V` lies over the `q`-power
Frobenius of `V` under the projection to `V`. -/
@[reassoc]
theorem pullbackEquivariantSnd_obj_act_fst (V : FiniteEtaleScheme Y) :
    ((pullbackEquivariantSnd h ha).obj V).act ≫ pullbackFst snd V =
      pullbackFst snd V ≫ Scheme.qPowerFrobenius k (V.obj.hom ≫ g) a ha := by
  let T := (pullbackEquivariant snd (Scheme.partialFrobenius_fst h.flip ha)).obj V
  let v : T.cover.obj.left ⟶ V.obj.left := pullbackFst snd V
  have hT : T.act ≫ v = v := pullbackEquivariant_obj_act_fst ..
  -- By definition the endomorphism in the statement is `complementAct` of `T`, see
  -- `complementFunctor_obj_act`.
  change T.complementAct ((Scheme.partialFrobenius_comp_partialFrobenius_flip h ha).trans
    (Scheme.qPowerFrobenius_eq_iterated ..)) ≫ v = v ≫ _
  conv_lhs => rw [← hT, Equivariant.complementAct_act_assoc]
  rw [Scheme.qPowerFrobenius_eq_iterated, Scheme.iterateFrobenius_naturality]

end PartialFrobenius

end TauCeti.FiniteEtaleScheme
