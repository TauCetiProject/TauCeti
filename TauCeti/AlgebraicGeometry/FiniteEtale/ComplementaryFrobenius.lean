/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Finite étale covers equivariant for a factor of the Frobenius

Let `S` be a scheme of characteristic `p`, and let `φ` and `ψ` be endomorphisms of `S` whose
composites in both orders are the `n`-fold absolute Frobenius of `S`. The main example is a product
`S = X ×_k Y` over a finite field with `q = p ^ n` elements, with its two partial Frobenius maps
`id × Frob_Y` and `Frob_X × id`.

A finite étale `S`-scheme `T` equivariant for `φ` has an endomorphism `F` over `φ` forming a
cartesian square. The absolute Frobenius of `T` factors uniquely as `G ≫ F` with `G` over `ψ`
(`TauCeti.FiniteEtaleScheme.Equivariant.complementAct`). This `G` commutes with `F`, it makes `T`
equivariant for `ψ`, and morphisms commuting with `F` commute with `G`. Hence the finite étale
schemes equivariant for `φ` and those equivariant for `ψ` form equivalent categories
(`TauCeti.FiniteEtaleScheme.Equivariant.complementEquivalence`).

Conversely, let `T` be étale over `S` with endomorphisms `F` over `φ` and `G` over `ψ` whose
composites in both orders are the Frobenius of `T`. Then the squares of `F` and `G` are cartesian
(`TauCeti.FiniteEtaleScheme.isPullback_of_comp_eq_iterateFrobenius`).

For a product of two schemes this shows that a finite étale cover with two commuting partial
Frobenius maps, whose composite is the Frobenius of the cover, is the same as a cover equivariant
for one of the two partial Frobenius maps.

## Main definitions

* `TauCeti.FiniteEtaleScheme.Equivariant.complementAct`: the endomorphism over `ψ` of a scheme
  equivariant for `φ`.
* `TauCeti.FiniteEtaleScheme.Equivariant.complementEquivalence`: the equivalence between the
  schemes equivariant for `φ` and those equivariant for `ψ`.
* `TauCeti.FiniteEtaleScheme.partialFrobeniusFlipEquivalence`: the case of the two
  partial Frobenius maps of a product.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0} {n : ℕ} {φ ψ : S ⟶ S}

/-- **The partial Frobenius maps of an étale cover form cartesian squares.** Let `T ⟶ S` be étale,
and let `φ` be an endomorphism of `S` such that `φ ≫ ψ` is the `n`-fold Frobenius for some `ψ`. If
`F` is an endomorphism of `T` over `φ` whose composites in both orders with some `G` are the
`n`-fold Frobenius of `T`, then the square formed by `F` and `φ` is cartesian. -/
theorem isPullback_of_comp_eq_iterateFrobenius (hφψ : φ ≫ ψ = S.iterateFrobenius p hS n)
    {T : Scheme.{u}} (π : T ⟶ S) [Etale π] {F G : T ⟶ T} (hF : F ≫ π = π ≫ φ)
    (hFG : F ≫ G = T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom π hS) n)
    (hGF : G ≫ F = T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom π hS) n) :
    IsPullback F π π φ := by
  -- The Frobenius is universally injective and surjective, so `F` is too, and `φ` is universally
  -- injective.
  have : UniversallyInjective φ :=
    have : UniversallyInjective (φ ≫ ψ) := hφψ ▸ inferInstance
    .of_comp φ ψ
  have : UniversallyInjective F :=
    have : UniversallyInjective (F ≫ G) := hFG ▸ inferInstance
    .of_comp F G
  have : Surjective F :=
    have : Surjective (G ≫ F) := hGF ▸ inferInstance
    .of_comp G F
  exact Scheme.Hom.isPullback_of_etale_of_universallyInjective_of_surjective φ π π F hF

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

/-- The characterization of `complementAct`. -/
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

/-- If `φ ≫ ψ` is also the `n`-fold Frobenius, the endomorphisms over `φ` and `ψ` commute. -/
@[reassoc]
theorem act_complementAct (hφψ : φ ≫ ψ = S.iterateFrobenius p hS n) :
    T.act ≫ T.complementAct hψφ = T.cover.obj.left.iterateFrobenius p
      (Scheme.natCast_eq_zero_of_hom T.cover.obj.hom hS) n := by
  apply T.isPullback.hom_ext
  · rw [Category.assoc, complementAct_act, Scheme.iterateFrobenius_naturality]
  · rw [Category.assoc, complementAct_hom, act_hom_assoc, hφψ, Scheme.iterateFrobenius_naturality]

/-- Morphisms of schemes equivariant for `φ` commute with the endomorphisms over `ψ`. -/
@[reassoc]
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
  ((eq_complementAct_iff hφψ _).mpr ⟨T.act_complementAct hψφ hφψ, T.act_hom⟩).symm

/-- Passing to the endomorphism over `ψ` and back is the identity functor, through the identity on
underlying schemes. -/
-- Exposed, since the two sides of the generated equations have the same type only by unfolding
-- `complementFunctor`.
@[expose, simps]
noncomputable def complementFunctorCompIso :
    complementFunctor hψφ ⋙ complementFunctor hφψ ≅ 𝟭 (Equivariant φ) where
  hom.app T :=
    { hom := 𝟙 T.cover
      comm := (Category.comp_id _).trans <|
        (complementAct_complementFunctor_obj hφψ hψφ T).trans (Category.id_comp _).symm }
  hom.naturality _ _ α := hom_ext ((Category.comp_id α.hom).trans (Category.id_comp α.hom).symm)
  inv.app T :=
    { hom := 𝟙 T.cover
      comm := (Category.comp_id _).trans <|
        (complementAct_complementFunctor_obj hφψ hψφ T).symm.trans (Category.id_comp _).symm }
  inv.naturality _ _ α := hom_ext ((Category.comp_id α.hom).trans (Category.id_comp α.hom).symm)
  hom_inv_id := by ext1; ext1 T; exact hom_ext (Category.comp_id (𝟙 T.cover))
  inv_hom_id := by ext1; ext1 T; exact hom_ext (Category.comp_id (𝟙 T.cover))

/-- **The two halves of the Frobenius carry the same covers.** If `φ` and `ψ` are endomorphisms of
`S` whose composites are an iterated Frobenius, the finite étale `S`-schemes equivariant for `φ` are
equivalent to those equivariant for `ψ`, with the same underlying schemes. -/
@[expose, simps]
noncomputable def complementEquivalence : Equivariant φ ≌ Equivariant ψ where
  functor := complementFunctor hψφ
  inverse := complementFunctor hφψ
  unitIso := (complementFunctorCompIso hφψ hψφ).symm
  counitIso := complementFunctorCompIso hψφ hφψ
  functor_unitIso_comp T := hom_ext (Category.comp_id (𝟙 T.cover))

end Equivariant

section PartialFrobenius

variable {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
  {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} (h : IsPullback fst snd f g) {a : ℕ}
  (ha : Nat.card k = p ^ a)

/-- **Covers with commuting partial Frobenius maps.** Let `T` be étale over a product `X ×_k Y` over
a finite field, and `F` an endomorphism of `T` over the partial Frobenius `id × Frob_Y`. If `F`
commutes with an endomorphism `G`, for instance one over `Frob_X × id`, and `F ≫ G` is the `q`-power
Frobenius of `T`, then the square formed by `F` and `id × Frob_Y` is cartesian. -/
theorem isPullback_of_comp_eq_qPowerFrobenius {T : Scheme.{u}} (π : T ⟶ P) [Etale π] {F G : T ⟶ T}
    (hF : F ≫ π = π ≫ Scheme.partialFrobenius h ha) (hcomm : F ≫ G = G ≫ F)
    (hFG : F ≫ G = Scheme.qPowerFrobenius k (π ≫ fst ≫ f) a ha) :
    IsPullback F π π (Scheme.partialFrobenius h ha) :=
  isPullback_of_comp_eq_iterateFrobenius
    ((Scheme.partialFrobenius_comp_partialFrobenius_flip h ha).trans
      (Scheme.qPowerFrobenius_eq_iterated ..))
    π hF (hFG.trans (Scheme.qPowerFrobenius_eq_iterated ..))
    (hcomm.symm.trans (hFG.trans (Scheme.qPowerFrobenius_eq_iterated ..)))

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

end PartialFrobenius

end TauCeti.FiniteEtaleScheme
