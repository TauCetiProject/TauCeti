/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Partial Frobenius maps of a product over a finite field

Let `k` be a finite field with `q = p ^ a` elements and `P = X ×_k Y` a product of `k`-schemes. The
*partial Frobenius* of `P` in the second factor is `id × Frob_Y`, where `Frob_Y` is the absolute
`q`-power Frobenius of `Y`, a morphism over `k`. It is defined for any cartesian square with corner
`Spec k`, so that exchanging the two factors gives the partial Frobenius `Frob_X × id` in the first
factor. The two partial Frobenius maps commute and their composite is the `q`-power Frobenius of
`P`.

## Main definitions

* `AlgebraicGeometry.Scheme.partialFrobenius`: the endomorphism `id × Frob_Y` of `X ×_k Y`.
* `AlgebraicGeometry.Scheme.partialFrobeniusAppTop`: the action of the partial Frobenius
  `Frob_S × id_X` of `S ×_k X` on global functions. It fixes the functions coming from `X`
  (`AlgebraicGeometry.Scheme.partialFrobeniusAppTop_snd_appTop`) and raises those coming from `S`
  to the `q`-th power (`AlgebraicGeometry.Scheme.partialFrobeniusAppTop_fst_appTop`).

## Main results

* `AlgebraicGeometry.Scheme.isPullback_partialFrobenius`: the partial Frobenius is the base change
  of the `q`-power Frobenius of `Y` along the projection.
* `AlgebraicGeometry.Scheme.app_comp_partialFrobenius_appLE`: the partial Frobenius fixes the
  functions coming from `X`.
* `AlgebraicGeometry.Scheme.partialFrobenius_paste_vert`: the partial Frobenius maps of `W ×_k Y`
  and `X ×_k Y` are compatible for a morphism `W ⟶ X`.
* `AlgebraicGeometry.Scheme.partialFrobenius_naturality`: the partial Frobenius maps commute with
  the morphisms of products induced by morphisms of the two factors. The case of
  `S' ×_k X ⟶ S ×_k X` is `AlgebraicGeometry.Scheme.partialFrobenius_comp_baseChangeMap`.
* `AlgebraicGeometry.Scheme.partialFrobenius_eq_baseChangeMap`: the partial Frobenius
  `Frob × id_X` of `S ×_k X` is the base change of the `q`-power Frobenius of `S`.
* `AlgebraicGeometry.Scheme.baseChangeMap_comp_baseChangeMap_eq_partialFrobenius`: a factorization
  of the `q`-power Frobenius of `S` factors the partial Frobenius `Frob × id_X`.
* `AlgebraicGeometry.Scheme.graphSection_qPowerFrobeniusOver_comp`: the graph of the Frobenius
  twist of an `S`-point `x` is the graph of `x` followed by the partial Frobenius `id_S × Frob`.
* `AlgebraicGeometry.Scheme.partialFrobenius_comp_partialFrobenius_flip`: the composite of the two
  partial Frobenius maps is the `q`-power Frobenius of the product.
* `AlgebraicGeometry.Scheme.partialFrobenius_flip_apply_partialFrobenius_apply`: the two partial
  Frobenius maps are inverse to each other on points.
* `AlgebraicGeometry.Scheme.partialFrobenius_flip_preimage_eq_self_iff`: the two partial Frobenius
  maps have the same stable sets of points.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
  (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card k = p ^ a)

/-- The partial Frobenius `id × Frob_Y` of the product `P = X ×_k Y` of two schemes over a finite
field `k` with `q = p ^ a` elements, for `Frob_Y` the absolute `q`-power Frobenius of `Y`. -/
noncomputable def partialFrobenius : P ⟶ P :=
  h.lift fst (snd ≫ qPowerFrobenius k g a ha) (by
    rw [Category.assoc, qPowerFrobenius_over, h.w])

/-- The endomorphism `φ` of `Γ(S × X, 𝒪)` given by pullback along the partial Frobenius
`Frob_S × id_X`. -/
noncomputable def partialFrobeniusAppTop (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k)))
    (ha : Nat.card k = p ^ a) : Γ(Limits.pullback S.hom f, ⊤) →+* Γ(Limits.pullback S.hom f, ⊤) :=
  (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha).appTop.hom

theorem partialFrobeniusAppTop_def (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k)))
    (ha : Nat.card k = p ^ a) : partialFrobeniusAppTop f S ha =
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha).appTop.hom :=
  (rfl)

/-- The partial Frobenius in the second factor lies over the first factor. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_fst : partialFrobenius h ha ≫ fst = fst :=
  h.lift_fst _ _ _

/-- The partial Frobenius in the second factor fixes the functions coming from the first factor. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem app_comp_partialFrobenius_appLE (U : X.Opens)
    (e : fst ⁻¹ᵁ U ≤ partialFrobenius h ha ⁻¹ᵁ fst ⁻¹ᵁ U) :
    fst.app U ≫ (partialFrobenius h ha).appLE _ _ e = fst.app U := by
  rw [Hom.app_eq_appLE, Hom.appLE_comp_appLE]
  exact Hom.congr_appLE _ (partialFrobenius_fst h ha) _ _ _ _

/-- The partial Frobenius in the second factor is the `q`-power Frobenius on that factor. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_snd :
    partialFrobenius h ha ≫ snd = snd ≫ qPowerFrobenius k g a ha :=
  h.lift_snd _ _ _

section AppTop

variable {S : Over (Spec (.of k))}

/-- The partial Frobenius `Frob_S × id_X` fixes the functions on `S × X` coming from `X`. -/
@[simp]
theorem partialFrobeniusAppTop_snd_appTop (s : Γ(X, ⊤)) :
    partialFrobeniusAppTop f S ha ((Limits.pullback.snd S.hom f).appTop s) =
      (Limits.pullback.snd S.hom f).appTop s := by
  rw [partialFrobeniusAppTop_def, ← CommRingCat.comp_apply, ← Hom.comp_appTop, partialFrobenius_fst]

/-- The partial Frobenius `Frob_S × id_X` raises the functions on `S × X` coming from `S` to the
`q`-th power. -/
@[simp]
theorem partialFrobeniusAppTop_fst_appTop (r : Γ(S.left, ⊤)) :
    partialFrobeniusAppTop f S ha ((Limits.pullback.fst S.hom f).appTop r) =
      (Limits.pullback.fst S.hom f).appTop r ^ Nat.card k := by
  rw [partialFrobeniusAppTop_def, ← CommRingCat.comp_apply, ← Hom.comp_appTop, partialFrobenius_snd,
    Hom.comp_appTop, CommRingCat.comp_apply, qPowerFrobenius_appTop_apply, map_pow]

end AppTop

/-- The partial Frobenius in the second factor is the base change of the `q`-power Frobenius of
that factor. -/
theorem isPullback_partialFrobenius :
    IsPullback (partialFrobenius h ha) snd snd (qPowerFrobenius k g a ha) := by
  refine .of_right ?_ (partialFrobenius_snd h ha) h
  rwa [partialFrobenius_fst, qPowerFrobenius_over]

/-- The partial Frobenius in the second factor is an isomorphism if the `q`-power Frobenius of
that factor is. -/
instance isIso_partialFrobenius [IsIso (qPowerFrobenius k g a ha)] :
    IsIso (partialFrobenius h ha) :=
  (isPullback_partialFrobenius h ha).isIso_fst_of_isIso

/-- Under the identification of `W ×_k Y` with `W ×_X (X ×_k Y)` for a morphism `w : W ⟶ X`, the
partial Frobenius of `W ×_k Y` is the base change of the partial Frobenius of `X ×_k Y`. -/
theorem partialFrobenius_paste_vert {W : Scheme.{u}} (w : W ⟶ X) :
    partialFrobenius ((IsPullback.of_hasPullback w fst).paste_vert h) ha =
      Limits.pullback.mapSnd w fst fst (partialFrobenius h ha) (partialFrobenius_fst h ha) := by
  apply ((IsPullback.of_hasPullback w fst).paste_vert h).hom_ext <;> simp

/-- The partial Frobenius maps of `P' = X' ×_k Y'` and `P = X ×_k Y` commute with a morphism
`φ : P' ⟶ P` that lies over morphisms `u : X' ⟶ X` and `v : Y' ⟶ Y`. -/
@[reassoc]
theorem partialFrobenius_naturality {P' X' Y' : Scheme.{u}} {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'}
    {f' : X' ⟶ Spec (.of k)} {g' : Y' ⟶ Spec (.of k)} (h' : IsPullback fst' snd' f' g')
    {φ : P' ⟶ P} {u : X' ⟶ X} {v : Y' ⟶ Y} (hu : φ ≫ fst = fst' ≫ u) (hv : φ ≫ snd = snd' ≫ v) :
    partialFrobenius h' ha ≫ φ = φ ≫ partialFrobenius h ha := by
  apply h.hom_ext
  · rw [Category.assoc, Category.assoc, partialFrobenius_fst, hu, partialFrobenius_fst_assoc]
  · rw [Category.assoc, Category.assoc, partialFrobenius_snd, hv, partialFrobenius_snd_assoc,
      reassoc_of% hv, qPowerFrobenius_naturality]

open TauCeti.AlgebraicGeometry in
/-- The partial Frobenius maps `Frob × id_X` of `S' ×_k X` and `S ×_k X` commute with `φ × id_X`,
for a morphism `φ : S' ⟶ S` over `k`. -/
@[reassoc]
theorem partialFrobenius_comp_baseChangeMap {S' S : Over (Spec (.of k))} (φ : S' ⟶ S) :
    partialFrobenius (IsPullback.of_hasPullback S'.hom f).flip ha ≫ baseChangeMap f φ =
      baseChangeMap f φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha :=
  partialFrobenius_naturality _ ha _ (u := 𝟙 X) (by simp) (baseChangeMap_fst f φ)

open TauCeti.AlgebraicGeometry in
/-- The action of the partial Frobenius `Frob_S × id_X` on functions on `S × X` is natural in `S`.
-/
theorem partialFrobeniusAppTop_baseChangeMap_appTop {S' S : Over (Spec (.of k))} (φ : S' ⟶ S)
    (s : Γ(Limits.pullback S.hom f, ⊤)) :
    partialFrobeniusAppTop f S' ha ((baseChangeMap f φ).appTop s) =
      (baseChangeMap f φ).appTop (partialFrobeniusAppTop f S ha s) := by
  rw [partialFrobeniusAppTop_def, partialFrobeniusAppTop_def, ← CommRingCat.comp_apply,
    ← Hom.comp_appTop, partialFrobenius_comp_baseChangeMap, Hom.comp_appTop, CommRingCat.comp_apply]

/-- The partial Frobenius maps `Frob_S × id` of `S ×_k X'` and `S ×_k X` commute with `id_S × i`,
for a morphism `i : X' ⟶ X` over `k`. -/
@[reassoc]
theorem partialFrobenius_comp_mapSnd {S X X' : Scheme.{u}} (s : S ⟶ Spec (.of k))
    {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)} (i : X' ⟶ X) (hi : i ≫ f = f') :
    partialFrobenius (IsPullback.of_hasPullback s f').flip ha ≫ Limits.pullback.mapSnd s f f' i hi =
      Limits.pullback.mapSnd s f f' i hi ≫
        partialFrobenius (IsPullback.of_hasPullback s f).flip ha :=
  partialFrobenius_naturality _ ha _ (u := i) (v := 𝟙 S) (by simp) (by simp)

open TauCeti.AlgebraicGeometry in
/-- The partial Frobenius `Frob × id_X` of `S ×_k X` is the base change `φ × id_X` of the `q`-power
Frobenius `φ` of `S`. -/
theorem partialFrobenius_eq_baseChangeMap (S : Over (Spec (.of k))) :
    partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha =
      baseChangeMap f (qPowerFrobeniusOver k a ha S) := by
  apply Limits.pullback.hom_ext
  · rw [baseChangeMap_fst, qPowerFrobeniusOver_left]
    exact partialFrobenius_snd (IsPullback.of_hasPullback S.hom f).flip ha
  · rw [baseChangeMap_snd]
    exact partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha

open TauCeti.AlgebraicGeometry in
/-- If the `q`-power Frobenius of `S` is a composite `r ≫ i`, the partial Frobenius `Frob × id_X` of
`S ×_k X` is the composite of the base changes `r × id_X` and `i × id_X`. -/
theorem baseChangeMap_comp_baseChangeMap_eq_partialFrobenius {S S₀ : Over (Spec (.of k))}
    {i : S₀ ⟶ S} {r : S ⟶ S₀} (h : r ≫ i = qPowerFrobeniusOver k a ha S) :
    baseChangeMap f r ≫ baseChangeMap f i =
      partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha := by
  rw [← baseChangeMap_comp, h, partialFrobenius_eq_baseChangeMap]

open TauCeti.AlgebraicGeometry in
/-- The graph of the composite of the `q`-power Frobenius of `S` with an `S`-point `x` of `X` is the
graph of `x` followed by the partial Frobenius `id_S × Frob_X` of `S ×_k X`. -/
theorem graphSection_qPowerFrobeniusOver_comp {S : Over (Spec (.of k))} (x : S ⟶ Over.mk f) :
    graphSection (qPowerFrobeniusOver k a ha S ≫ x) =
      graphSection x ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f) ha := by
  rw [← comp_qPowerFrobeniusOver]
  apply Limits.pullback.hom_ext <;> simp

/-- The composite of the partial Frobenius maps in the two factors is the `q`-power Frobenius of
the product. -/
@[reassoc]
theorem partialFrobenius_comp_partialFrobenius_flip :
    partialFrobenius h ha ≫ partialFrobenius h.flip ha = qPowerFrobenius k (fst ≫ f) a ha := by
  apply h.hom_ext
  · rw [Category.assoc, partialFrobenius_snd, partialFrobenius_fst_assoc,
      qPowerFrobenius_naturality]
  · rw [Category.assoc, partialFrobenius_fst, partialFrobenius_snd, qPowerFrobenius_naturality]

/-- The two partial Frobenius maps are inverse to each other on points. -/
@[simp]
theorem partialFrobenius_flip_apply_partialFrobenius_apply (x : P) :
    partialFrobenius h.flip ha (partialFrobenius h ha x) = x := by
  rw [← Hom.comp_apply, partialFrobenius_comp_partialFrobenius_flip, qPowerFrobenius_eq_iterated,
    iterateFrobenius_apply]

/-- The partial Frobenius is surjective, with the other partial Frobenius as inverse on points. -/
instance surjective_partialFrobenius : Surjective (partialFrobenius h ha) :=
  ⟨fun x ↦ ⟨partialFrobenius h.flip ha x,
    partialFrobenius_flip_apply_partialFrobenius_apply h.flip ha x⟩⟩

/-- A set of points is stable under one partial Frobenius if and only if it is stable under the
other. -/
theorem partialFrobenius_flip_preimage_eq_self_iff {W : Set P} :
    partialFrobenius h.flip ha ⁻¹' W = W ↔ partialFrobenius h ha ⁻¹' W = W := by
  have hl : Function.LeftInverse (partialFrobenius h.flip ha) (partialFrobenius h ha) :=
    partialFrobenius_flip_apply_partialFrobenius_apply h ha
  have hr : Function.LeftInverse (partialFrobenius h ha) (partialFrobenius h.flip ha) :=
    partialFrobenius_flip_apply_partialFrobenius_apply h.flip ha
  exact ⟨fun hW ↦ (congrArg _ hW).symm.trans (hl.preimage_preimage W),
    fun hW ↦ (congrArg _ hW).symm.trans (hr.preimage_preimage W)⟩

/-- The partial Frobenius maps in the two factors commute. -/
@[reassoc]
theorem partialFrobenius_comm :
    partialFrobenius h ha ≫ partialFrobenius h.flip ha =
      partialFrobenius h.flip ha ≫ partialFrobenius h ha := by
  apply h.hom_ext <;> simp

end AlgebraicGeometry.Scheme
