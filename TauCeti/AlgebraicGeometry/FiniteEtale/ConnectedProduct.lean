/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Clopen
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Etale
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Invariant
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected

/-!
# Finite étale covers of a product of connected schemes equivariant for a partial Frobenius

Let `k` be a finite field and `P = X ×_k Y` a product of `k`-schemes. Drinfeld's lemma describes the
finite étale covers of `P` equivariant for the partial Frobenius `id × Frob_Y` in terms of covers of
`X` and of `Y`. This file proves the parts of it which follow from the connectedness of `X` and `Y`.

If `Y` is connected, base change from the finite étale covers of `X` to the equivariant covers of
`P` is fully faithful. Fullness is the descent to `X` of morphisms invariant under the partial
Frobenius (`AlgebraicGeometry.Scheme.existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq_self`),
and faithfulness only needs `Y` to be nonempty.

If `X` and `Y` are both connected, `P` is in general not connected, but it has no nontrivial open
and closed subset stable under the partial Frobenius
(`AlgebraicGeometry.Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self`). Therefore
equivariant covers of `P` have constant rank, and a morphism between them is an isomorphism as soon
as it is one at a single point of `P`. The latter is the axiom that a geometric fibre functor
reflects isomorphisms, for the category of equivariant covers.

## Main results

* `TauCeti.FiniteEtaleScheme.full_pullbackEquivariant_partialFrobenius` and
  `TauCeti.FiniteEtaleScheme.faithful_pullbackEquivariant_partialFrobenius`: base change from `X` to
  equivariant covers of `X ×_k Y` is fully faithful for connected `Y`.
* `TauCeti.FiniteEtaleScheme.Equivariant.finrank_hom_eq_of_partialFrobenius_of_preconnectedSpace`:
  for connected `X` and `Y`, an equivariant cover has constant rank.
* `isIso_of_isIso_pullback_map_of_partialFrobenius_of_preconnectedSpace`, in the same namespace: for
  connected `X` and `Y`, isomorphisms of equivariant covers are detected at one point.
* `TauCeti.FiniteEtaleScheme.Equivariant.ext_of_partialFrobenius_comp_eq_comp_act`: for connected
  `X`, equivariant morphisms from `X ×_k Y` to an equivariant cover are determined over one point
  of `X`.
* `TauCeti.FiniteEtaleScheme.Equivariant.isPullback_of_isPullback_comp`: for connected `U`, an
  equivariant morphism from `U ×_k V`, with `V` a cover of `Y`, to an equivariant cover `T` of
  `X ×_k Y` identifies `U ×_k V` with `T ×_X U` as soon as it does so over one point of `U`.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemmas 8.5 and 8.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
  (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card k = p ^ a)

/-- **Morphisms of base changes descend.** Let `Y` be connected. A morphism between the base changes
to `X ×_k Y` of two finite étale `X`-schemes which commutes with the partial Frobenius `id × Frob_Y`
is the base change of a morphism over `X`. -/
theorem full_pullbackEquivariant_partialFrobenius [ConnectedSpace Y] :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).Full where
  map_surjective {T T'} α := by
    have hα : α.hom.hom.left ≫ pullback.snd T'.obj.hom fst = pullback.snd T.obj.hom fst :=
      Over.w α.hom.hom
    obtain ⟨β, ⟨hβ, hβ'⟩, -⟩ := Scheme.existsUnique_pullback_fst_comp_eq_of_mapSnd_comp_eq h ha
      T.obj.hom T'.obj.hom α.hom.hom.left hα α.comm
    refine ⟨ObjectProperty.homMk (Over.homMk β hβ),
      Equivariant.hom_ext (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))⟩
    -- The underlying morphism of a base change in `pullbackEquivariant` is that of `Over.pullback`
    -- by unfolding `pullbackEquivariant` and `pullback`. Rewriting fails, as its source and target
    -- are identified in the same way.
    refine (Over.pullback_map_left ..).trans ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hβ'
    · exact (pullback.lift_snd _ _ _).trans hα.symm

/-- Base change from finite étale `X`-schemes to covers of `X ×_k Y` equivariant for the partial
Frobenius is faithful if `Y` is nonempty, as `X ×_k Y ⟶ X` is then faithfully flat. -/
theorem faithful_pullbackEquivariant_partialFrobenius [Nonempty Y] :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).Faithful := by
  have : Flat fst := MorphismProperty.of_isPullback h.flip inferInstance
  have : Surjective fst := MorphismProperty.of_isPullback h.flip inferInstance
  infer_instance

namespace Equivariant

/-- **Rigidity of equivariant morphisms.** Let `X` be connected and `T` a finite étale scheme
equivariant for an endomorphism. Two morphisms `X ×_k Y ⟶ T` over the same morphism to the base of
`T`, which commute with the partial Frobenius `id × Frob_Y` and the endomorphism of `T`, are equal
if they agree on a test scheme whose image in `Y` is dense, for instance on `x ×_k Y` for a
geometric point `x` of `X`. -/
theorem ext_of_partialFrobenius_comp_eq_comp_act [PreconnectedSpace X] {S : Scheme.{u}}
    {φ : S ⟶ S} (T : Equivariant φ) {u v : P ⟶ T.cover.obj.left}
    (huv : u ≫ T.cover.obj.hom = v ≫ T.cover.obj.hom)
    (hu : Scheme.partialFrobenius h ha ≫ u = u ≫ T.act)
    (hv : Scheme.partialFrobenius h ha ≫ v = v ≫ T.act) {W : Scheme.{u}} (q : W ⟶ P)
    [IsDominant (q ≫ snd)] (hq : q ≫ u = q ≫ v) : u = v := by
  obtain ⟨E, hE, hEq⟩ :=
    AlgebraicGeometry.exists_isClopen_forall_comp_eq_iff_range_subset T.cover.obj.hom huv
  have hmem (x : P) {W : Scheme.{u}} (t : W ⟶ P) (ht : Set.range t = {x}) :
      x ∈ E ↔ t ≫ u = t ≫ v := by rw [hEq, ht, Set.singleton_subset_iff]
  have hstable : Scheme.partialFrobenius h ha ⁻¹' E = E := by
    ext x
    let t := P.fromSpecResidueField x
    have ht : Set.range (t ≫ Scheme.partialFrobenius h ha) = {Scheme.partialFrobenius h ha x} := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, P.range_fromSpecResidueField,
        Set.image_singleton]
    rw [Set.mem_preimage, hmem _ _ ht, hmem x t (P.range_fromSpecResidueField x), Category.assoc,
      Category.assoc, hu, hv]
    refine ⟨fun H ↦ T.isPullback.hom_ext (by simpa using H) (by simp [huv]), fun H ↦ ?_⟩
    rw [reassoc_of% H]
  obtain ⟨W₀, hW, rfl⟩ := (Scheme.isClopen_and_partialFrobenius_preimage_eq_self_iff h.flip ha).mp
    ⟨hE, (Scheme.partialFrobenius_flip_preimage_eq_self_iff h ha).mpr hstable⟩
  have hW₀ : W₀ = Set.univ := by
    refine hW.isClosed.closure_eq.symm.trans ((q ≫ snd).denseRange.mono ?_).closure_eq
    rintro _ ⟨w, rfl⟩
    exact (hEq q).mp hq ⟨w, rfl⟩
  simpa [hW₀] using hEq (𝟙 P)

variable [PreconnectedSpace X] [PreconnectedSpace Y]
  (T : Equivariant (Scheme.partialFrobenius h ha))

/-- **Equivariant covers have constant rank.** If `X` and `Y` are connected, the rank of a finite
étale cover of `X ×_k Y` equivariant for the partial Frobenius is the same at all points, although
`X ×_k Y` need not be connected. -/
theorem finrank_hom_eq_of_partialFrobenius_of_preconnectedSpace (x y : P) :
    T.cover.obj.hom.finrank x = T.cover.obj.hom.finrank y :=
  T.finrank_hom_eq (fun _ ↦ Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha)
    x y

variable {T} {T' : Equivariant (Scheme.partialFrobenius h ha)}

/-- **Isomorphisms of equivariant covers are detected at one point.** Let `X` and `Y` be connected.
A morphism of finite étale covers of `X ×_k Y` equivariant for the partial Frobenius is an
isomorphism if its base change to some nonempty scheme `W ⟶ X ×_k Y`, for instance a geometric
point, is. -/
theorem isIso_of_isIso_pullback_map_of_partialFrobenius_of_preconnectedSpace (α : T ⟶ T')
    {W : Scheme.{u}} [Nonempty W] (x : W ⟶ P) [IsIso ((pullback x).map α.hom)] : IsIso α :=
  isIso_of_isIso_pullback_map
    (fun _ ↦ Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha) α x

omit [PreconnectedSpace Y] in
/-- **Isomorphisms from external products are detected over one point.** Let `X` be connected, `V` a
finite étale `Y`-scheme and `T` an equivariant cover of `X ×_k Y`. An equivariant morphism
`β : X ×_k V ⟶ T` over `X ×_k Y` is an isomorphism if it is one over some nonempty
`y : A ⟶ X`, that is, if the base change `R` of `X ×_k V` along `y` is also that of `T`, through
`β`. -/
theorem isIso_of_isPullback_comp {V : FiniteEtaleScheme Y}
    {S A R : Scheme.{u}} [Nonempty A] {pr₁ : S ⟶ X} {pr₂ : S ⟶ V.obj.left}
    (hS : IsPullback pr₁ pr₂ f (V.obj.hom ≫ g)) {β : S ⟶ T.cover.obj.left}
    (hβ₁ : β ≫ T.cover.obj.hom ≫ fst = pr₁)
    (hβ₂ : β ≫ T.cover.obj.hom ≫ snd = pr₂ ≫ V.obj.hom)
    (hβ₃ : Scheme.partialFrobenius hS ha ≫ β = β ≫ T.act) {y : A ⟶ X} {j : R ⟶ S} {r : R ⟶ A}
    (hj : IsPullback j r pr₁ y) (hjβ : IsPullback (j ≫ β) r (T.cover.obj.hom ≫ fst) y) :
    IsIso β := by
  let γ := β ≫ T.cover.obj.hom
  have hγ₁ : γ ≫ fst = pr₁ := by rw [Category.assoc, hβ₁]
  have hγ₂ : γ ≫ snd = pr₂ ≫ V.obj.hom := by rw [Category.assoc, hβ₂]
  have hγ : IsPullback γ pr₂ snd V.obj.hom := .of_right (by rwa [hγ₁]) hγ₂ h
  -- `S` is an equivariant cover of `P`, through the partial Frobenius
  have : IsFinite γ := MorphismProperty.of_isPullback hγ.flip inferInstance
  have : Etale γ := MorphismProperty.of_isPullback hγ.flip inferInstance
  let S' : Equivariant (Scheme.partialFrobenius h ha) :=
    { cover := ⟨Over.mk γ, (finiteEtaleSchemeProperty_iff _).mpr ⟨‹_›, ‹_›⟩⟩
      act := Scheme.partialFrobenius hS ha
      isPullback := Scheme.isPullback_partialFrobenius_of_comp_eq_qPowerFrobenius h ha γ
        (Scheme.partialFrobenius_naturality h ha hS (hγ₁.trans (Category.comp_id _).symm) hγ₂)
        (Scheme.partialFrobenius_comm hS ha) (by
          rw [Scheme.partialFrobenius_comp_partialFrobenius_flip]
          congr 1
          rw [reassoc_of% hγ₁]) }
  let α : S' ⟶ T := { hom := ObjectProperty.homMk (Over.homMk β rfl), comm := hβ₃ }
  -- over `W = A × Y` both `S` and `T` become `R`
  let W := Limits.pullback fst y
  let x : W ⟶ P := pullback.fst _ _
  have hW : IsPullback x (pullback.snd _ _) fst y := .of_hasPullback _ _
  let ω : R ⟶ W := hW.lift (j ≫ γ) r (by rw [Category.assoc, hγ₁, hj.w])
  have hω₁ : ω ≫ x = j ≫ γ := hW.lift_fst _ _ _
  have hω₂ : ω ≫ pullback.snd _ _ = r := hW.lift_snd _ _ _
  have h₁ : IsPullback j ω γ x := .of_bot (by rwa [hω₂, hγ₁]) hω₁.symm hW
  have h₂ : IsPullback (j ≫ β) ω T.cover.obj.hom x :=
    .of_bot (by rwa [hω₂]) (by rw [Category.assoc, hω₁]) hW
  have : Surjective (x ≫ snd) :=
    MorphismProperty.of_isPullback (hW.flip.paste_vert h.flip.flip) inferInstance
  have hiso : IsIso ((TauCeti.FiniteEtaleScheme.pullback x).map α.hom) := by
    let m : Limits.pullback γ x ⟶ Limits.pullback T.cover.obj.hom x :=
      pullback.lift (pullback.fst _ _ ≫ β) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    have hm : m = h₁.isoPullback.inv ≫ h₂.isoPullback.hom := by
      rw [Iso.eq_inv_comp]
      apply pullback.hom_ext <;> simp [m]
    have hα : ((Over.pullback x).map α.hom.hom).left = m := Over.pullback_map_left x ..
    have hα' : IsIso ((Over.pullback x).map α.hom.hom).left := by rw [hα, hm]; infer_instance
    -- By definition `pullback x` is `Over.pullback x` on underlying schemes.
    have : IsIso (((finiteEtaleSchemeProperty W).ι ⋙ Over.forget W).map
        ((TauCeti.FiniteEtaleScheme.pullback x).map α.hom)) := hα'
    exact isIso_of_reflects_iso _ ((finiteEtaleSchemeProperty W).ι ⋙ Over.forget W)
  have := isIso_of_isIso_pullback_map_of_forall_exists α x fun C hC hCφ ⟨c, hc⟩ ↦ by
    obtain ⟨D, -, rfl⟩ := (Scheme.isClopen_and_partialFrobenius_preimage_eq_self_iff h.flip ha).mp
      ⟨hC, (Scheme.partialFrobenius_flip_preimage_eq_self_iff h ha).mpr hCφ⟩
    obtain ⟨w, hw⟩ := (x ≫ snd).surjective (snd c)
    exact ⟨w, by simpa [← hw] using hc⟩
  -- By definition `β` is the image of `α` under the functor to schemes.
  exact inferInstanceAs (IsIso (((forget _) ⋙ (finiteEtaleSchemeProperty _).ι ⋙
    Over.forget _).map α))

omit [PreconnectedSpace X] [PreconnectedSpace Y] in
/-- **External products are recognised over one point.** Let `U` be connected, `V` a finite étale
`Y`-scheme and `T` an equivariant cover of `X ×_k Y`. An equivariant morphism
`β : U ×_k V ⟶ T` over `X ×_k Y` identifies `U ×_k V` with `T ×_X U` if it does so over some
nonempty `y : A ⟶ U`. -/
theorem isPullback_of_isPullback_comp {V : FiniteEtaleScheme Y}
    {U S A R : Scheme.{u}} [PreconnectedSpace U] [Nonempty A] {u : U ⟶ X} {pr₁ : S ⟶ U}
    {pr₂ : S ⟶ V.obj.left} (hS : IsPullback pr₁ pr₂ (u ≫ f) (V.obj.hom ≫ g))
    {β : S ⟶ T.cover.obj.left} (hβ₁ : β ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ u)
    (hβ₂ : β ≫ T.cover.obj.hom ≫ snd = pr₂ ≫ V.obj.hom)
    (hβ₃ : Scheme.partialFrobenius hS ha ≫ β = β ≫ T.act) {y : A ⟶ U} {j : R ⟶ S} {r : R ⟶ A}
    (hj : IsPullback j r pr₁ y)
    (hjβ : IsPullback (j ≫ β) r (T.cover.obj.hom ≫ fst) (y ≫ u)) :
    IsPullback β pr₁ (T.cover.obj.hom ≫ fst) u := by
  -- `q` is the base change `U × Y ⟶ X × Y` of `u`
  let hQ := IsPullback.of_hasPullback (u ≫ f) g
  let q : Limits.pullback (u ≫ f) g ⟶ P :=
    h.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _) (by simpa using hQ.w)
  have hq₁ : q ≫ fst = pullback.fst _ _ ≫ u := h.lift_fst _ _ _
  have hq₂ : q ≫ snd = pullback.snd _ _ := h.lift_snd _ _ _
  have hq := Scheme.partialFrobenius_naturality h ha hQ hq₁ (hq₂.trans (Category.comp_id _).symm)
  have hT := (IsPullback.of_hasPullback T.cover.obj.hom q).paste_vert
    (.of_right (by rw [hq₂]; exact hQ.flip) hq₁ h.flip)
  let β' : S ⟶ Limits.pullback T.cover.obj.hom q := hT.lift β pr₁ hβ₁
  have hβ'₁ : β' ≫ pullback.fst _ _ = β := hT.lift_fst _ _ _
  have hβ'₂ : β' ≫ pullback.snd _ _ ≫ pullback.fst _ _ = pr₁ := hT.lift_snd _ _ _
  have hβ'₃ : β' ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pr₂ ≫ V.obj.hom := by
    rw [← hβ₂, ← hβ'₁, Category.assoc, pullback.condition_assoc, hq₂]
  have hβ'₄ : Scheme.partialFrobenius hS ha ≫ β' =
      β' ≫ pullback.map _ _ _ _ T.act _ _ T.act_hom.symm hq.symm := by
    apply hT.hom_ext
    · rw [Category.assoc, Category.assoc, hβ'₁, hβ₃, pullback.map, pullback.lift_fst,
        reassoc_of% hβ'₁]
    · rw [Category.assoc, Category.assoc, hβ'₂, Scheme.partialFrobenius_fst, pullback.map,
        pullback.lift_snd_assoc, Category.assoc, Scheme.partialFrobenius_fst, hβ'₂]
  have hj' : IsPullback (j ≫ β') r (pullback.snd _ _ ≫ pullback.fst _ _) y :=
    .of_right (by rwa [Category.assoc, hβ'₁]) (by rw [Category.assoc, hβ'₂, hj.w]) hT
  have : IsIso β' := isIso_of_isPullback_comp hQ ha (T := (baseChange q hq).obj T) hS hβ'₂ hβ'₃
    hβ'₄ hj hj'
  exact .of_iso_pullback ⟨hβ₁⟩ (asIso β' ≪≫ hT.isoPullback)
    (by simp [hβ'₁]) (by simp [hβ'₂])

end Equivariant

end TauCeti.FiniteEtaleScheme
