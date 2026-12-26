/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Clopen
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Invariant

/-!
# Finite étale covers of a product of connected schemes equivariant for a partial Frobenius

Let `k` be a finite field and `P = X ×_k Y` a product of `k`-schemes. Drinfeld's lemma describes the
finite étale covers of `P` equivariant for the partial Frobenius `id × Frob_Y` in terms of covers of
`X` and of `Y`. This file proves the parts of it which follow from the connectedness of `X` and `Y`.

If `Y` is connected, base change from the finite étale covers of `X` to the equivariant covers of
`P` is fully faithful. Fullness is the descent to `X` of morphisms invariant under the partial
Frobenius (`AlgebraicGeometry.Scheme.existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq`), and
faithfulness only needs `Y` to be nonempty.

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
* `TauCeti.FiniteEtaleScheme.Equivariant.finrank_hom_eq`: an equivariant cover has constant rank.
* `TauCeti.FiniteEtaleScheme.Equivariant.isIso_of_isIso_pullback_map`: isomorphisms of equivariant
  covers are detected at one point.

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
    refine (Over.pullback_map_left ..).trans ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hβ'
    · exact (pullback.lift_snd _ _ _).trans hα.symm

/-- Base change from finite étale `X`-schemes to covers of `X ×_k Y` equivariant for the partial
Frobenius is faithful if `Y` is nonempty, as `X ×_k Y ⟶ X` is then faithfully flat. -/
theorem faithful_pullbackEquivariant_partialFrobenius [Nonempty Y] :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).Faithful := by
  have : Surjective g := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat fst := MorphismProperty.of_isPullback h.flip inferInstance
  have : Surjective fst := MorphismProperty.of_isPullback h.flip inferInstance
  infer_instance

namespace Equivariant

variable [PreconnectedSpace X] [PreconnectedSpace Y]
  (T : Equivariant (Scheme.partialFrobenius h ha))

/-- **Equivariant covers have constant rank.** If `X` and `Y` are connected, the rank of a finite
étale cover of `X ×_k Y` equivariant for the partial Frobenius is the same at all points, although
`X ×_k Y` need not be connected. -/
theorem finrank_hom_eq (x y : P) : T.cover.obj.hom.finrank x = T.cover.obj.hom.finrank y := by
  have hW : IsClopen {z | T.cover.obj.hom.finrank z = T.cover.obj.hom.finrank y} :=
    T.cover.obj.hom.isLocallyConstant_finrank.isClopen_fiber _
  have hφ : Scheme.partialFrobenius h ha ⁻¹'
      {z | T.cover.obj.hom.finrank z = T.cover.obj.hom.finrank y} =
      {z | T.cover.obj.hom.finrank z = T.cover.obj.hom.finrank y} := by
    ext z
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      ← Scheme.Hom.finrank_of_isPullback _ _ _ _ T.isPullback]
  obtain h₀ | h₁ := Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha hW hφ
  · exact absurd (h₀.le (Set.mem_ofPred.mpr rfl)) (Set.notMem_empty y)
  · exact h₁.ge (Set.mem_univ x)

variable {T} {T' : Equivariant (Scheme.partialFrobenius h ha)}

/-- **Isomorphisms of equivariant covers are detected at one point.** Let `X` and `Y` be connected.
A morphism of finite étale covers of `X ×_k Y` equivariant for the partial Frobenius is an
isomorphism if its base change to some nonempty scheme `W ⟶ X ×_k Y`, for instance a geometric
point, is. -/
theorem isIso_of_isIso_pullback_map (α : T ⟶ T') {W : Scheme.{u}} [Nonempty W] (x : W ⟶ P)
    [IsIso ((pullback x).map α.hom)] : IsIso α := by
  let d := α.hom.hom.left
  have hd : IsPullback T.act d d T'.act := by
    refine .of_bot ?_ α.comm T'.isPullback
    have hw : d ≫ T'.cover.obj.hom = T.cover.obj.hom := Over.w α.hom.hom
    rw [hw]
    exact T.isPullback
  -- The set `C` of points of `P` over which `d` is not an isomorphism is open, closed and stable.
  let C : Set P := T'.cover.obj.hom '' {t | d.finrank t ≠ 1}
  have hC : IsClopen C := by
    have hE : IsClopen {t | d.finrank t ≠ 1} :=
      (d.isLocallyConstant_finrank.isClopen_fiber 1).compl
    exact ⟨T'.cover.obj.hom.isClosedMap _ hE.1, T'.cover.obj.hom.isOpenMap _ hE.2⟩
  have hφ : Scheme.partialFrobenius h ha ⁻¹' C = C := by
    ext z
    constructor
    · rintro ⟨t, ht, htz⟩
      obtain ⟨t', rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback T'.isPullback t z htz
      exact ⟨t', by rwa [Set.mem_ofPred_eq, Scheme.Hom.finrank_of_isPullback _ _ _ _ hd], rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨T'.act t, ?_, ?_⟩
      · rwa [Set.mem_ofPred_eq, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ hd]
      · rw [← Scheme.Hom.comp_apply, T'.act_hom, Scheme.Hom.comp_apply]
  -- Over a point `x w` the morphism `d` is an isomorphism, so `C` is empty.
  obtain h₀ | h₁ := Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha hC hφ
  · have : IsIso d := d.isIso_iff_finrank_eq.mpr <| funext fun t ↦ by_contra fun ht ↦
      h₀.le ⟨t, ht, rfl⟩
    have : IsIso ((forget _).map α) :=
      (isIso_iff_of_reflects_iso _ ((finiteEtaleSchemeProperty P).ι ⋙ Over.forget P)).mp this
    exact isIso_of_reflects_iso α (forget _)
  · obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨t, ht, htw⟩ := h₁.ge (Set.mem_univ (x w))
    obtain ⟨r, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback t w htw
    let β := (pullback x).map α.hom
    have hβ : IsIso β.hom.left := inferInstanceAs
      (IsIso (((finiteEtaleSchemeProperty W).ι ⋙ Over.forget W).map β))
    have hd' : IsPullback β.hom.left (pullback.fst _ _) (pullback.fst _ _) d :=
      Over.isPullback_pullback_map_left x α.hom.hom
    exact absurd ((Scheme.Hom.finrank_of_isPullback _ _ _ _ hd'.flip r).symm.trans
      (congrFun ((Scheme.Hom.isIso_iff_finrank_eq β.hom.left).mp hβ) r)) ht

end Equivariant

end TauCeti.FiniteEtaleScheme
