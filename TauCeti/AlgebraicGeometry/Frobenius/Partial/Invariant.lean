/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Clopen
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected

/-!
# Morphisms invariant under a partial Frobenius

Let `k` be a finite field and `P = X ×_k Y` a product of `k`-schemes with `Y` connected. The partial
Frobenius `id × Frob_Y` of `P` lies over `X`. This file proves that `X` behaves as the quotient of
`P` by the partial Frobenius for morphisms to unramified schemes, for instance to finite étale
covers: a morphism `P ⟶ Z` over a morphism `X ⟶ B`, with `Z ⟶ B` unramified, which is invariant
under the partial Frobenius comes from a unique morphism `X ⟶ Z`.

Over a point `x` of `X`, where `Z` becomes a separated scheme over `κ(x)`, two invariant morphisms
to `Z` agree on an open and closed subset of the fibre `Spec κ(x) ×_k Y` stable under the partial
Frobenius. This subset is empty or everything
(`AlgebraicGeometry.Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self`), so the two
morphisms are equal if they agree on a scheme surjecting onto `X`. Applied to the two pullbacks of
`P ⟶ Z` to `P ×_X P`, which agree on the diagonal, this gives the descent datum along the fpqc cover
`P ⟶ X`.

## Main results

* `AlgebraicGeometry.Scheme.ext_of_partialFrobenius_comp_eq_of_preconnectedSpace`: for connected `X`
  and `Y` and a separated target, invariant morphisms are determined on any nonempty test scheme.
* `AlgebraicGeometry.Scheme.ext_of_partialFrobenius_comp_eq`: for connected `Y`, invariant morphisms
  are determined on any test scheme that surjects onto `X`.
* `AlgebraicGeometry.Scheme.existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq`: invariant
  morphisms descend to `X`.
* `AlgebraicGeometry.Scheme.existsUnique_pullback_fst_comp_eq_of_mapSnd_comp_eq`: morphisms between
  base changes from `X` to `P` which commute with the partial Frobenius descend to `X`.
* `AlgebraicGeometry.Scheme.existsUnique_prod_of_partialFrobenius_comp_eq`: a morphism from
  `X ×_k Y` to a product of two covers which commutes with the partial Frobenius maps is a product
  of morphisms.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemmas 8.5 and 8.11.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {P X Y Z B : Scheme.{u}}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
  (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card k = p ^ a)

/-- **Invariant morphisms are determined on any nonempty test scheme.** Let `X` and `Y` be connected
and `Z ⟶ B` separated and unramified, for instance finite étale. Two morphisms from `X ×_k Y` to `Z`
over the same morphism to `B` which are invariant under the partial Frobenius `id × Frob_Y` are
equal if they agree on some nonempty scheme `W ⟶ X ×_k Y`, for instance a geometric point. -/
theorem ext_of_partialFrobenius_comp_eq_of_preconnectedSpace [PreconnectedSpace X]
    [PreconnectedSpace Y] (s : Z ⟶ B) [IsSeparated s] [FormallyUnramified s]
    [LocallyOfFiniteType s] {u v : P ⟶ Z} (huv : u ≫ s = v ≫ s) (hu : partialFrobenius h ha ≫ u = u)
    (hv : partialFrobenius h ha ≫ v = v) {W : Scheme.{u}} [Nonempty W] (q : W ⟶ P)
    (hq : q ≫ u = q ≫ v) : u = v := by
  -- The two morphisms agree on an open and closed subset stable under the partial Frobenius.
  obtain ⟨E, hE, hEq⟩ := exists_isClopen_forall_comp_eq_iff_range_subset s huv
  have hmem (x : P) {T : Scheme.{u}} (t : T ⟶ P) (ht : Set.range t = {x}) :
      x ∈ E ↔ t ≫ u = t ≫ v := by rw [hEq, ht, Set.singleton_subset_iff]
  have hφ : partialFrobenius h ha ⁻¹' E = E := by
    ext x
    let t := P.fromSpecResidueField x
    rw [Set.mem_preimage, hmem _ (t ≫ partialFrobenius h ha), hmem x t (by simp [t]),
      Category.assoc, Category.assoc, hu, hv]
    ext y
    simp [t, eq_comm]
  obtain rfl | rfl := eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha hE hφ
  · exact absurd ((hEq q).mp hq (Set.mem_range_self (Classical.arbitrary W))) (Set.notMem_empty _)
  · simpa using (hEq (𝟙 P)).mpr (Set.subset_univ _)

variable (s : Z ⟶ B) [FormallyUnramified s] [LocallyOfFiniteType s]

/-- **Rigidity of invariant morphisms.** Let `Y` be connected and `Z ⟶ B` unramified. Two morphisms
from `X ×_k Y` to `Z` over a morphism `X ⟶ B` which are invariant under the partial Frobenius
`id × Frob_Y` are equal if they agree on a test scheme that surjects onto `X`. -/
theorem ext_of_partialFrobenius_comp_eq [PreconnectedSpace Y] (b : X ⟶ B) {u v : P ⟶ Z}
    (hub : u ≫ s = fst ≫ b) (hvb : v ≫ s = fst ≫ b) (hu : partialFrobenius h ha ≫ u = u)
    (hv : partialFrobenius h ha ≫ v = v) {W : Scheme.{u}} (q : W ⟶ P) [Surjective (q ≫ fst)]
    (hq : q ≫ u = q ≫ v) : u = v := by
  -- It suffices to compare `u` and `v` on the fibres of `P` over the points of `X`.
  let j (x : X) := pullback.snd (X.fromSpecResidueField x) fst
  have hj (x : X) (z : P) (hz : fst z = x) : ∃ z', j x z' = z := by
    rw [← Set.mem_range, Pullback.range_snd]
    simp [hz]
  have : Surjective (Sigma.desc j) := ⟨fun z ↦ by
    obtain ⟨z', hz'⟩ := hj _ z rfl
    exact ⟨Sigma.ι (fun x ↦ pullback (X.fromSpecResidueField x) fst) _ z', by
      rw [← Hom.comp_apply, Sigma.ι_comp_desc, hz']⟩⟩
  refine ext_of_surjective_of_formallyUnramified s (hub.trans hvb.symm) (Sigma.desc j)
    (Sigma.hom_ext _ _ fun x ↦ ?_)
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  -- On the fibre over `x` they are morphisms to `Z ×_B Spec κ(x)`, which is separated over `κ(x)`.
  let i := X.fromSpecResidueField x
  let s' := pullback.snd s (i ≫ b)
  have : FormallyUnramified s' :=
    MorphismProperty.of_isPullback (P := @FormallyUnramified.{u}) (.of_hasPullback s (i ≫ b)) ‹_›
  have : IsSeparated s' := .of_locallyQuasiFinite_of_discreteTopology s'
  have hub' : (j x ≫ u) ≫ s = pullback.fst i fst ≫ i ≫ b := by
    rw [Category.assoc, hub, pullback.condition_assoc]
  have hvb' : (j x ≫ v) ≫ s = pullback.fst i fst ≫ i ≫ b := by
    rw [Category.assoc, hvb, pullback.condition_assoc]
  obtain ⟨w, hw⟩ := (q ≫ fst).surjective x
  obtain ⟨z, hz⟩ := hj x (q w) (by rw [← Hom.comp_apply, hw])
  obtain ⟨w', -, -⟩ := Pullback.exists_preimage_pullback z w hz
  have : Nonempty ↥(pullback (j x) q) := ⟨w'⟩
  have hi := (IsPullback.of_hasPullback i fst).paste_vert h
  have hF : partialFrobenius hi ha ≫ j x = j x ≫ partialFrobenius h ha := by
    rw [partialFrobenius_paste_vert h]
    exact pullback.mapSnd_snd ..
  have key : pullback.lift _ _ hub' = pullback.lift _ _ hvb' := by
    refine ext_of_partialFrobenius_comp_eq_of_preconnectedSpace hi ha s' ?_ ?_ ?_
      (pullback.fst (j x) q) ?_
    · rw [pullback.lift_snd, pullback.lift_snd]
    · apply pullback.hom_ext <;> simp [reassoc_of% hF, hu]
    · apply pullback.hom_ext <;> simp [reassoc_of% hF, hv]
    · apply pullback.hom_ext <;> simp [pullback.condition_assoc, hq]
  simpa using congr($key ≫ pullback.fst s (i ≫ b))

variable [ConnectedSpace Y]

/-- **Morphisms invariant under a partial Frobenius descend.** Let `Y` be connected and `Z ⟶ B`
unramified, for instance finite étale. A morphism `u : X ×_k Y ⟶ Z` which is invariant under the
partial Frobenius `id × Frob_Y`, and lies over a morphism `b : X ⟶ B`, comes from a unique morphism
`X ⟶ Z` over `b`. -/
theorem existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq (b : X ⟶ B) (u : P ⟶ Z)
    (hub : u ≫ s = fst ≫ b) (hu : partialFrobenius h ha ≫ u = u) :
    ∃! v : X ⟶ Z, v ≫ s = b ∧ fst ≫ v = u := by
  have : Surjective g := ⟨Function.surjective_to_subsingleton _⟩
  have : IsFpqcCover fst := MorphismProperty.of_isPullback h.flip inferInstance
  -- On `P ×_X P = P ×_k Y` the two pullbacks of `u` are invariant and agree on the diagonal.
  have h₂ := (IsPullback.of_hasPullback fst fst).paste_vert h
  have hcoeq : pullback.fst fst fst ≫ u = pullback.snd fst fst ≫ u := by
    have : Surjective (pullback.diagonal fst ≫ pullback.fst fst fst) := by
      rw [pullback.diagonal_fst]; infer_instance
    refine ext_of_partialFrobenius_comp_eq h₂ ha s (fst ≫ b) ?_ ?_ ?_ ?_ (pullback.diagonal fst)
      (by simp)
    · rw [Category.assoc, hub]
    · rw [Category.assoc, hub, pullback.condition_assoc]
    · rw [partialFrobenius_fst_assoc]
    · rw [partialFrobenius_paste_vert h, pullback.mapSnd_snd_assoc, hu]
  have hfac {W : Scheme.{u}} (g₁ g₂ : W ⟶ P) (hg : g₁ ≫ fst = g₂ ≫ fst) : g₁ ≫ u = g₂ ≫ u := by
    rw [← pullback.lift_fst g₁ g₂ hg, Category.assoc, hcoeq, pullback.lift_snd_assoc]
  let v : X ⟶ Z := EffectiveEpi.desc fst u hfac
  have hv : fst ≫ v = u := EffectiveEpi.fac fst u hfac
  refine ⟨v, ⟨?_, hv⟩, fun v' hv' ↦ ?_⟩
  · rw [← cancel_epi fst, reassoc_of% hv, hub]
  · rw [← cancel_epi fst, hv, hv'.2]

/-- **Morphisms between base changes descend.** Let `Y` be connected, `w : W ⟶ X` a morphism and
`Z ⟶ X` unramified. A morphism `W ×_X P ⟶ Z ×_X P` over `P = X ×_k Y` that commutes with the
endomorphisms induced by the partial Frobenius `id × Frob_Y` is the base change of a unique morphism
`W ⟶ Z` over `X`. -/
theorem existsUnique_pullback_fst_comp_eq_of_mapSnd_comp_eq {W : Scheme.{u}} (w : W ⟶ X)
    (s : Z ⟶ X) [FormallyUnramified s] [LocallyOfFiniteType s]
    (α : pullback w fst ⟶ pullback s fst) (hα : α ≫ pullback.snd _ _ = pullback.snd _ _)
    (hact : pullback.mapSnd w fst fst _ (partialFrobenius_fst h ha) ≫ α =
      α ≫ pullback.mapSnd s fst fst _ (partialFrobenius_fst h ha)) :
    ∃! v : W ⟶ Z, v ≫ s = w ∧ pullback.fst _ _ ≫ v = α ≫ pullback.fst _ _ := by
  refine existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq
    ((IsPullback.of_hasPullback w fst).paste_vert h) ha s w _ ?_ ?_
  · rw [Category.assoc, pullback.condition, reassoc_of% hα, pullback.condition]
  · rw [partialFrobenius_paste_vert h, reassoc_of% hact, pullback.mapSnd_fst]

/-- **Morphisms between products of covers.** Let `X` and `Y` be connected, and `Z ⟶ B` and
`Z' ⟶ B'` unramified. A morphism `X ×_k Y ⟶ Z ×_k Z'` over `B` and `B'` that commutes with the
partial Frobenius maps in the second factor is the product of unique morphisms `X ⟶ Z` over `B` and
`Y ⟶ Z'` over `B'`. -/
theorem existsUnique_prod_of_partialFrobenius_comp_eq [ConnectedSpace X] {Q Z' B' : Scheme.{u}}
    (s' : Z' ⟶ B') [FormallyUnramified s'] [LocallyOfFiniteType s']
    {fst' : Q ⟶ Z} {snd' : Q ⟶ Z'} {f' : Z ⟶ Spec (.of k)} {g' : Z' ⟶ Spec (.of k)}
    (h' : IsPullback fst' snd' f' g') (b : X ⟶ B) (b' : Y ⟶ B') (α : P ⟶ Q)
    (hb : α ≫ fst' ≫ s = fst ≫ b) (hb' : α ≫ snd' ≫ s' = snd ≫ b')
    (hα : partialFrobenius h ha ≫ α = α ≫ partialFrobenius h' ha) :
    ∃! v : (X ⟶ Z) × (Y ⟶ Z'), (v.1 ≫ s = b ∧ v.2 ≫ s' = b') ∧
      fst ≫ v.1 = α ≫ fst' ∧ snd ≫ v.2 = α ≫ snd' := by
  -- The second component is invariant under the partial Frobenius in the first factor. As its
  -- target is unramified over `B'`, this can be checked after the surjective partial Frobenius in
  -- the second factor.
  have hsnd : partialFrobenius h.flip ha ≫ α ≫ snd' = α ≫ snd' := by
    have : Surjective (partialFrobenius h ha) :=
      ⟨fun x ↦ ⟨_, partialFrobenius_flip_apply_partialFrobenius_apply h.flip ha x⟩⟩
    refine ext_of_surjective_of_formallyUnramified s' ?_ (partialFrobenius h ha) ?_
    · rw [Category.assoc, Category.assoc, hb', partialFrobenius_fst_assoc]
    · rw [partialFrobenius_comp_partialFrobenius_flip_assoc, reassoc_of% hα, partialFrobenius_snd,
        ← Category.assoc α, qPowerFrobenius_naturality]
  obtain ⟨v, ⟨hv, hv'⟩, hv_unique⟩ := existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq h ha s b
    (α ≫ fst') (by rw [Category.assoc, hb]) (by rw [reassoc_of% hα, partialFrobenius_fst])
  obtain ⟨w, ⟨hw, hw'⟩, hw_unique⟩ := existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq h.flip ha
    s' b' (α ≫ snd') (by rw [Category.assoc, hb']) hsnd
  exact ⟨(v, w), ⟨⟨hv, hw⟩, hv', hw'⟩, fun x hx ↦
    Prod.ext (hv_unique _ ⟨hx.1.1, hx.2.1⟩) (hw_unique _ ⟨hx.1.2, hx.2.2⟩)⟩

end AlgebraicGeometry.Scheme
