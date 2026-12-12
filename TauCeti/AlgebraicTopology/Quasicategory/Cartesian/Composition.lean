/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Composition of Cartesian edges

A pair of Cartesian edges gives a trivial fibration on relative slices when restricting
from their spine to the final vertex. Passing from the spine to a composition triangle
keeps this property, and restricting the triangle to its long edge gives the result.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {K L M X S : SSet.{u}} {p : X ⟶ S} {σ : K ⟶ X}

namespace slice

/-- For a fixed diagram, a trivial fibration on relative slices amounts to extension of
families of cones with prescribed restriction and prescribed image in the base. -/
theorem rlp_restrictionMap_iff {i : L ⟶ K} :
    (monomorphisms SSet.{u}).rlp (restrictionMap i p σ) ↔
      ∀ ⦃A B : SSet.{u}⦄ (j : A ⟶ B) [Mono j] (a : join A K ⟶ X)
        (b : join B L ⟶ X) (c : join B K ⟶ S),
        join.inr A K ≫ a = σ →
        join.map (𝟙 A) i ≫ a = join.map j (𝟙 L) ≫ b →
        a ≫ p = join.map j (𝟙 K) ≫ c →
        b ≫ p = join.map (𝟙 B) i ≫ c →
          ∃ l : join B K ⟶ X, join.map j (𝟙 K) ≫ l = a ∧
            join.map (𝟙 B) i ≫ l = b ∧ l ≫ p = c := by
  constructor
  · intro H A B j hj a b c ha hab hac hbc
    have hb : join.inr B L ≫ b = i ≫ σ := by
      rw [← Category.id_comp (join.inr B L), ← join.inr_map j (𝟙 L), Category.assoc, ← hab,
        join.inr_map_assoc, ha]
    have hc : join.inr B K ≫ c = σ ≫ p := by
      rw [← Category.id_comp (join.inr B K), ← join.inr_map j (𝟙 K), Category.assoc, ← hac,
        ← Category.assoc, ha]
    have sq : CommSq (homEquiv.symm ⟨a, ha⟩) j (restrictionMap i p σ)
        (pullback.lift (homEquiv.symm ⟨b, hb⟩) (homEquiv.symm ⟨c, hc⟩)
          (hom_ext (by simp [hbc]))) :=
      ⟨pullback.hom_ext (hom_ext (by simp [hab])) (hom_ext (by simp [hac]))⟩
    have := H j hj
    refine ⟨(homEquiv sq.lift).val, ?_, ?_, ?_⟩
    · rw [← homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
    · rw [← homEquiv_comp_restrictionMap_fst_coe, ← Category.assoc, sq.fac_right,
        pullback.lift_fst, Equiv.apply_symm_apply]
    · rw [← homEquiv_comp_restrictionMap_snd_coe, ← Category.assoc, sq.fac_right,
        pullback.lift_snd, Equiv.apply_symm_apply]
  · intro H A B j hj
    have : Mono j := hj
    refine ⟨fun {a b} sq ↦ ?_⟩
    have h₁ := congrArg (fun F ↦ (homEquiv F).val) (sq.w =≫ pullback.fst _ _)
    have h₂ := congrArg (fun F ↦ (homEquiv F).val) (sq.w =≫ pullback.snd _ _)
    have h₃ := congrArg (fun F ↦ (homEquiv F).val) (b ≫= pullback.condition)
    rw [Category.assoc, homEquiv_comp_restrictionMap_fst_coe, Category.assoc,
      homEquiv_comp_coe] at h₁
    rw [Category.assoc, homEquiv_comp_restrictionMap_snd_coe, Category.assoc,
      homEquiv_comp_coe] at h₂
    simp only [← Category.assoc, homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      Category.comp_id] at h₃
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := H j _ _ _ (homEquiv a).property h₁ h₂ h₃
    have hl : join.inr B K ≫ l = σ := by
      rw [← Category.id_comp (join.inr B K), ← join.inr_map j (𝟙 K), Category.assoc, hl₁]
      exact (homEquiv a).property
    exact ⟨⟨⟨homEquiv.symm ⟨l, hl⟩, hom_ext (by simp [hl₁]),
      pullback.hom_ext (hom_ext (by simp [hl₂])) (hom_ext (by simp [hl₃]))⟩⟩⟩

/-- Triviality of relative cone restriction is stable under composition of diagram inclusions. -/
theorem rlp_restrictionMap_comp_left {i : M ⟶ L} {k : L ⟶ K}
    (hi : (monomorphisms SSet.{u}).rlp (restrictionMap i p (k ≫ σ)))
    (hk : (monomorphisms SSet.{u}).rlp (restrictionMap k p σ)) :
    (monomorphisms SSet.{u}).rlp (restrictionMap (i ≫ k) p σ) := by
  refine rlp_restrictionMap_iff.mpr fun {A B} j _ a b c ha hab hac hbc ↦ ?_
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := rlp_restrictionMap_iff.mp hi j
    (join.map (𝟙 A) k ≫ a) b (join.map (𝟙 B) k ≫ c)
    (by rw [join.inr_map_assoc, ha])
    (by rw [← join.map_comp_assoc, Category.id_comp, hab])
    (by rw [Category.assoc, hac, ← join.map_comp_assoc, ← join.map_comp_assoc,
      Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id])
    (by rw [← join.map_comp_assoc, Category.id_comp, hbc])
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := rlp_restrictionMap_iff.mp hk j a d c ha hd₁.symm hac hd₃
  refine ⟨l, hl₁, ?_, hl₃⟩
  rw [← Category.id_comp (𝟙 B), join.map_comp_assoc, hl₂, hd₂]

/-- A pushout of the indexing simplicial sets preserves triviality of the corresponding
relative restriction of cones. -/
theorem rlp_restrictionMap_of_isPushout {D : SSet.{u}} {i : M ⟶ L} {k : M ⟶ D}
    {r : L ⟶ K} {s : D ⟶ K} (sq : IsPushout i k r s)
    (hi : (monomorphisms SSet.{u}).rlp (restrictionMap i p (r ≫ σ))) :
    (monomorphisms SSet.{u}).rlp (restrictionMap s p σ) := by
  refine rlp_restrictionMap_iff.mpr fun {A B} j _ a b c ha hab hac hbc ↦ ?_
  have eq {Y Z : SSet.{u}} (t : Y ⟶ Z) {U V : SSet.{u}} (v : U ⟶ V) :
      join.map t (𝟙 _) ≫ join.map (𝟙 _) v = join.map (𝟙 _) v ≫ join.map t (𝟙 _) := by
    simp only [← join.map_comp, Category.id_comp, Category.comp_id]
  have w (Y : SSet.{u}) := (join.isPushout_map_id_left Y sq).w
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := rlp_restrictionMap_iff.mp hi j
    (join.map (𝟙 A) r ≫ a) (join.map (𝟙 B) k ≫ b) (join.map (𝟙 B) r ≫ c)
    (by rw [join.inr_map_assoc, ha])
    (by rw [reassoc_of% (w A), hab, reassoc_of% (eq j k)])
    (by rw [Category.assoc, hac, reassoc_of% (eq j r)])
    (by rw [Category.assoc, hbc, reassoc_of% (w B)])
  let push := join.isPushout_map_id_left B sq
  refine ⟨push.desc d b hd₂, (join.isPushout_map_id_left A sq).hom_ext ?_ ?_,
    push.inr_desc _ _ _, push.hom_ext ?_ ?_⟩
  · rw [← reassoc_of% (eq j r), push.inl_desc, hd₁]
  · rw [← reassoc_of% (eq j s), push.inr_desc, hab]
  · rw [push.inl_desc_assoc, hd₃]
  · rw [push.inr_desc_assoc, hbc]

/-- Cancel a left anodyne inclusion on the right of a restriction. Extend the base cone
along the inclusion, then lift that extension over the original parameter subspace. -/
theorem rlp_restrictionMap_of_comp [Quasicategory S] [InnerFibration p] {i : M ⟶ L}
    {k : L ⟶ K} (hk : leftAnodyneExtensions k)
    (h : (monomorphisms SSet.{u}).rlp (restrictionMap (i ≫ k) p σ)) :
    (monomorphisms SSet.{u}).rlp (restrictionMap i p (k ≫ σ)) := by
  refine rlp_restrictionMap_iff.mpr fun {A B} j _ a b c ha hab hac hbc ↦ ?_
  have hc : join.inr B L ≫ c = k ≫ σ ≫ p := by
    rw [← Category.id_comp (join.inr B L), ← join.inr_map j (𝟙 L), Category.assoc, ← hac,
      ← Category.assoc, ha, Category.assoc]
  let r : slice (σ ≫ p) ⟶ slice (k ≫ σ ≫ p) := map k (𝟙 _) (by simp)
  have : IsSplitEpi r := isSplitEpi_of_rlp_monomorphisms
    (rlp_map_of_leftAnodyneExtensions (σ ≫ p) hk)
  let d := homEquiv.symm ⟨c, hc⟩ ≫ section_ r
  have hd : join.map (𝟙 B) k ≫ (homEquiv d).val = c := by
    have eq : d ≫ r = homEquiv.symm ⟨c, hc⟩ := by simp [d]
    simpa only [r, homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] using
      congrArg (fun F ↦ (homEquiv F).val) eq
  let t := pullback.lift (homEquiv.symm ⟨a, ha⟩) (j ≫ d)
    (show homEquiv.symm ⟨a, ha⟩ ≫ map (𝟙 L) p (q := k ≫ σ ≫ p) (by simp) =
        (j ≫ d) ≫ r from hom_ext (by
      rw [homEquiv_comp_map_coe, join.map_id, Category.id_comp, Equiv.apply_symm_apply,
        homEquiv_comp_map_coe, homEquiv_comp_coe, Category.comp_id, hac, ← hd,
        ← join.map_comp_assoc, ← join.map_comp_assoc]
      simp))
  have := isSplitEpi_of_rlp_monomorphisms (rlp_restrictionMap k hk p σ)
  let e := t ≫ section_ (restrictionMap k p σ)
  have he : e ≫ restrictionMap k p σ = t := by simp [e]
  have he₁ : join.map (𝟙 A) k ≫ (homEquiv e).val = a := by
    rw [← homEquiv_comp_restrictionMap_fst_coe, ← Category.assoc, he, pullback.lift_fst,
      Equiv.apply_symm_apply]
  have he₂ : (homEquiv e).val ≫ p = join.map j (𝟙 K) ≫ (homEquiv d).val := by
    rw [← homEquiv_comp_restrictionMap_snd_coe, ← Category.assoc, he, pullback.lift_snd,
      homEquiv_comp_coe]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := rlp_restrictionMap_iff.mp h j (homEquiv e).val b
    (homEquiv d).val (homEquiv e).property
    (by rw [← Category.id_comp (𝟙 A), join.map_comp_assoc, he₁, hab]) he₂
    (by rw [← Category.id_comp (𝟙 B), join.map_comp_assoc, hd, hbc])
  refine ⟨join.map (𝟙 B) k ≫ l, ?_, ?_, by rw [Category.assoc, hl₃, hd]⟩
  · rw [← he₁, ← hl₁, ← join.map_comp_assoc, ← join.map_comp_assoc]
    simp
  · rw [← join.map_comp_assoc, Category.id_comp, hl₂]

end slice

/-- The long edge inclusion into a triangle is left anodyne. Attach the other edge
out of the initial vertex, and then fill the resulting first horn. -/
lemma leftAnodyneExtensions.δ_two_one :
    leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 3)) := by
  have h : leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [← horn.ι_ι 0 1 (by decide)]
    have := horn.isIso_ι_one 0 1 (by decide)
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _)
      (leftAnodyneExtensions.horn_ι (by decide))
  rw [← horn.ι_ι 0 1 (by decide)]
  exact leftAnodyneExtensions.comp_mem _ _
    (leftAnodyneExtensions.of_isPushout horn₂₀.isPushout.flip h)
    (leftAnodyneExtensions.horn_ι (by decide))

namespace Edge

variable [Quasicategory S] [InnerFibration p] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- A composite of two Cartesian edges of an inner fibration over a quasicategory
is Cartesian (HTT Proposition 2.4.1.7). -/
theorem IsCartesian.of_compStruct (hf : f.IsCartesian p) (hg : g.IsCartesian p)
    (c : CompStruct f g h) : h.IsCartesian p := by
  let σ := yonedaEquiv.symm c.simplex
  have h₀ : stdSimplex.δ 0 ≫ σ = yonedaEquiv.symm g.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
  have h₁ : stdSimplex.δ 1 ≫ σ = yonedaEquiv.symm h.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
  have h₂ : stdSimplex.δ 2 ≫ σ = yonedaEquiv.symm f.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]
  rw [isCartesian_iff] at hf hg ⊢
  rw [← h₁]
  apply slice.rlp_restrictionMap_of_comp leftAnodyneExtensions.δ_two_one
  rw [← dsimp% stdSimplex.δ_comp_δ_self (i := (0 : Fin 2))]
  apply slice.rlp_restrictionMap_comp_left
  · rw [h₀]
    exact hg
  rw [← horn.ι_ι 1 0 (by decide)]
  apply slice.rlp_restrictionMap_comp_left _ (slice.rlp_restrictionMap _
    (leftAnodyneExtensions.horn_ι (by decide)) _ _)
  apply slice.rlp_restrictionMap_of_isPushout horn₂₁.isPushout
  rw [horn.ι_ι_assoc, h₂]
  exact hf

/-- A composite of two coCartesian edges of an inner fibration over a quasicategory
is coCartesian. -/
theorem IsCoCartesian.of_compStruct (hf : f.IsCoCartesian p) (hg : g.IsCoCartesian p)
    (c : CompStruct f g h) : h.IsCoCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv] at hf hg ⊢
  exact hg.of_compStruct hf (CompStruct.opEquiv c)

end Edge

end SSet
