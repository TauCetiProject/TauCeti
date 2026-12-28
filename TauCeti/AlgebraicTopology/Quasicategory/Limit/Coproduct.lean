/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Colimits across a coproduct of shapes

A cocone on a coproduct of simplicial diagrams consists of cocones on the summands with a
common apex. If each summand has a colimit cocone, the whole diagram has a colimit if and
only if their apices have a coproduct. This is the coproduct step of Lurie's *Higher Topos Theory*,
Proposition 4.4.2.6.

For a diagram on a coproduct of cone shapes `K i ⋆ Δ[0]`, restricting cocones to the coproduct of
the apices is a trivial fibration, compatibly with pushing cocones forward along a map of
quasicategories. So such a map preserves the colimits of the diagram exactly when it preserves those
of its restriction to the apices (`SSet.coslice.forall_isColimit_map_sigma_join_iff`), the
coproduct step of the criterion for preservation of colimits, *Higher Topos Theory*, Proposition
4.4.2.7.
-/

public section

universe v u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet.coslice

variable {I : Type v} {K L : I → SSet.{u}} {X A : SSet.{u}}
  [HasCoproduct K] [HasCoproduct L]

/-- Restrict a cocone on a coproduct of diagrams to one summand. -/
noncomputable def sigmaRestrict (p : ∐ K ⟶ X) (i : I) :
    coslice p ⟶ coslice (Sigma.ι K i ≫ p) :=
  map (Sigma.ι K i) (𝟙 X) (by rw [Category.comp_id])

/-- Restriction to a summand leaves the apex unchanged. -/
@[reassoc]
lemma sigmaRestrict_π (p : ∐ K ⟶ X) (i : I) :
    sigmaRestrict p i ≫ π (Sigma.ι K i ≫ p) = π p := by
  rw [sigmaRestrict, map_π, Category.comp_id]

/-- Restricting a cocone to a summand restricts it along the inclusion of that summand. -/
lemma homEquiv_comp_sigmaRestrict_coe (p : ∐ K ⟶ X) (i : I) (f : A ⟶ coslice p) :
    (homEquiv (f ≫ sigmaRestrict p i)).val = join.map (Sigma.ι K i) (𝟙 A) ≫ (homEquiv f).val := by
  rw [sigmaRestrict, homEquiv_comp_map_coe, Category.comp_id]

/-- Maps into the coslice under a coproduct diagram are determined by their common apex
and their restrictions to the summands. -/
lemma sigma_hom_ext {p : ∐ K ⟶ X} {f g : A ⟶ coslice p}
    (hπ : f ≫ π p = g ≫ π p) (h : ∀ i, f ≫ sigmaRestrict p i = g ≫ sigmaRestrict p i) :
    f = g :=
  hom_ext_of_restrict (Sigma.ι K) (fun h ↦ Sigma.hom_ext _ _ h) (fun _ ↦ rfl) hπ fun i ↦ by
    simpa only [sigmaRestrict] using h i

/-- A family of cocones on the summands with a common apex glues to a cocone on the
coproduct diagram. -/
lemma exists_sigma_hom {p : ∐ K ⟶ X} (t : A ⟶ X)
    (f : ∀ i, A ⟶ coslice (Sigma.ι K i ≫ p))
    (h : ∀ i, f i ≫ π (Sigma.ι K i ≫ p) = t) :
    ∃ F : A ⟶ coslice p, F ≫ π p = t ∧ ∀ i, F ≫ sigmaRestrict p i = f i := by
  -- No compatibility is needed: the relations are indexed by the empty type.
  obtain ⟨F, hF, hf⟩ := exists_hom_of_restrict (Sigma.ι K) (M := Empty.elim) (s := Empty.elim)
    (t := Empty.elim) (fun r ↦ r.elim) (fun r ↦ r.elim) (fun h ↦ Sigma.hom_ext _ _ h)
    (fun g _ ↦ ⟨Sigma.desc g, Sigma.ι_comp_desc g⟩) (fun _ ↦ rfl) t f h (fun r ↦ r.elim)
  exact ⟨F, hF, fun i ↦ by simpa only [sigmaRestrict] using hf i⟩

/-- If restriction of cocones on each summand has the right lifting property against
monomorphisms, so does restriction along the coproduct of the shape maps. -/
lemma rlp_map_sigmaMap (k : ∀ i, K i ⟶ L i) (q : ∐ L ⟶ X)
    (hk : ∀ i, (monomorphisms SSet.{u}).rlp
      (map (p := Sigma.ι L i ≫ q) (q := k i ≫ Sigma.ι L i ≫ q) (k i) (𝟙 X)
        (by rw [Category.comp_id]))) :
    (monomorphisms SSet.{u}).rlp
      (map (p := q) (q := Limits.Sigma.map k ≫ q) (Limits.Sigma.map k) (𝟙 X)
        (by rw [Category.comp_id])) := by
  let p := Limits.Sigma.map k ≫ q
  let r : coslice q ⟶ coslice p := map (Limits.Sigma.map k) (𝟙 X) (by rw [Category.comp_id])
  let rᵢ (i : I) : coslice (Sigma.ι L i ≫ q) ⟶ coslice (Sigma.ι K i ≫ p) :=
    map (k i) (𝟙 X) (by simp [p])
  have hr (i : I) : sigmaRestrict q i ≫ rᵢ i = r ≫ sigmaRestrict p i := by
    dsimp [r, rᵢ, sigmaRestrict]
    rw [map_comp, map_comp]
    exact map_eq_map (Sigma.ι_map k i).symm rfl _ _
  have hπr : r ≫ π p = π q := by
    dsimp only [r]
    rw [map_π, Category.comp_id]
  intro A B j hj
  refine ⟨fun {a b} s ↦ ?_⟩
  have sq (i : I) : CommSq (a ≫ sigmaRestrict q i) j (rᵢ i) (b ≫ sigmaRestrict p i) :=
    ⟨by rw [Category.assoc, hr, s.w_assoc]⟩
  have (i : I) : HasLiftingProperty j (rᵢ i) :=
    (rlp_map_iff_of_eq (k i) (𝟙 X) rfl _ _).1 (hk i) j hj
  obtain ⟨F, hπ, hF⟩ := exists_sigma_hom (b ≫ π p) (fun i ↦ (sq i).lift) (fun i ↦ by
    have he := (sq i).fac_right_assoc (π (Sigma.ι K i ≫ p))
    simpa only [rᵢ, Category.assoc, map_π, Category.comp_id, sigmaRestrict_π] using he)
  have hleft : j ≫ F = a := by
    apply sigma_hom_ext
    · simp only [Category.assoc, hπ]
      rw [← s.w_assoc, hπr]
    · intro i
      rw [Category.assoc, hF, (sq i).fac_left]
  have hright : F ≫ r = b := by
    apply sigma_hom_ext
    · simpa only [Category.assoc, hπr] using hπ
    · intro i
      rw [Category.assoc, ← hr, reassoc_of% (hF i), (sq i).fac_right]
  exact ⟨⟨{ l := F, fac_left := hleft, fac_right := hright }⟩⟩

omit [HasCoproduct K] in
/-- In a quasicategory, a diagram on a coproduct of cone shapes has a colimit exactly when its
restriction to the coproduct of their apices does. -/
theorem exists_isColimit_sigma_join_iff [Quasicategory X]
    [HasCoproduct (fun _ : I ↦ (Δ[0] : SSet.{u}))] [HasCoproduct (fun i ↦ (K i).join Δ[0])]
    (q : ∐ (fun i ↦ (K i).join Δ[0]) ⟶ X) :
    (∃ c, IsColimit q c) ↔
      ∃ c, IsColimit (Limits.Sigma.map (fun i ↦ join.inr (K i) Δ[0]) ≫ q) c := by
  simpa only [isColimit_iff] using exists_isInitialVertex_iff_of_rlp
    (rlp_map_sigmaMap (fun i ↦ join.inr (K i) Δ[0]) q fun i ↦
      rlp_map_inr_stdSimplex_zero (Sigma.ι (fun i ↦ (K i).join Δ[0]) i ≫ q))

omit [HasCoproduct K] in
/-- **Preservation of colimits across a coproduct of cone shapes.** A map `G` of quasicategories
preserves the colimits of a diagram on a coproduct of cone shapes `K i ⋆ Δ[0]` exactly when it
preserves the colimits of its restriction to the coproduct of their apices. -/
theorem forall_isColimit_map_sigma_join_iff {Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (G : X ⟶ Y) [HasCoproduct (fun _ : I ↦ (Δ[0] : SSet.{u}))]
    [HasCoproduct (fun i ↦ (K i).join Δ[0])] (q : ∐ (fun i ↦ (K i).join Δ[0]) ⟶ X) :
    (∀ c, IsColimit q c → IsColimit (q ≫ G) ((map (𝟙 _) G (Category.id_comp _)).app _ c)) ↔
      ∀ c, IsColimit (Limits.Sigma.map (fun i ↦ join.inr (K i) Δ[0]) ≫ q) c →
        IsColimit (Limits.Sigma.map (fun i ↦ join.inr (K i) Δ[0]) ≫ q ≫ G)
          ((map (𝟙 _) G (by rw [Category.id_comp, Category.assoc])).app _ c) := by
  -- Restriction to the apices is a trivial fibration on both sides, compatible with `G`.
  simp only [isColimit_iff]
  refine forall_isInitialVertex_app_iff_of_rlp (a := 𝟙 _) (a' := 𝟙 _)
    ((monomorphisms SSet.{u}).rlp.id_mem _)
    (rlp_map_sigmaMap _ q fun i ↦
      rlp_map_inr_stdSimplex_zero (Sigma.ι (fun i ↦ (K i).join Δ[0]) i ≫ q))
    ((monomorphisms SSet.{u}).rlp.id_mem _)
    (rlp_map_sigmaMap _ (q ≫ G) fun i ↦
      rlp_map_inr_stdSimplex_zero (Sigma.ι (fun i ↦ (K i).join Δ[0]) i ≫ q ≫ G))
    (by rw [Category.id_comp, Category.comp_id]) ?_
  rw [map_comp, map_comp]
  exact map_eq_map (by simp) (by simp) _ _

/-- A coproduct of diagrams with colimit cocones has a colimit exactly when their cone points
have a coproduct. -/
theorem exists_isColimit_sigma_iff [Quasicategory X] [HasCoproduct (fun _ : I ↦ (Δ[0] : SSet.{u}))]
    [HasCoproduct (fun i ↦ (K i).join Δ[0])]
    (p : ∐ K ⟶ X) (c : ∀ i, (coslice (Sigma.ι K i ≫ p)) _⦋0⦌)
    (hc : ∀ i, IsColimit (Sigma.ι K i ≫ p) (c i)) :
    (∃ z, IsColimit p z) ↔ ∃ z, IsColimit (Sigma.desc fun i ↦
      yonedaEquiv.symm ((π (Sigma.ι K i ≫ p)).app _ (c i))) z := by
  let q := Sigma.desc fun i ↦ (objEquiv (c i)).val
  let l := Limits.Sigma.map fun i ↦ join.inl (K i) Δ[0]
  let r := Limits.Sigma.map fun i ↦ join.inr (K i) Δ[0]
  have hl : l ≫ q = p := Sigma.hom_ext _ _ fun i ↦ by
    simp only [l, q, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    exact (objEquiv (c i)).property
  have hr : r ≫ q = Sigma.desc (fun i ↦
      yonedaEquiv.symm ((π (Sigma.ι K i ≫ p)).app _ (c i))) := Sigma.hom_ext _ _ fun i ↦ by
    simp only [r, q, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    rw [objEquiv_apply, ← comp_π, yonedaEquiv_symm_comp]
  have h₁ := rlp_map_sigmaMap (fun i ↦ join.inl (K i) Δ[0]) q (fun i ↦ by
    have he : (objEquiv (c i)).val = Sigma.ι (fun i ↦ (K i).join Δ[0]) i ≫ q := by
      simp only [q, Sigma.ι_comp_desc]
    exact (rlp_map_iff_of_eq _ _ he _ _).1 ((isColimit_iff_rlp_map_inl (c i)).1 (hc i)))
  calc
    (∃ z, IsColimit p z) ↔ ∃ z, IsColimit (l ≫ q) z := by rw [hl]
    _ ↔ ∃ z, IsColimit q z := by
      simpa only [isColimit_iff] using (exists_isInitialVertex_iff_of_rlp h₁).symm
    _ ↔ ∃ z, IsColimit (r ≫ q) z := exists_isColimit_sigma_join_iff q
    _ ↔ _ := by rw [hr]

end SSet.coslice
