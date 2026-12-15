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
    f = g := by
  apply hom_ext
  let t := f ≫ π p
  let f' : ∐ K ⟶ slice t := slice.homEquiv.symm ⟨(homEquiv f).val, (comp_π f).symm⟩
  let g' : ∐ K ⟶ slice t := slice.homEquiv.symm
    ⟨(homEquiv g).val, (comp_π g).symm.trans hπ.symm⟩
  have he : f' = g' := Sigma.hom_ext _ _ fun i ↦ by
    apply slice.hom_ext
    simpa only [f', g', slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      homEquiv_comp_sigmaRestrict_coe] using congrArg (fun F ↦ (homEquiv F).val) (h i)
  simpa only [f', g', Equiv.apply_symm_apply] using
    congrArg (fun F ↦ (slice.homEquiv F).val) he

/-- A family of cocones on the summands with a common apex glues to a cocone on the
coproduct diagram. -/
lemma exists_sigma_hom {p : ∐ K ⟶ X} (t : A ⟶ X)
    (f : ∀ i, A ⟶ coslice (Sigma.ι K i ≫ p))
    (h : ∀ i, f i ≫ π (Sigma.ι K i ≫ p) = t) :
    ∃ F : A ⟶ coslice p, F ≫ π p = t ∧ ∀ i, F ≫ sigmaRestrict p i = f i := by
  let g : ∐ K ⟶ slice t := Sigma.desc fun i ↦
    slice.homEquiv.symm ⟨(homEquiv (f i)).val, (comp_π (f i)).symm.trans (h i)⟩
  have hg (i : I) : join.map (Sigma.ι K i) (𝟙 A) ≫ (slice.homEquiv g).val =
      (homEquiv (f i)).val := by
    rw [← slice.homEquiv_comp_coe]
    simp only [g, Sigma.ι_comp_desc, Equiv.apply_symm_apply]
  have hp : join.inl (∐ K) A ≫ (slice.homEquiv g).val = p := Sigma.hom_ext _ _ fun i ↦ by
    rw [← join.inl_map_assoc _ (𝟙 A), hg, (homEquiv (f i)).property]
  refine ⟨homEquiv.symm ⟨_, hp⟩, ?_, fun i ↦ hom_ext ?_⟩
  · rw [comp_π, Equiv.apply_symm_apply]
    exact (slice.homEquiv g).property
  · rw [homEquiv_comp_sigmaRestrict_coe, Equiv.apply_symm_apply, hg]

variable {Y : SSet.{u}}

/-- The lifting property of a coslice map is invariant under equality of its two diagrams. -/
lemma rlp_map_iff_of_eq {Z D : SSet.{u}} {p p' : Y ⟶ X} {q q' : Z ⟶ D} (i : Z ⟶ Y)
    (g : X ⟶ D) (hp : p = p') (h : i ≫ p ≫ g = q) (h' : i ≫ p' ≫ g = q') :
    (monomorphisms SSet.{u}).rlp (map i g h) ↔ (monomorphisms SSet.{u}).rlp (map i g h') := by
  subst p' q q'
  rfl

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

/-- Restricting cocones along the base of a colimit cocone is a trivial fibration. -/
lemma IsColimit.rlp_map_inl {p : Y ⟶ X} {c : (coslice p) _⦋0⦌} (hc : IsColimit p c) :
    (monomorphisms SSet.{u}).rlp
      (map (p := (objEquiv c).val) (q := p) (join.inl Y Δ[0]) (𝟙 X)
        (by rw [Category.comp_id, (objEquiv c).property])) := by
  have h := (isInitialVertex_iff_rlp_monomorphisms_π c).1 ((isColimit_iff c).1 hc)
  rw [← iteratedIso_hom_map_inl, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp] at h
  exact (rlp_map_iff_of_eq _ _ (congrArg Subtype.val (objEquiv_apply c).symm) _ _).1 h

/-- In a quasicategory, restricting cocones along the apex of a cone shape is a trivial
fibration. -/
lemma rlp_map_inr_stdSimplex_zero [Quasicategory X] (q : Y.join Δ[0] ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (map (p := q) (q := join.inr Y Δ[0] ≫ q) (join.inr Y Δ[0]) (𝟙 X)
        (by rw [Category.comp_id])) := by
  let p := join.inl Y Δ[0] ≫ q
  let c : Δ[0] ⟶ coslice p := homEquiv.symm ⟨q, rfl⟩
  have he : (homEquiv c).val = q := by simp only [c, Equiv.apply_symm_apply]
  have h := rlp_map_of_leftFibration (π p) c (y := c ≫ π p) (Category.id_comp _)
  rw [← iteratedIso_hom_map_inr, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp] at h
  exact (rlp_map_iff_of_eq _ _ he _ _).1 h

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
    exact (rlp_map_iff_of_eq _ _ he _ _).1 (hc i).rlp_map_inl)
  calc
    (∃ z, IsColimit p z) ↔ ∃ z, IsColimit (l ≫ q) z := by rw [hl]
    _ ↔ ∃ z, IsColimit q z := by
      simpa only [isColimit_iff] using (exists_isInitialVertex_iff_of_rlp h₁).symm
    _ ↔ ∃ z, IsColimit (r ≫ q) z := exists_isColimit_sigma_join_iff q
    _ ↔ _ := by rw [hr]

end SSet.coslice
