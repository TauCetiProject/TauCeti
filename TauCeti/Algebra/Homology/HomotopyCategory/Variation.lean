/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Variation on a mapping cone

For a specialization map `φ : K ⟶ L` and an endomorphism `σ` of `L` fixing `φ`,
`variation` sends the unshifted cone to `L`. It is zero on the shifted source and
acts by `σ - 𝟙 L` on the target. For inertia acting on nearby cycles these are maps
of underlying complexes. An individual variation need not respect Galois descent.

The identities of SGA 7 II, Exposé XIII, 1.4.3.2–1.4.3.4 hold before localization.
We use Joël Riou's `mappingCone.descShortComplex` and `mappingCone.map` from Mathlib.
-/

public section

open CategoryTheory Category Limits Preadditive

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C]
  {K L K' L' : CochainComplex C ℤ} {φ : K ⟶ L} {ψ : K' ⟶ L'}
  {σ τ : L ⟶ L} (hσ : φ ≫ σ = φ)

/-- Variation for an endomorphism fixing the specialization map. -/
noncomputable def variation : mappingCone φ ⟶ L :=
  descShortComplex (.mk φ (σ - 𝟙 L) (by simp [comp_sub, hσ]))

/-- Variation is the cone descent of the short complex formed by `φ` and `σ - 𝟙 L`. -/
lemma variation_def :
    variation hσ = descShortComplex (.mk φ (σ - 𝟙 L) (by simp [comp_sub, hσ])) := by
  unfold variation
  rfl

/-- In degree `p`, variation projects to the target and applies `σ.f p - 𝟙 _`. -/
lemma variation_f (p : ℤ) :
    (variation hσ).f p = (snd φ).v p p (add_zero p) ≫ (σ.f p - 𝟙 _) := by
  simp [variation_def, descShortComplex, desc_f _ _ _ _ p (p + 1) rfl]

/-- The two summands determine variation uniquely as a chain map. -/
lemma eq_variation_iff (v : mappingCone φ ⟶ L) :
    v = variation hσ ↔
      (∀ i j (h : i + -1 = j), (inl φ).v i j h ≫ v.f j = 0) ∧ inr φ ≫ v = σ - 𝟙 L := by
  refine ⟨?_, fun ⟨hl, hr⟩ => ?_⟩
  · rintro rfl
    rw [variation_def]
    let S := ShortComplex.mk φ (σ - 𝟙 L) (by simp [comp_sub, hσ])
    exact ⟨inl_v_descShortComplex_f S, inr_descShortComplex S⟩
  ext n
  apply ext_from _ (n + 1) n rfl
  · simp [hl, variation_f]
  · simpa [variation_f] using congrArg (fun f => HomologicalComplex.Hom.f f n) hr

/-- On the cone the induced endomorphism differs from the identity by variation
followed by the canonical map. -/
@[reassoc]
lemma variation_inr :
    variation hσ ≫ inr φ = map φ φ (𝟙 K) σ (by simpa using hσ) - 𝟙 _ := by
  ext n
  apply ext_from _ (n + 1) n rfl <;> simp [variation_f, comp_sub, sub_comp]

/-- The identity has zero variation. -/
@[simp]
lemma variation_id (φ : K ⟶ L) : variation (comp_id φ) = 0 := by
  ext n
  simp [variation_f]

/-- The product formula for variation, in diagrammatic order. -/
lemma variation_comp (hτ : φ ≫ τ = φ) :
    variation (show φ ≫ (σ ≫ τ) = φ by rw [← assoc, hσ, hτ]) =
      variation hσ ≫ inr φ ≫ variation hτ + variation hσ + variation hτ := by
  ext n
  apply ext_from _ (n + 1) n rfl
  · simp [variation_f]
  · simp [variation_f, sub_comp, comp_sub]

/-- A square intertwining the two endomorphisms transports variation. -/
@[reassoc]
lemma variation_naturality {τ' : L' ⟶ L'} (hτ' : ψ ≫ τ' = ψ)
    {a : K ⟶ K'} {b : L ⟶ L'} (w : φ ≫ b = a ≫ ψ) (e : σ ≫ b = b ≫ τ') :
    map φ ψ a b w ≫ variation hτ' = variation hσ ≫ b := by
  rw [variation_def, variation_def]
  exact descShortComplex_naturality
    (S₁ := .mk φ (σ - 𝟙 _) (by simp [comp_sub, hσ]))
    (S₂ := .mk ψ (τ' - 𝟙 _) (by simp [comp_sub, hτ']))
    { τ₁ := a, τ₂ := b, τ₃ := b, comm₁₂ := w.symm, comm₂₃ := by simp [sub_comp, comp_sub, e] }

/-- Covariance under pullback followed by an isomorphism of specialization arrows.
For a descent isomorphism the intertwining condition identifies the new operator
with the conjugate of the pulled-back one. -/
lemma inv_comp_map_variation_comp_hom {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive]
    {A B : CochainComplex D ℤ} {χ : A ⟶ B} {ρ : B ⟶ B} (hρ : χ ≫ ρ = χ)
    (a : (F.mapHomologicalComplex (.up ℤ)).obj K ≅ A)
    (b : (F.mapHomologicalComplex (.up ℤ)).obj L ≅ B)
    (w : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ b.hom = a.hom ≫ χ)
    (e : (F.mapHomologicalComplex (.up ℤ)).map σ ≫ b.hom = b.hom ≫ ρ) :
    (mapHomologicalComplexIso φ F ≪≫ mapIso a b w).inv ≫
      (F.mapHomologicalComplex (.up ℤ)).map (variation hσ) ≫ b.hom = variation hρ := by
  rw [Iso.inv_comp_eq, Iso.trans_hom, assoc, mapIso_hom,
    variation_def, variation_def, ← mapHomologicalComplexIso_hom_descShortComplex_assoc]
  congr 1
  exact (descShortComplex_naturality
    (S₁ := (ShortComplex.mk φ (σ - 𝟙 _) (by simp [comp_sub, hσ])).map
      (F.mapHomologicalComplex (.up ℤ)))
    (S₂ := .mk χ (ρ - 𝟙 _) (by simp [comp_sub, hρ]))
    { τ₁ := a.hom, τ₂ := b.hom, τ₃ := b.hom, comm₁₂ := w.symm
      comm₂₃ := by simp [sub_comp, comp_sub, e] }).symm

section

variable {E : Type*} [Category* E] [Abelian E]
  {S : ShortComplex (CochainComplex E ℤ)} {τ : S.X₂ ⟶ S.X₂}

/-- A map from the third term represents variation exactly when it factors the
difference from the identity. This criterion does not require exactness. -/
lemma descShortComplex_comp_eq_variation_iff (hτ : S.f ≫ τ = S.f) (v : S.X₃ ⟶ S.X₂) :
    descShortComplex S ≫ v = variation hτ ↔ S.g ≫ v = τ - 𝟙 _ := by
  rw [eq_variation_iff]
  simp

/-- For an exact sequence ending in an epimorphism, cone variation is the pullback
of the canonical factor through the quotient. -/
@[reassoc]
lemma descShortComplex_comp_desc_eq_variation (hS : S.Exact) [Epi S.g] (hτ : S.f ≫ τ = S.f) :
    descShortComplex S ≫ hS.desc (τ - 𝟙 _) (by simp [comp_sub, hτ]) = variation hτ :=
  (descShortComplex_comp_eq_variation_iff hτ _).2 (hS.g_desc _ _)

end

end CochainComplex.mappingCone
