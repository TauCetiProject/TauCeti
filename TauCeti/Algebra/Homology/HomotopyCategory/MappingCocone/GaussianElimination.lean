/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Gaussian elimination for mapping cones

Let `f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂` be a morphism of cochain complexes whose component `K₁ ⟶ L₂` is an
isomorphism `e`. Writing `f` as the matrix `(a, b) ↦ (f₁₁ a + f₂₁ b, e a + f₂₂ b)`, the mapping
cone of `f` contracts onto the mapping cone of the *Schur complement*
`g = f₂₁ - f₂₂ ≫ e⁻¹ ≫ f₁₁ : K₂ ⟶ L₁`, by a special contraction (`TauCeti.SpecialContraction`,
a strong deformation retraction) whose inclusion and projection are maps of mapping cones induced
by commutative squares:

* the projection `mappingCone f ⟶ mappingCone g` is induced by the projection `K₁ ⊞ K₂ ⟶ K₂` and
  by `(x, y) ↦ x - f₁₁ e⁻¹ y : L₁ ⊞ L₂ ⟶ L₁`;
* the inclusion `mappingCone g ⟶ mappingCone f` is induced by `b ↦ (-e⁻¹ f₂₂ b, b) : K₂ ⟶ K₁ ⊞ K₂`
  and by the inclusion `L₁ ⟶ L₁ ⊞ L₂`;
* the contracting homotopy sends the `L₁ ⊞ L₂`-summand of the cone to its `K₁ ⊞ K₂`-summand by
  `(x, y) ↦ (e⁻¹ y, 0)`.

Shifting by `-1` gives a homotopy equivalence of mapping cocones, compatible with their
projections. This is the mapping cone form of the Gaussian elimination lemma for complexes.

The main instance is the morphism `(a, b) ↦ (u a, e a - s b) : A ⊞ F ⟶ A' ⊞ B` with `e : A ≅ B`,
whose Schur complement is `s ≫ e⁻¹ ≫ u : F ⟶ A'`. Its second component imposes the relation
`e a = s b`, and eliminating `a` shows that its fibre is homotopy equivalent to the single fibre
of `s ≫ e⁻¹ ≫ u` (`CochainComplex.mappingCocone.biprodLiftHomotopyEquiv`). Besser's rigid
syntomic complex of weight `r` is the fibre of a morphism of this shape, with `A` the rigid
cohomology of the special fibre over `K₀`, `u = 1 - p^(-r) φ`, `e` the scalar extension from `K₀`
to `K`, `F` the `r`-th Hodge step of de Rham cohomology of the generic fibre and `s` the
specialization map `sp_r`. When `K = K₀`, `e` is an isomorphism, and the complex becomes the single
fibre of `(1 - p^(-r) φ) ∘ e⁻¹ ∘ sp_r`, with `sp_r` retained as a map (Besser, Remark 8.7).

## Main definitions

* `CochainComplex.mappingCone.gaussianEliminationContraction`: the special contraction of
  `mappingCone f` onto `mappingCone g`, with homotopy
  `CochainComplex.mappingCone.gaussianEliminationHomotopy`.
* `CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv`: the homotopy equivalence
  `mappingCocone f ≃ mappingCocone g`.
* `CochainComplex.mappingCocone.biprodLiftHomotopyEquiv`: the homotopy equivalence between the
  fibre of `(a, b) ↦ (u a, e a - s b)` and the fibre of `s ≫ e⁻¹ ≫ u`.

## Main results

* `CochainComplex.mappingCone.δ_gaussianEliminationHomotopy`: the differential of the contracting
  homotopy is the identity minus the projection onto `mappingCone g` followed by the inclusion.
* `CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv_inv_hom_id`: the homotopy
  inverse is a section of the equivalence on the nose.
* `CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv_hom_comp_fst`,
  `CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv_inv_comp_fst`: compatibility
  with the projections to `K₁ ⊞ K₂` and to `K₂`.
* `CochainComplex.mappingCocone.biprodLiftHomotopyEquiv_hom_comp_fst`,
  `CochainComplex.mappingCocone.biprodLiftHomotopyEquiv_inv_comp_fst`: the same for the fibre of
  `(a, b) ↦ (u a, e a - s b)`, whose homotopy inverse is `b ↦ (e⁻¹ s b, b)` on the first
  component.

## References

* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  Lemma 4.2 (Gaussian elimination).
* A. Besser, *Syntomic regulators and p-adic integration I: rigid syntomic regulators*, Israel J.
  Math. 120 (2000), Definition 6.1, Proposition 6.3 and Remark 8.7.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

open HomComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

section

variable {K₁ K₂ L₁ L₂ : CochainComplex C ℤ} (f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂) (e : K₁ ≅ L₂)
  (he : biprod.inl ≫ f ≫ biprod.snd = e.hom) (g : K₂ ⟶ L₁)
  (hg : biprod.inr ≫ f ≫ biprod.fst -
    biprod.inr ≫ f ≫ biprod.snd ≫ e.inv ≫ biprod.inl ≫ f ≫ biprod.fst = g)

namespace mappingCone

include he in
private lemma gaussianElimination_inl_snd_inv {Z : CochainComplex C ℤ} (h : K₁ ⟶ Z) :
    biprod.inl ≫ f ≫ biprod.snd ≫ e.inv ≫ h = h := by
  rw [reassoc_of% he, e.hom_inv_id_assoc]

include he hg in
/-- The square from `f` to its Schur complement `g` with vertical maps the projection
`K₁ ⊞ K₂ ⟶ K₂` and `(x, y) ↦ x - f₁₁ e⁻¹ y : L₁ ⊞ L₂ ⟶ L₁` commutes. -/
lemma gaussianElimination_comm_hom :
    f ≫ biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)) = biprod.snd ≫ g := by
  apply biprod.hom_ext'
  · simp [biprod.desc_eq, gaussianElimination_inl_snd_inv f e he]
  · simp [biprod.desc_eq, ← hg, sub_eq_add_neg]

include he hg in
/-- The square from the Schur complement `g` to `f` with vertical maps
`b ↦ (-e⁻¹ f₂₂ b, b) : K₂ ⟶ K₁ ⊞ K₂` and the inclusion `L₁ ⟶ L₁ ⊞ L₂` commutes. -/
lemma gaussianElimination_comm_inv :
    g ≫ biprod.inl = biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂) ≫ f := by
  apply biprod.hom_ext
  · simp [biprod.lift_eq, ← hg, sub_eq_add_neg, add_comm]
  · simp [biprod.lift_eq, he]

include he in
/-- The decomposition of the identity of `K₁ ⊞ K₂` used by the contracting homotopy of
`gaussianEliminationContraction`. -/
private lemma gaussianElimination_id_source :
    f ≫ biprod.snd ≫ e.inv ≫ biprod.inl +
        biprod.snd ≫ biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂) =
      𝟙 (K₁ ⊞ K₂) := by
  apply biprod.hom_ext'
  · simp [biprod.lift_eq, gaussianElimination_inl_snd_inv f e he]
  · simp [biprod.lift_eq]

include he in
/-- The decomposition of the identity of `L₁ ⊞ L₂` used by the contracting homotopy of
`gaussianEliminationContraction`. -/
private lemma gaussianElimination_id_target :
    biprod.snd ≫ e.inv ≫ biprod.inl ≫ f +
        biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)) ≫ biprod.inl =
      𝟙 (L₁ ⊞ L₂) := by
  apply biprod.hom_ext'
  · simp
  · apply biprod.hom_ext
    · simp
    · simp [he]

/-- The contracting homotopy of `gaussianEliminationContraction`: it sends the `L₁ ⊞ L₂`-summand of
`mappingCone f` to its `K₁ ⊞ K₂`-summand by `(x, y) ↦ (e⁻¹ y, 0)`, and vanishes on the
`K₁ ⊞ K₂`-summand. -/
noncomputable def gaussianEliminationHomotopy : Cochain (mappingCone f) (mappingCone f) (-1) :=
  descCochain f (0 : Cochain _ _ (-2))
    ((Cochain.ofHom (biprod.snd ≫ e.inv ≫ biprod.inl)).comp (inl f) (zero_add _)) (by lia)

/-- `gaussianEliminationHomotopy` vanishes on the `K₁ ⊞ K₂`-summand of `mappingCone f`. -/
@[simp]
lemma inl_gaussianEliminationHomotopy :
    (inl f).comp (gaussianEliminationHomotopy f e) (show (-1 : ℤ) + -1 = -2 by lia) = 0 :=
  inl_descCochain ..

/-- `gaussianEliminationHomotopy` sends the `L₁ ⊞ L₂`-summand of `mappingCone f` to its
`K₁ ⊞ K₂`-summand by `(x, y) ↦ (e⁻¹ y, 0)`. -/
@[simp]
lemma inr_gaussianEliminationHomotopy :
    (Cochain.ofHom (inr f)).comp (gaussianEliminationHomotopy f e) (zero_add _) =
      (Cochain.ofHom (biprod.snd ≫ e.inv ≫ biprod.inl)).comp (inl f) (zero_add _) :=
  inr_descCochain ..

/-- The componentwise form of `inl_gaussianEliminationHomotopy`. -/
@[reassoc (attr := simp)]
lemma inl_v_gaussianEliminationHomotopy_v (p₁ p₂ p₃ : ℤ) (h₁₂ : p₁ + (-1) = p₂)
    (h₂₃ : p₂ + (-1) = p₃) :
    (inl f).v p₁ p₂ h₁₂ ≫ (gaussianEliminationHomotopy f e).v p₂ p₃ h₂₃ = 0 := by
  rw [gaussianEliminationHomotopy, inl_v_descCochain_v, Cochain.zero_v]

/-- The componentwise form of `inr_gaussianEliminationHomotopy`. -/
@[reassoc (attr := simp)]
lemma inr_f_gaussianEliminationHomotopy_v (p₁ p₂ : ℤ) (h₁₂ : p₁ + (-1) = p₂) :
    (inr f).f p₁ ≫ (gaussianEliminationHomotopy f e).v p₁ p₂ h₁₂ =
      (biprod.snd ≫ e.inv ≫ biprod.inl : L₁ ⊞ L₂ ⟶ K₁ ⊞ K₂).f p₁ ≫ (inl f).v p₁ p₂ h₁₂ := by
  rw [gaussianEliminationHomotopy, inr_f_descCochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v]

/-- `gaussianEliminationHomotopy` is a contracting homotopy: its differential is the identity of
`mappingCone f` minus the projection onto `mappingCone g` followed by the inclusion back. -/
lemma δ_gaussianEliminationHomotopy :
    δ (-1) 0 (gaussianEliminationHomotopy f e) = Cochain.ofHom (𝟙 _ -
      map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
        (gaussianElimination_comm_hom f e he g hg) ≫
      map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
        (gaussianElimination_comm_inv f e he g hg)) := by
  rw [ext_cochain_from_iff f (-1) 0 (neg_add_cancel 1), ← map_comp, gaussianEliminationHomotopy,
    δ_descCochain _ _ _ _ _ (neg_add_cancel 1)]
  constructor
  · simp only [δ_zero, Int.negOnePow_zero, Cochain.ofHom_comp,
      Cochain.comp_assoc_of_first_is_zero_cochain, one_smul, zero_add, δ_ofHom_comp, δ_inl,
      Cochain.comp_add, inl_fst_assoc, inl_snd_assoc, add_zero, Cochain.ofHom_sub,
      Cochain.comp_sub, Cochain.comp_id]
    rw [eq_sub_iff_add_eq]
    simp only [map, inl_desc, ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
      ← Cochain.add_comp, ← Cochain.ofHom_add, Category.assoc,
      gaussianElimination_id_source f e he, Cochain.id_comp]
  · simp only [δ_zero, Int.negOnePow_zero, one_smul, zero_add, δ_ofHom_comp, δ_inl,
      Cochain.comp_add, inr_fst_assoc, inr_snd_assoc, ← Cochain.ofHom_comp]
    congr 1
    rw [Preadditive.comp_sub, Category.comp_id, map, inr_desc, eq_sub_iff_add_eq]
    conv_rhs => rw [← Category.id_comp (inr f), ← gaussianElimination_id_target f e he]
    simp only [Preadditive.add_comp, Category.assoc]

/-- **Gaussian elimination for mapping cones.** If the component `K₁ ⟶ L₂` of
`f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂` is an isomorphism `e`, then `mappingCone f` contracts onto the mapping
cone of the Schur complement `g = f₂₁ - f₂₂ ≫ e⁻¹ ≫ f₁₁ : K₂ ⟶ L₁`, by a special contraction
(a strong deformation retraction). Its inclusion is induced by `b ↦ (-e⁻¹ f₂₂ b, b)` and the
inclusion `L₁ ⟶ L₁ ⊞ L₂`, its projection by the projection `K₁ ⊞ K₂ ⟶ K₂` and
`(x, y) ↦ x - f₁₁ e⁻¹ y`, and its homotopy is `gaussianEliminationHomotopy`. -/
noncomputable def gaussianEliminationContraction :
    TauCeti.SpecialContraction (mappingCone f) (mappingCone g) where
  incl := map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
    (gaussianElimination_comm_inv f e he g hg)
  proj := map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
    (gaussianElimination_comm_hom f e he g hg)
  homotopy := gaussianEliminationHomotopy f e
  incl_comp_proj := by rw [← map_comp]; simp [map_id]
  δ_homotopy := δ_gaussianEliminationHomotopy f e he g hg
  incl_comp_homotopy := by
    ext p q hpq
    simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v]
    apply ext_from g (p + 1) p rfl
    · simp
    · simp
  homotopy_comp_proj := by
    ext p q hpq
    simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v]
    apply ext_from f (p + 1) p rfl
    · simp
    · simp
  homotopy_comp_homotopy := by
    ext p q hpq
    simp only [Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by lia) p (p + -1) q rfl (by lia),
      Cochain.zero_v]
    apply ext_from f (p + 1) p rfl
    · simp
    · simp
@[simp]
lemma gaussianEliminationContraction_incl :
    (gaussianEliminationContraction f e he g hg).incl =
      map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
        (gaussianElimination_comm_inv f e he g hg) :=
  (rfl)

@[simp]
lemma gaussianEliminationContraction_proj :
    (gaussianEliminationContraction f e he g hg).proj =
      map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
        (gaussianElimination_comm_hom f e he g hg) :=
  (rfl)

@[simp]
lemma gaussianEliminationContraction_homotopy :
    (gaussianEliminationContraction f e he g hg).homotopy = gaussianEliminationHomotopy f e :=
  (rfl)

end mappingCone

namespace mappingCocone

/-- **Gaussian elimination for mapping cocones.** If the component `K₁ ⟶ L₂` of
`f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂` is an isomorphism `e`, then the mapping cocone of `f` is homotopy
equivalent to the mapping cocone of the Schur complement `g = f₂₁ - f₂₂ ≫ e⁻¹ ≫ f₁₁ : K₂ ⟶ L₁`.
Its map to `mappingCocone g` is the shift by `-1` of the projection of
`CochainComplex.mappingCone.gaussianEliminationContraction`, and its homotopy inverse is the shift
of the inclusion. -/
noncomputable def gaussianEliminationHomotopyEquiv :
    HomotopyEquiv (mappingCocone f) (mappingCocone g) :=
  ((mappingCone.gaussianEliminationContraction f e he g hg).homotopyEquiv.shift (-1)).symm

/-- The map `mappingCocone f ⟶ mappingCocone g` of `gaussianEliminationHomotopyEquiv` is the
shifted projection of `CochainComplex.mappingCone.gaussianEliminationContraction`. -/
lemma gaussianEliminationHomotopyEquiv_hom :
    (gaussianEliminationHomotopyEquiv f e he g hg).hom =
      (mappingCone.map f g biprod.snd
        (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
        (mappingCone.gaussianElimination_comm_hom f e he g hg))⟦(-1 : ℤ)⟧' := by
  rw [gaussianEliminationHomotopyEquiv, HomotopyEquiv.symm_hom, HomotopyEquiv.shift_inv,
    TauCeti.Contraction.homotopyEquiv_inv, mappingCone.gaussianEliminationContraction_proj]

/-- The homotopy inverse `mappingCocone g ⟶ mappingCocone f` of
`gaussianEliminationHomotopyEquiv` is the shifted inclusion of
`CochainComplex.mappingCone.gaussianEliminationContraction`. -/
lemma gaussianEliminationHomotopyEquiv_inv :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv =
      (mappingCone.map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂))
        biprod.inl (mappingCone.gaussianElimination_comm_inv f e he g hg))⟦(-1 : ℤ)⟧' := by
  rw [gaussianEliminationHomotopyEquiv, HomotopyEquiv.symm_inv, HomotopyEquiv.shift_hom,
    TauCeti.Contraction.homotopyEquiv_hom, mappingCone.gaussianEliminationContraction_incl]

/-- The homotopy inverse of `gaussianEliminationHomotopyEquiv` is a section of it on the nose. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_inv_hom_id :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv ≫
      (gaussianEliminationHomotopyEquiv f e he g hg).hom = 𝟙 _ := by
  have h := congrArg (fun φ ↦ φ⟦(-1 : ℤ)⟧')
    (mappingCone.gaussianEliminationContraction f e he g hg).incl_comp_proj
  rw [Functor.map_comp, CategoryTheory.Functor.map_id,
    mappingCone.gaussianEliminationContraction_incl,
    mappingCone.gaussianEliminationContraction_proj] at h
  rw [gaussianEliminationHomotopyEquiv_hom, gaussianEliminationHomotopyEquiv_inv]
  -- `h` is stated for `(mappingCone g)⟦-1⟧`, which is `mappingCocone g` by definition.
  exact h

/-- The equivalence `mappingCocone f ⟶ mappingCocone g` is compatible with the projections to
`K₁ ⊞ K₂` and `K₂`: on the first component it is the projection `K₁ ⊞ K₂ ⟶ K₂`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_hom_comp_fst :
    (gaussianEliminationHomotopyEquiv f e he g hg).hom ≫ fst g = fst f ≫ biprod.snd := by
  rw [gaussianEliminationHomotopyEquiv_hom]
  exact shiftFunctor_map_mappingCone_map_comp_fst _ _ _ _ _

/-- The homotopy inverse `mappingCocone g ⟶ mappingCocone f` is compatible with the projections
to `K₂` and `K₁ ⊞ K₂`: on the first component it is `b ↦ (-e⁻¹ f₂₂ b, b)`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_inv_comp_fst :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv ≫ fst f =
      fst g ≫ biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂) := by
  rw [gaussianEliminationHomotopyEquiv_inv]
  exact shiftFunctor_map_mappingCone_map_comp_fst _ _ _ _ _

/-- On the second component, the equivalence `mappingCocone f ⟶ mappingCocone g` is
`(x, y) ↦ x - f₁₁ e⁻¹ y`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_hom_f_snd_v (p : ℤ) :
    (gaussianEliminationHomotopyEquiv f e he g hg).hom.f p ≫ (snd g).v p (p + -1) rfl =
      (snd f).v p (p + -1) rfl ≫
        (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst))).f (p + -1) := by
  rw [gaussianEliminationHomotopyEquiv_hom]
  exact shiftFunctor_map_mappingCone_map_f_snd_v _ _ _ _ _ p

/-- On the second component, the homotopy inverse `mappingCocone g ⟶ mappingCocone f` is the
inclusion `L₁ ⟶ L₁ ⊞ L₂`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_inv_f_snd_v (p : ℤ) :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv.f p ≫ (snd f).v p (p + -1) rfl =
      (snd g).v p (p + -1) rfl ≫ (biprod.inl : L₁ ⟶ L₁ ⊞ L₂).f (p + -1) := by
  rw [gaussianEliminationHomotopyEquiv_inv]
  exact shiftFunctor_map_mappingCone_map_f_snd_v _ _ _ _ _ p

end mappingCocone

end

namespace mappingCocone

variable {A A' B F : CochainComplex C ℤ} (u : A ⟶ A') (e : A ≅ B) (s : F ⟶ B)

/-- The fibre of `(a, b) ↦ (u a, e a - s b) : A ⊞ F ⟶ A' ⊞ B`, where `e : A ≅ B`, is homotopy
equivalent to the fibre of `s ≫ e⁻¹ ≫ u : F ⟶ A'`: the second component of the first morphism
imposes the relation `e a = s b`, which eliminates `a`. This is the case of
`gaussianEliminationHomotopyEquiv` whose Schur complement is `s ≫ e⁻¹ ≫ u`. -/
noncomputable def biprodLiftHomotopyEquiv :
    HomotopyEquiv (mappingCocone (biprod.lift (biprod.fst ≫ u) (biprod.fst ≫ e.hom -
      biprod.snd ≫ s))) (mappingCocone (s ≫ e.inv ≫ u)) :=
  gaussianEliminationHomotopyEquiv _ e (by simp) _ (by simp)

/-- The homotopy inverse of `biprodLiftHomotopyEquiv` is a section of it on the nose. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_inv_hom_id :
    (biprodLiftHomotopyEquiv u e s).inv ≫ (biprodLiftHomotopyEquiv u e s).hom = 𝟙 _ :=
  gaussianEliminationHomotopyEquiv_inv_hom_id ..

/-- On the first component, the equivalence `biprodLiftHomotopyEquiv` is the projection
`A ⊞ F ⟶ F`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_hom_comp_fst :
    (biprodLiftHomotopyEquiv u e s).hom ≫ fst (s ≫ e.inv ≫ u) = fst _ ≫ biprod.snd :=
  gaussianEliminationHomotopyEquiv_hom_comp_fst ..

/-- On the first component, the homotopy inverse of `biprodLiftHomotopyEquiv` is
`b ↦ (e⁻¹ s b, b) : F ⟶ A ⊞ F`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_inv_comp_fst :
    (biprodLiftHomotopyEquiv u e s).inv ≫ fst _ =
      fst (s ≫ e.inv ≫ u) ≫ biprod.lift (s ≫ e.inv) (𝟙 F) := by
  simp [biprodLiftHomotopyEquiv]

/-- On the second component, the equivalence `biprodLiftHomotopyEquiv` is
`(x, y) ↦ x - u e⁻¹ y : A' ⊞ B ⟶ A'`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_hom_f_snd_v (p : ℤ) :
    (biprodLiftHomotopyEquiv u e s).hom.f p ≫ (snd (s ≫ e.inv ≫ u)).v p (p + -1) rfl =
      (snd _).v p (p + -1) rfl ≫ (biprod.desc (𝟙 A') (-(e.inv ≫ u))).f (p + -1) := by
  simp [biprodLiftHomotopyEquiv]

/-- On the second component, the homotopy inverse of `biprodLiftHomotopyEquiv` is the inclusion
`A' ⟶ A' ⊞ B`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_inv_f_snd_v (p : ℤ) :
    (biprodLiftHomotopyEquiv u e s).inv.f p ≫ (snd _).v p (p + -1) rfl =
      (snd (s ≫ e.inv ≫ u)).v p (p + -1) rfl ≫ (biprod.inl : A' ⟶ A' ⊞ B).f (p + -1) :=
  gaussianEliminationHomotopyEquiv_inv_f_snd_v ..

end mappingCocone

end CochainComplex
