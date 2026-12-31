/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OperatorCategory.FullSymbol

/-!
# The principal symbol sequence of the full symbol category

Let `M` be a manifold modelled on `ℝⁿ` and let `X`, `Y` be smooth complex vector bundles over `M`.
In the full symbol category (`TauCeti.PseudodifferentialCat.fullSymbol`) the full symbols
`S^m(X, Y) = Ψ^m(X, Y) / Ψ^{-∞}(X, Y)` of order `m` form a submodule of the morphisms from `X` to
`Y` (`TauCeti.PseudodifferentialCat.fullSymbolsOfOrder`). This file studies their principal symbols,
which are smooth positively homogeneous symbols of degree `m` on `T*M \ 0` with values in
`Hom(X, Y)`.

* **The principal symbol sequence.** The principal symbol of operators descends to a linear map
  `σ_m` on `S^m(X, Y)` (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol`). The sequence
  `0 → S^(m - 1)(X, Y) → S^m(X, Y) → S^m_hom(T*M \ 0; Hom(X, Y)) → 0` is exact in the middle
  (`TauCeti.PseudodifferentialCat.exact_inclusion_fullSymbolPrincipalSymbol`) and, on a σ-compact
  manifold, on the right
  (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol_surjective`).
* **Composition.** Principal symbols compose fibrewise
  (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol_comp`), and the principal symbol of an
  identity is the identity of the fibre at every nonzero covector
  (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol_id`).
* **Isomorphisms.** On a σ-compact manifold a full symbol of order `m` is an isomorphism with
  inverse of order `-m` exactly when its principal symbol is bijective at every nonzero covector
  (`TauCeti.PseudodifferentialCat.exists_iso_iff_bijective_fullSymbolPrincipalSymbol`), and the
  principal symbol of the inverse is then the fibrewise inverse
  (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol_inv`).
* **One bundle.** On the endomorphisms of one bundle this is the principal symbol of the full
  symbol algebra
  (`TauCeti.PseudodifferentialCat.sectionClassicalFullSymbolPrincipalSymbol_fullSymbolEndAlgEquiv`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (principal symbols of operators between sections of vector bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

universe u v w

namespace PseudodifferentialCat

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {X Y Z : PseudodifferentialCat.{u, v, w} n M} {m m' : ℝ}

/-! ### The full symbol map on the operators of order `m` -/

/-- The full symbol map `Ψ^m(X, Y) → S^m(X, Y)` on the operators of order `m`. -/
def fullSymbolLinearMap (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    homOfOrder m X Y →ₗ[ℂ] fullSymbolsOfOrder m X Y :=
  ((fullSymbol n M).mapLinearMap ℂ).restrict fun _ hf ↦
    fullSymbol_map_mem_fullSymbolsOfOrder_iff.2 hf

@[simp]
theorem coe_fullSymbolLinearMap_apply (f : homOfOrder m X Y) :
    (fullSymbolLinearMap m X Y f).val = (fullSymbol n M).map f.val :=
  (rfl)

theorem fullSymbolLinearMap_surjective : Function.Surjective (fullSymbolLinearMap m X Y) := by
  rintro ⟨a, ha⟩
  obtain ⟨f, hf, rfl⟩ := mem_fullSymbolsOfOrder_iff.1 ha
  exact ⟨⟨f, hf⟩, Subtype.ext (coe_fullSymbolLinearMap_apply _)⟩

/-- **The full symbol of order `m` vanishes exactly on the operators of order `-∞`.** -/
theorem fullSymbolLinearMap_eq_zero_iff {f : homOfOrder m X Y} :
    fullSymbolLinearMap m X Y f = 0 ↔ f.val ∈ (smoothingIdeal n M).hom X Y := by
  rw [← Submodule.coe_eq_zero, coe_fullSymbolLinearMap_apply,
    MorphismIdeal.quotientFunctor_map_eq_zero_iff]

/-! ### The principal symbol sequence -/

/-- The principal symbol of the morphisms of order `m`, as a linear map on `homOfOrder m X Y`. -/
def homPrincipalSymbol (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    homOfOrder m X Y →ₗ[ℂ]
      sectionHomogeneousCotangentSymbols n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m :=
  sectionClassicalPrincipalSymbolLinearMap n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m ∘ₗ
    (toLinearMapLM X Y).restrict fun f hf ↦ by
      rwa [toLinearMapLM_apply, ← mem_homOfOrder_iff]

@[simp]
theorem coe_homPrincipalSymbol_apply (f : homOfOrder m X Y) :
    (homPrincipalSymbol m X Y f).val = sectionClassicalPrincipalSymbol m f.val.toLinearMap := by
  rw [homPrincipalSymbol, LinearMap.comp_apply, coe_sectionClassicalPrincipalSymbolLinearMap_apply,
    LinearMap.coe_restrict_apply, toLinearMapLM_apply]

/-- **The principal symbol of order `m` vanishes exactly on the operators of order `m - 1`.** -/
theorem homPrincipalSymbol_eq_zero_iff {f : homOfOrder m X Y} :
    homPrincipalSymbol m X Y f = 0 ↔ f.val ∈ homOfOrder (m - 1) X Y := by
  rw [homPrincipalSymbol, LinearMap.comp_apply, ← LinearMap.mem_ker,
    ker_sectionClassicalPrincipalSymbolLinearMap, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.coe_restrict_apply, toLinearMapLM_apply, mem_homOfOrder_iff]

/-- The **principal symbol of a full symbol of order `m`**: the map
`σ_m : S^m(X, Y) → S^m_hom(T*M \ 0; Hom(X, Y))` induced by the principal symbol of the operators of
order `m`. -/
def fullSymbolPrincipalSymbol (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    fullSymbolsOfOrder m X Y →ₗ[ℂ]
      sectionHomogeneousCotangentSymbols n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m :=
  (fullSymbolLinearMap m X Y).liftOfSurjective fullSymbolLinearMap_surjective
    ⟨homPrincipalSymbol m X Y, fun _ hf ↦ homPrincipalSymbol_eq_zero_iff.2 <|
      mem_smoothingIdeal_hom_iff_forall_mem_homOfOrder.1 (fullSymbolLinearMap_eq_zero_iff.1 hf) _⟩

/-- The principal symbol of the full symbol of `f` is the principal symbol of `f`. -/
@[simp]
theorem fullSymbolPrincipalSymbol_fullSymbolLinearMap (f : homOfOrder m X Y) :
    fullSymbolPrincipalSymbol m X Y (fullSymbolLinearMap m X Y f) = homPrincipalSymbol m X Y f :=
  LinearMap.equivOfSurjective_apply _ _

/-- The principal symbol of a full symbol `a` of order `m` is the principal symbol of any operator
of order `m` with full symbol `a`. -/
theorem coe_fullSymbolPrincipalSymbol_eq {a : fullSymbolsOfOrder m X Y} {f : X ⟶ Y}
    (hf : f ∈ homOfOrder m X Y) (hfa : (fullSymbol n M).map f = a.val) :
    (fullSymbolPrincipalSymbol m X Y a).val =
      sectionClassicalPrincipalSymbol m f.toLinearMap := by
  obtain rfl : fullSymbolLinearMap m X Y ⟨f, hf⟩ = a :=
    Subtype.ext ((coe_fullSymbolLinearMap_apply _).trans hfa)
  rw [fullSymbolPrincipalSymbol_fullSymbolLinearMap, coe_homPrincipalSymbol_apply]

/-- **The full symbols of order `m` with vanishing principal symbol are the full symbols of order
`m - 1`.** -/
theorem fullSymbolPrincipalSymbol_eq_zero_iff {a : fullSymbolsOfOrder m X Y} :
    fullSymbolPrincipalSymbol m X Y a = 0 ↔ a.val ∈ fullSymbolsOfOrder (m - 1) X Y := by
  obtain ⟨f, rfl⟩ := fullSymbolLinearMap_surjective a
  rw [fullSymbolPrincipalSymbol_fullSymbolLinearMap, homPrincipalSymbol_eq_zero_iff,
    coe_fullSymbolLinearMap_apply, fullSymbol_map_mem_fullSymbolsOfOrder_iff]

variable (m X Y) in
/-- **The principal symbol sequence is exact in the middle**: the image of the inclusion
`S^(m - 1)(X, Y) → S^m(X, Y)` is the kernel of the principal symbol. -/
theorem exact_inclusion_fullSymbolPrincipalSymbol :
    Function.Exact
      (Submodule.inclusion (fullSymbolsOfOrder_le (X := X) (Y := Y) (m := m)
        (m' := m - 1) 1 (by rw [Nat.cast_one])))
      (fullSymbolPrincipalSymbol m X Y) := fun a ↦ by
  rw [fullSymbolPrincipalSymbol_eq_zero_iff]
  exact ⟨fun ha ↦ ⟨⟨a.val, ha⟩, rfl⟩, fun ⟨b, hb⟩ ↦ hb ▸ b.property⟩

/-- **The principal symbol sequence is exact on the right.** On a σ-compact manifold every smooth
homogeneous symbol of degree `m` with values in `Hom(X, Y)` is the principal symbol of a full symbol
of order `m`. -/
theorem fullSymbolPrincipalSymbol_surjective [SigmaCompactSpace M] :
    Function.Surjective (fullSymbolPrincipalSymbol m X Y) := by
  intro s
  obtain ⟨P, rfl⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective s
  let f : X ⟶ Y :=
    ⟨P.val, sectionClassicalPseudodifferentialOperators_le_realOrderOperators m P.property⟩
  have hf : f ∈ homOfOrder m X Y := mem_homOfOrder_iff.2 P.property
  exact ⟨⟨_, fullSymbol_map_mem_fullSymbolsOfOrder_iff.2 hf⟩, Subtype.ext <|
    (coe_fullSymbolPrincipalSymbol_eq hf rfl).trans
      (coe_sectionClassicalPrincipalSymbolLinearMap_apply P).symm⟩

/-! ### Principal symbols of composites and inverses -/

variable (X) in
/-- The principal symbol of the identity of a bundle in the full symbol category is, at every
nonzero covector, the identity of the fibre. -/
theorem fullSymbolPrincipalSymbol_id (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (fullSymbolPrincipalSymbol 0 X X ⟨𝟙 _, id_mem_fullSymbolsOfOrder X⟩).val x ξ =
      LinearMap.id := by
  rw [coe_fullSymbolPrincipalSymbol_eq (id_mem_homOfOrder X) ((fullSymbol n M).map_id X),
    toLinearMap_id, sectionClassicalPrincipalSymbol_id x hξ]

/-- **The principal symbol of a composite is the fibrewise composite**: for `a ∈ S^m(X, Y)` and
`b ∈ S^m'(Y, Z)`, `σ_{m + m'}(b ∘ a)(x, ξ) = σ_{m'}(b)(x, ξ) ∘ σ_m(a)(x, ξ)`. -/
theorem fullSymbolPrincipalSymbol_comp (a : fullSymbolsOfOrder m X Y)
    (b : fullSymbolsOfOrder m' Y Z) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (fullSymbolPrincipalSymbol (m + m') X Z
      ⟨a.val ≫ b.val, comp_mem_fullSymbolsOfOrder a.property b.property⟩).val x ξ =
        (fullSymbolPrincipalSymbol m' Y Z b).val x ξ ∘ₗ
          (fullSymbolPrincipalSymbol m X Y a).val x ξ := by
  obtain ⟨f, hf, hfa⟩ := mem_fullSymbolsOfOrder_iff.1 a.property
  obtain ⟨g, hg, hgb⟩ := mem_fullSymbolsOfOrder_iff.1 b.property
  rw [coe_fullSymbolPrincipalSymbol_eq hf hfa, coe_fullSymbolPrincipalSymbol_eq hg hgb,
    coe_fullSymbolPrincipalSymbol_eq (comp_mem_homOfOrder hf hg)
      (((fullSymbol n M).map_comp f g).trans (by rw [hfa, hgb])), toLinearMap_comp, add_comm m m']
  exact sectionClassicalPrincipalSymbol_comp (mem_homOfOrder_iff.1 hg) (mem_homOfOrder_iff.1 hf) x ξ

/-- If full symbols `a` of `X → Y` and `b` of `Y → X` of opposite orders compose to the identity of
`X`, then at every nonzero covector the principal symbol of `b` is a left inverse of that of `a`. -/
theorem fullSymbolPrincipalSymbol_comp_eq_id (hm : m + m' = 0) {a : fullSymbolsOfOrder m X Y}
    {b : fullSymbolsOfOrder m' Y X} (hab : a.val ≫ b.val = 𝟙 _) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (fullSymbolPrincipalSymbol m' Y X b).val x ξ ∘ₗ
      (fullSymbolPrincipalSymbol m X Y a).val x ξ = LinearMap.id := by
  have h1 : (fullSymbol n M).map (𝟙 X) = a.val ≫ b.val := ((fullSymbol n M).map_id X).trans hab.symm
  rw [← fullSymbolPrincipalSymbol_comp,
    coe_fullSymbolPrincipalSymbol_eq (hm ▸ id_mem_homOfOrder X) h1, toLinearMap_id, hm,
    sectionClassicalPrincipalSymbol_id x hξ]

/-- **Isomorphisms of full symbols and principal symbols.** On a σ-compact manifold, a full symbol
of order `m` is an isomorphism whose inverse has order `-m` exactly when its principal symbol is
bijective at every nonzero covector. -/
theorem exists_iso_iff_bijective_fullSymbolPrincipalSymbol [SigmaCompactSpace M]
    {a : fullSymbolsOfOrder m X Y} :
    (∃ e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y,
      e.hom = a.val ∧ e.inv ∈ fullSymbolsOfOrder (-m) Y X) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Bijective ((fullSymbolPrincipalSymbol m X Y a).val x ξ) := by
  obtain ⟨f, rfl⟩ := fullSymbolLinearMap_surjective a
  simp only [fullSymbolPrincipalSymbol_fullSymbolLinearMap, coe_homPrincipalSymbol_apply,
    coe_fullSymbolLinearMap_apply]
  rw [← isSectionClassicalElliptic_iff_exists_fullSymbol_iso f.property]
  simp only [isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff]

/-- **The principal symbol of the inverse is the fibrewise inverse.** If an isomorphism `e` in the
full symbol category has order `m` and its inverse has order `-m`, then
`σ_{-m}(e⁻¹)(x, ξ) = σ_m(e)(x, ξ)⁻¹`. -/
theorem fullSymbolPrincipalSymbol_inv {e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y}
    (he : e.hom ∈ fullSymbolsOfOrder m X Y) (he' : e.inv ∈ fullSymbolsOfOrder (-m) Y X) :
    (fullSymbolPrincipalSymbol (-m) Y X ⟨e.inv, he'⟩).val =
      sectionSymbolInverse (fullSymbolPrincipalSymbol m X Y ⟨e.hom, he⟩).val := by
  have h₁ := fullSymbolPrincipalSymbol_comp_eq_id (add_neg_cancel m) (a := ⟨_, he⟩)
    (b := ⟨_, he'⟩) e.hom_inv_id
  have h₂ := fullSymbolPrincipalSymbol_comp_eq_id (neg_add_cancel m) (a := ⟨_, he'⟩)
    (b := ⟨_, he⟩) e.inv_hom_id
  ext x ξ : 2
  by_cases hξ : ξ = 0
  · subst hξ
    rw [sectionSymbolInverse_zero_covector]
    exact apply_zero_of_mem_sectionHomogeneousCotangentSymbols (Subtype.property _) x
  · have hb : Function.Bijective ((fullSymbolPrincipalSymbol m X Y ⟨e.hom, he⟩).val x ξ) :=
      Function.bijective_iff_has_inverse.2 ⟨_, LinearMap.congr_fun (h₁ x hξ),
        LinearMap.congr_fun (h₂ x hξ)⟩
    rw [← LinearMap.comp_id ((fullSymbolPrincipalSymbol (-m) Y X ⟨e.inv, he'⟩).val x ξ),
      ← self_comp_sectionSymbolInverse hξ hb, ← LinearMap.comp_assoc, h₁ x hξ, LinearMap.id_comp]

/-! ### The endomorphisms of one bundle -/

/-- **The identification with the full symbol algebra preserves principal symbols.** The principal
symbol of an endomorphism of a bundle of order `m` in the full symbol category is that of the
corresponding element of the full symbol algebra. -/
@[simp]
theorem sectionClassicalFullSymbolPrincipalSymbol_fullSymbolEndAlgEquiv
    {a : End ((fullSymbol n M).obj X)} (ha : fullSymbolEndAlgEquiv X a ∈
      sectionClassicalFullSymbolsOfOrder n M X.ModelFiber X.Fiber m) :
    sectionClassicalFullSymbolPrincipalSymbol n M X.ModelFiber X.Fiber m
      ⟨fullSymbolEndAlgEquiv X a, ha⟩ = fullSymbolPrincipalSymbol m X X
        ⟨a.asHom, fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolsOfOrder_iff.1 ha⟩ := by
  obtain ⟨f, hf, hfa⟩ := mem_fullSymbolsOfOrder_iff.1
    (fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolsOfOrder_iff.1 ha)
  obtain rfl : End.of ((fullSymbol n M).map f) = a := End.ext hfa
  refine Subtype.ext (Eq.trans ?_ (coe_fullSymbolPrincipalSymbol_eq hf rfl).symm)
  rw [← coe_sectionClassicalPrincipalSymbolLinearMap_apply
      ⟨f.toLinearMap, mem_homOfOrder_iff.1 hf⟩,
    ← sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap]
  refine congrArg (fun b ↦ (sectionClassicalFullSymbolPrincipalSymbol _ _ _ _ m b).val)
    (Subtype.ext ?_)
  rw [coe_sectionClassicalFullSymbolLinearMap_apply]
  exact (fullSymbolEndAlgEquiv_of_map f).trans
    (congrArg _ (Subtype.ext (coe_endAlgEquiv_apply _)))

end PseudodifferentialCat

end TauCeti
