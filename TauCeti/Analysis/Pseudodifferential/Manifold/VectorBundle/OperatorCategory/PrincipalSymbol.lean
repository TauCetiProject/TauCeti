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

Let `M` be a manifold modelled on `ℝⁿ`. In the full symbol category of `M`, the morphisms between
two smooth complex vector bundles `X` and `Y` are the classical pseudodifferential operators modulo
order `-∞`, and those of real order `m` form the submodule `S^m(X, Y) = Ψ^m(X, Y) / Ψ^{-∞}(X, Y)`
(`TauCeti.PseudodifferentialCat.fullSymbolsOfOrder`). This file studies the principal symbols of
these morphisms.

* **The principal symbol sequence.** The principal symbol of operators descends to a linear map
  `σ_m` from `S^m(X, Y)` to the smooth homogeneous symbols of degree `m` with values in `Hom(X, Y)`
  (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol`). On a σ-compact manifold

  `0 → S^(m - 1)(X, Y) → S^m(X, Y) → S^m_hom(T*M \ 0; Hom(X, Y)) → 0`

  is exact (`TauCeti.PseudodifferentialCat.exact_inclusion_fullSymbolPrincipalSymbol`,
  `TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol_surjective`).
* **Functoriality.** The principal symbol sends composition of full symbols to composition of maps
  between the fibres, and identities to identities at nonzero covectors.
* **Isomorphisms.** On a σ-compact manifold, a full symbol of order `m` is an isomorphism with
  inverse of order `-m` exactly when its principal symbol is bijective at every nonzero covector
  (`TauCeti.PseudodifferentialCat.exists_iso_iff_bijective_fullSymbolPrincipalSymbol`; the
  principal symbol of such an isomorphism is bijective on any manifold,
  `TauCeti.PseudodifferentialCat.bijective_fullSymbolPrincipalSymbol_of_iso`), and every
  smooth homogeneous symbol with this property is the principal symbol of such an isomorphism. The
  principal symbol of the inverse is the fibrewise inverse
  (`TauCeti.PseudodifferentialCat.fullSymbolPrincipalSymbol_inv`). The condition on the order
  of the inverse cannot be dropped: for an operator `D` of order `1` on `X`, the operator
  `[[1, D], [0, 1]]` of order `1` on `X ⊕ X` has the inverse `[[1, -D], [0, 1]]`, but its principal
  symbol of order `1` is nilpotent.
* **One bundle.** For `X = Y` this is the principal symbol of the full symbol algebra
  (`TauCeti.PseudodifferentialCat.sectionClassicalFullSymbolPrincipalSymbol_fullSymbolEndAlgEquiv`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the filtered
  algebra of pseudodifferential operators on a manifold and its principal symbol sequence).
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
  {X Y Z : PseudodifferentialCat.{u, v, w} n M} {m m' k : ℝ}

/-! ### The principal symbol of a full symbol -/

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
  rw [← Submodule.coe_eq_zero, coe_homPrincipalSymbol_apply, mem_homOfOrder_iff,
    ← sectionClassicalPrincipalSymbol_eq_zero_iff (mem_homOfOrder_iff.1 f.property)]
  simp only [funext_iff, Pi.zero_apply]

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

/-- The principal symbol of the full symbol of an operator `f` is the principal symbol of `f`. -/
@[simp]
theorem fullSymbolPrincipalSymbol_map {f : X ⟶ Y}
    (hf : (fullSymbol n M).map f ∈ fullSymbolsOfOrder m X Y) :
    fullSymbolPrincipalSymbol m X Y ⟨(fullSymbol n M).map f, hf⟩ =
      sectionClassicalPrincipalSymbolLinearMap n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m
        ⟨f.toLinearMap, mem_homOfOrder_iff.1 (fullSymbol_map_mem_fullSymbolsOfOrder_iff.1 hf)⟩ :=
  Subtype.ext <| by
    rw [coe_sectionClassicalPrincipalSymbolLinearMap_apply,
      coe_fullSymbolPrincipalSymbol_eq (fullSymbol_map_mem_fullSymbolsOfOrder_iff.1 hf) rfl]

/-- The principal symbol of a full symbol vanishes at the zero covector. -/
@[simp]
theorem fullSymbolPrincipalSymbol_zero_covector (a : fullSymbolsOfOrder m X Y) (x : M) :
    (fullSymbolPrincipalSymbol m X Y a).val x 0 = 0 := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨f, -, rfl⟩ := mem_fullSymbolsOfOrder_iff.1 ha
  simp

/-! ### The principal symbol sequence -/

/-- **The principal symbol vanishes exactly on the full symbols of order `m - 1`.** -/
theorem fullSymbolPrincipalSymbol_eq_zero_iff {a : fullSymbolsOfOrder m X Y} :
    fullSymbolPrincipalSymbol m X Y a = 0 ↔ a.val ∈ fullSymbolsOfOrder (m - 1) X Y := by
  obtain ⟨f, rfl⟩ := fullSymbolLinearMap_surjective a
  rw [fullSymbolPrincipalSymbol_fullSymbolLinearMap, homPrincipalSymbol_eq_zero_iff,
    coe_fullSymbolLinearMap_apply, fullSymbol_map_mem_fullSymbolsOfOrder_iff]

/-- **Exactness in the middle** of the principal symbol sequence
`0 → S^(m - 1)(X, Y) → S^m(X, Y) → S^m_hom(T*M \ 0; Hom(X, Y)) → 0`. -/
theorem exact_inclusion_fullSymbolPrincipalSymbol :
    Function.Exact
      (Submodule.inclusion (fullSymbolsOfOrder_le (m' := m - 1) (m := m) 1
        (by rw [Nat.cast_one])))
      (fullSymbolPrincipalSymbol m X Y) := fun a ↦ by
  rw [fullSymbolPrincipalSymbol_eq_zero_iff]
  exact ⟨fun ha ↦ ⟨⟨a, ha⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.property⟩

/-- **Exactness on the right.** On a σ-compact manifold every smooth homogeneous symbol of degree
`m` with values in `Hom(X, Y)` is the principal symbol of a full symbol of order `m`. -/
theorem fullSymbolPrincipalSymbol_surjective [SigmaCompactSpace M] :
    Function.Surjective (fullSymbolPrincipalSymbol m X Y) := by
  intro s
  obtain ⟨P, rfl⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective s
  let f : X ⟶ Y :=
    ⟨P, sectionClassicalPseudodifferentialOperators_le_realOrderOperators _ P.property⟩
  exact ⟨_, fullSymbolPrincipalSymbol_map (f := f)
    (fullSymbol_map_mem_fullSymbolsOfOrder_iff.2 (mem_homOfOrder_iff.2 P.property))⟩

/-! ### Functoriality -/

variable (X) in
/-- **The principal symbol of an identity** at a nonzero covector is the identity of the fibre. -/
@[simp]
theorem fullSymbolPrincipalSymbol_id (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (fullSymbolPrincipalSymbol 0 X X ⟨𝟙 _, id_mem_fullSymbolsOfOrder X⟩).val x ξ =
      LinearMap.id := by
  have h : (⟨𝟙 _, id_mem_fullSymbolsOfOrder X⟩ : fullSymbolsOfOrder 0 X X) =
      ⟨(fullSymbol n M).map (𝟙 X),
        fullSymbol_map_mem_fullSymbolsOfOrder_iff.2 (id_mem_homOfOrder X)⟩ :=
    Subtype.ext ((fullSymbol n M).map_id X).symm
  rw [h, fullSymbolPrincipalSymbol_map]
  simp [hξ]

/-- **The principal symbol is multiplicative**: for full symbols `a : X ⟶ Y` of order `m` and
`b : Y ⟶ Z` of order `m'`, `σ_{m + m'}(a ≫ b)(x, ξ) = σ_{m'}(b)(x, ξ) ∘ σ_m(a)(x, ξ)`. The order
of the composition is a variable `k = m + m'`. -/
@[simp]
theorem fullSymbolPrincipalSymbol_comp (a : fullSymbolsOfOrder m X Y)
    (b : fullSymbolsOfOrder m' Y Z) (hk : m + m' = k) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (fullSymbolPrincipalSymbol k X Z
      ⟨a.val ≫ b.val, hk ▸ comp_mem_fullSymbolsOfOrder a.property b.property⟩).val x ξ =
        (fullSymbolPrincipalSymbol m' Y Z b).val x ξ ∘ₗ
          (fullSymbolPrincipalSymbol m X Y a).val x ξ := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨_, hb⟩ := b
  obtain ⟨f, hf, rfl⟩ := mem_fullSymbolsOfOrder_iff.1 ha
  obtain ⟨g, hg, rfl⟩ := mem_fullSymbolsOfOrder_iff.1 hb
  obtain rfl : m' + m = k := (add_comm m' m).trans hk
  simp only [← Functor.map_comp, fullSymbolPrincipalSymbol_map, toLinearMap_comp,
    coe_sectionClassicalPrincipalSymbolLinearMap_apply]
  exact sectionClassicalPrincipalSymbol_comp (mem_homOfOrder_iff.1 hg) (mem_homOfOrder_iff.1 hf) x ξ

/-! ### Isomorphisms and elliptic symbols -/

/-- **The principal symbol of a one-sided inverse.** If a full symbol `a : X ⟶ Y` of order `m` and a
full symbol `b : Y ⟶ X` of the opposite order `m'` satisfy `a ≫ b = 𝟙`, then at every nonzero
covector the principal symbol of `b` is a left inverse of the principal symbol of `a`. -/
theorem fullSymbolPrincipalSymbol_comp_eq_id (a : fullSymbolsOfOrder m X Y)
    (b : fullSymbolsOfOrder m' Y X) (hm : m + m' = 0) (hab : a.val ≫ b.val = 𝟙 _) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (fullSymbolPrincipalSymbol m' Y X b).val x ξ ∘ₗ
      (fullSymbolPrincipalSymbol m X Y a).val x ξ = LinearMap.id := by
  rw [← fullSymbolPrincipalSymbol_comp a b hm]
  simp only [hab]
  exact fullSymbolPrincipalSymbol_id X x hξ

/-- An operator is elliptic of order `m` exactly when the principal symbol of its full symbol is
bijective at every nonzero covector. -/
theorem isSectionClassicalElliptic_iff_bijective_fullSymbolPrincipalSymbol {f : X ⟶ Y}
    (hf : (fullSymbol n M).map f ∈ fullSymbolsOfOrder m X Y) :
    IsSectionClassicalElliptic m f.toLinearMap ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Bijective
          ((fullSymbolPrincipalSymbol m X Y ⟨(fullSymbol n M).map f, hf⟩).val x ξ) := by
  simp only [fullSymbolPrincipalSymbol_map, coe_sectionClassicalPrincipalSymbolLinearMap_apply,
    isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff]

/-- **The principal symbol of an isomorphism is bijective.** If a full symbol `a` of order `m`
between two bundles is an isomorphism whose inverse has order `-m`, then its principal symbol is
bijective at every nonzero covector. -/
theorem bijective_fullSymbolPrincipalSymbol_of_iso (a : fullSymbolsOfOrder m X Y)
    (e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y) (he : e.hom = a.val)
    (he' : e.inv ∈ fullSymbolsOfOrder (-m) Y X) :
    ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Bijective ((fullSymbolPrincipalSymbol m X Y a).val x ξ) := by
  intro x ξ hξ
  have h₁ := fullSymbolPrincipalSymbol_comp_eq_id a ⟨e.inv, he'⟩ (add_neg_cancel m)
    (he ▸ e.hom_inv_id) x hξ
  have h₂ := fullSymbolPrincipalSymbol_comp_eq_id ⟨e.inv, he'⟩ a (neg_add_cancel m)
    (he ▸ e.inv_hom_id) x hξ
  exact Function.bijective_iff_has_inverse.2
    ⟨_, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩

/-- **The principal symbol of the inverse is the fibrewise inverse.** If an isomorphism `e` in the
full symbol category has order `m` and its inverse has order `-m`, then
`σ_{-m}(e⁻¹)(x, ξ) = σ_m(e)(x, ξ)⁻¹`. -/
theorem fullSymbolPrincipalSymbol_inv {e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y}
    (he : e.hom ∈ fullSymbolsOfOrder m X Y) (he' : e.inv ∈ fullSymbolsOfOrder (-m) Y X) :
    (fullSymbolPrincipalSymbol (-m) Y X ⟨e.inv, he'⟩).val =
      sectionSymbolInverse (fullSymbolPrincipalSymbol m X Y ⟨e.hom, he⟩).val := by
  ext x ξ : 2
  by_cases hξ : ξ = 0
  · rw [hξ, sectionSymbolInverse_zero_covector, fullSymbolPrincipalSymbol_zero_covector]
  · rw [← LinearMap.comp_id ((fullSymbolPrincipalSymbol (-m) Y X ⟨e.inv, he'⟩).val x ξ),
      ← self_comp_sectionSymbolInverse hξ
        (bijective_fullSymbolPrincipalSymbol_of_iso ⟨e.hom, he⟩ e rfl he' x ξ hξ),
      ← LinearMap.comp_assoc, fullSymbolPrincipalSymbol_comp_eq_id ⟨e.hom, he⟩ ⟨e.inv, he'⟩
        (add_neg_cancel m) e.hom_inv_id x hξ, LinearMap.id_comp]

/-- **Isomorphisms are detected by the principal symbol.** On a σ-compact manifold, a full symbol
`a` of order `m` between two bundles is an isomorphism whose inverse has order `-m` exactly when its
principal symbol is bijective at every nonzero covector. -/
theorem exists_iso_iff_bijective_fullSymbolPrincipalSymbol [SigmaCompactSpace M]
    (a : fullSymbolsOfOrder m X Y) :
    (∃ e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y,
      e.hom = a.val ∧ e.inv ∈ fullSymbolsOfOrder (-m) Y X) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Bijective ((fullSymbolPrincipalSymbol m X Y a).val x ξ) := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨f, hf, rfl⟩ := mem_fullSymbolsOfOrder_iff.1 ha
  rw [← isSectionClassicalElliptic_iff_bijective_fullSymbolPrincipalSymbol,
    isSectionClassicalElliptic_iff_exists_fullSymbol_iso hf]

/-- **Elliptic symbols are principal symbols of isomorphisms.** On a σ-compact manifold, every
smooth homogeneous symbol `s` of degree `m` with values in `Hom(X, Y)` which is bijective at every
nonzero covector is the principal symbol of an isomorphism of order `m` of the full symbol category,
whose inverse has order `-m`. -/
theorem exists_iso_fullSymbolPrincipalSymbol_eq [SigmaCompactSpace M]
    (s : sectionHomogeneousCotangentSymbols n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m)
    (hs : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Bijective (s.val x ξ)) :
    ∃ (e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y)
      (he : e.hom ∈ fullSymbolsOfOrder m X Y),
      e.inv ∈ fullSymbolsOfOrder (-m) Y X ∧ fullSymbolPrincipalSymbol m X Y ⟨e.hom, he⟩ = s := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := fullSymbolPrincipalSymbol_surjective s
  obtain ⟨e, rfl, he⟩ := (exists_iso_iff_bijective_fullSymbolPrincipalSymbol _).2 hs
  exact ⟨e, ha, he, rfl⟩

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
