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
  condition on the order of the inverse cannot be dropped: for an operator `D` of order `1` on `X`,
  the operator `[[1, D], [0, 1]]` of order `1` on `X ⊕ X` has the inverse `[[1, -D], [0, 1]]`, but
  its principal symbol of order `1` is nilpotent.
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

/-- The principal symbol map `Ψ^m(X, Y) → S^m_hom(T*M \ 0; Hom(X, Y))` on morphisms. -/
private def homPrincipalSymbol (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    homOfOrder m X Y →ₗ[ℂ]
      sectionHomogeneousCotangentSymbols n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m :=
  sectionClassicalPrincipalSymbolLinearMap n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m ∘ₗ
    (toLinearMapLM X Y).restrict fun f hf ↦ by
      rwa [toLinearMapLM_apply, ← mem_homOfOrder_iff]

private theorem homPrincipalSymbol_apply {f : homOfOrder m X Y} :
    homPrincipalSymbol m X Y f =
      sectionClassicalPrincipalSymbolLinearMap n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m
        ⟨f.val.toLinearMap, mem_homOfOrder_iff.1 f.property⟩ := by
  rw [homPrincipalSymbol, LinearMap.comp_apply, LinearMap.restrict_apply]
  simp only [toLinearMapLM_apply]

/-- The principal symbol map vanishes exactly on the operators of order `m - 1`. -/
private theorem homPrincipalSymbol_eq_zero_iff {f : homOfOrder m X Y} :
    homPrincipalSymbol m X Y f = 0 ↔ f.val ∈ homOfOrder (m - 1) X Y := by
  rw [homPrincipalSymbol_apply, ← LinearMap.mem_ker,
    ker_sectionClassicalPrincipalSymbolLinearMap, Submodule.mem_comap, Submodule.subtype_apply]
  exact mem_homOfOrder_iff.symm

private theorem ker_submoduleMap_fullSymbol_le :
    LinearMap.ker (((fullSymbol n M).mapLinearMap ℂ).submoduleMap (homOfOrder m X Y)) ≤
      LinearMap.ker (homPrincipalSymbol m X Y) := by
  intro f hf
  have hf' : (fullSymbol n M).map f.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hf)
  rw [LinearMap.mem_ker, homPrincipalSymbol_eq_zero_iff]
  exact mem_smoothingIdeal_hom_iff_forall_mem_homOfOrder.1
    ((smoothingIdeal n M).quotientFunctor_map_eq_zero_iff.1 hf') _

/-- The **principal symbol of a full symbol of order `m`**: the map
`σ_m : S^m(X, Y) → S^m_hom(T*M \ 0; Hom(X, Y))` induced by the principal symbol of the operators of
order `m` between two bundles. -/
def fullSymbolPrincipalSymbol (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    fullSymbolsOfOrder m X Y →ₗ[ℂ]
      sectionHomogeneousCotangentSymbols n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m :=
  (((fullSymbol n M).mapLinearMap ℂ).submoduleMap (homOfOrder m X Y)).liftOfSurjective
    (LinearMap.submoduleMap_surjective _ _)
    ⟨homPrincipalSymbol m X Y, ker_submoduleMap_fullSymbol_le⟩

/-- The principal symbol of the full symbol of an operator `f` is the principal symbol of `f`. -/
@[simp]
theorem fullSymbolPrincipalSymbol_map {f : X ⟶ Y}
    (hf : (fullSymbol n M).map f ∈ fullSymbolsOfOrder m X Y) :
    fullSymbolPrincipalSymbol m X Y ⟨(fullSymbol n M).map f, hf⟩ =
      sectionClassicalPrincipalSymbolLinearMap n X.ModelFiber X.Fiber Y.ModelFiber Y.Fiber m
        ⟨f.toLinearMap, mem_homOfOrder_iff.1 (fullSymbol_map_mem_fullSymbolsOfOrder_iff.1 hf)⟩ :=
  (LinearMap.equivOfSurjective_apply (LinearMap.submoduleMap_surjective _ _)
    ker_submoduleMap_fullSymbol_le
    (m := ⟨f, fullSymbol_map_mem_fullSymbolsOfOrder_iff.1 hf⟩)).trans homPrincipalSymbol_apply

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
  obtain ⟨_, ha⟩ := a
  obtain ⟨f, hf, rfl⟩ := mem_fullSymbolsOfOrder_iff.1 ha
  rw [fullSymbolPrincipalSymbol_map, ← homPrincipalSymbol_apply (f := ⟨f, hf⟩),
    homPrincipalSymbol_eq_zero_iff, fullSymbol_map_mem_fullSymbolsOfOrder_iff]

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

/-- **The principal symbol of the inverse.** If an isomorphism of the full symbol category has order
`m` and its inverse has order `-m`, then at every nonzero covector the principal symbol of the
inverse is a left inverse of the principal symbol. Applied to `e.symm`, this shows that it is also a
right inverse. -/
theorem fullSymbolPrincipalSymbol_inv_comp_hom
    (e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y)
    (he : e.hom ∈ fullSymbolsOfOrder m X Y) (hm : m + m' = 0)
    (he' : e.inv ∈ fullSymbolsOfOrder m' Y X) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (fullSymbolPrincipalSymbol m' Y X ⟨e.inv, he'⟩).val x ξ ∘ₗ
      (fullSymbolPrincipalSymbol m X Y ⟨e.hom, he⟩).val x ξ = LinearMap.id := by
  rw [← fullSymbolPrincipalSymbol_comp _ _ hm]
  simp only [e.hom_inv_id]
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
  obtain ⟨_, ha⟩ := a
  subst he
  intro x ξ hξ
  have h₁ := fullSymbolPrincipalSymbol_inv_comp_hom e ha (add_neg_cancel m) he' x hξ
  have h₂ := fullSymbolPrincipalSymbol_inv_comp_hom e.symm he' (neg_add_cancel m) ha x hξ
  exact Function.bijective_iff_has_inverse.2
    ⟨_, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩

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

/-- **The identification with the full symbol algebra preserves principal symbols.** For an
endomorphism of order `m` of a bundle `X` in the full symbol category, the principal symbol of the
corresponding element of the full symbol algebra is its principal symbol. -/
theorem sectionClassicalFullSymbolPrincipalSymbol_fullSymbolEndAlgEquiv
    {a : End ((fullSymbol n M).obj X)} (ha : a.asHom ∈ fullSymbolsOfOrder m X X) :
    sectionClassicalFullSymbolPrincipalSymbol n M X.ModelFiber X.Fiber m
      ⟨fullSymbolEndAlgEquiv X a,
        fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolsOfOrder_iff.2 ha⟩ =
      fullSymbolPrincipalSymbol m X X ⟨a.asHom, ha⟩ := by
  obtain ⟨f, hf, hfa⟩ := mem_fullSymbolsOfOrder_iff.1 ha
  obtain rfl : End.of ((fullSymbol n M).map f) = a := End.ext hfa
  have h : (⟨fullSymbolEndAlgEquiv X (End.of ((fullSymbol n M).map f)),
      fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolsOfOrder_iff.2 ha⟩ :
        sectionClassicalFullSymbolsOfOrder n M X.ModelFiber X.Fiber m) =
      sectionClassicalFullSymbolLinearMap n M X.ModelFiber X.Fiber m
        ⟨f.toLinearMap, mem_homOfOrder_iff.1 hf⟩ := by
    refine Subtype.ext <| (fullSymbolEndAlgEquiv_of_map f).trans ?_
    rw [coe_sectionClassicalFullSymbolLinearMap_apply]
    exact congrArg _ (Subtype.ext (coe_endAlgEquiv_apply _))
  rw [h, sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap]
  exact (fullSymbolPrincipalSymbol_map _).symm

end PseudodifferentialCat

end TauCeti
