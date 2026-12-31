/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OperatorCategory.Basic
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Endomorphism

/-!
# The full symbol category of pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`. In the category `TauCeti.PseudodifferentialCat n M` of
smooth complex vector bundles over `M` and finite sums `Ψ^ℝ(E, F)` of classical pseudodifferential
operators of real orders, the operators of order `-∞` form a two-sided ideal. The quotient by this
ideal is the **full symbol category**: its objects are the bundles over `M`, and its morphisms from
`E` to `F` are the full symbols `Ψ^ℝ(E, F) / Ψ^{-∞}(E, F)`. The quotient functor
`TauCeti.PseudodifferentialCat.fullSymbol n M` sends an operator to its full symbol.
As a quotient of a `ℂ`-linear category by an ideal (`TauCeti.MorphismIdeal.Quotient`), the full
symbol category is `ℂ`-linear, and an additive functor on operators factors through it exactly when
it kills the operators of order `-∞` (`TauCeti.MorphismIdeal.exists_quotientFunctor_comp_eq_iff`).

* **Orders.** The full symbols of order `m`, `S^m(E, F) = Ψ^m(E, F) / Ψ^{-∞}(E, F)`, form a
  submodule (`TauCeti.PseudodifferentialCat.fullSymbolsOfOrder`). An operator has order `m` exactly
  when its full symbol does, and composition adds orders. The full symbol map
  `Ψ^m(E, F) → S^m(E, F)` is `TauCeti.PseudodifferentialCat.fullSymbolLinearMap`.
* **Elliptic operators are isomorphisms.** An operator `P ∈ Ψ^m(E, F)` whose full symbol is an
  isomorphism with inverse of order `-m` is elliptic of order `m`. On a σ-compact manifold the
  converse holds
  (`TauCeti.PseudodifferentialCat.isSectionClassicalElliptic_iff_exists_fullSymbol_iso`): the
  inverse is the full symbol of a parametrix.
* **One bundle.** The endomorphism algebra of `E` in the full symbol category is the full symbol
  algebra `Ψ^ℝ(E) / Ψ^{-∞}(E)` (`TauCeti.PseudodifferentialCat.fullSymbolEndAlgEquiv`), with the
  same full symbols of order `m`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles and their parametrices).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3 (the filtered algebra of
  pseudodifferential operators on a manifold and its quotients).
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

variable (n M) in
/-- The **full symbol** functor, from the category of classical pseudodifferential operators between
smooth complex vector bundles over `M` to the **full symbol category**, its quotient by the ideal of
operators of order `-∞`. It sends an operator to its class modulo order `-∞`. -/
abbrev fullSymbol : PseudodifferentialCat.{u, v, w} n M ⥤ (smoothingIdeal.{u, v, w} n M).Quotient :=
  (smoothingIdeal n M).quotientFunctor

variable {X Y Z : PseudodifferentialCat.{u, v, w} n M} {m m' : ℝ}

/-- **The full symbols of `f` and `g` compose to the identity exactly when `g ∘ f - 1` has order
`-∞`.** -/
theorem fullSymbol_map_comp_map_eq_id_iff {f : X ⟶ Y} {g : Y ⟶ X} :
    (fullSymbol n M).map f ≫ (fullSymbol n M).map g = 𝟙 _ ↔
      g.toLinearMap ∘ₗ f.toLinearMap - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [MorphismIdeal.quotientFunctor_map_comp_map_eq_id_iff, mem_smoothingIdeal_hom_iff,
    toLinearMap_sub, toLinearMap_comp, toLinearMap_id]

/-- For a submodule `S` of operators containing those of order `-∞`, the full symbol of `f` is the
full symbol of an operator in `S` exactly when `f ∈ S`. -/
theorem fullSymbol_map_mem_map_iff {S : Submodule ℂ (X ⟶ Y)}
    (hS : ∀ f ∈ (smoothingIdeal n M).hom X Y, f ∈ S) {f : X ⟶ Y} :
    (fullSymbol n M).map f ∈ S.map ((fullSymbol n M).mapLinearMap ℂ) ↔ f ∈ S :=
  SetLike.ext_iff.1 (Submodule.comap_map_eq_self (f := (fullSymbol n M).mapLinearMap ℂ) (p := S)
    fun g hg ↦ hS g ((smoothingIdeal n M).quotientFunctor_map_eq_zero_iff.1 hg)) f

/-! ### Orders of full symbols -/

/-- The **full symbols of order `m`**, `S^m(X, Y) = Ψ^m(X, Y) / Ψ^{-∞}(X, Y)`: the classes modulo
order `-∞` of the classical operators of real order `m` from `X` to `Y`. -/
def fullSymbolsOfOrder (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    Submodule ℂ ((fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y) :=
  (homOfOrder m X Y).map ((fullSymbol n M).mapLinearMap ℂ)

theorem mem_fullSymbolsOfOrder_iff {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y} :
    a ∈ fullSymbolsOfOrder m X Y ↔ ∃ f ∈ homOfOrder m X Y, (fullSymbol n M).map f = a :=
  Iff.rfl

/-- **The full symbol detects the order.** -/
@[simp]
theorem fullSymbol_map_mem_fullSymbolsOfOrder_iff {f : X ⟶ Y} :
    (fullSymbol n M).map f ∈ fullSymbolsOfOrder m X Y ↔ f ∈ homOfOrder m X Y :=
  fullSymbol_map_mem_map_iff fun _ hf ↦ mem_smoothingIdeal_hom_iff_forall_mem_homOfOrder.1 hf m

/-- Full symbols of order `m - k`, `k ∈ ℕ`, have order `m`. -/
theorem fullSymbolsOfOrder_le (k : ℕ) (hk : m' = m - k) :
    fullSymbolsOfOrder m' X Y ≤ fullSymbolsOfOrder m X Y :=
  Submodule.map_mono (homOfOrder_le k hk)

variable (X) in
/-- The identities of the full symbol category have order `0`. -/
theorem id_mem_fullSymbolsOfOrder : 𝟙 ((fullSymbol n M).obj X) ∈ fullSymbolsOfOrder 0 X X :=
  ⟨𝟙 X, id_mem_homOfOrder X, (fullSymbol n M).map_id X⟩

/-- **Composition of full symbols adds orders.** -/
theorem comp_mem_fullSymbolsOfOrder {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y}
    {b : (fullSymbol n M).obj Y ⟶ (fullSymbol n M).obj Z} (ha : a ∈ fullSymbolsOfOrder m X Y)
    (hb : b ∈ fullSymbolsOfOrder m' Y Z) : a ≫ b ∈ fullSymbolsOfOrder (m + m') X Z := by
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨g, hg, rfl⟩ := hb
  exact ⟨f ≫ g, comp_mem_homOfOrder hf hg, (fullSymbol n M).map_comp f g⟩

/-- **Every full symbol is a finite sum of full symbols of real orders.** -/
theorem iSup_fullSymbolsOfOrder : ⨆ m, fullSymbolsOfOrder m X Y = ⊤ := by
  simp_rw [fullSymbolsOfOrder, ← Submodule.map_iSup, iSup_homOfOrder, Submodule.map_top]
  exact LinearMap.range_eq_top.2 (fullSymbol n M).map_surjective

/-- The full symbol map `Ψ^m(X, Y) → S^m(X, Y)` on the operators of order `m`. -/
def fullSymbolLinearMap (m : ℝ) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    homOfOrder m X Y →ₗ[ℂ] fullSymbolsOfOrder m X Y :=
  ((fullSymbol n M).mapLinearMap ℂ).submoduleMap (homOfOrder m X Y)

@[simp]
theorem coe_fullSymbolLinearMap_apply (f : homOfOrder m X Y) :
    (fullSymbolLinearMap m X Y f).val = (fullSymbol n M).map f.val :=
  (LinearMap.submoduleMap_coe_apply _ f).trans <|
    congrFun ((fullSymbol n M).coe_mapLinearMap ℂ) f.val

theorem fullSymbolLinearMap_surjective : Function.Surjective (fullSymbolLinearMap m X Y) :=
  LinearMap.submoduleMap_surjective _ _

/-- **The full symbol of order `m` vanishes exactly on the operators of order `-∞`.** -/
theorem fullSymbolLinearMap_eq_zero_iff {f : homOfOrder m X Y} :
    fullSymbolLinearMap m X Y f = 0 ↔ f.val ∈ (smoothingIdeal n M).hom X Y := by
  rw [← Submodule.coe_eq_zero, coe_fullSymbolLinearMap_apply,
    MorphismIdeal.quotientFunctor_map_eq_zero_iff]

/-! ### Elliptic operators are the isomorphisms with inverse of the opposite order -/

/-- **Elliptic operators are isomorphisms of the full symbol category.** On a σ-compact manifold,
the full symbol of an elliptic operator `f` of real order `m` is an isomorphism, whose inverse is
the full symbol of a parametrix and has order `-m`. -/
theorem exists_fullSymbol_iso_of_isSectionClassicalElliptic [SigmaCompactSpace M] {f : X ⟶ Y}
    (hf : f ∈ homOfOrder m X Y) (hfe : IsSectionClassicalElliptic m f.toLinearMap) :
    ∃ e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y,
      e.hom = (fullSymbol n M).map f ∧ e.inv ∈ fullSymbolsOfOrder (-m) Y X := by
  obtain ⟨Q, hQ, hfQ, hQf⟩ :=
    hfe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators
      (mem_homOfOrder_iff.1 hf)
  let g : Y ⟶ X := ⟨Q, sectionClassicalPseudodifferentialOperators_le_realOrderOperators _ hQ⟩
  exact ⟨⟨(fullSymbol n M).map f, (fullSymbol n M).map g, fullSymbol_map_comp_map_eq_id_iff.2 hQf,
    fullSymbol_map_comp_map_eq_id_iff.2 hfQ⟩, rfl,
    fullSymbol_map_mem_fullSymbolsOfOrder_iff.2 (mem_homOfOrder_iff.2 hQ)⟩

/-- **Isomorphisms with inverse of the opposite order are elliptic.** If the full symbol of an
operator `f` of order `m` is an isomorphism whose inverse has order `-m`, then `f` is elliptic of
order `m`. -/
theorem isSectionClassicalElliptic_of_fullSymbol_iso {f : X ⟶ Y} (hf : f ∈ homOfOrder m X Y)
    (e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y) (he : e.hom = (fullSymbol n M).map f)
    (he' : e.inv ∈ fullSymbolsOfOrder (-m) Y X) :
    IsSectionClassicalElliptic m f.toLinearMap := by
  obtain ⟨g, hg, hge⟩ := mem_fullSymbolsOfOrder_iff.1 he'
  have hgf := (fullSymbol_map_comp_map_eq_id_iff (f := f) (g := g)).1
    (by rw [← he, hge, e.hom_inv_id])
  have hfg := (fullSymbol_map_comp_map_eq_id_iff (f := g) (g := f)).1
    (by rw [← he, hge, e.inv_hom_id])
  exact isSectionClassicalElliptic_iff.2 <| IsSectionClassicalEllipticAt.of_comp_sub_id_mem
    (mem_homOfOrder_iff.1 hg) (mem_homOfOrder_iff.1 hf) (neg_add_cancel m)
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hgf _)
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hfg _)

/-- **Ellipticity in the full symbol category.** On a σ-compact manifold, an operator of real order
`m` between two bundles is elliptic exactly when its full symbol is an isomorphism whose inverse has
order `-m`. -/
theorem isSectionClassicalElliptic_iff_exists_fullSymbol_iso [SigmaCompactSpace M] {f : X ⟶ Y}
    (hf : f ∈ homOfOrder m X Y) :
    IsSectionClassicalElliptic m f.toLinearMap ↔
      ∃ e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y,
        e.hom = (fullSymbol n M).map f ∧ e.inv ∈ fullSymbolsOfOrder (-m) Y X :=
  ⟨exists_fullSymbol_iso_of_isSectionClassicalElliptic hf,
    fun ⟨e, he, he'⟩ ↦ isSectionClassicalElliptic_of_fullSymbol_iso hf e he he'⟩

/-- On a σ-compact manifold, the full symbol of an elliptic operator between two bundles is an
isomorphism. -/
theorem isIso_fullSymbol_map_of_isSectionClassicalElliptic [SigmaCompactSpace M] {f : X ⟶ Y}
    (hf : f ∈ homOfOrder m X Y) (hfe : IsSectionClassicalElliptic m f.toLinearMap) :
    IsIso ((fullSymbol n M).map f) :=
  let ⟨e, he, _⟩ := exists_fullSymbol_iso_of_isSectionClassicalElliptic hf hfe
  he ▸ e.isIso_hom

/-! ### The endomorphisms of one bundle -/

/-- The full symbol of an endomorphism in the full symbol algebra. -/
private def endFullSymbol (X : PseudodifferentialCat.{u, v, w} n M) :
    End X →ₐ[ℂ] SectionClassicalFullSymbolAlgebra n M X.ModelFiber X.Fiber :=
  (sectionClassicalFullSymbol n M X.ModelFiber X.Fiber).comp (endAlgEquiv X).toAlgHom

private theorem endFullSymbol_surjective (X : PseudodifferentialCat.{u, v, w} n M) :
    Function.Surjective (endFullSymbol X) :=
  sectionClassicalFullSymbol_surjective.comp (endAlgEquiv X).surjective

private theorem endFullSymbol_eq_zero_iff (f : End X) :
    endFullSymbol X f = 0 ↔ f.asHom ∈ (smoothingIdeal n M).hom X X := by
  rw [endFullSymbol, AlgHom.comp_apply, sectionClassicalFullSymbol_eq_zero_iff]
  simp

/-- **The endomorphism algebra of a bundle `X` in the full symbol category is its full symbol
algebra** `Ψ^ℝ(X) / Ψ^{-∞}(X)`. -/
def fullSymbolEndAlgEquiv (X : PseudodifferentialCat.{u, v, w} n M) :
    End ((fullSymbol n M).obj X) ≃ₐ[ℂ]
      SectionClassicalFullSymbolAlgebra n M X.ModelFiber X.Fiber :=
  (smoothingIdeal n M).endAlgEquivOfSurjective (endFullSymbol X) (endFullSymbol_surjective X)
    endFullSymbol_eq_zero_iff

/-- The identification of the endomorphisms of a bundle in the full symbol category with its full
symbol algebra sends the full symbol of an operator to its full symbol. -/
@[simp]
theorem fullSymbolEndAlgEquiv_of_map (f : X ⟶ X) :
    fullSymbolEndAlgEquiv X (End.of ((fullSymbol n M).map f)) =
      sectionClassicalFullSymbol n M X.ModelFiber X.Fiber (endAlgEquiv X (End.of f)) :=
  MorphismIdeal.endAlgEquivOfSurjective_of_map ..

/-- The inverse identification sends the full symbol of an operator in the full symbol algebra to
its full symbol in the full symbol category. -/
@[simp]
theorem fullSymbolEndAlgEquiv_symm_sectionClassicalFullSymbol
    (P : sectionClassicalPseudodifferentialRealOrderAlgebra n M X.ModelFiber X.Fiber) :
    (fullSymbolEndAlgEquiv X).symm (sectionClassicalFullSymbol n M X.ModelFiber X.Fiber P) =
      End.of ((fullSymbol n M).map ((endAlgEquiv X).symm P).asHom) := by
  rw [AlgEquiv.symm_apply_eq, fullSymbolEndAlgEquiv_of_map]
  exact congrArg _ ((endAlgEquiv X).apply_symm_apply P).symm

/-- **The identification with the full symbol algebra preserves orders.** An endomorphism of a
bundle in the full symbol category has order `m` exactly when the corresponding element of the full
symbol algebra does. -/
@[simp]
theorem fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolsOfOrder_iff
    {a : End ((fullSymbol n M).obj X)} :
    fullSymbolEndAlgEquiv X a ∈ sectionClassicalFullSymbolsOfOrder n M X.ModelFiber X.Fiber m ↔
      a.asHom ∈ fullSymbolsOfOrder m X X := by
  obtain ⟨f, hf⟩ := (fullSymbol n M).map_surjective a.asHom
  obtain rfl : End.of ((fullSymbol n M).map f) = a := End.ext hf
  rw [fullSymbolEndAlgEquiv_of_map, sectionClassicalFullSymbol_mem_fullSymbolsOfOrder_iff,
    coe_endAlgEquiv_apply]
  exact mem_homOfOrder_iff.symm.trans fullSymbol_map_mem_fullSymbolsOfOrder_iff.symm

end PseudodifferentialCat

end TauCeti
