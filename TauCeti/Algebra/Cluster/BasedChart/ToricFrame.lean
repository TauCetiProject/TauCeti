/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization

/-!
# Generating based charts and toric frames

A based chart in a division algebra is generating if its canonical map from the skew
field of fractions is surjective. Fix a form-preserving isomorphism from the chart's
lattice to the initial lattice. The chart generates its ambient division algebra exactly
when a unique algebra equivalence from the initial skew field carries the reindexed
initial monomials to the chart's monomials. For a chart in the initial skew field, this
equivalence is the automorphism in the toric-frame criterion.

When the parameter has infinite order, `BasedChart.form_eq_of_map_monomial` recovers
preservation of the integral forms from the monomial formula, giving the toric-frame
criterion at the generic parameter.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), Definition 4.3.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.BasedChart

variable {R L L' D : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup L] [Module.IsTorsionFree ℤ L] [AddCommGroup L'] [Module.IsTorsionFree ℤ L']
  [DivisionRing D] [Algebra R D] {u : Rˣ}
  {Λ : LinearMap.BilinForm ℤ L} {Λ' : LinearMap.BilinForm ℤ L'}

local notation "F" => OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)
local notation "F'" => OreLocalization (QuantumTorus R L' u Λ')⁰ (QuantumTorus R L' u Λ')

/-- A based chart generates its ambient division algebra if every element is a fraction
of elements in the chart image. -/
def IsGenerating (M : BasedChart u Λ D) : Prop :=
  Function.Surjective M.liftOreLocalization

/-- A chart is generating exactly when its canonical fraction map is surjective. -/
theorem isGenerating_iff (M : BasedChart u Λ D) :
    M.IsGenerating ↔ Function.Surjective M.liftOreLocalization := Iff.rfl

/-- A generating chart identifies its ambient division algebra with the skew field of
fractions of its based torus. -/
noncomputable def IsGenerating.algEquiv {M : BasedChart u Λ D} (h : M.IsGenerating) :
    F ≃ₐ[R] D :=
  AlgEquiv.ofBijective M.liftOreLocalization ⟨RingHom.injective _, (isGenerating_iff M).mp h⟩

/-- The fraction equivalence of a generating chart restricts to its canonical fraction map. -/
@[simp]
theorem IsGenerating.algEquiv_toAlgHom {M : BasedChart u Λ D} (h : M.IsGenerating) :
    h.algEquiv.toAlgHom = M.liftOreLocalization :=
  (rfl)

/-- The fraction equivalence of a generating chart acts as its canonical fraction map. -/
@[simp]
theorem IsGenerating.algEquiv_apply {M : BasedChart u Λ D} (h : M.IsGenerating) (x : F) :
    h.algEquiv x = M.liftOreLocalization x :=
  (rfl)

/-- On a normalized monomial the fraction equivalence evaluates the chart. -/
@[simp↓]
theorem IsGenerating.algEquiv_monomial {M : BasedChart u Λ D} (h : M.IsGenerating) (a : L) :
    h.algEquiv ((oreLocalization u Λ).monomial a : F) = M.monomial a := by
  simp

/-- A chart whose monomials are the images of the canonical monomials under an algebra
equivalence from the skew field of fractions is generating. -/
theorem isGenerating_of_algEquiv_monomial (M : BasedChart u Λ D) (f : F ≃ₐ[R] D)
    (hf : ∀ a, f ((oreLocalization u Λ).monomial a : F) = M.monomial a) :
    M.IsGenerating := by
  rw [isGenerating_iff, ← M.eq_liftOreLocalization (φ := f.toAlgHom) hf]
  exact f.surjective

/-- Generating charts are precisely those extending the canonical monomials through an
algebra equivalence from the skew field of fractions. The equivalence is unique. -/
theorem isGenerating_iff_existsUnique_algEquiv_monomial (M : BasedChart u Λ D) :
    M.IsGenerating ↔ ∃! f : F ≃ₐ[R] D,
      ∀ a, f ((oreLocalization u Λ).monomial a : F) = M.monomial a := by
  constructor
  · intro h
    refine ⟨h.algEquiv, h.algEquiv_monomial, fun f hf ↦ ?_⟩
    apply AlgEquiv.coe_toAlgHom_injective
    rw [h.algEquiv_toAlgHom]
    exact M.eq_liftOreLocalization (φ := f.toAlgHom) hf
  · rintro ⟨f, hf, _⟩
    exact M.isGenerating_of_algEquiv_monomial f hf

/-- The canonical based chart generates its skew field of fractions. -/
@[simp]
theorem isGenerating_oreLocalization :
    (oreLocalization u Λ).IsGenerating :=
  (oreLocalization u Λ).isGenerating_of_algEquiv_monomial AlgEquiv.refl fun _ ↦ rfl

/-- Reindexing a chart by a lattice isomorphism preserves generation. -/
@[simp]
theorem isGenerating_reindex (e : L ≃ₗ[ℤ] L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b)
    (M : BasedChart u Λ D) :
    (M.reindex e he).IsGenerating ↔ M.IsGenerating := by
  simp only [isGenerating_iff, liftOreLocalization_reindex, AlgHom.coe_comp]
  exact Function.Surjective.of_comp_iff _ (oreLocalizationCongr (u := u) e he).symm.surjective

/-- For a fixed isometry from a chart's lattice to the initial lattice, the chart generates
its ambient division algebra exactly when a unique algebra equivalence from the initial
skew field carries the reindexed initial monomials to the chart's monomials. -/
theorem isGenerating_iff_existsUnique_algEquiv_monomial_reindex (M : BasedChart u Λ D)
    (e : L ≃ₗ[ℤ] L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    M.IsGenerating ↔ ∃! f : F' ≃ₐ[R] D,
      ∀ a, f ((oreLocalization u Λ').monomial (e a) : F') = M.monomial a := by
  rw [← isGenerating_reindex e he, isGenerating_iff_existsUnique_algEquiv_monomial]
  apply existsUnique_congr
  intro f
  simp only [reindex_monomial]
  exact ⟨fun h a ↦ by simpa using h (e a), fun h a ↦ by simpa using h (e.symm a)⟩

/-- At an infinite-order parameter, the toric-frame monomial formula with an algebra
equivalence from the initial skew field holds precisely for generating charts whose form
is the pullback of the initial form along a lattice isomorphism. -/
theorem exists_toricFrame_iff (M : BasedChart u Λ D) (hu : ¬ IsOfFinOrder u) :
    (∃ (e : L ≃ₗ[ℤ] L') (f : F' ≃ₐ[R] D),
      ∀ a, f ((oreLocalization u Λ').monomial (e a) : F') = M.monomial a) ↔
      M.IsGenerating ∧ ∃ e : L ≃ₗ[ℤ] L', ∀ a b, Λ' (e a) (e b) = Λ a b := by
  constructor
  · rintro ⟨e, f, hf⟩
    have he : ∀ a b, Λ' (e a) (e b) = Λ a b :=
      M.form_eq_of_map_monomial (oreLocalization u Λ') hu e.toAddMonoidHom f.toAlgHom hf
    refine ⟨(isGenerating_reindex e he M).mp
      ((M.reindex e he).isGenerating_of_algEquiv_monomial f fun a ↦ by
        simpa using hf (e.symm a)), e, he⟩
  · rintro ⟨hM, e, he⟩
    obtain ⟨f, hf, _⟩ := (M.isGenerating_iff_existsUnique_algEquiv_monomial_reindex e he).mp hM
    exact ⟨e, f, hf⟩

end TauCeti.BasedChart
