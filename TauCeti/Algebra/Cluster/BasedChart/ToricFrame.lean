/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Generating based charts and toric frames

A based chart in a division algebra is generating if its canonical map from the skew
field of fractions is surjective. A lattice isomorphism preserving the integral
forms identifies the two skew fields, sending each normalized monomial to the
monomial with transported exponent. Consequently a generating chart in a fixed
skew field is obtained from its canonical chart by an ambient automorphism and
such a lattice isomorphism. The automorphism is unique for a fixed choice of
lattice isomorphism.

When the parameter has infinite order, the monomial formula itself forces
preservation of the integral forms. This gives the toric-frame criterion at the
generic parameter.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), Definition 4.3.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.BasedChart

section

variable {R L L' B D : Type*} [CommSemiring R] [AddCommGroup L] [AddCommGroup L']
  [Semiring B] [Algebra R B] [Semiring D] [Algebra R D] {u : Rˣ}
  {Λ : LinearMap.BilinForm ℤ L} {Λ' : LinearMap.BilinForm ℤ L'}

/-- At an infinite-order parameter, an algebra map transporting the monomials of one based
chart to another along an additive map forces the bilinear forms to agree on transported
exponents. -/
theorem form_eq_of_map_monomial (M : BasedChart u Λ D) (N : BasedChart u Λ' B)
    (hu : ¬ IsOfFinOrder u) (e : L →+ L') (f : B →ₐ[R] D)
    (hf : ∀ a, f (N.monomial (e a) : B) = M.monomial a) (a b : L) :
    Λ' (e a) (e b) = Λ a b := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr hu
  apply Units.ext
  apply M.algebraMap_injective
  have h := congrArg f (N.val_monomial_mul (e a) (e b))
  simp only [map_mul, f.commutes, ← e.map_add, hf, M.val_monomial_mul, Algebra.smul_def] at h
  exact ((M.monomial (a + b)).mul_left_inj.mp h).symm

end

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
theorem isGenerating_of_algEquiv (M : BasedChart u Λ D) (f : F ≃ₐ[R] D)
    (hf : ∀ a, f ((oreLocalization u Λ).monomial a : F) = M.monomial a) :
    M.IsGenerating := by
  rw [isGenerating_iff, ← M.eq_liftOreLocalization (φ := f.toAlgHom) hf]
  exact f.surjective

/-- Generating charts are precisely those extending the canonical monomials through an
algebra equivalence from the skew field of fractions. The equivalence is unique. -/
theorem isGenerating_iff_existsUnique_algEquiv (M : BasedChart u Λ D) :
    M.IsGenerating ↔ ∃! f : F ≃ₐ[R] D,
      ∀ a, f ((oreLocalization u Λ).monomial a : F) = M.monomial a := by
  constructor
  · intro h
    refine ⟨h.algEquiv, h.algEquiv_monomial, fun f hf ↦ ?_⟩
    apply AlgEquiv.coe_toAlgHom_injective
    rw [h.algEquiv_toAlgHom]
    exact M.eq_liftOreLocalization (φ := f.toAlgHom) hf
  · rintro ⟨f, hf, _⟩
    exact M.isGenerating_of_algEquiv f hf

/-- The canonical based chart generates its skew field of fractions. -/
@[simp]
theorem isGenerating_oreLocalization :
    (oreLocalization u Λ).IsGenerating :=
  (oreLocalization u Λ).isGenerating_of_algEquiv AlgEquiv.refl fun _ ↦ rfl

variable (e : L ≃ₗ[ℤ] L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b)

/-- A form-preserving lattice isomorphism induces an equivalence of the skew fields
of fractions of the two based tori. -/
noncomputable def oreLocalizationCongr
    (e : L ≃ₗ[ℤ] L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) : F ≃ₐ[R] F' := by
  have heSymm (a b : L') : Λ (e.symm a) (e.symm b) = Λ' a b := by
    simpa only [e.apply_symm_apply] using (he (e.symm a) (e.symm b)).symm
  let f := ((oreLocalization u Λ').reindex e.symm heSymm).liftOreLocalization
  let g := ((oreLocalization u Λ).reindex e he).liftOreLocalization
  refine AlgEquiv.ofAlgHom f g ?_ ?_ <;> apply OreLocalization.algHom_ext <;>
    apply QuantumTorus.algHom_ext <;> intro a <;> simp [f, g]

/-- The induced fraction equivalence transports normalized monomials by the lattice map. -/
@[simp↓]
theorem oreLocalizationCongr_monomial (a : L) :
    oreLocalizationCongr (u := u) e he ((oreLocalization u Λ).monomial a : F) =
      (oreLocalization u Λ').monomial (e a) := by
  simp [oreLocalizationCongr]

/-- The inverse fraction equivalence transports normalized monomials by the inverse lattice map. -/
@[simp↓]
theorem oreLocalizationCongr_symm_monomial (a : L') :
    (oreLocalizationCongr (u := u) e he).symm ((oreLocalization u Λ').monomial a : F') =
      (oreLocalization u Λ).monomial (e.symm a) := by
  apply (oreLocalizationCongr (u := u) e he).injective
  simp

/-- The canonical fraction map of a reindexed chart uses the inverse fraction equivalence. -/
theorem liftOreLocalization_reindex (M : BasedChart u Λ D) :
    (M.reindex e he).liftOreLocalization =
      M.liftOreLocalization.comp (oreLocalizationCongr (u := u) e he).symm.toAlgHom := by
  symm
  apply (M.reindex e he).eq_liftOreLocalization
  intro a
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, oreLocalizationCongr_symm_monomial]
  simp

/-- Reindexing a chart by a lattice isomorphism preserves generation. -/
@[simp]
theorem isGenerating_reindex (M : BasedChart u Λ D) :
    (M.reindex e he).IsGenerating ↔ M.IsGenerating := by
  simp only [isGenerating_iff, liftOreLocalization_reindex, AlgHom.coe_comp]
  exact Function.Surjective.of_comp_iff _ (oreLocalizationCongr (u := u) e he).symm.surjective

/-- For a fixed isometry from a chart's lattice to the initial lattice, the chart generates
the initial skew field exactly when an ambient automorphism carries the initial monomials
to the given monomials via that isometry. The automorphism is unique for this isometry. -/
theorem isGenerating_iff_existsUnique_toricFrame (M : BasedChart u Λ F')
    (e : L ≃ₗ[ℤ] L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    M.IsGenerating ↔ ∃! f : F' ≃ₐ[R] F',
      ∀ a, f ((oreLocalization u Λ').monomial (e a) : F') = M.monomial a := by
  rw [← isGenerating_reindex e he, isGenerating_iff_existsUnique_algEquiv]
  apply existsUnique_congr
  intro f
  simp only [reindex_monomial]
  exact ⟨fun h a ↦ by simpa using h (e a), fun h a ↦ by simpa using h (e.symm a)⟩

/-- At an infinite-order parameter, the toric-frame monomial formula holds precisely
for generating charts whose form is the pullback of the initial form along a lattice
isomorphism. -/
theorem exists_toricFrame_iff (M : BasedChart u Λ F') (hu : ¬ IsOfFinOrder u) :
    (∃ (e : L ≃ₗ[ℤ] L') (f : F' ≃ₐ[R] F'),
      ∀ a, f ((oreLocalization u Λ').monomial (e a) : F') = M.monomial a) ↔
      M.IsGenerating ∧ ∃ e : L ≃ₗ[ℤ] L', ∀ a b, Λ' (e a) (e b) = Λ a b := by
  constructor
  · rintro ⟨e, f, hf⟩
    have he : ∀ a b, Λ' (e a) (e b) = Λ a b :=
      M.form_eq_of_map_monomial (oreLocalization u Λ') hu e.toAddMonoidHom f.toAlgHom hf
    refine ⟨(isGenerating_reindex e he M).mp
      ((M.reindex e he).isGenerating_of_algEquiv f fun a ↦ by simpa using hf (e.symm a)), e, he⟩
  · rintro ⟨hM, e, he⟩
    obtain ⟨f, hf, _⟩ := (M.isGenerating_iff_existsUnique_toricFrame e he).mp hM
    exact ⟨e, f, hf⟩

end TauCeti.BasedChart
