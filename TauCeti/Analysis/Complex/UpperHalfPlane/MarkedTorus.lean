/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Complex
public import TauCeti.AlgebraicTopology.Singular.Torus.PeriodLoop
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Change

/-!
# Complex tori with ordered periods

For `τ : ℍ`, the quotient of `ℂ` by `ℤ + τ ℤ` has an ordered marking in first singular homology
given by the projected segments from zero to `1` and to `τ`. A biholomorphism between such
tori lifts to an affine map of the plane. Its induced action on periods is multiplication by
the affine multiplier, so preservation of the first class forces this multiplier to be one.

## Main declarations

* `UpperHalfPlane.ComplexTorus`: the quotient by `ℤ + τ ℤ`.
* `UpperHalfPlane.torusPeriod`, `UpperHalfPlane.torusPeriodClass`: the ordered period basis and
  the first homology classes of its loops.
* `UpperHalfPlane.map_lattice_periodChange`: the period change maps the source lattice onto
  the target lattice.
* `UpperHalfPlane.exists_biholomorph_preserving_torusPeriodClass_iff`: ordered marking rigidity.
* `UpperHalfPlane.not_exists_biholomorph_shear_torusPeriodClass`: nonzero shears of the marking
  cannot be realized by biholomorphic automorphisms.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* [Ordered marked tori in Lean Low-Dimensional Topology][normalized-ordered-marked-torus].
* The period change transports the lattice as in [OriginalGenusOneParameterSupport]
  in Lean Low-Dimensional Topology (Apache 2.0).

[OriginalGenusOneParameterSupport]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOneParameterSupport.lean#L37-L43
[normalized-ordered-marked-torus]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/NormalizedOrderedMarkedTorus.lean
-/

public section

noncomputable section

open TauCeti TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace UpperHalfPlane

/-- The complex torus `ℂ / (ℤ + τ ℤ)`. -/
abbrev ComplexTorus (τ : ℍ) : Type :=
  AddAction.orbitRel.Quotient τ.periodPair.lattice ℂ

/-- The integer lattice basis in marking order, first `1` and then `τ`. -/
def torusPeriod (τ : ℍ) : Module.Basis (Fin 2) ℤ τ.periodPair.lattice :=
  τ.periodPair.latticeBasis.reindex (Equiv.swap 0 1)

/-- The complex values of the normalized periods, in marking order. -/
@[simp]
theorem coe_torusPeriod (τ : ℍ) (i : Fin 2) : (τ.torusPeriod i : ℂ) = ![1, (τ : ℂ)] i := by
  fin_cases i <;> simp [torusPeriod, Module.Basis.reindex_apply]

/-- The period change carries each ordered lattice basis vector to the matching vector. -/
theorem periodChange_torusPeriod (τ σ : ℍ) (i : Fin 2) :
    τ.periodChange σ (τ.torusPeriod i : ℂ) = (σ.torusPeriod i : ℂ) := by
  fin_cases i <;> simp

/-- The period change maps the source integral lattice onto the target integral lattice. -/
theorem map_lattice_periodChange (τ σ : ℍ) :
    τ.periodPair.lattice.map ((τ.periodChange σ).toLinearEquiv.restrictScalars ℤ).toLinearMap =
      σ.periodPair.lattice := by
  simp [PeriodPair.lattice, Submodule.map_span]

/-- The first homology class of the period loop at index `i`, with `1` at index zero and
`τ` at index one. -/
def torusPeriodClass (τ : ℍ) (i : Fin 2) :
    ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 :=
  τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm (τ.torusPeriod i)

/-- The marking class is represented by the projected segment from `b` to `b + τ.torusPeriod i`
for every choice of the lift `b` of the base point. -/
theorem torusPeriodClass_eq_loopClass (τ : ℍ) (i : Fin 2) (b : ℂ) :
    τ.torusPeriodClass i = H₁AddEquivHomology ℤ _
      (loopClass ℤ
        (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop b (τ.torusPeriod i))) :=
  τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_symm_apply_eq_loopClass b _

/-- The period displacement of the marked first homology class at index `i`. -/
@[simp]
theorem orbitRelQuotientFirstHomologyEquiv_torusPeriodClass (τ : ℍ) (i : Fin 2) :
    (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (τ.torusPeriodClass i) : ℂ) = ![1, (τ : ℂ)] i := by
  simp [torusPeriodClass]

/-- A biholomorphism preserving the first marked class preserves the displacement of every
homology class, viewed in `ℂ` via the two lattice equivalences. -/
private theorem firstHomology_displacement_eq {τ σ : ℍ}
    (φ : τ.ComplexTorus ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ σ.ComplexTorus)
    (hfirst : ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
      (τ.torusPeriodClass 0) = σ.torusPeriodClass 0)
    (c : ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1) :
    (σ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap c) : ℂ) =
      (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv c : ℂ) := by
  have hhol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 φ.toHomeomorph.toContinuousMap := by
    simpa only [Homeomorph.coe_toContinuousMap, Diffeomorph.coe_toHomeomorph] using φ.contMDiff
  obtain ⟨a, hmap⟩ := hhol.exists_singularHomologyMap_eq_mul one_ne_zero
  have ha : a = 1 := by
    have h := hmap (τ.torusPeriodClass 0)
    rw [hfirst] at h
    simpa using h.symm
  simpa [ha] using hmap c

/-- The complex tori with their ordered standard period classes admit a marking-preserving
biholomorphism exactly when their parameters agree. -/
theorem exists_biholomorph_preserving_torusPeriodClass_iff (τ σ : ℍ) :
    (∃ φ : τ.ComplexTorus ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ σ.ComplexTorus,
      ∀ i, ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
        (τ.torusPeriodClass i) = σ.torusPeriodClass i) ↔ τ = σ := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h := firstHomology_displacement_eq φ (hφ 0) (τ.torusPeriodClass 1)
    rw [hφ 1] at h
    exact UpperHalfPlane.ext (by simpa using h.symm)
  · rintro rfl
    let φ := Diffeomorph.refl 𝓘(ℂ) τ.ComplexTorus 1
    have hφ : φ.toHomeomorph.toContinuousMap = ContinuousMap.id _ := by
      ext x
      simp [φ, Diffeomorph.coe_refl]
    exact ⟨φ, fun i ↦ by rw [hφ, ContinuousMap.singularHomologyMap_id]⟩

/-- No biholomorphic automorphism of a normalized complex torus fixes the first period class
and adds a nonzero integer multiple of it to the second period class. -/
theorem not_exists_biholomorph_shear_torusPeriodClass (τ : ℍ) (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ φ : τ.ComplexTorus ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ τ.ComplexTorus,
      ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap (τ.torusPeriodClass 0) =
        τ.torusPeriodClass 0 ∧
      ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap (τ.torusPeriodClass 1) =
        τ.torusPeriodClass 1 + n • τ.torusPeriodClass 0 := by
  rintro ⟨φ, h₀, h₁⟩
  have h := firstHomology_displacement_eq φ h₀ (τ.torusPeriodClass 1)
  rw [h₁] at h
  have hn' : (n : ℂ) = 0 := by simpa [zsmul_eq_mul] using h
  exact hn (by exact_mod_cast hn')

end UpperHalfPlane
