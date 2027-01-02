/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Endomorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Descent
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Period multipliers over the field of definition

Let `W` be an elliptic Weierstrass curve over a field `F` embedded in `ℂ`. A multiplier `α`
of its complex period lattice defines an endomorphism over `F` exactly when `α` belongs to `F`.
In particular, when `F` contains the imaginary quadratic multiplier order, all complex
endomorphisms are defined over `F`. This allows the analytic multiplication maps to be treated
as algebraic endomorphisms over number fields, before reducing them at finite primes.

The ring equivalence `WeierstrassCurve.periodMultiplierEquivHom` identifies the endomorphisms
over `F` with the subring of `F` whose images preserve the complex period lattice. Its inverse
is the scalar on invariant differentials. Base change recovers the complex endomorphism
`WeierstrassCurve.periodLatticeEquivHom`, with its degree equal to the squared complex norm.
No algebraicity of the extension `ℂ/F` is required.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, §II.2,
  Proposition 2.2 (the field of definition of complex multiplication).
-/

public noncomputable section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {F : Type} [Field F] [Algebra F ℂ] (W : WeierstrassCurve F) [W.IsElliptic]

/-- A complex period multiplier defines an endomorphism over the ground field exactly when
that multiplier lies in the ground field. This applies even when `ℂ/F` is transcendental. -/
theorem exists_map_periodLatticeEquivHom_iff (α : (W⁄ℂ).periodLattice.leftOrder) :
    (∃ f : Hom W.toAffine W.toAffine,
      f.map (algebraMap F ℂ) = (W⁄ℂ).periodLatticeEquivHom α) ↔
        (α : ℂ) ∈ Set.range (algebraMap F ℂ) := by
  have : CharZero F := ((algebraMap F ℂ).charZero_iff (algebraMap F ℂ).injective).mpr inferInstance
  have : Algebra.IsInvariant F ℂ (ℂ ≃ₐ[F] ℂ) :=
    (TauCeti.IsAlgClosed.isGaloisGroup (K := F) (Ω := ℂ)).isInvariant
  exact Hom.exists_map_eq_iff_mem_range_of_pullbackDifferential_eq_smul _
    ((W⁄ℂ).pullbackDifferential_periodLatticeEquivHom_invariantDifferential α)

/-- The differential scalars of endomorphisms over `F` are exactly the elements of `F` whose
complex images preserve the period lattice. -/
theorem mem_range_endDifferentialRingHom_iff (α : F) :
    α ∈ (endDifferentialRingHom W).range ↔
      algebraMap F ℂ α ∈ (W⁄ℂ).periodLattice.leftOrder := by
  constructor
  · rintro ⟨f, rfl⟩
    let g : Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine := f.map (algebraMap F ℂ)
    have hg : g.differentialScalar = algebraMap F ℂ (endDifferentialRingHom W f) := by
      rw [endDifferentialRingHom_apply]
      exact Hom.differentialScalar_map f (algebraMap F ℂ)
    have h := ((W⁄ℂ).pullbackDifferential_eq_smul_iff g g.differentialScalar).mp
      g.pullbackDifferential_invariantDifferential_eq_differentialScalar_smul
    rw [← hg, ← h]
    exact ((W⁄ℂ).periodLatticeEquivHom.symm g).property
  · intro hα
    obtain ⟨f, hf⟩ := (W.exists_map_periodLatticeEquivHom_iff ⟨_, hα⟩).mpr ⟨α, rfl⟩
    refine ⟨f, (algebraMap F ℂ).injective ?_⟩
    rw [endDifferentialRingHom_apply, ← Hom.differentialScalar_map, hf]
    exact Hom.differentialScalar_eq_of_pullbackDifferential_eq_smul
      ((W⁄ℂ).pullbackDifferential_periodLatticeEquivHom_invariantDifferential ⟨_, hα⟩)

/-- The endomorphisms over `F` are the period multipliers lying in `F`, with the specified
embedding in `ℂ`. The inverse reads off the scalar on invariant differentials. -/
def periodMultiplierEquivHom :
    ((W⁄ℂ).periodLattice.leftOrder.comap (algebraMap F ℂ).toIntAlgHom) ≃+*
      Hom W.toAffine W.toAffine := by
  have : CharZero F := ((algebraMap F ℂ).charZero_iff (algebraMap F ℂ).injective).mpr inferInstance
  let f := (endDifferentialRingHom W).codRestrict
    ((W⁄ℂ).periodLattice.leftOrder.comap (algebraMap F ℂ).toIntAlgHom)
    (fun g ↦ (W.mem_range_endDifferentialRingHom_iff _).mp ⟨g, rfl⟩)
  exact (RingEquiv.ofBijective f
    ⟨fun _ _ h ↦ endDifferentialRingHom_injective W (congrArg Subtype.val h),
      fun α ↦ by
        obtain ⟨g, hg⟩ := (W.mem_range_endDifferentialRingHom_iff α).mpr α.property
        exact ⟨g, Subtype.ext hg⟩⟩).symm

/-- The inverse of the multiplier dictionary is the differential scalar. -/
@[simp]
theorem coe_periodMultiplierEquivHom_symm (f : Hom W.toAffine W.toAffine) :
    (W.periodMultiplierEquivHom.symm f : F) = endDifferentialRingHom W f := by
  unfold periodMultiplierEquivHom
  rw [RingEquiv.symm_symm]
  exact congrArg Subtype.val (RingEquiv.ofBijective_apply _ _ f)

/-- The endomorphism of a ground-field period multiplier has that differential scalar. -/
@[simp]
theorem differentialScalar_periodMultiplierEquivHom
    (α : (W⁄ℂ).periodLattice.leftOrder.comap (algebraMap F ℂ).toIntAlgHom) :
    (W.periodMultiplierEquivHom α).differentialScalar = α := by
  rw [← endDifferentialRingHom_apply, ← coe_periodMultiplierEquivHom_symm,
    RingEquiv.symm_apply_apply]

/-- Base change of a ground-field multiplier recovers its complex algebraic endomorphism. -/
@[simp]
theorem map_periodMultiplierEquivHom
    (α : (W⁄ℂ).periodLattice.leftOrder.comap (algebraMap F ℂ).toIntAlgHom) :
    (W.periodMultiplierEquivHom α).map (algebraMap F ℂ) =
      (W⁄ℂ).periodLatticeEquivHom ⟨algebraMap F ℂ α, by
        simpa only [Subalgebra.mem_comap, RingHom.toIntAlgHom_apply] using α.property⟩ := by
  apply Hom.differentialScalar_injective
  have hα := (W⁄ℂ).pullbackDifferential_periodLatticeEquivHom_invariantDifferential
    (⟨algebraMap F ℂ α, by
      simpa only [Subalgebra.mem_comap, RingHom.toIntAlgHom_apply] using α.property⟩ :
        (W⁄ℂ).periodLattice.leftOrder)
  have hscalar := Hom.differentialScalar_eq_of_pullbackDifferential_eq_smul hα
  rw [Hom.differentialScalar_map, differentialScalar_periodMultiplierEquivHom]
  exact hscalar.symm

/-- The degree of a ground-field multiplier is its squared complex norm. -/
@[simp]
theorem degree_periodMultiplierEquivHom
    (α : (W⁄ℂ).periodLattice.leftOrder.comap (algebraMap F ℂ).toIntAlgHom) :
    ((W.periodMultiplierEquivHom α).degree : ℝ) = Complex.normSq (algebraMap F ℂ α) := by
  have h := (W⁄ℂ).degree_periodLatticeEquivHom
    ⟨algebraMap F ℂ α, by
      simpa only [Subalgebra.mem_comap, RingHom.toIntAlgHom_apply] using α.property⟩
  rw [← map_periodMultiplierEquivHom] at h
  simpa only [Affine.baseChange, WeierstrassCurve.baseChange, Hom.degree_map] using h

/-- All complex endomorphisms descend precisely when the full period multiplier order lies
in the ground field. This includes both exceptional imaginary quadratic unit groups. -/
theorem map_endomorphism_surjective_iff :
    Function.Surjective (fun f : Hom W.toAffine W.toAffine ↦ f.map (algebraMap F ℂ)) ↔
      ∀ α : (W⁄ℂ).periodLattice.leftOrder,
        (α : ℂ) ∈ Set.range (algebraMap F ℂ) := by
  constructor
  · intro h α
    exact (W.exists_map_periodLatticeEquivHom_iff α).mp (h _)
  · intro h f
    obtain ⟨α, rfl⟩ := (W⁄ℂ).periodLatticeEquivHom.surjective f
    exact (W.exists_map_periodLatticeEquivHom_iff α).mpr (h α)

end WeierstrassCurve
