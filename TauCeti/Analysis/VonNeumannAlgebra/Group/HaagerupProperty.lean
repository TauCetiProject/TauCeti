/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Group.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.HaagerupProperty
public import TauCeti.GroupTheory.HaagerupProperty.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.PositiveDefinite
import TauCeti.Analysis.VonNeumannAlgebra.Group.FourierMultiplier
import TauCeti.GroupTheory.HaagerupProperty.FreeGroup
import TauCeti.GroupTheory.PositiveDefinite.Basic
import TauCeti.Topology.MetricSpace.SimultaneousApproximation

/-!
# The Haagerup property of a group and of its von Neumann algebra

A group has the Haagerup property if and only if its group von Neumann algebra has the Haagerup
property for its canonical trace (`TauCeti.hasHaagerupProperty_groupVonNeumannAlgebra_iff`).

If the group von Neumann algebra has the Haagerup property for its canonical trace, then
the group has the Haagerup property. More generally the same conclusion holds for any
unitary representation whose elements form an orthonormal family in the GNS space of a
tracial algebra with the Haagerup property.

The coefficient `τ(u_g⋆ φ(u_g))` is positive definite by the Stinespring construction and
vanishes at infinity by compactness of the GNS implementer of `φ`. A subunital map may give a
value below one at the identity. Raising that value to one adds a positive diagonal matrix
to the kernel, leaving all other coefficients unchanged.

Conversely, if the group has the Haagerup property, the Fourier multipliers
`TauCeti.groupVonNeumannFourierMultiplier` of a net of normalized positive-definite functions
vanishing at infinity and converging pointwise to `1` are Haagerup approximants. Their `L²`
implementers are diagonal in the canonical Hilbert basis of `L²(L(Γ), τ)` with the functions as
entries, so they converge strongly to the identity. In particular the von Neumann algebra of a free
group has the Haagerup property.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Proposition 16.2.2.
-/

public section

open Filter Topology MeasureTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace lp ENNReal

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra →ₚ[ℂ] ℂ}
  {G : Type*} [Group G]

/-- A group represented by trace-orthonormal unitaries in a von Neumann algebra admitting
Haagerup approximation for that trace has the Haagerup property. The trace need not be faithful. -/
theorem HasHaagerupApproximation.hasHaagerupProperty_of_orthonormal
    (hM : M.HasHaagerupApproximation τ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (u : G →* M.toStarSubalgebra)
    (hu : ∀ g, star (u g) = u g⁻¹) (ho : Orthonormal ℂ fun g ↦ τ.toGNS (u g)) :
    TauCeti.HasHaagerupProperty G := by
  classical
  rw [TauCeti.hasHaagerupProperty_iff]
  rw [hasHaagerupApproximation_iff] at hM
  intro F ε hε
  obtain ⟨φ, hφ, hF⟩ := hM (F.image u) ε hε
  let f (g : G) := τ (star (u g) * φ (u g))
  have h1 : f 1 ≤ 1 := by
    have ht := τ.norm_toGNS_sq (u 1)
    rw [ho.1 1] at ht
    have ht1 : τ 1 = 1 := by simpa using ht.symm
    simpa [f, ht1] using τ.monotone hφ.map_one_le
  refine ⟨fun g ↦ if g = 1 then 1 else f g, ?_, by simp, ?_, ?_⟩
  · have hd : (Matrix.diagonal fun _ : G ↦ 1 - f 1).PosSemidef :=
      .diagonal fun _ ↦ sub_nonneg.mpr h1
    have hf : (Matrix.of fun g k ↦ f (g⁻¹ * k)).PosSemidef :=
      φ.posSemidef_star_mul_map_of_tracial τ hτ u hu
    convert hf.add hd using 1
    ext g k
    by_cases h : g = k
    · simp [h]
    · simp [inv_mul_eq_one, h]
  · exact (hφ.tendsto_cofinite ho).congr'
      ((eventually_cofinite_ne 1).mono fun _ hg ↦ (ite_eq_right hg).symm)
  · intro g hg
    dsimp only
    split
    · simpa using hε
    have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toGNS (u g))
      (τ.toGNS (φ (u g)) - τ.toGNS (u g))
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, ho.1 g, one_mul, τ.inner_toGNS] at h
    have hdist := hF _ (Finset.mem_image_of_mem u hg)
    rw [dist_eq_norm] at hdist
    simpa [f] using h.trans_lt hdist

end VonNeumannAlgebra

namespace TauCeti

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

/-- If `L(Γ)` has the Haagerup property with respect to the canonical trace, then `Γ` has
the Haagerup property. No countability hypothesis is needed. -/
theorem hasHaagerupProperty_of_groupVonNeumannAlgebra
    (h : (groupVonNeumannAlgebra Γ).HasHaagerupProperty
      (groupVonNeumannPositiveTracialFunctional Γ)) :
    HasHaagerupProperty Γ := by
  let u := ((Measure.count : Measure Γ).leftRegular ℂ ℂ 2).toMonoidHom.codRestrict
    (groupVonNeumannAlgebra Γ).toStarSubalgebra leftRegular_mem_groupVonNeumannAlgebra
  refine h.approximation.hasHaagerupProperty_of_orthonormal
    (groupVonNeumannPositiveTracialFunctional Γ).map_mul_comm u ?_ ?_
  · intro g
    exact Subtype.ext (Measure.star_leftRegular _ g)
  · convert (groupVonNeumannGNSHilbertBasis Γ).orthonormal using 1
    ext g
    simp [u, ContRepresentation.toMonoidHom_apply]

/-- **Fourier multipliers transfer the Haagerup property.** If `Γ` has the Haagerup property, then
`L(Γ)` has the Haagerup property with respect to the canonical trace: the Fourier multipliers of a
net of normalized positive-definite functions vanishing at infinity and converging pointwise to `1`
are Haagerup approximants converging to the identity on `L²(L(Γ), τ)`. No countability hypothesis
is needed. -/
theorem hasHaagerupProperty_groupVonNeumannAlgebra (h : HasHaagerupProperty Γ) :
    (groupVonNeumannAlgebra Γ).HasHaagerupProperty
      (groupVonNeumannPositiveTracialFunctional Γ) := by
  classical
  rw [VonNeumannAlgebra.hasHaagerupProperty_iff _ _ (by simp [groupVonNeumannTrace_one])
    (by simpa using isNormalFunctional_groupVonNeumannTrace)
    fun a ha ↦ (groupVonNeumannTrace_star_mul_self_eq_zero_iff a).1 (by simpa using ha)]
  obtain ⟨φ, hφ, hlim⟩ := exists_net_tendsto_of_forall_finset_dist_lt
    (p := fun φ : Γ → ℂ ↦ (Matrix.of fun g h ↦ φ (g⁻¹ * h)).PosSemidef ∧ φ 1 = 1 ∧
      Tendsto φ cofinite (𝓝 0))
    (F := fun g φ ↦ φ g) (x := fun _ ↦ 1) fun F ε hε ↦ by
      obtain ⟨φ, h1, h2, h3, h4⟩ := hasHaagerupProperty_iff.1 h F ε hε
      exact ⟨φ, ⟨h1, h2, h3⟩, fun g hg ↦ by simpa [dist_eq_norm] using h4 g hg⟩
  refine VonNeumannAlgebra.HasHaagerupApproximation.of_tendsto
    (l := (atTop : Filter (Finset Γ × ℕ)))
    (fun i ↦ isHaagerupApproximant_groupVonNeumannFourierMultiplier (hφ := (hφ i).1)
      (hφ i).2.1.le (hφ i).2.2) fun a ↦ ?_
  simp_rw [toGNS_groupVonNeumannFourierMultiplier]
  -- The symbols are bounded by `φ 1 = 1` and converge pointwise to `1`.
  have hbdd (i) : ‖(⟨φ i, (hφ i).1.memℓp_infty⟩ : ℓ^∞(Γ, ℂ))‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one fun g ↦ by
      simpa [(hφ i).2.1] using (hφ i).1.norm_apply_le_re_apply_one g
  simpa using (groupVonNeumannGNSHilbertBasis Γ).tendsto_diagonal_apply (m₀ := 1)
    (Eventually.of_forall hbdd) (fun g ↦ by simpa using hlim g)
    ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS a)

/-- **Anantharaman–Popa, Proposition 16.2.2.** A group has the Haagerup property if and only if its
group von Neumann algebra has the Haagerup property with respect to the canonical trace. -/
theorem hasHaagerupProperty_groupVonNeumannAlgebra_iff :
    (groupVonNeumannAlgebra Γ).HasHaagerupProperty (groupVonNeumannPositiveTracialFunctional Γ) ↔
      HasHaagerupProperty Γ :=
  ⟨hasHaagerupProperty_of_groupVonNeumannAlgebra, hasHaagerupProperty_groupVonNeumannAlgebra⟩

/-- The von Neumann algebra of a free group has the Haagerup property, by Haagerup's theorem and
Fourier multipliers. -/
theorem hasHaagerupProperty_groupVonNeumannAlgebra_freeGroup (ι : Type*)
    [MeasurableSpace (FreeGroup ι)] [MeasurableMul (FreeGroup ι)]
    [MeasurableSingletonClass (FreeGroup ι)] :
    (groupVonNeumannAlgebra (FreeGroup ι)).HasHaagerupProperty
      (groupVonNeumannPositiveTracialFunctional (FreeGroup ι)) :=
  hasHaagerupProperty_groupVonNeumannAlgebra (hasHaagerupProperty_freeGroup ι)

end TauCeti
