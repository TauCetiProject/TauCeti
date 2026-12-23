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

/-!
# Recovering the Haagerup property of a group from its von Neumann algebra

If the group von Neumann algebra has the Haagerup property for its canonical trace, then
the group has the Haagerup property. More generally the same conclusion holds for any
unitary representation whose elements form an orthonormal family in the GNS space of a
tracial algebra with the Haagerup property.

The coefficient `τ(u_g⋆ φ(u_g))` is positive definite by the Stinespring construction and
vanishes at infinity by compactness of the GNS implementer of `φ`. A subunital map may give a
value below one at the identity. Raising that value to one adds a positive diagonal matrix
to the kernel, leaving all other coefficients unchanged.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Proposition 16.2.2.
-/

public section

open Filter Topology MeasureTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra →ₚ[ℂ] ℂ}
  {G : Type*} [Group G]

/-- A group represented by trace-orthonormal unitaries in a von Neumann algebra with the
Haagerup property has the Haagerup property. The unitaries need not generate the algebra. -/
theorem HasHaagerupProperty.group_of_orthonormal (hM : M.HasHaagerupProperty τ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (u : G →* M.toStarSubalgebra)
    (hu : ∀ g, star (u g) = u g⁻¹) (ho : Orthonormal ℂ fun g ↦ τ.toGNS (u g)) :
    TauCeti.HasHaagerupProperty G := by
  classical
  rw [TauCeti.hasHaagerupProperty_iff]
  rw [hasHaagerupProperty_iff] at hM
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
      φ.posSemidef_inv_mul_of_tracial τ hτ u hu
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
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, ho.1 g, one_mul] at h
    have hdist := hF _ (Finset.mem_image_of_mem u hg)
    rw [dist_eq_norm] at hdist
    simpa [f, PositiveLinearMap.preGNS_inner_def] using h.trans_lt hdist

end VonNeumannAlgebra

namespace TauCeti

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

/-- If `L(Γ)` has the Haagerup property with respect to the canonical trace, then `Γ` has
the Haagerup property. No countability hypothesis is needed. -/
theorem hasHaagerupProperty_of_groupVonNeumannAlgebra
    (h : (groupVonNeumannAlgebra Γ).HasHaagerupProperty (groupVonNeumannTracePositive Γ)) :
    HasHaagerupProperty Γ := by
  classical
  let u := ((Measure.count : Measure Γ).leftRegular ℂ ℂ 2).toMonoidHom.codRestrict
    (groupVonNeumannAlgebra Γ).toStarSubalgebra leftRegular_mem_groupVonNeumannAlgebra
  refine h.group_of_orthonormal (fun a b ↦ by
    simp only [groupVonNeumannTracePositive_apply, groupVonNeumannTrace_mul_comm a b]) u ?_ ?_
  · intro g
    exact Subtype.ext (Measure.star_leftRegular _ g)
  · rw [orthonormal_iff_ite]
    intro g k
    simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.ofPreGNS_toPreGNS,
      groupVonNeumannTracePositive_apply, groupVonNeumannTrace_star_mul]
    simp [u, ContRepresentation.toMonoidHom_apply,
      orthonormal_iff_ite.mp (L2.countHilbertBasis ℂ Γ).orthonormal]

end TauCeti
