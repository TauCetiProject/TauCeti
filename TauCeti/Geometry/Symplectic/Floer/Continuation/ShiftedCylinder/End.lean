/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Flow

/-!
# Floer cylinders of the ends of a homotopy as shifted cylinders

Let `(G, J)` be a homotopy of Floer data on a manifold `M` that is constant for `s ≤ -r`, where it
is `(H₀, J₀)`, and for `s ≥ r`, where it is `(H₁, J₁)`. The points over `σ = -∞` of the space of
shifted cylinders (`TauCeti.SmoothTwoForm.shiftedCylinderSpace`) are the Floer cylinders of
`(H₀, J₀)`, and those over `σ = +∞` are the Floer cylinders of `(H₁, J₁)`. This file constructs the
corresponding embeddings of the spaces of Floer cylinders with values in a set `Q`, which commute
with the translations in `s`.

The data of an end are given as separate variables, related to the homotopy by
`TauCeti.Floer.IsFloerEnd`. So the space of Floer cylinders of an end does not depend on the
homotopy, and different homotopies with the same end share it.

## Main definitions

* `TauCeti.Floer.IsFloerEnd`: the data of a homotopy over `σ = ±∞`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.endCylinder`: the embedding of the Floer
  cylinders of an end.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.isEmbedding_endCylinder`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.endCylinder_floerCylinderFlow`: it is an
  embedding that commutes with the translations.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.shiftedCylinderLoop_endCylinder`: it
  preserves the loop `u(0, ·)`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.mem_range_endCylinder_iff`: its image
  consists of the shifted cylinders over the end.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.exists_endCylinder_eq_of_forall_eq`: the
  rest points of the translation flow of shifted cylinders are the images of the rest points of the
  two ends.
* `IsFloerHomotopy.finite_setOf_forall_shiftedCylinderFlow_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: so there are finitely many of them if both ends have
  finitely many one-periodic orbits in `Q`.
* `IsFloerHomotopy.finite_setOf_mem_periodicSolutions_of_isFloerEnd`, in the same namespace: an end
  has finitely many one-periodic orbits in a compact set `Q` if these are nondegenerate.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
-/

public section

open Function Set Topology
open scoped Manifold NNReal

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {r : ℝ≥0} {σ : EReal} {H' : ℝ → M → ℝ}
  {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The data of an end of a homotopy.** The time-dependent data `(H', J')` are those of the
homotopy `(G, J)`, which is constant for `s ≤ -r` and for `s ≥ r`, over `σ = -∞` or `σ = +∞`. -/
structure Floer.IsFloerEnd (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (σ : EReal)
    (H' : ℝ → M → ℝ) (J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) : Prop where
  /-- The shift is infinite. -/
  eq_bot_or_eq_top : σ = ⊥ ∨ σ = ⊤
  /-- The Hamiltonians over `σ` are `H'`. -/
  hamiltonian_eq : ∀ t, G (Floer.shiftPoint r σ (0, t)) = H' t
  /-- The almost complex structures over `σ` are `J'`. -/
  almostComplex_eq : ∀ t, J (Floer.shiftPoint r σ (0, t)) = J' t

namespace SmoothTwoForm.IsNondegenerate.IsFloerHomotopy

open Floer

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Q : Set M} [FiniteDimensional ℝ E]
  {hω : ω.IsNondegenerate}

/-- The Hamiltonians of an end are smooth. -/
theorem contMDiff_of_isFloerEnd (h : hω.IsFloerHomotopy r G J) (hE : IsFloerEnd r G J σ H' J') :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H') := by
  obtain rfl := funext hE.hamiltonian_eq
  exact h.contMDiff_shiftPoint_zero_prodMk σ

/-- **An end has finitely many one-periodic orbits in a compact set** `Q` if these are
nondegenerate. -/
theorem finite_setOf_mem_periodicSolutions_of_isFloerEnd [I.Boundaryless] [T2Space M]
    (h : hω.IsFloerHomotopy r G J) (hE : IsFloerEnd r G J σ H' J') (hQ : IsCompact Q)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1, (∀ t, x t ∈ Q) →
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0)) :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1 | ∀ t, x t ∈ Q}.Finite :=
  hω.finite_setOf_mem_periodicSolutions_hamiltonianVectorField_of_isCompact
    ((h.contMDiff_of_isFloerEnd hE).of_le (by simp)) hQ hnd

variable [I.Boundaryless] (h : hω.IsFloerHomotopy r G J) (hE : IsFloerEnd r G J σ H' J')

/-- **The Floer cylinders of an end as shifted cylinders**: a Floer cylinder `u` of the end `σ` with
values in `Q` is sent to the point `(σ, u)`. -/
def endCylinder (u : floerCylinderSpace ω H' J' Q) : shiftedCylinderSpace ω r G J Q :=
  ⟨(σ, u.val), mem_shiftedCylinderSpace.2 <| by
    have hu := (mem_floerCylinderSpace.1 u.property).1
    refine h.isShiftedFloerCylinder_of_contMDiff_one hu.contMDiff_one hu.apply_add_one
      (mem_floerCylinderSpace.1 u.property).2 fun z ↦ ?_
    simpa only [shiftPoint_eq_of_eq_bot_or_eq_top hE.eq_bot_or_eq_top (_, _), hE.hamiltonian_eq,
      hE.almostComplex_eq] using hu.isComplexLinearMap z⟩

/-- The shifted cylinder of a Floer cylinder `u` of the end `σ` is `(σ, u)`. -/
@[simp]
theorem coe_endCylinder (u : floerCylinderSpace ω H' J' Q) :
    (h.endCylinder hE u).val = (σ, u.val) :=
  (rfl)

/-- **The loop of a Floer cylinder of an end** is the loop of its shifted cylinder. -/
@[simp]
theorem shiftedCylinderLoop_endCylinder (u : floerCylinderSpace ω H' J' Q) :
    shiftedCylinderLoop ω r G J Q (h.endCylinder hE u) = floerCylinderLoop ω H' J' Q u :=
  TauCeti.AddCircle.continuousMap_ext_coe fun t ↦ by simp

/-- The Floer cylinders of an end form a subspace of the space of shifted cylinders. -/
theorem isEmbedding_endCylinder : IsEmbedding (h.endCylinder (Q := Q) hE) :=
  .of_comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _) continuous_subtypeVal
    ((isEmbedding_prodMkRight σ).comp .subtypeVal)

/-- The embedding of an end commutes with the translations in `s`. -/
theorem endCylinder_floerCylinderFlow (c : ℝ) (u : floerCylinderSpace ω H' J' Q) :
    h.endCylinder hE (floerCylinderFlow ω H' J' Q c u) =
      shiftedCylinderFlow ω r G J Q c (h.endCylinder hE u) := by
  refine shiftedCylinderSpace_ext ?_ fun z ↦ by simp
  rcases hE.eq_bot_or_eq_top with rfl | rfl <;> simp

/-- The image of the embedding of an end consists of the shifted cylinders over this end. -/
theorem mem_range_endCylinder_iff {x : shiftedCylinderSpace ω r G J Q} :
    x ∈ range (h.endCylinder (Q := Q) hE) ↔ x.val.1 = σ := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    simp
  · obtain ⟨⟨_, u⟩, hu⟩ := x
    obtain rfl : _ = σ := hx
    have hu' := mem_shiftedCylinderSpace.1 hu
    refine ⟨⟨u, mem_floerCylinderSpace.2 ⟨⟨hu'.contMDiff.of_le (by simp), hu'.apply_add_one,
      fun z ↦ ?_⟩, hu'.mem⟩⟩, Subtype.ext (by simp)⟩
    simpa only [hE.hamiltonian_eq, hE.almostComplex_eq] using
      hu'.isComplexLinearMap_of_eq_bot_or_eq_top hE.eq_bot_or_eq_top z

/-- **The rest points of the translation flow of shifted cylinders** are the images of the rest
points of the translation flows of the two ends `-∞` and `+∞`. -/
theorem exists_endCylinder_eq_of_forall_eq {H₀ H₁ : ℝ → M → ℝ}
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (h₀ : IsFloerEnd r G J ⊥ H₀ J₀) (h₁ : IsFloerEnd r G J ⊤ H₁ J₁)
    {x : shiftedCylinderSpace ω r G J Q} (hx : ∀ c, shiftedCylinderFlow ω r G J Q c x = x) :
    (∃ z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}, h.endCylinder h₀ z.val = x) ∨
      ∃ z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}, h.endCylinder h₁ z.val = x := by
  rcases (forall_shiftedCylinderFlow_eq_iff.1 hx).1 with hx' | hx'
  · obtain ⟨z, rfl⟩ := (h.mem_range_endCylinder_iff h₀).2 hx'
    exact .inl ⟨⟨z, fun c ↦ (h.isEmbedding_endCylinder h₀).injective
      ((h.endCylinder_floerCylinderFlow h₀ c z).trans (hx c))⟩, rfl⟩
  · obtain ⟨z, rfl⟩ := (h.mem_range_endCylinder_iff h₁).2 hx'
    exact .inr ⟨⟨z, fun c ↦ (h.isEmbedding_endCylinder h₁).injective
      ((h.endCylinder_floerCylinderFlow h₁ c z).trans (hx c))⟩, rfl⟩

include h in
/-- **There are finitely many rest points** of the translation flow of shifted cylinders if there
are finitely many one-periodic orbits in `Q` at both ends `-∞` and `+∞`. -/
theorem finite_setOf_forall_shiftedCylinderFlow_eq {H₀ H₁ : ℝ → M → ℝ}
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (h₀ : IsFloerEnd r G J ⊥ H₀ J₀) (h₁ : IsFloerEnd r G J ⊤ H₁ J₁)
    (hfin₀ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
    (hfin₁ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite) :
    {x : shiftedCylinderSpace ω r G J Q | ∀ c, shiftedCylinderFlow ω r G J Q c x = x}.Finite := by
  have := hfin₀.to_subtype
  have := hfin₁.to_subtype
  have := (hω.stationaryCylinderEquiv
    ((h.contMDiff_of_isFloerEnd h₀).of_le (by simp)) J₀ Q).finite_iff.2 ‹_›
  have := (hω.stationaryCylinderEquiv
    ((h.contMDiff_of_isFloerEnd h₁).of_le (by simp)) J₁ Q).finite_iff.2 ‹_›
  exact ((finite_range fun z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z} ↦
    h.endCylinder h₀ z.val).union (finite_range fun z :
      {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z} ↦ h.endCylinder h₁ z.val)).subset
        fun _ hx ↦ h.exists_endCylinder_eq_of_forall_eq h₀ h₁ hx

end SmoothTwoForm.IsNondegenerate.IsFloerHomotopy

end TauCeti
