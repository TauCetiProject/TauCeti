/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient.Cube
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing
public import TauCeti.Topology.VectorBundle.Complex.LineFrame

/-!
# Smooth frames of complex lines over a torus

Let `E ⧸ Λ` be a two-dimensional torus, the quotient of a two-dimensional real normed space `E` by
the lattice `Λ` spanned over `ℤ` by a basis `b`, for instance a complex torus `ℂ ⧸ Λ`. Reading the
unit square in the coordinates of `b` (`Module.Basis.cubeToQuotient`) presents the torus as the
square with opposite edges glued, so a complex line bundle `V` over `E ⧸ Λ` has a torus clutching
number along it (`TauCeti.torusClutchingNumber`), its first Chern number.

This file shows that a `C^n` complex line bundle over the torus has a nowhere vanishing `C^n`
section, that is, a `C^n` frame, exactly when its torus clutching number vanishes
(`TauCeti.torusClutchingNumber_cubeToQuotient_eq_zero_iff`). The clutching number
`0` gives a frame over the square that agrees on opposite edges
(`TauCeti.exists_continuous_frame_of_torusClutchingNumber_eq_zero`), which descends to a continuous
nowhere vanishing section over the torus
(`TauCeti.exists_continuous_forall_ne_zero_of_torusClutchingNumber_eq_zero`), and the convex gluing
of local sections by a partition of unity smooths it
(`TauCeti.exists_contMDiffSection_forall_ne_zero_of_continuous`). Conversely, a frame over the
torus frames the line along the square, so the clutching number vanishes
(`TauCeti.torusClutchingNumber_eq_zero_of_continuous_ne_zero`).

For the normal line of an embedded square-zero torus in an almost complex four-manifold, such a
smooth frame is the input in which its normal Cauchy–Riemann operator becomes the operator
`∂bar + ν + μ conj` on functions on the torus
(`TauCeti.SmoothEmbedding.torusTwistSign_lineFrameOperator_normalCauchyRiemannOperator_eq`).

## Main results

* `TauCeti.torusClutchingNumber_cubeToQuotient_eq_zero_iff`: a `C^n` complex line over a lattice
  torus has a nowhere vanishing `C^n` section exactly when its torus clutching number is `0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 10.
-/

public section

open Bundle Module Set Submodule
open scoped Manifold ContDiff unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Basis (Fin 2) ℝ E} {Λ : AddSubgroup E} [DiscreteTopology Λ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {n : ℕ∞}
  {V : E ⧸ Λ → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]

/-- **Smooth frames of complex lines over a torus.** Let `E ⧸ Λ` be the torus of the lattice `Λ`
spanned over `ℤ` by a basis `b` of a two-dimensional real space `E`, and `V` a `C^n` complex line
bundle over it, `dim_ℂ F = 1`. The torus clutching number of `V` along the unit square read in the
coordinates of `b` is `0` exactly when `V` has a nowhere vanishing `C^n` section. -/
theorem torusClutchingNumber_cubeToQuotient_eq_zero_iff
    (hb : (span ℤ (range b)).toAddSubgroup = Λ) (hF : finrank ℂ F = 1) :
    torusClutchingNumber F V (b.cubeToQuotient Λ) = 0 ↔
      ∃ e : Cₛ^n⟮𝓘(ℝ, E); F, V⟯, ∀ x, e x ≠ 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : CompactSpace (E ⧸ Λ) :=
    (b.cubeToQuotient_surjective hb).compactSpace (b.cubeToQuotient Λ).continuous
  rw [torusClutchingNumber_eq_zero_iff_exists_continuous_forall_ne_zero hF
    (b.isQuotientMap_cubeToQuotient hb) fun _ _ ↦ b.cubeToQuotient_eq_cubeToQuotient_iff hb]
  exact ⟨fun ⟨_, hs, hs₀⟩ ↦ exists_contMDiffSection_forall_ne_zero_of_continuous hs hs₀,
    fun ⟨e, he⟩ ↦ ⟨e, e.contMDiff.continuous, he⟩⟩

end TauCeti
