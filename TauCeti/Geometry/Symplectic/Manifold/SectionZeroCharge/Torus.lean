/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SectionZeroCharge
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge.Square
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The clutching number of a line over a torus counts the zeros of a section

Let `E` be a complex line bundle over a space `X`, and `u : I² → X` a map of the square agreeing
on opposite edges, read as a map of the torus. The first Chern number of `E` on the torus is
defined by clutching (`TauCeti.torusClutchingNumber`): it is the winding, around the boundary of
the square, of a frame over the two circles `S¹ ∨ S¹` along which the square is glued, measured
against a frame over the whole square. This file identifies it with the number of zeros of a
section, the clutching side of the formula `c₁(E)[T²] = ∑ (indices of the zeros of a section)`.

Let `s` be a continuous section of `E` such that `s ∘ u` vanishes nowhere on the boundary `∂I²`
of the square, that is, nowhere on `S¹ ∨ S¹`. Then the torus clutching number is the zero charge of
`s` on the disc `u ∘ squareDisc` (`ContinuousMap.sectionZeroCharge`), where `TauCeti.squareDisc`
is the radial disc onto the open square: the number of zeros of `s ∘ u` in the torus cut open
along `S¹ ∨ S¹`, counted with their topological multiplicities
(`TauCeti.torusClutchingNumber_eq_sectionZeroCharge`). By the additivity of zero charges
(`ContinuousMap.sectionZeroCharge_eq_sum`), it is the sum of the zero charges of small discs about
the zeros of `s ∘ u`, their local winding numbers.

The proof compares the two sides in one frame. Along `u` the line has a frame `φ` over the whole
square, and `s ∘ u = φ c` for a continuous coordinate `c : I² → ℂ`. Where `s` does not vanish,
`v ↦ v s` is a frame of the line, and on `∂I²` it is a torus frame (`TauCeti.IsTorusFrame`), so
the torus clutching number is the degree of its transition `c` to `φ` around `∂I²`
(`TauCeti.relativeClutchingNumber_eq_squareBoundaryDegree`). The zero charge is that of `c`
(`ContinuousMap.sectionZeroCharge_eq_zeroCharge`), and the argument principle on the square
(`ContinuousMap.zeroCharge_squareDisc_eq_squareBoundaryDegree`) identifies the two.

## Main results

* `TauCeti.torusClutchingNumber_eq_sectionZeroCharge`: the torus clutching number of a line is the
  zero charge on the open square of a section that vanishes nowhere on the two circles of the
  torus.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Euler class as the obstruction to a nonvanishing section).
-/

public section

noncomputable section

open Bundle Module Set
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- **The torus clutching number counts the zeros of a section.** Let `E` be a complex line bundle
over `X` with a continuous section `s`, and `u : I² → X` a map of the square agreeing on opposite
edges, read as a map of the torus. If `s ∘ u` vanishes nowhere on the boundary `∂I²` of the
square, then the first Chern number of `E` on the torus `u` is the zero charge of `s` on the disc
`u ∘ squareDisc`, the number of zeros of `s ∘ u` in the open square counted with their
topological multiplicities. -/
theorem torusClutchingNumber_eq_sectionZeroCharge {u : C(Fin 2 → I, X)}
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ r, u ![r, 1] = u ![r, 0]) {s : ∀ x, E x}
    (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hs₀ : ∀ y ∈ Cube.boundary (Fin 2), s (u y) ≠ 0) :
    torusClutchingNumber ℂ E u =
      ContinuousMap.sectionZeroCharge ⟨fun x ↦ TotalSpace.mk' ℂ x (s x), hs⟩
        (u.comp squareDisc) := by
  classical
  -- A frame `φ` along the whole square, and the coordinate `c` of `s ∘ u` in it.
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := ℂ) (E := E) (map_continuous u)
  let c : C(Fin 2 → I, ℂ) :=
    ⟨fun y ↦ (φ y).symm (s (u y)),
      continuous_symm_apply_of_continuous_frame hφ (hs.comp u.continuous)⟩
  have hc (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) : c y ≠ 0 :=
    (φ y).symm.map_ne_zero_iff.2 (hs₀ y hy)
  -- The frame `v ↦ v • s` where `s` does not vanish, completed by `φ`.
  let τ : ∀ y, ℂ ≃L[ℂ] E (u y) := fun y ↦
    if h : s (u y) = 0 then φ y else (VectorBundle.lineCoord (F := ℂ) (finrank_self ℂ) h).symm
  have hτ (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) (v : ℂ) : τ y v = v • s (u y) := by
    simp [τ, hs₀ y hy, VectorBundle.lineCoord_symm_apply]
  -- On opposite edges `τ` is `v ↦ v • s` at the same point of `X`.
  have hsmul {x x' : X} (h : x = x') (v : ℂ) :
      TotalSpace.mk' ℂ x (v • s x) = TotalSpace.mk' ℂ x' (v • s x') := by
    rw [h]
  have hframe : IsTorusFrame u τ :=
    { continuousOn :=
        ((continuous_snd.smul_totalSpace
          ((hs.comp u.continuous).comp continuous_fst)).continuousOn).congr
          fun q hq ↦ by rw [hτ q.1 hq.1]; rfl
      right_eq_left := fun t v ↦ by
        rw [hτ _ ⟨0, Or.inr rfl⟩, hτ _ ⟨0, Or.inl rfl⟩]
        exact hsmul (hR t) v
      top_eq_bottom := fun r v ↦ by
        rw [hτ _ ⟨1, Or.inr rfl⟩, hτ _ ⟨1, Or.inl rfl⟩]
        exact hsmul (hT r) v }
  -- Both sides are read off the coordinate `c`.
  rw [hframe.torusClutchingNumber_eq, relativeClutchingNumber_eq_squareBoundaryDegree u τ hφ,
    ContinuousMap.sectionZeroCharge_eq_zeroCharge _ (g := fun z ↦ u (squareDisc z))
      (φ := fun z ↦ φ (squareDisc z))
      (hφ.comp ((squareDisc.continuous.comp continuous_fst).prodMk continuous_snd))
      (c := c.comp squareDisc) fun z ↦ by simp [c],
    ContinuousMap.id_zeroCharge_comp]
  refine (c.zeroCharge_squareDisc_eq_squareBoundaryDegree hc fun y hy ↦ ?_).symm
  -- On the boundary the transition from `τ` to `φ` is multiplication by `c`.
  have hdet : LinearMap.det (((τ y).trans (φ y).symm).toLinearEquiv : ℂ →ₗ[ℂ] ℂ) = c y := by
    rw [LinearMap.det_ring]
    simp [c, hτ y hy]
  rw [ContinuousLinearEquiv.coe_normalizedDet, hdet]

end TauCeti
