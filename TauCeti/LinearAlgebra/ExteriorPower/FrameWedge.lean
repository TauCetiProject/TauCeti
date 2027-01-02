/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Pi

/-!
# Exterior products of frames

In a free module over a domain, a nonzero exterior product detects injectivity.
Over a field, the exterior product of an injective frame determines its range.
A change of basis multiplies this product by the determinant. A projection along
a nonzero vector makes the product vanish exactly when the vector belongs to the
range of the original injective frame. The coordinates of the
product in the exterior basis are the Plücker coordinates of the columns in the
original basis, even when the basis is infinite. The same vanishing criterion
applies to these coordinates.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 2.15 and 2.17,
  pp. 22–23, and Proposition 2.24, pp. 25–26.
-/

public section

open Set Set.powersetCard Module Matrix

open TauCeti

section
variable {𝕜 R : Type*} [CommRing 𝕜] [AddCommGroup R] [Module 𝕜 R] {k : ℕ}

namespace LinearMap

/-- The exterior product of the columns of the frame. -/
noncomputable def frameWedge (B : (Fin k → 𝕜) →ₗ[𝕜] R) : ⋀[𝕜]^k R :=
  exteriorPower.ιMulti 𝕜 k (fun j ↦ B (Pi.single j 1))

/-- Express the frame wedge in terms of the columns. -/
theorem frameWedge_def (B : (Fin k → 𝕜) →ₗ[𝕜] R) :
    frameWedge B = exteriorPower.ιMulti 𝕜 k (fun j ↦ B (Pi.single j 1)) := (rfl)

/-- The exterior power of a map sends the wedge of a frame to the wedge of its image. -/
theorem frameWedge_comp {S : Type*} [AddCommGroup S] [Module 𝕜 S]
    (L : R →ₗ[𝕜] S) (B : (Fin k → 𝕜) →ₗ[𝕜] R) :
    frameWedge (L.comp B) = exteriorPower.map k L (frameWedge B) := by
  simp only [frameWedge_def, exteriorPower.map_apply_ιMulti, comp_apply,
    Function.comp_def]

/-- A coordinate change scales the exterior product by its determinant. -/
theorem frameWedge_comp_eq_det_smul (B : (Fin k → 𝕜) →ₗ[𝕜] R)
    (D : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) :
    frameWedge (B.comp D) = D.det • frameWedge B := by
  have h := (Pi.basisFun 𝕜 (Fin k)).map_ιMulti_eq_det_smul_of_comp_eq
    LinearMap.id (B.comp D) B D
    (LinearMap.id_comp _)
  simpa only [exteriorPower.map_apply_ιMulti, LinearMap.id_apply, Function.comp_def,
    Pi.basisFun_apply, frameWedge_def] using h

end LinearMap

end

section

variable {𝕜 R ι : Type*} [CommRing 𝕜] [AddCommGroup R] [Module 𝕜 R] {k : ℕ}
  [LinearOrder ι] (b : Module.Basis ι 𝕜 R) {B : (Fin k → 𝕜) →ₗ[𝕜] R}

namespace LinearMap

/-- The exterior basis reads the Plücker coordinates of the columns of a frame. -/
theorem repr_frameWedge (B : (Fin k → 𝕜) →ₗ[𝕜] R) :
    ⇑((b.exteriorPower k).repr (frameWedge B)) =
      plucker (fun i j ↦ b.repr (B (Pi.single i 1)) j) := by
  funext s
  simp only [frameWedge_def, Module.Basis.exteriorPower_repr_ιMulti]

/-- The minor of the columns indexed by `s` is the determinant of the frame followed by
projection onto the corresponding basis coordinates. -/
theorem plucker_eq_det_pi_coord_comp (B : (Fin k → 𝕜) →ₗ[𝕜] R) (s : powersetCard ι k) :
    plucker (fun i j ↦ b.repr (B (Pi.single i 1)) j) s =
      LinearMap.det ((LinearMap.pi fun i ↦ b.coord (ofFinEmbEquiv.symm s i)).comp B) := by
  rw [plucker_apply, ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, LinearMap.toMatrix'_apply,
    LinearMap.comp_apply, LinearMap.pi_apply, Module.Basis.coord_apply]

/-- The Plücker coordinates of the columns detect injectivity of a frame. -/
theorem _root_.Module.Basis.plucker_ne_zero_iff [IsDomain 𝕜] :
    plucker (fun i j ↦ b.repr (B (Pi.single i 1)) j) ≠ 0 ↔
      Function.Injective B := by
  rw [TauCeti.plucker_ne_zero_iff, B.injective_iff_linearIndependent_single]
  have hc : Function.Injective (LinearMap.pi b.coord) := by
    intro x y h
    refine b.ext_elem_iff.mpr fun i ↦ ?_
    simpa only [LinearMap.pi_apply, Module.Basis.coord_apply] using congrFun h i
  have he : (LinearMap.pi b.coord) ∘ (fun i ↦ B (Pi.single i 1)) =
      fun i j ↦ b.repr (B (Pi.single i 1)) j := by
    funext i j
    rw [Function.comp_apply, LinearMap.pi_apply, Module.Basis.coord_apply]
  rw [← he, (LinearMap.pi b.coord).linearIndependent_iff (LinearMap.ker_eq_bot.mpr hc)]

/-- Precomposition scales the Plücker coordinates by the determinant. -/
theorem plucker_comp_eq_det_smul (B : (Fin k → 𝕜) →ₗ[𝕜] R)
    (D : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) :
    plucker (fun i j ↦ b.repr (B.comp D (Pi.single i 1)) j) =
      D.det • plucker (fun i j ↦ b.repr (B (Pi.single i 1)) j) := by
  rw [← repr_frameWedge, ← repr_frameWedge, frameWedge_comp_eq_det_smul,
    map_smul, FunLike.coe_smul]

end LinearMap

end

section

variable {𝕜 R : Type*} [CommRing 𝕜] [IsDomain 𝕜] [AddCommGroup R] [Module 𝕜 R]
  [Module.Free 𝕜 R] {k : ℕ} {B : (Fin k → 𝕜) →ₗ[𝕜] R}

/-- In a free module over an integral domain, the wedge of a frame is nonzero
exactly when the frame is injective. -/
theorem LinearMap.frameWedge_ne_zero_iff : B.frameWedge ≠ 0 ↔ Function.Injective B := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex 𝕜 R) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis 𝕜 R
  rw [← b.plucker_ne_zero_iff, ← LinearMap.repr_frameWedge]
  simp only [ne_eq, FunLike.coe_zero_iff, LinearEquiv.map_eq_zero_iff]

end

section

variable {𝕜 R : Type*} [Field 𝕜] [AddCommGroup R] [Module 𝕜 R] {k : ℕ}
  {B : (Fin k → 𝕜) →ₗ[𝕜] R}

open LinearMap (frameWedge frameWedge_def frameWedge_ne_zero_iff)

/-- For an injective frame, a vector is in the range if and only if its exterior product
with the frame wedge vanishes. -/
theorem Function.Injective.mem_range_iff_ι_mul_frameWedge_eq_zero
    (hb : Function.Injective B) (v : R) :
    v ∈ LinearMap.range B ↔
      ExteriorAlgebra.ι 𝕜 v * (frameWedge B : ExteriorAlgebra 𝕜 R) = 0 := by
  have hi := B.injective_iff_linearIndependent_single.mp hb
  rw [(Pi.basisFun 𝕜 (Fin k)).range_eq_span_comp B]
  simp only [Function.comp_def, Pi.basisFun_apply]
  rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hi, frameWedge_def]

/-- Two proportional frame wedges give the same range if the first frame is injective. -/
theorem Function.Injective.range_eq_of_frameWedge_eq_smul {D : (Fin k → 𝕜) →ₗ[𝕜] R} {c : 𝕜}
    (hb : Function.Injective B) (he : frameWedge B = c • frameWedge D) :
    LinearMap.range B = LinearMap.range D := by
  have hi := B.injective_iff_linearIndependent_single.mp hb
  rw [(Pi.basisFun 𝕜 (Fin k)).range_eq_span_comp B, (Pi.basisFun 𝕜 (Fin k)).range_eq_span_comp D]
  simp only [Function.comp_def, Pi.basisFun_apply]
  exact TauCeti.exteriorPower.span_range_eq_of_ιMulti_eq_smul hi he

/-- An exterior product of independent columns determines their span. -/
theorem Function.Injective.range_eq_of_frameWedge_eq {D : (Fin k → 𝕜) →ₗ[𝕜] R}
    (hb : Function.Injective B) (he : frameWedge B = frameWedge D) :
    LinearMap.range B = LinearMap.range D :=
  hb.range_eq_of_frameWedge_eq_smul (c := 1) (by rwa [one_smul])

/-- Project along a nonzero vector. The wedge of the projected frame vanishes
exactly when the range of the original injective frame contains the vector. -/
theorem Ne.exists_frameWedge_comp_eq_zero_iff_mem_range {v : R} (hv : v ≠ 0) :
    ∃ L : R →ₗ[𝕜] R, ∀ {k : ℕ} (B : (Fin k → 𝕜) →ₗ[𝕜] R), Function.Injective B →
      (frameWedge (L.comp B) = 0 ↔ v ∈ LinearMap.range B) := by
  obtain ⟨W, hW⟩ := (Submodule.span 𝕜 {v}).exists_isCompl
  let P := W.projection (Submodule.span 𝕜 {v}) hW.symm
  refine ⟨P, ?_⟩
  intro k B hi
  have hker : LinearMap.ker P = Submodule.span 𝕜 {v} := Submodule.ker_projection hW.symm
  rw [← not_iff_not, ← ne_eq, frameWedge_ne_zero_iff,
    ← Submodule.disjoint_span_singleton' hv, ← hker, LinearMap.disjoint_ker_iff_injOn,
    LinearMap.coe_comp, LinearMap.coe_range]
  exact ⟨Function.Injective.injOn_range, fun h ↦ (h.injective_iff _ Set.Subset.rfl).mpr hi⟩

end

/-- Project along a nonzero vector. The Plücker coordinates of the projected frame
vanish precisely when the range of the original injective frame contains the vector. -/
theorem Ne.exists_plucker_comp_eq_zero_iff_mem_range {𝕜 R ι : Type*} [Field 𝕜]
    [AddCommGroup R] [Module 𝕜 R] [LinearOrder ι] {v : R} (hv : v ≠ 0)
    (b : Module.Basis ι 𝕜 R) :
    ∃ L : R →ₗ[𝕜] R, ∀ {k : ℕ} (B : (Fin k → 𝕜) →ₗ[𝕜] R), Function.Injective B →
      (plucker (fun i j ↦ b.repr (L.comp B (Pi.single i 1)) j) = 0 ↔
        v ∈ LinearMap.range B) := by
  obtain ⟨L, hL⟩ := hv.exists_frameWedge_comp_eq_zero_iff_mem_range (𝕜 := 𝕜)
  refine ⟨L, ?_⟩
  intro k B hi
  rw [← not_iff_not, ← ne_eq, b.plucker_ne_zero_iff,
    ← LinearMap.frameWedge_ne_zero_iff, ne_eq, hL B hi]
