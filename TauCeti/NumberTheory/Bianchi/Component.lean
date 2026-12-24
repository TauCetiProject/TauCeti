/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Projective
public import TauCeti.NumberTheory.Bianchi.GeneralLinear
import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient

/-!
# Projective images of Bianchi component groups

For an imaginary quadratic field the image of the determinant-one subgroup has index two
in the image of each `Γ₀(𝔫, 𝔞)`. In particular, at unit level in the principal component,
the smaller group is `bianchi K ι`. The factor of two comes from the square classes of
the **integral units**, not the square classes of the ambient complex field.

See J. E. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over
complex quadratic fields*, §2.2, p. 283.
-/

public section

open Matrix NumberField
open scoped MatrixGroups nonZeroDivisors

namespace TauCeti.Gamma0Component

variable {K : Type*} [Field K] (ι : K →+* ℂ)

variable (𝔫 : Ideal (𝓞 K)) (𝔞 : FractionalIdeal (𝓞 K)⁰ K)

/-- In the principal component the special linear image is the Bianchi image of the
integral `SL₂` level `Γ₀`. -/
theorem map_bianchiGLMap_inf_range_toGL_one [IsFractionRing (𝓞 K) K] :
    (Gamma0Component 𝔫 (1 : FractionalIdeal (𝓞 K)⁰ K) ⊓ SpecialLinearGroup.toGL.range).map
      (bianchiGLMap ι) = ((GL2K0 𝔫).comap SpecialLinearGroup.toGL).map (bianchiMap K ι) := by
  let f := GeneralLinearGroup.map (n := Fin 2) (algebraMap (𝓞 K) K)
  have hdet : GeneralLinearGroup.det.ker.comap f = GeneralLinearGroup.det.ker := by
    ext g
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, GeneralLinearGroup.map_det]
    exact (Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom)
      (IsFractionRing.injective (𝓞 K) K)).eq_iff' (map_one _)
  have hcomp : ((bianchiGLMap ι).comp f).comp SpecialLinearGroup.toGL = bianchiMap K ι :=
    MonoidHom.ext (bianchiGLMap_map_toGL ι)
  -- Pull the determinant condition back to integral matrices before projecting.
  rw [← map_GL2K0, SpecialLinearGroup.range_toGL_eq_ker_det, ← Subgroup.map_inf_comap, hdet]
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det, inf_comm, ← Subgroup.map_comap_eq]
  rw [Subgroup.map_map, Subgroup.map_map, hcomp]

variable [NumberField K]

/-- The index of the special linear image in a projective component group over a number
field is `2 ^ (r + 1)`, where `r` is the unit rank. -/
theorem relIndex_map_bianchiGLMap_inf_range_toGL :
    ((Gamma0Component 𝔫 𝔞 ⊓ SpecialLinearGroup.toGL.range).map (bianchiGLMap ι)).relIndex
      ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)) = 2 ^ (NumberField.Units.rank K + 1) := by
  rw [← units_sq_index_eq, ← relIndex_map_mk_inf_range_toGL 𝔫 𝔞]
  simp only [Subgroup.relIndex_map_map, ker_bianchiGLMap, ProjGenLinGroup.ker_mk]

/-- Over an imaginary quadratic field the projective `SL₂` image has index two at every
level and in every component. -/
theorem relIndex_map_bianchiGLMap_inf_range_toGL_of_isTotallyComplex [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    ((Gamma0Component 𝔫 𝔞 ⊓ SpecialLinearGroup.toGL.range).map (bianchiGLMap ι)).relIndex
      ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)) = 2 := by
  rw [relIndex_map_bianchiGLMap_inf_range_toGL,
    NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K hK, zero_add, pow_one]

/-- At unit level the classical Bianchi group has index two in the projective image of
`GL₂(𝓞 K)` for an imaginary quadratic field. -/
theorem relIndex_bianchi_map_bianchiGLMap_top_one [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    (bianchi K ι).relIndex ((Gamma0Component ⊤ (1 : FractionalIdeal (𝓞 K)⁰ K)).map
      (bianchiGLMap ι)) = 2 := by
  simpa only [map_bianchiGLMap_inf_range_toGL_one, GL2K0_top, Subgroup.comap_top,
    Subgroup.map_top, bianchi_def] using
    relIndex_map_bianchiGLMap_inf_range_toGL_of_isTotallyComplex ι ⊤ 1 hK

end TauCeti.Gamma0Component
