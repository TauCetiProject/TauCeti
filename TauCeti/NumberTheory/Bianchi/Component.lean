/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Projective
public import TauCeti.NumberTheory.Bianchi.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient

/-!
# Projective images of Bianchi component groups

`bianchiGLMap` takes a matrix over an embedded field `K` to its class in `PSL(2, ℂ)`
without choosing a square root of the determinant. On integral special linear matrices it
agrees with `bianchiMap`.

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

namespace TauCeti

variable {K : Type*} [Field K] (ι : K →+* ℂ)

/-- The projective action homomorphism `GL₂(K) → PSL₂(ℂ)` for the embedding `ι`. -/
noncomputable def bianchiGLMap : GL (Fin 2) K →* PSL(2, ℂ) :=
  ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.toMonoidHom.comp
    ((ProjGenLinGroup.map ι).comp ProjGenLinGroup.mk)

/-- The image in `PSL₂(ℂ)` is the projective class of the entrywise complex matrix. -/
theorem bianchiGLMap_apply (g : GL (Fin 2) K) :
    bianchiGLMap ι g = ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed
      (ProjGenLinGroup.mk (GeneralLinearGroup.map ι g)) := by
  rw [bianchiGLMap, MonoidHom.comp_apply, MonoidHom.comp_apply, ProjGenLinGroup.map_mk,
    MulEquiv.coe_toMonoidHom]

/-- Exactly the scalar matrices act trivially. -/
@[simp]
theorem ker_bianchiGLMap : (bianchiGLMap ι).ker = Subgroup.center (GL (Fin 2) K) := by
  rw [bianchiGLMap, MonoidHom.ker_comp_of_injective _ _
    ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.injective,
    MonoidHom.ker_comp_of_injective _ _ (ProjGenLinGroup.map_injective ι.injective),
    ProjGenLinGroup.ker_mk]

/-- Restricting the general linear map to integral determinant-one matrices recovers the
Bianchi homomorphism. -/
@[simp]
theorem bianchiGLMap_map_toGL (g : SL(2, 𝓞 K)) :
    bianchiGLMap ι (GeneralLinearGroup.map (algebraMap (𝓞 K) K) (SpecialLinearGroup.toGL g)) =
      bianchiMap K ι g := by
  -- Compare the two projective classes in `PGL₂(ℂ)`.
  rw [bianchiGLMap_apply, ← MulEquiv.eq_symm_apply,
    ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed_symm_apply, bianchiMap_apply]
  rw [ProjectiveSpecialLinearGroup.toPGL_mk, SpecialLinearGroup.toGL_map,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

namespace Gamma0Component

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
  simp only [bianchiGLMap, ← Subgroup.map_map]
  rw [Subgroup.relIndex_map_map_of_injective _ _
      ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.injective,
    Subgroup.relIndex_map_map_of_injective _ _ (ProjGenLinGroup.map_injective ι.injective),
    relIndex_map_mk_inf_range_toGL, units_sq_index_eq]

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

end Gamma0Component

end TauCeti
