/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.DoubleCosetGL

/-!
# The components of the adelic quotients for `GL₂` over `ℚ`

For an open subgroup `U` of `GL₂(𝔸_f)`, the components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U` are indexed by
the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U` (`TauCeti.AdelicExamples.GL2.Components`). Strong
approximation for `SL₂` shows that the determinant classifies them: it induces a bijection

`GL₂(ℚ)^+\GL₂(𝔸_f)/U ≃ 𝔸_f^×/ℚ_{>0} det U`,

where `ℚ_{>0}` is `IsDedekindDomain.FiniteAdeleRing.ideleRatPos`.

Since `𝔸_f^× = ℚ_{>0} Ô^×`, there is a single component, `GL₂(𝔸_f) = GL₂(ℚ)^+ U`, as soon as `det U`
contains the everywhere-integral units `Ô^×`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.glPosRat`: the subgroup `GL₂(ℚ)^+` of `GL₂(𝔸_f)`.
* `TauCeti.AdelicExamples.GL2.Components U`: the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U`.
* `TauCeti.AdelicExamples.GL2.componentsEquiv`: the bijection `Components U ≃ 𝔸_f^×/ℚ_{>0} det U`
  induced by the determinant, for open `U`.

## Main results

* `TauCeti.AdelicExamples.GL2.mk_eq_mk_iff_det`: two elements lie in the same double coset exactly
  when their determinants agree modulo `ℚ_{>0} det U`.
* `TauCeti.AdelicExamples.GL2.subsingleton_components`,
  `TauCeti.AdelicExamples.GL2.exists_glpos_mul_eq`: a single component when `Ô^× ⊆ det U`.
* `TauCeti.AdelicExamples.GL2.subsingleton_components_level0`,
  `TauCeti.AdelicExamples.GL2.subsingleton_components_level1`: a single component at the levels
  `K₀(N)` and `K₁(N)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

/-- The group `GL₂(ℚ)^+` of rational matrices of positive determinant, embedded diagonally in
`GL₂(𝔸_f)`. -/
def glPosRat : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
  (GLPos (Fin 2) ℚ).map (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)))

/-- An element of `GL₂(𝔸_f)` lies in `glPosRat` exactly when it is the diagonal image of a rational
matrix of positive determinant. -/
@[simp]
theorem mem_glPosRat_iff {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    g ∈ glPosRat ↔ ∃ q ∈ GLPos (Fin 2) ℚ,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q = g :=
  Subgroup.mem_map

/-- The components of the adelic quotient of level `U`: the double cosets
`GL₂(ℚ)^+\GL₂(𝔸_f)/U`. -/
abbrev Components (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) : Type :=
  DoubleCoset.Quotient (glPosRat : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) U

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-- `SL₂(ℚ)` is contained in `GL₂(ℚ)^+`. -/
private theorem range_toGL_le_glPos :
    (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℚ →* GL (Fin 2) ℚ).range ≤
      GLPos (Fin 2) ℚ := by
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  exact MonoidHom.ker_le_comap _ _

/-- The determinants of the elements of `GL₂(ℚ)^+` are the positive rational ideles. -/
private theorem map_det_glPos_map_unitEmbedding :
    ((GLPos (Fin 2) ℚ).map GeneralLinearGroup.det).map (unitEmbedding ℤ ℚ) = ideleRatPos := by
  rw [GLPos, Subgroup.map_comap_eq_self_of_surjective GeneralLinearGroup.det_surjective]
  ext x
  rw [mem_ideleRatPos_iff, Subgroup.mem_map]
  simp only [Units.mem_posSubgroup]

/-- **The determinant classifies the components.** For open `U`, two elements of `GL₂(𝔸_f)` lie in
the same double coset of `GL₂(ℚ)^+` and `U` exactly when their determinants agree modulo
`ℚ_{>0} det U`. -/
theorem mk_eq_mk_iff_det (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    DoubleCoset.mk glPosRat U g = DoubleCoset.mk glPosRat U h ↔
      (GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det h ∈
        ideleRatPos ⊔ U.map GeneralLinearGroup.det := by
  rw [glPosRat, doubleCosetMk_eq_mk_iff_det range_toGL_le_glPos hU,
    map_det_glPos_map_unitEmbedding]

/-- **The components are indexed by the ideles modulo `ℚ_{>0} det U`.** For an open subgroup `U` of
`GL₂(𝔸_f)` the determinant induces a bijection from the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U` to
`𝔸_f^×/ℚ_{>0} det U`. -/
def componentsEquiv (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    Components U ≃ (FiniteAdeleRing ℤ ℚ)ˣ ⧸ (ideleRatPos ⊔ U.map GeneralLinearGroup.det) :=
  (doubleCosetEquivDet range_toGL_le_glPos hU).trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [map_det_glPos_map_unitEmbedding])).toEquiv

/-- The bijection `componentsEquiv` sends the double coset of `g` to the class of `det g`. -/
@[simp]
theorem componentsEquiv_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    componentsEquiv hU (DoubleCoset.mk glPosRat U g) = (GeneralLinearGroup.det g : _ ⧸ _) :=
  -- `glPosRat` is by definition the image of `GL₂(ℚ)^+` that occurs in `doubleCosetEquivDet`.
  (congrArg (QuotientGroup.quotientMulEquivOfEq (by rw [map_det_glPos_map_unitEmbedding]))
    (doubleCosetEquivDet_mk range_toGL_le_glPos hU g)).trans
      (QuotientGroup.quotientMulEquivOfEq_mk _ _)

/-- The finite ideles of `ℚ` are `ℚ_{>0} det U` when `det U` contains the everywhere-integral
units. -/
private theorem ideleRatPos_sup_map_det_eq_top
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det) :
    ideleRatPos ⊔ U.map GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.2 (ideleRatPos_sup_integralUnits_eq_top.symm.le.trans (sup_le_sup_left hdet _))

/-- **A single component.** If `U` is open and `det U` contains the everywhere-integral units, then
`GL₂(ℚ)^+\GL₂(𝔸_f)/U` has only one element. -/
theorem subsingleton_components (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det) : Subsingleton (Components U) := by
  refine ⟨?_⟩
  rintro ⟨g⟩ ⟨h⟩
  refine (mk_eq_mk_iff_det hU).2 ?_
  rw [ideleRatPos_sup_map_det_eq_top hdet]
  exact Subgroup.mem_top _

/-- **`GL₂(𝔸_f) = GL₂(ℚ)^+ U`** for every open subgroup `U` whose determinants contain the
everywhere-integral units, for instance `GL₂(Ô)`, `K₀(N)` and `K₁(N)`. -/
theorem exists_glpos_mul_eq (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ∃ q ∈ GLPos (Fin 2) ℚ, ∃ u ∈ U,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * u = g := by
  refine exists_mem_map_mul_eq range_toGL_le_glPos hU ?_ g
  rw [map_det_glPos_map_unitEmbedding]
  exact ideleRatPos_sup_map_det_eq_top hdet

/-- At level `K₀(N)`, `N ≠ 0`, there is a single component. -/
theorem subsingleton_components_level0 {N : Ideal ℤ} (hN : N ≠ ⊥) :
    Subsingleton (Components (level0 ℚ N)) :=
  subsingleton_components (isOpen_level0 ℚ hN) (map_det_level0 ℚ N).ge

/-- At level `K₁(N)`, `N ≠ 0`, there is a single component. -/
theorem subsingleton_components_level1 {N : Ideal ℤ} (hN : N ≠ ⊥) :
    Subsingleton (Components (level1 ℚ N)) :=
  subsingleton_components (isOpen_level1 ℚ hN) (map_det_level1 ℚ N).ge

end AdelicExamples.GL2

end TauCeti
