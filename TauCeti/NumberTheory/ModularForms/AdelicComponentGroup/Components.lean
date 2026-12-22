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
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.StrongApproximation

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

/-- **The determinant classifies the components.** For open `U`, two elements of `GL₂(𝔸_f)` lie in
the same double coset of `GL₂(ℚ)^+` and `U` exactly when their determinants agree modulo
`ℚ_{>0} det U`. -/
theorem mk_eq_mk_iff_det (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    DoubleCoset.mk glPosRat U g = DoubleCoset.mk glPosRat U h ↔
      (GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det h ∈
        ideleRatPos ⊔ U.map GeneralLinearGroup.det := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨_, hq', u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := mem_glPosRat_iff.1 hq'
    -- `(det g)⁻¹ det(q g u) = det q · det u`.
    rw [map_mul, map_mul, mul_right_comm _ (GeneralLinearGroup.det g),
      mul_comm (GeneralLinearGroup.det g)⁻¹, mul_inv_cancel_right]
    exact Subgroup.mul_mem_sup
      (mem_ideleRatPos_iff.2 ⟨_, hq, (GeneralLinearGroup.map_det _ _).symm⟩)
      (Subgroup.mem_map_of_mem _ hu)
  · intro hgh
    obtain ⟨_, hq', _, ⟨u, hu, rfl⟩, hqu⟩ := Subgroup.mem_sup.1 hgh
    obtain ⟨q, hq, rfl⟩ := mem_ideleRatPos_iff.1 hq'
    -- After multiplication by `diag(q, 1)` and `u` the determinants agree.
    let d : GL (Fin 2) ℚ := GeneralLinearGroup.diagonal ![q, 1]
    have hd : GeneralLinearGroup.det d = q := by
      ext
      simp [d]
    have hd' : GeneralLinearGroup.det
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) d) = unitEmbedding ℤ ℚ q :=
      (GeneralLinearGroup.map_det _ _).trans (congrArg (unitEmbedding ℤ ℚ) hd)
    obtain ⟨γ, w, hw, hγw⟩ := exists_specialLinearGroup_mul_mul_eq hU
      (g := GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) d * g * u) (h := h) <| by
        -- `det(d g u) = q · det g · det u = det g · (det g)⁻¹ det h`.
        rw [map_mul, map_mul, hd', mul_right_comm _ (GeneralLinearGroup.det g), hqu,
          mul_comm _ (GeneralLinearGroup.det g), mul_inv_cancel_left]
    refine ⟨_, mem_glPosRat_iff.2 ⟨SpecialLinearGroup.toGL γ * d, ?_, rfl⟩, u * w, mul_mem hu hw,
      ?_⟩
    · rw [mem_glpos, map_mul, hd]
      simpa using hq
    · rw [← hγw, map_mul]
      simp only [mul_assoc]

/-- **The components are indexed by the ideles modulo `ℚ_{>0} det U`.** For an open subgroup `U` of
`GL₂(𝔸_f)` the determinant induces a bijection from the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U` to
`𝔸_f^×/ℚ_{>0} det U`. -/
def componentsEquiv (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    Components U ≃ (FiniteAdeleRing ℤ ℚ)ˣ ⧸ (ideleRatPos ⊔ U.map GeneralLinearGroup.det) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ (GeneralLinearGroup.det g : _ ⧸ (ideleRatPos ⊔ U.map _)))
      fun _ _ h ↦ QuotientGroup.eq.2 ((mk_eq_mk_iff_det hU).1 (DoubleCoset.eq''.2 h))) <| by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact (mk_eq_mk_iff_det hU).2 (QuotientGroup.eq.1 hgh)
    · rintro ⟨x⟩
      obtain ⟨g, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) x
      exact ⟨DoubleCoset.mk glPosRat U g, rfl⟩

/-- The bijection `componentsEquiv` sends the double coset of `g` to the class of `det g`. -/
@[simp]
theorem componentsEquiv_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    componentsEquiv hU (DoubleCoset.mk glPosRat U g) = (GeneralLinearGroup.det g : _ ⧸ _) :=
  (rfl)

/-- **A single component.** If `U` is open and `det U` contains the everywhere-integral units, then
`GL₂(ℚ)^+\GL₂(𝔸_f)/U` has only one element. -/
theorem subsingleton_components (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det) : Subsingleton (Components U) := by
  refine ⟨?_⟩
  rintro ⟨g⟩ ⟨h⟩
  refine (mk_eq_mk_iff_det hU).2 ?_
  rw [eq_top_iff.2 (ideleRatPos_sup_integralUnits_eq_top.symm.le.trans (sup_le_sup_left hdet _))]
  exact Subgroup.mem_top _

/-- **`GL₂(𝔸_f) = GL₂(ℚ)^+ U`** for every open subgroup `U` whose determinants contain the
everywhere-integral units, for instance `GL₂(Ô)`, `K₀(N)` and `K₁(N)`. -/
theorem exists_glpos_mul_eq (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ∃ q ∈ GLPos (Fin 2) ℚ, ∃ u ∈ U,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * u = g := by
  have := subsingleton_components hU hdet
  obtain ⟨_, hq', u, hu, h⟩ := DoubleCoset.eq.1
    (Subsingleton.elim (DoubleCoset.mk glPosRat U 1) (DoubleCoset.mk glPosRat U g))
  obtain ⟨q, hq, rfl⟩ := mem_glPosRat_iff.1 hq'
  exact ⟨q, hq, u, hu, by rw [h, mul_one]⟩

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
