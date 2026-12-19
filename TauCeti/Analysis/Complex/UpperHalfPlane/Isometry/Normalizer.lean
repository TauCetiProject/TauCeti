/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Quotient
public import TauCeti.Topology.MetricSpace.Orbit.Normalizer

/-!
# Normalizers and isometries of hyperbolic quotients

For a discrete torsion-free subgroup `Γ ≤ PGL(2, ℝ)`, the normalizer quotient
`N(Γ) / Γ` is the full isometry group of the hyperbolic orbit space `ℍ / Γ`.
A normalizer representative acts by `[z] ↦ [n • z]`. Orientation-reversing
projective transformations are included, without compactness assumptions.

The identification uses `IsometryEquiv.exists_pgl_lift`: existence of a projective
lift gives surjectivity, and its uniqueness up to left multiplication by `Γ`
gives injectivity. The metric descent is supplied by
`Subgroup.normalizerQuotientOrbitRelQuotientIsometryHom`.
-/

public section

noncomputable section

open scoped MatrixGroups UpperHalfPlane

namespace Subgroup

variable (Γ : Subgroup PGL(2, ℝ)) [DiscreteTopology Γ] [IsMulTorsionFree Γ]

/-- The normalizer quotient of a discrete torsion-free projective real subgroup is the
full isometry group of its hyperbolic orbit space. -/
def normalizerQuotientEquivOrbitRelQuotientIsometryEquiv :
    Γ.normalizerQuotient ≃*
      (MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Γ ℍ) :=
  MulEquiv.ofBijective (Γ.normalizerQuotientOrbitRelQuotientIsometryHom (X := ℍ)) <| by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro e
    obtain ⟨a, ha, hconj, huniq⟩ := e.exists_pgl_lift
    let n : normalizer (Γ : Set PGL(2, ℝ)) :=
      ⟨a, mem_normalizer_iff_map_conj_eq.mpr hconj⟩
    refine ⟨Γ.normalizerQuotientMk n, ?_, ?_⟩
    · apply IsometryEquiv.ext
      intro z
      induction z using Quotient.inductionOn with | h z => ?_
      simpa only [normalizerQuotientMk_apply] using
        (Γ.normalizerQuotientOrbitRelQuotientIsometryHom_mk_apply n z).trans (ha z)
    · intro q hq
      obtain ⟨k, rfl⟩ := Γ.normalizerQuotientMk_surjective q
      apply (Γ.normalizerQuotientMk_eq_iff_exists_mul k n).mpr
      obtain ⟨d, hd⟩ := huniq (k : PGL(2, ℝ)) (fun z ↦ by
        simpa only [normalizerQuotientMk_apply,
          normalizerQuotientOrbitRelQuotientIsometryHom_mk_apply] using
          DFunLike.congr_fun hq (Quotient.mk'' z))
      exact ⟨d, d.property, hd.symm⟩

/-- The normalizer-quotient identification sends `[n]` to the isometry `[z] ↦ [n • z]`. -/
@[simp]
theorem normalizerQuotientEquivOrbitRelQuotientIsometryEquiv_mk_apply
    (n : normalizer (Γ : Set PGL(2, ℝ))) (z : ℍ) :
    Γ.normalizerQuotientEquivOrbitRelQuotientIsometryEquiv (n : Γ.normalizerQuotient)
        (Quotient.mk'' z) = Quotient.mk'' ((n : PGL(2, ℝ)) • z) := by
  simp [normalizerQuotientEquivOrbitRelQuotientIsometryEquiv]

end Subgroup
