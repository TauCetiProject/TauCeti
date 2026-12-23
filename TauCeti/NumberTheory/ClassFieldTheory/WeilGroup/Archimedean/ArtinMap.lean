/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
public import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The arithmetic local Artin maps of `ℝ` and `ℂ`

The identifications `W_ℂ = ℂˣ` and `W_ℝ^ab ≅ ℝˣ` (`WeilGroupReal.topologicalAbelianizationEquiv`,
through the reciprocity norm) belong to the geometric normalization of reciprocity. The
arithmetic normalization, the one of the nonarchimedean Artin map `weilArtinMap`, composes them
with inversion `ContinuousMulEquiv.inv`: these are `WeilGroupComplex.localWeilArtinEquiv` and
`WeilGroupReal.localWeilArtinEquiv`. With them the Weil norm of the Artin symbol of `x` is the
inverse `|x|_v⁻¹` of the normalized absolute value at every place, as is proved in
`TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Norm`.

## References

* B. H. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.
* T. J. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

namespace WeilGroupComplex

/-- **The arithmetic local Artin map of `ℂ`**, `z ↦ z⁻¹` from `ℂˣ` onto `W_ℂ = ℂˣ`. It is the
identification `W_ℂ = ℂˣ` composed with inversion, so that the Weil norm of the Artin symbol of
`z` is `|z|_ℂ⁻¹` (`coe_absNorm_localWeilArtinEquiv`), as for the arithmetic Artin map of a
nonarchimedean local field. -/
def localWeilArtinEquiv : ℂˣ ≃ₜ* WeilGroupComplex :=
  ContinuousMulEquiv.inv ℂˣ

/-- The arithmetic Artin symbol of `z ∈ ℂˣ` is `z⁻¹ ∈ W_ℂ`. -/
@[simp]
theorem localWeilArtinEquiv_apply (z : ℂˣ) : localWeilArtinEquiv z = z⁻¹ :=
  ContinuousMulEquiv.inv_apply _ z

/-- The inverse of the arithmetic Artin map of `ℂ` is again `w ↦ w⁻¹`. -/
@[simp]
theorem localWeilArtinEquiv_symm_apply (w : WeilGroupComplex) :
    localWeilArtinEquiv.symm w = w⁻¹ := by
  rw [localWeilArtinEquiv, ContinuousMulEquiv.symm_inv, ContinuousMulEquiv.inv_apply]

end WeilGroupComplex

namespace WeilGroupReal

/-- **The arithmetic local Artin map of `ℝ`**, `ℝˣ ≃ₜ* W_ℝ^ab`: it sends `x` to the class on which
the reciprocity norm takes the value `x⁻¹`. It is the identification
`topologicalAbelianizationEquiv` composed with inversion, so that the Weil norm of the Artin symbol
of `x` is `|x|⁻¹` (`coe_absNormAbelianization_localWeilArtinEquiv`), as for the arithmetic Artin map
of a nonarchimedean local field. -/
def localWeilArtinEquiv : ℝˣ ≃ₜ* TopologicalAbelianization WeilGroupReal :=
  (ContinuousMulEquiv.inv ℝˣ).trans topologicalAbelianizationEquiv.symm

/-- The arithmetic Artin symbol of `x ∈ ℝˣ` is the class on which the reciprocity norm takes the
value `x⁻¹`. -/
theorem localWeilArtinEquiv_apply (x : ℝˣ) :
    localWeilArtinEquiv x = topologicalAbelianizationEquiv.symm x⁻¹ := by
  rw [localWeilArtinEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.inv_apply]

/-- The reciprocity norm takes the value `x⁻¹` on the arithmetic Artin symbol of `x ∈ ℝˣ`. -/
@[simp]
theorem topologicalAbelianizationEquiv_localWeilArtinEquiv (x : ℝˣ) :
    topologicalAbelianizationEquiv (localWeilArtinEquiv x) = x⁻¹ := by
  rw [localWeilArtinEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The inverse of the arithmetic Artin map of `ℝ` sends a class to the inverse of its image under
`topologicalAbelianizationEquiv`. -/
@[simp]
theorem localWeilArtinEquiv_symm_apply (w : TopologicalAbelianization WeilGroupReal) :
    localWeilArtinEquiv.symm w = (topologicalAbelianizationEquiv w)⁻¹ := by
  rw [ContinuousMulEquiv.symm_apply_eq, localWeilArtinEquiv_apply, inv_inv,
    ContinuousMulEquiv.symm_apply_apply]

/-- The inverse of the arithmetic Artin map of `ℝ` sends the class of `w` to the inverse of its
reciprocity norm. -/
theorem localWeilArtinEquiv_symm_mk (w : WeilGroupReal) :
    localWeilArtinEquiv.symm (w : TopologicalAbelianization WeilGroupReal) = (norm w)⁻¹ := by
  simp

end WeilGroupReal

end TauCeti.ClassFieldTheory
