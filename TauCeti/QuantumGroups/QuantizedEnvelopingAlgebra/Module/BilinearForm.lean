/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Bilinear forms and weight spaces

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` with a bilinear form for which the
`K_y` are self-adjoint. Weight spaces on which some `K_y` acts by different scalars are orthogonal.
If `M` is a type-1 weight module and the form is nondegenerate, it is nondegenerate on each weight
space. Both hold for every `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.bilinForm_eq_zero_of_zpow_ne`: orthogonality.
* `TauCeti.QuantizedEnvelopingAlgebra.bilinForm_restrict_weightSpace_nondegenerate`:
  nondegeneracy on each weight space.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- Two weight spaces are orthogonal for a bilinear form as soon as some `K_y` is self-adjoint and
acts on them by different scalars. -/
theorem bilinForm_eq_zero_of_zpow_ne {B : LinearMap.BilinForm K M} {y : Y}
    (hk : ∀ v w, B (k D q y • v) w = B v (k D q y • w)) {μ ν : X}
    (hy : q ^ D.pairing μ y ≠ q ^ D.pairing ν y) {v w : M}
    (hv : v ∈ weightSpace D q M μ) (hw : w ∈ weightSpace D q M ν) : B v w = 0 := by
  have h : LinearMap.IsAdjointPair B B (Algebra.lsmul K K M (k D q y))
      (Algebra.lsmul K K M (k D q y)) := fun v w => by
    simpa only [Algebra.lsmul_coe] using hk v w
  exact h.apply_eq_zero_of_mem_genEigenspace (.of_ne_zero (sub_ne_zero.mpr hy))
    (Module.End.mem_genEigenspace_one.mpr <| by
      simpa only [Algebra.lsmul_coe] using mem_weightSpace.mp hv y)
    (Module.End.mem_genEigenspace_one.mpr <| by
      simpa only [Algebra.lsmul_coe] using mem_weightSpace.mp hw y)

/-- Let `B` be a nondegenerate bilinear form on a type-1 weight module for which every `K_y` is
self-adjoint. Then `B` is nondegenerate on each weight space. This holds for every `q`: weight
spaces on which all `K_y` act by the same scalars are equal, and the others are orthogonal. -/
theorem bilinForm_restrict_weightSpace_nondegenerate {B : LinearMap.BilinForm K M}
    (hk : ∀ y v w, B (k D q y • v) w = B v (k D q y • w))
    (hM : IsTypeOneWeightModule D q M) (hn : B.Nondegenerate) (μ : X) :
    (B.restrict (weightSpace D q M μ)).Nondegenerate := by
  have key {C : LinearMap.BilinForm K M} (hC : ∀ y v w, C (k D q y • v) w = C v (k D q y • w))
      (hs : C.SeparatingLeft) {v : M} (hv : v ∈ weightSpace D q M μ)
      (h0 : ∀ w ∈ weightSpace D q M μ, C v w = 0) : v = 0 := by
    refine LinearMap.separatingLeft_iff_linear_nontrivial.mp hs v <|
      Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM) fun ν w hw => ?_
    rw [LinearMap.zero_apply]
    by_cases h : ∀ y, q ^ D.pairing μ y = q ^ D.pairing ν y
    · exact h0 w (mem_weightSpace.mpr fun y => by rw [mem_weightSpace.mp hw, h])
    · obtain ⟨y, hy⟩ := not_forall.mp h
      exact bilinForm_eq_zero_of_zpow_ne (hC y) hy hv hw
  refine ⟨fun v hv => Subtype.ext (key hk hn.1 v.property fun w hw => ?_),
    fun v hv => Subtype.ext (key (C := B.flip) (fun y v w => ?_)
      (LinearMap.flip_separatingLeft.mpr hn.2) v.property fun w hw => ?_)⟩
  · simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using hv ⟨w, hw⟩
  · rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply, hk]
  · rw [LinearMap.BilinForm.flip_apply]
    simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using hv ⟨w, hw⟩

end TauCeti.QuantizedEnvelopingAlgebra
