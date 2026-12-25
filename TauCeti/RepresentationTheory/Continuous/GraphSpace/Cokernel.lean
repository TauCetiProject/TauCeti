/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.HermitianDilation
public import TauCeti.RepresentationTheory.Continuous.KernelCokernel
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# The cokernel of an equivariant closed operator

Let `f : E → F` be a closed densely defined operator between Hilbert spaces, commuting with unitary
representations `π` and `ρ` of a group `G`. As an intertwining map on its graph space
(`LinearPMap.graphSndIntertwiningMap`) it has a kernel and a cokernel, on which `G` acts. The
kernel is `ker f` with the restriction of `π` (`LinearPMap.kerRepresentationGraphSndEquiv`). When
the range of `f` is closed, the cokernel is `ker f†` with the restriction of `ρ`
(`LinearPMap.cokerRepresentationGraphSndEquiv`): the class of `w` corresponds to the orthogonal
projection of `w` to the complement of the range, which is `ker f†`
(`LinearPMap.orthogonal_range_eq_ker_adjoint`).

## Main declarations

* `LinearPMap.cokerRepresentationGraphSndEquiv`: the equivalence of the cokernel representation of
  `f` with the restriction of `ρ` to `ker f†`.
* `LinearPMap.cokerRepresentationGraphSndEquiv_symm_apply`: its inverse sends a vector of `ker f†`
  to its class.
* `LinearPMap.coe_cokerRepresentationGraphSndEquiv_apply_mk`: it sends the class of `w` to the
  orthogonal projection of `w` onto the complement of the range.
* `LinearPMap.quotientMk_apply_add`: values of `f` vanish in the cokernel.
-/

public section

namespace LinearPMap

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {f : E →ₗ.[𝕜] F} {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
  (hf : f.IsEquivariant π ρ) (hcl : f.IsClosed) (hd : Dense (f.domain : Set E))
  (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)
  (hR : _root_.IsClosed (LinearMap.range f.toFun : Set F))

omit [CompleteSpace E] [CompleteSpace F] in
/-- Adding a value of `f` to a vector does not change its class in the cokernel of `f`. -/
theorem quotientMk_apply_add (x : f.domain) (w : F) :
    (Submodule.Quotient.mk (f x + w) :
        F ⧸ (graphSndIntertwiningMap hf).toContinuousLinearMap.range) =
      Submodule.Quotient.mk w := by
  rw [Submodule.Quotient.eq, add_sub_cancel_right, toContinuousLinearMap_graphSndIntertwiningMap,
    range_graphSnd]
  exact LinearMap.mem_range_self f.toFun x

include hcl hR in
/-- **The cokernel of `f` as a representation.** For a closed densely defined operator `f` with
closed range, commuting with unitary representations `π` and `ρ`, the cokernel representation of the
intertwining map `LinearPMap.graphSndIntertwiningMap` is equivalent to the restriction of `ρ` to the
kernel of the adjoint `f†`, which is the orthogonal complement of the range of `f`. -/
noncomputable def cokerRepresentationGraphSndEquiv :
    (graphSndIntertwiningMap hf).cokerRepresentation.Equiv
      (hf.adjoint hd hπu hρu).kerRepresentation :=
  have := hcl.completeSpace_graphSpace
  have hGu := isUnitary_graphSpaceRepresentation hf hπu hρu
  have : CompleteSpace (graphSndIntertwiningMap hf).toContinuousLinearMap.range := by
    rw [toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd]
    exact hR.completeSpace_coe
  ((graphSndIntertwiningMap hf).cokerEquivKerAdjoint hGu hρu).trans <| .mk
    (LinearIsometryEquiv.ofEq _ _ <| by
      rw [ContIntertwiningMap.toContinuousLinearMap_adjoint,
        toContinuousLinearMap_graphSndIntertwiningMap, ← ContinuousLinearMap.orthogonal_range,
        range_graphSnd, orthogonal_range_eq_ker_adjoint hd]).toContinuousLinearEquiv
    fun g ↦ by
      ext v
      simp

/-- `LinearPMap.cokerRepresentationGraphSndEquiv` sends the class of `w` to the orthogonal
projection of `w` onto the orthogonal complement of the range of `f`, which is `ker f†`. -/
@[simp]
theorem coe_cokerRepresentationGraphSndEquiv_apply_mk (w : F) :
    (cokerRepresentationGraphSndEquiv hf hcl hd hπu hρu hR (Submodule.Quotient.mk w) : F) =
      (LinearMap.range f.toFun)ᗮ.orthogonalProjectionOnto w := by
  have := hcl.completeSpace_graphSpace
  have hrange : (graphSndIntertwiningMap hf).toContinuousLinearMap.range =
      LinearMap.range f.toFun := by
    rw [toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd]
  have : CompleteSpace (graphSndIntertwiningMap hf).toContinuousLinearMap.range :=
    hrange ▸ hR.completeSpace_coe
  rw [cokerRepresentationGraphSndEquiv, ContRepresentation.Equiv.trans_apply,
    ContRepresentation.Equiv.mk_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_ofEq_apply, ContIntertwiningMap.coe_cokerEquivKerAdjoint_apply_mk,
    ← Submodule.starProjection_apply, ← Submodule.starProjection_apply]
  simp only [hrange]

/-- The inverse of `LinearPMap.cokerRepresentationGraphSndEquiv` sends a vector of `ker f†` to its
class. -/
@[simp]
theorem cokerRepresentationGraphSndEquiv_symm_apply (v : f†.ker) :
    (cokerRepresentationGraphSndEquiv hf hcl hd hπu hρu hR).symm v =
      Submodule.Quotient.mk (v : F) := by
  have := hR.completeSpace_coe
  have hv : (v : F) ∈ (LinearMap.range f.toFun)ᗮ := by
    rw [orthogonal_range_eq_ker_adjoint hd]
    exact v.property
  apply EquivLike.injective (cokerRepresentationGraphSndEquiv hf hcl hd hπu hρu hR)
  ext
  rw [ContRepresentation.Equiv.apply_symm_apply, coe_cokerRepresentationGraphSndEquiv_apply_mk,
    ← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr hv]

/-- `LinearPMap.cokerRepresentationGraphSndEquiv` sends the class of a vector of `ker f†` to this
vector. -/
@[simp]
theorem cokerRepresentationGraphSndEquiv_apply_mk_coe (v : f†.ker) :
    cokerRepresentationGraphSndEquiv hf hcl hd hπu hρu hR (Submodule.Quotient.mk (v : F)) = v := by
  rw [← cokerRepresentationGraphSndEquiv_symm_apply hf hcl hd hπu hρu hR,
    ContRepresentation.Equiv.apply_symm_apply]

end LinearPMap
