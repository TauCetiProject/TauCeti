/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.KernelDeterminant
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
import TauCeti.Analysis.Complex.Sqrt.OfReal

/-!
# The positive square root of the adjoint modulus

For a Borel subgroup with its torus projection, the kernel of the differential
is the Lie algebra of the unipotent radical. Its adjoint determinant gives the
normalizing factor for induction. On compact subgroups this factor is trivial.
-/

public noncomputable section

open WithConv ValuativeRel

namespace TauCeti.LocalIntegration

open scoped PointTopology

section

variable {R H k : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Field k] [Algebra R k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

variable (R H k) in
/-- The positive square root of the adjoint modulus on local points, as a complex character. -/
def adjointModulusSqrt : WithConv (H →ₐ[R] k) →ₜ* ℂˣ :=
  let χ := (NNReal.toRealHom.toMonoidHom.comp (adjointModulus R H k)).toHomUnits
  let f := χ.codRestrict (Units.posSubgroup ℝ) fun g ↦
    (Units.mem_posSubgroup _).mpr (NNReal.coe_pos.mpr (adjointModulus_pos g))
  Complex.ofRealSqrtHom.comp ⟨f, by
    refine Continuous.subtype_mk (Units.isEmbedding_val₀.continuous_iff.2 ?_) _
    exact NNReal.continuous_coe.comp (continuous_adjointModulus R H k)⟩

/-- The complex character takes the positive real square root at every point. -/
@[simp]
theorem _root_.WithConv.coe_adjointModulusSqrt_apply (g : WithConv (H →ₐ[R] k)) :
    (adjointModulusSqrt R H k g : ℂ) = Real.sqrt (adjointModulus R H k g : ℝ) := by
  rw [adjointModulusSqrt, ContinuousMonoidHom.comp_toFun]
  exact Complex.val_ofRealSqrtHom _

variable (R H k) in
/-- For a commutative group the normalizing factor is trivial. -/
@[simp]
theorem adjointModulusSqrt_eq_one_of_isCocomm [Coalgebra.IsCocomm R H] :
    adjointModulusSqrt R H k = 1 := by
  ext1 g
  apply Units.ext
  simp

/-- The square root of the adjoint modulus is trivial on any compact subgroup. -/
theorem _root_.IsCompact.adjointModulusSqrt_eq_one_of_mem
    {U : Subgroup (WithConv (H →ₐ[R] k))}
    (hU : IsCompact (U : Set (WithConv (H →ₐ[R] k)))) {g : WithConv (H →ₐ[R] k)} (hg : g ∈ U) :
    adjointModulusSqrt R H k g = 1 := by
  apply Units.ext
  rw [g.coe_adjointModulusSqrt_apply, adjointModulus_eq_one_of_mem_of_isCompact hU hg]
  simp

end

variable {k H T : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

attribute [local instance] Derivation.adjointComodule in
/-- For a homomorphism to a commutative group we may take the adjoint determinant
on the Lie algebra of its kernel. -/
theorem _root_.BialgHom.coe_adjointModulusSqrt_eq_sqrt_normalizedAbsoluteValue_det_ker
    [CommRing T] [HopfAlgebra k T]
    [Module.Finite k (Bialgebra.CotangentSpace k T)] [Coalgebra.IsCocomm k T]
    (φ : T →ₐc[k] H) (g : WithConv (H →ₐ[k] k)) :
    (adjointModulusSqrt k H k g : ℂ) =
      Real.sqrt ((normalizedAbsoluteValue k
        (LinearMap.det (M := ↥(φ.dualCotangentIntertwiner.ker.toSubmodule))
        (φ.dualCotangentIntertwiner.ker.toRepresentation g)) : ℚ≥0) : ℝ) := by
  rw [g.coe_adjointModulusSqrt_apply, adjointModulus_apply,
    BialgHom.det_adjointRepresentation_eq_det_ker φ, ← NNReal.coe_toRealHom, map_nnratCast]

end TauCeti.LocalIntegration
