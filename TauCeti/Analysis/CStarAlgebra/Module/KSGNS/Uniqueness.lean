/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Dilation
import TauCeti.Analysis.CStarAlgebra.Module.TensorInner
import TauCeti.Topology.Algebra.Module.Span

/-!
# Uniqueness of the minimal Kasparov–Stinespring dilation

Let `φ : A →CP AdjointableMap C E E` be a completely positive map, `ρ` a representation of `A` by
adjointable operators on a complete Hilbert C⋆-module `G`, and `W : E → G` adjointable with
`W⋆ ρ(a) W = φ a`. Such a dilation is *minimal* when the vectors `ρ(a) W x` span a dense subspace
of `G`. Then `a ⊗ x ↦ ρ(a) W x` extends to a module unitary from the KSGNS module of `φ` onto `G`
that intertwines the representations and the operators. Consequently any two minimal dilations are
related by exactly one such unitary. Minimality already forces `φ` to be strict
(`CompletelyPositiveMap.IsStrict.of_dense_span`).

## Main declarations

* `CompletelyPositiveMap.ksgnsUnitary`: the unitary `φ.KSGNS ≅ G` of a minimal dilation, with
  `ksgnsUnitary_intertwines` and `ksgnsUnitary_ksgnsOp`.
* `CompletelyPositiveMap.existsUnique_unitary_of_dense_span`: uniqueness of minimal dilations.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Theorem 5.6.
* The statements follow the Hilbert-space case in
  `TauCeti.Analysis.CStarAlgebra.Stinespring.Uniqueness`, in particular
  `CompletelyPositiveMap.stinespringEquiv`, which is now the case `C = ℂ` of
  `CompletelyPositiveMap.ksgnsUnitary`, and `CompletelyPositiveMap.existsUnique_unitary_of_minimal`.
-/

public section

open Filter TauCeti TauCeti.InteriorTensor TensorProduct Topology
open scoped CStarAlgebra

namespace CompletelyPositiveMap

variable {A C E G : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C E] [CStarModule C E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul C G] [CStarModule C G] [CompleteSpace G]
  {φ : A →CP AdjointableMap C E E}

section ksgnsUnitary

variable (ρ : A →⋆ₙₐ[ℂ] AdjointableMap C G G) (W : AdjointableMap C E G)

/-- The linear map `a ⊗ x ↦ ρ a (W x)`. -/
private noncomputable def dilationLift : A ⊗[ℂ] E →ₗ[ℂ] G :=
  actionLift ρ ∘ₗ W.toContinuousLinearMap.toLinearMap.lTensor A

omit [PartialOrder A] [StarOrderedRing A] [CompleteSpace E] in
private theorem dilationLift_tmul (a : A) (x : E) : dilationLift ρ W (a ⊗ₜ x) = ρ a (W x) := by
  simp [dilationLift]

variable {ρ W}

variable (hW : ∀ a, W.adjoint.comp ((ρ a).comp W) = φ a)
include hW

private theorem inner_dilationLift (t t' : A ⊗[ℂ] E) :
    inner C (dilationLift ρ W t) (dilationLift ρ W t') = innerForm φ t t' := by
  simpa using CStarModule.inner_map_of_tmul (NonUnitalStarAlgHom.id ℂ C)
    (ι := φ.toKSGNSLinearMap) (Q := dilationLift ρ W) (fun a x b y ↦ by
      simp [dilationLift_tmul, ← hW, map_mul, map_star, mul_apply_eq_comp,
        AdjointableMap.star_eq_adjoint, AdjointableMap.adjoint_inner_right]) t t'

variable (hd : Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ ρ p.1 (W p.2)) : Set G))

/-- The module unitary `φ.KSGNS ≅ G`, `a ⊗ x ↦ ρ(a) W x`, onto the module of a minimal dilation
`W⋆ ρ(a) W = φ a`. -/
noncomputable def ksgnsUnitary : CStarModuleUnitary C φ.KSGNS G :=
  KSGNS.unitaryOfInner (dilationLift ρ W) (inner_dilationLift hW)
    (.of_dense_span (g := fun p : A × E ↦ p.1 ⊗ₜ[ℂ] p.2) (by simpa [dilationLift_tmul] using hd))

/-- The unitary of a minimal dilation on elementary tensors. -/
@[simp] theorem ksgnsUnitary_toKSGNS (a : A) (x : E) :
    ksgnsUnitary hW hd (φ.toKSGNS a x) = ρ a (W x) := by
  rw [ksgnsUnitary, KSGNS.unitaryOfInner_toKSGNS, dilationLift_tmul]

/-- The unitary of a minimal dilation intertwines the representations. -/
@[simp] theorem ksgnsUnitary_intertwines (a : A) (z : φ.KSGNS) :
    ksgnsUnitary hW hd (φ.ksgnsHom a z) = ρ a (ksgnsUnitary hW hd z) := by
  have h : (ksgnsUnitary hW hd).toAdjointableMap.comp (φ.ksgnsHom a) =
      (ρ a).comp (ksgnsUnitary hW hd).toAdjointableMap :=
    KSGNS.adjointableMap_ext fun b x ↦ by simp [map_mul, mul_apply_eq_comp]
  simpa using DFunLike.congr_fun h z

/-- The unitary of a minimal dilation carries `V` to `W`. -/
@[simp] theorem ksgnsUnitary_ksgnsOp (hφ : φ.IsStrict) (x : E) :
    ksgnsUnitary hW hd (hφ.ksgnsOp x) = W x := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have h := (NonUnitalStarAlgHom.isNondegenerateAction_iff_tendsto
    hl.tendsto_mul_right).mp (.of_dense_span_range hd) (W x)
  refine tendsto_nhds_unique (((ksgnsUnitary hW hd).continuous.tendsto _).comp
    (hφ.tendsto_toKSGNS hl.tendsto_mul_right x)) ?_
  simpa [Function.comp_def] using h

/-- The inverse unitary on the vectors `ρ(a) W x`. -/
theorem ksgnsUnitary_symm_apply (a : A) (x : E) :
    (ksgnsUnitary hW hd).symm (ρ a (W x)) = φ.toKSGNS a x :=
  (ksgnsUnitary hW hd).symm_apply_eq.mpr (by simp)

/-- The inverse unitary intertwines the representations. -/
@[simp] theorem ksgnsUnitary_symm_intertwines (a : A) (z : G) :
    (ksgnsUnitary hW hd).symm (ρ a z) = φ.ksgnsHom a ((ksgnsUnitary hW hd).symm z) :=
  (ksgnsUnitary hW hd).symm_apply_eq.mpr (by simp)

/-- The inverse unitary carries `W` to `V`. -/
@[simp] theorem ksgnsUnitary_symm_apply_op (x : E) :
    (ksgnsUnitary hW hd).symm (W x) = (IsStrict.of_dense_span hW hd).ksgnsOp x :=
  (ksgnsUnitary hW hd).symm_apply_eq.mpr (by simp)

end ksgnsUnitary

/-- **Uniqueness of the minimal Kasparov–Stinespring dilation.** For two minimal dilations
`(G, ρ, W)` and `(G', ρ', W')` of `φ` there is exactly one module unitary `U : G ≅ G'` with
`U ρ(a) = ρ'(a) U` and `U W = W'`. -/
theorem existsUnique_unitary_of_dense_span {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [SMul C G'] [CStarModule C G'] [CompleteSpace G'] {ρ : A →⋆ₙₐ[ℂ] AdjointableMap C G G}
    {W : AdjointableMap C E G} {ρ' : A →⋆ₙₐ[ℂ] AdjointableMap C G' G'} {W' : AdjointableMap C E G'}
    (hW : ∀ a, W.adjoint.comp ((ρ a).comp W) = φ a)
    (hd : Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ ρ p.1 (W p.2)) : Set G))
    (hW' : ∀ a, W'.adjoint.comp ((ρ' a).comp W') = φ a)
    (hd' : Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ ρ' p.1 (W' p.2)) : Set G')) :
    ∃! U : CStarModuleUnitary C G G',
      (∀ a z, U (ρ a z) = ρ' a (U z)) ∧ ∀ x, U (W x) = W' x := by
  let U₀ := (ksgnsUnitary hW hd).symm.trans (ksgnsUnitary hW' hd')
  have h₁ (a : A) (z : G) : U₀ (ρ a z) = ρ' a (U₀ z) := by simp [U₀]
  have h₂ (x : E) : U₀ (W x) = W' x := by simp [U₀]
  refine ⟨U₀, ⟨h₁, h₂⟩, fun U hU ↦ CStarModuleUnitary.ext fun z ↦ ?_⟩
  have h : U.toAdjointableMap.toContinuousLinearMap = U₀.toAdjointableMap.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on hd <| by
      rintro _ ⟨⟨a, x⟩, rfl⟩
      simp [h₁, h₂, hU.1, hU.2]
  simpa using DFunLike.congr_fun h z

end CompletelyPositiveMap
