/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Dilation
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.LeftUnit

/-!
# Uniqueness of the minimal Kasparov–Stinespring dilation

Let `φ : A →CP AdjointableMap C E E` be a completely positive map, `ρ` a representation of `A` by
adjointable operators on a complete Hilbert C⋆-module `G`, and `W : E → G` adjointable with
`W⋆ ρ(a) W = φ a`. Such a dilation is *minimal* when the vectors `ρ(a) W x` span a dense subspace
of `G`. Then `a ⊗ x ↦ ρ(a) W x` extends to a module unitary from the KSGNS module of `φ` onto `G`
that intertwines the representations and the operators. Consequently any two minimal dilations are
related by exactly one such unitary. Minimality already forces `φ` to be strict.

## Main declarations

* `CompletelyPositiveMap.ksgnsUnitary`: the unitary `φ.KSGNS ≅ G` of a minimal dilation, with
  `ksgnsUnitary_ksgnsHom` and `ksgnsUnitary_ksgnsOp`.
* `CompletelyPositiveMap.existsUnique_unitary_of_dense_span`: uniqueness of minimal dilations.
* `CompletelyPositiveMap.IsStrict.of_dense_span`: a map with a minimal dilation is strict.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Theorem 5.6.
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
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
  | tmul a x =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, CStarModule.inner_add_right, h₁, h₂]
    | tmul b y =>
      simp [dilationLift_tmul, ← hW, map_mul, map_star, mul_apply_eq_comp,
        AdjointableMap.star_eq_adjoint, AdjointableMap.adjoint_inner_right]

omit [CompleteSpace G] in
/-- A dilation `W⋆ ρ(a) W = φ a` that is minimal, in the sense that the vectors `ρ a (W x)` span a
dense subspace, forces `φ` to be strict. -/
theorem IsStrict.of_dense_span
    (hd : Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ ρ p.1 (W p.2)) : Set G)) :
    φ.IsStrict :=
  .of_isNondegenerateAction (.of_dense_span_range hd) W hW

variable (hd : Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ ρ p.1 (W p.2)) : Set G))

/-- The module unitary `φ.KSGNS ≅ G`, `a ⊗ x ↦ ρ(a) W x`, onto the module of a minimal dilation
`W⋆ ρ(a) W = φ a`. -/
noncomputable def ksgnsUnitary : CStarModuleUnitary C φ.KSGNS G :=
  have hnorm (t : A ⊗[ℂ] E) : ‖dilationLift ρ W t‖ = ‖φ.toKSGNSLinearMap t‖ :=
    CStarModule.norm_eq_of_inner_self_eq (A := C) <| by
      rw [inner_dilationLift hW, inner_toKSGNSLinearMap]
  let i := (dilationLift ρ W).extendOfIsometry φ.denseRange_toKSGNSLinearMap hnorm
  have hi (t : A ⊗[ℂ] E) : i (φ.toKSGNSLinearMap t) = dilationLift ρ W t :=
    LinearMap.extendOfIsometry_eq _ _ hnorm t
  .ofSurjective i
    (i.surjective_of_denseRange <| hd.mono fun z hz ↦ by
      have hle : Submodule.span ℂ (Set.range fun p : A × E ↦ ρ p.1 (W p.2)) ≤
          LinearMap.range i.toLinearMap := Submodule.span_le.mpr <| by
        rintro _ ⟨⟨a, x⟩, rfl⟩
        exact ⟨φ.toKSGNSLinearMap (a ⊗ₜ x), by simpa [dilationLift_tmul] using hi (a ⊗ₜ x)⟩
      exact hle hz)
    fun u v ↦ by
      induction u using KSGNS.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | h t =>
        induction v using KSGNS.induction_on with
        | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
        | h t' => rw [hi, hi, inner_dilationLift hW, inner_toKSGNSLinearMap]

/-- The unitary of a minimal dilation on elementary tensors. -/
@[simp] theorem ksgnsUnitary_toKSGNS (a : A) (x : E) :
    ksgnsUnitary hW hd (φ.toKSGNS a x) = ρ a (W x) := by
  rw [ksgnsUnitary, CStarModuleUnitary.ofSurjective_apply, ← toKSGNSLinearMap_tmul,
    LinearMap.extendOfIsometry_eq, dilationLift_tmul]

/-- The unitary of a minimal dilation intertwines the representations. -/
@[simp] theorem ksgnsUnitary_ksgnsHom (a : A) (z : φ.KSGNS) :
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
    (hφ.tendsto_toKSGNS x)) ?_
  simpa [Function.comp_def] using h

@[simp] theorem ksgnsUnitary_symm_apply (a : A) (z : G) :
    (ksgnsUnitary hW hd).symm (ρ a z) = φ.ksgnsHom a ((ksgnsUnitary hW hd).symm z) :=
  (ksgnsUnitary hW hd).symm_apply_eq.mpr (by simp)

@[simp] theorem ksgnsUnitary_symm_apply_ksgnsOp (hφ : φ.IsStrict) (x : E) :
    (ksgnsUnitary hW hd).symm (W x) = hφ.ksgnsOp x :=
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
  have hφ : φ.IsStrict := .of_dense_span hW hd
  let U₀ := (ksgnsUnitary hW hd).symm.trans (ksgnsUnitary hW' hd')
  have h₁ (a : A) (z : G) : U₀ (ρ a z) = ρ' a (U₀ z) := by simp [U₀]
  have h₂ (x : E) : U₀ (W x) = W' x := by simp [U₀, ksgnsUnitary_symm_apply_ksgnsOp hW hd hφ]
  refine ⟨U₀, ⟨h₁, h₂⟩, fun U hU ↦ CStarModuleUnitary.ext fun z ↦ ?_⟩
  have h : U.toAdjointableMap.toContinuousLinearMap = U₀.toAdjointableMap.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on hd <| by
      rintro _ ⟨⟨a, x⟩, rfl⟩
      simp [h₁, h₂, hU.1, hU.2]
  simpa using DFunLike.congr_fun h z

end CompletelyPositiveMap
