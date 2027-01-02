/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
public import TauCeti.Analysis.CStarAlgebra.Stinespring.Basic
public import TauCeti.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Uniqueness
import TauCeti.Analysis.CStarAlgebra.Module.TensorInner
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Unitary uniqueness of minimal Stinespring dilations

Any minimal Stinespring dilation `(K, π, V)` of `φ : A →CP (H →L[ℂ] H)` is unitarily equivalent to
the canonical dilation `(φ.Stinespring, φ.stinespringHom, φ.stinespringOp)` by a unique unitary
`U : φ.Stinespring ≃ₗᵢ[ℂ] K` (`CompletelyPositiveMap.stinespringEquiv`) satisfying
`U (φ.stinespringOp ξ) = V ξ` and `U (φ.stinespringHom a x) = π a (U x)`. It is the case of Hilbert
C⋆-modules over `ℂ` of the unitary `CompletelyPositiveMap.ksgnsUnitary` from the KSGNS module.

We also relate scalar positive functionals (`H = ℂ`) to their GNS representation
(`PositiveLinearMap.gnsStinespringEquiv`, using `PositiveLinearMap.toCompletelyPositiveMapOfId`) and
contrast the minimal dilation `(H, id, 1)` of `id_{B(H)}` with the non-minimal doubled dilation on
`H ⊕ H`.

## References

* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  Theorems 1 and 3.
* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.9.7.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Proposition 4.2.
-/

public section

universe u v w w'

open Filter TauCeti Topology TensorProduct
open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal WithCStarModule

namespace NonUnitalStarAlgHom

section StinespringLift

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

/-- The algebraic evaluation map `A ⊗[ℂ] H →ₗ[ℂ] K` sending `a ⊗ₜ ξ` to `π a (V ξ)`. -/
noncomputable def stinespringLiftLinear : (A ⊗[ℂ] H) →ₗ[ℂ] K :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a ξ => π a (V ξ))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

@[simp] theorem stinespringLiftLinear_tmul (a : A) (ξ : H) :
    π.stinespringLiftLinear V (a ⊗ₜ[ℂ] ξ) = π a (V ξ) := (rfl)

theorem range_stinespringLiftLinear :
    LinearMap.range (π.stinespringLiftLinear V) =
      Submodule.span ℂ {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)} := by
  rw [← Submodule.map_top, ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
  congr 1; ext; simp [stinespringLiftLinear_tmul, eq_comm]

theorem denseRange_stinespringLiftLinear
    (hmin : (Submodule.span ℂ {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤) :
    DenseRange (π.stinespringLiftLinear V) := by
  rwa [DenseRange, ← LinearMap.coe_range, π.range_stinespringLiftLinear V,
    Submodule.dense_iff_topologicalClosure_eq_top]

/-- In any minimal dilation `(K, π, V)`, `π` is automatically nondegenerate. -/
theorem isNondegenerate_of_minimal
    (hmin : (Submodule.span ℂ {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤) :
    π.IsNondegenerate := by
  rw [isNondegenerate_iff_dense, Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← hmin]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨a, ξ, rfl⟩
  exact Set.mem_iUnion.mpr ⟨a, V ξ, rfl⟩

end StinespringLift

end NonUnitalStarAlgHom

namespace CompletelyPositiveMap

section NonUnital

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (φ : A →CP (H →L[ℂ] H)) (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

/-- Any dilation `(K, π, V)` of `φ` induces the canonical Stinespring inner product on
`A ⊗[ℂ] H`. -/
theorem inner_stinespringLiftLinear_eq (hφ : ∀ a, φ a = V.adjoint.comp ((π a).comp V))
    (s t : A ⊗[ℂ] H) :
    ⟪π.stinespringLiftLinear V s, π.stinespringLiftLinear V t⟫_ℂ =
      ⟪φ.toStinespringLinearMap s, φ.toStinespringLinearMap t⟫_ℂ := by
  refine CStarModule.inner_map_of_tmul (NonUnitalStarAlgHom.id ℂ ℂ)
    (Q := π.stinespringLiftLinear V) (ι := φ.toStinespringLinearMap) (fun a ξ b η ↦ ?_) s t
  simpa [hφ, ContinuousLinearMap.adjoint_inner_right] using
    (TauCeti.inner_star_mul_right π (V ξ) (V η) a b).symm

/-- Any dilation `(K, π, V)` of `φ` preserves the Stinespring norm on `A ⊗[ℂ] H`. -/
theorem norm_stinespringLiftLinear_eq (hφ : ∀ a, φ a = V.adjoint.comp ((π a).comp V))
    (t : A ⊗[ℂ] H) : ‖π.stinespringLiftLinear V t‖ = ‖φ.toStinespringLinearMap t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ),
    RCLike.ofReal_pow, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    ← inner_self_eq_norm_sq_to_K]
  exact φ.inner_stinespringLiftLinear_eq π V hφ t t

section Minimal

variable (hφ : ∀ a, φ a = V.adjoint.comp ((π a).comp V))
  (hmin : (Submodule.span ℂ {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤)

/-- The representation `π` by adjointable operators on the Hilbert C⋆-module `K` over `ℂ`. -/
private noncomputable def adjointableRep : A →⋆ₙₐ[ℂ] AdjointableMap ℂ K K :=
  (NonUnitalStarAlgHom.ofClass
    (AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := K)).symm).comp π

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] private theorem adjointableRep_apply (a : A) (x : K) : adjointableRep π a x = π a x := by
  simp [adjointableRep]

/-- `V` as an adjointable map of Hilbert C⋆-modules over `ℂ`. -/
private noncomputable def adjointableOp : AdjointableMap ℂ H K :=
  AdjointableMap.equivContinuousLinearMapComplex.symm V

@[simp] private theorem adjointableOp_apply (ξ : H) : adjointableOp V ξ = V ξ := by
  simp [adjointableOp]

include hφ in
private theorem adjointable_dilation_eq (a : A) :
    (adjointableOp V).adjoint.comp ((adjointableRep π a).comp (adjointableOp V)) =
      φ.toAdjointableMap a :=
  AdjointableMap.ext fun ξ => by simp [hφ a, adjointableOp]

omit [PartialOrder A] [StarOrderedRing A] in
include hmin in
private theorem dense_span_adjointableRep : Dense (Submodule.span ℂ
    (Set.range fun p : A × H => adjointableRep π p.1 (adjointableOp V p.2)) : Set K) := by
  have h : (Set.range fun p : A × H => adjointableRep π p.1 (adjointableOp V p.2)) =
      {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)} := by
    ext; simp [Prod.exists, eq_comm]
  rw [h]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hmin

/-- The canonical unitary equivalence from `φ.Stinespring` to any minimal Stinespring dilation
`(K, π, V)` of `φ`, sending `[a ⊗ ξ]` to `π a (V ξ)`. It is the unitary of the KSGNS module
(`CompletelyPositiveMap.ksgnsUnitary`) for the Hilbert C⋆-module `H` over `ℂ`. -/
noncomputable def stinespringEquiv : φ.Stinespring ≃ₗᵢ[ℂ] K :=
  (φ.ksgnsStinespringUnitary.symm.trans (ksgnsUnitary (φ.adjointable_dilation_eq π V hφ)
    (dense_span_adjointableRep π V hmin))).toLinearIsometryEquiv

theorem stinespringEquiv_toStinespringLinearMap (t : A ⊗[ℂ] H) :
    φ.stinespringEquiv π V hφ hmin (φ.toStinespringLinearMap t) = π.stinespringLiftLinear V t := by
  have h : (φ.stinespringEquiv π V hφ hmin).toLinearEquiv.toLinearMap ∘ₗ
      φ.toStinespringLinearMap = π.stinespringLiftLinear V :=
    TensorProduct.ext' fun a ξ => by simp [stinespringEquiv]
  exact DFunLike.congr_fun h t

@[simp] theorem stinespringEquiv_apply_coe (t : A ⊗[ℂ] H) :
    φ.stinespringEquiv π V hφ hmin (φ.toPreStinespring t : φ.Stinespring) =
      π.stinespringLiftLinear V t := by
  rw [← toStinespringLinearMap_apply]
  exact φ.stinespringEquiv_toStinespringLinearMap π V hφ hmin t

theorem stinespringEquiv_toStinespring (a : A) (ξ : H) :
    φ.stinespringEquiv π V hφ hmin (φ.toStinespring a ξ) = π a (V ξ) := by simp

@[simp] theorem stinespringEquiv_intertwines (a : A) (x : φ.Stinespring) :
    φ.stinespringEquiv π V hφ hmin (φ.stinespringHom a x) =
      π a (φ.stinespringEquiv π V hφ hmin x) := by
  simp [stinespringEquiv]

@[simp] theorem stinespringEquiv_stinespringOp (ξ : H) :
    φ.stinespringEquiv π V hφ hmin (φ.stinespringOp ξ) = V ξ := by
  simp [stinespringEquiv]

theorem stinespringEquiv_symm_apply (a : A) (ξ : H) :
    (φ.stinespringEquiv π V hφ hmin).symm (π a (V ξ)) = φ.toStinespring a ξ :=
  (φ.stinespringEquiv π V hφ hmin).injective (by simp)

@[simp] theorem stinespringEquiv_symm_intertwines (a : A) (y : K) :
    (φ.stinespringEquiv π V hφ hmin).symm (π a y) =
      φ.stinespringHom a ((φ.stinespringEquiv π V hφ hmin).symm y) :=
  (φ.stinespringEquiv π V hφ hmin).injective (by simp)

@[simp] theorem stinespringEquiv_symm_apply_op (ξ : H) :
    (φ.stinespringEquiv π V hφ hmin).symm (V ξ) = φ.stinespringOp ξ :=
  (φ.stinespringEquiv π V hφ hmin).injective (by simp)

/-- Any unitary sending `φ.stinespringOp` to `V` and intertwining `φ.stinespringHom` with `π`
equals `φ.stinespringEquiv`. -/
theorem stinespringEquiv_unique (U : φ.Stinespring ≃ₗᵢ[ℂ] K)
    (hV : ∀ ξ, U (φ.stinespringOp ξ) = V ξ)
    (hπ : ∀ a x, U (φ.stinespringHom a x) = π a (U x)) :
    U = φ.stinespringEquiv π V hφ hmin := by
  ext x
  refine congrFun (φ.denseRange_toStinespringLinearMap.equalizer U.continuous
    (φ.stinespringEquiv π V hφ hmin).continuous ?_) x
  funext t
  induction t using TensorProduct.inductionOn with
  | tmul a ξ =>
    have hbt : φ.toStinespringLinearMap (a ⊗ₜ[ℂ] ξ) = φ.stinespringHom a (φ.stinespringOp ξ) := by
      rw [toStinespringLinearMap_apply, ← toStinespring_apply,
        ← φ.stinespringHom_apply_stinespringOp]
    rw [Function.comp_apply, Function.comp_apply, hbt, hπ, hV,
      φ.stinespringHom_apply_stinespringOp, φ.stinespringEquiv_toStinespring]
  | add s₁ s₂ hs₁ hs₂ =>
    simp only [Function.comp_apply, map_add] at hs₁ hs₂ ⊢; rw [hs₁, hs₂]

include hφ hmin in
/-- Existence and uniqueness of a unitary intertwiner from `φ.Stinespring` to any minimal
Stinespring dilation `(K, π, V)` of `φ`. -/
theorem existsUnique_stinespringEquiv :
    ∃! U : φ.Stinespring ≃ₗᵢ[ℂ] K, (∀ ξ, U (φ.stinespringOp ξ) = V ξ) ∧
      ∀ (a : A) (x : φ.Stinespring), U (φ.stinespringHom a x) = π a (U x) :=
  ⟨φ.stinespringEquiv π V hφ hmin,
    ⟨φ.stinespringEquiv_stinespringOp π V hφ hmin, φ.stinespringEquiv_intertwines π V hφ hmin⟩,
    fun U ⟨hV, hπ⟩ => φ.stinespringEquiv_unique π V hφ hmin U hV hπ⟩

include hφ hmin in
/-- In any minimal Stinespring dilation `(K, π, V)` of `φ`, `‖V‖ ^ 2 = ‖φ‖`. -/
theorem norm_op_sq_of_minimal : ‖V‖ ^ 2 = ‖φ.toContinuousLinearMap‖ := by
  let U := φ.stinespringEquiv π V hφ hmin
  have hV : V = U.toLinearIsometry.toContinuousLinearMap.comp φ.stinespringOp :=
    ContinuousLinearMap.ext fun ξ => (φ.stinespringEquiv_stinespringOp π V hφ hmin ξ).symm
  rw [hV, U.toLinearIsometry.norm_toContinuousLinearMap_comp, φ.norm_stinespringOp_sq]

end Minimal

/-- Any two minimal Stinespring dilations of `φ` are intertwined by a unique unitary preserving
both `π` and `V`. -/
theorem existsUnique_unitary_of_minimal
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₂ : A →⋆ₙₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (hφ₁ : ∀ a, φ a = V.adjoint.comp ((π a).comp V))
    (hmin₁ : (Submodule.span ℂ {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤)
    (hφ₂ : ∀ a, φ a = V₂.adjoint.comp ((π₂ a).comp V₂))
    (hmin₂ :
      (Submodule.span ℂ {x : K₂ | ∃ (a : A) (ξ : H), x = π₂ a (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V ξ) = V₂ ξ) ∧ ∀ (a : A) (x : K), U (π a x) = π₂ a (U x) := by
  let U₁ := φ.stinespringEquiv π V hφ₁ hmin₁
  let U₂ := φ.stinespringEquiv π₂ V₂ hφ₂ hmin₂
  refine ⟨U₁.symm.trans U₂, ⟨fun _ => by simp [U₁, U₂], fun _ _ => by simp [U₁, U₂]⟩,
    fun U ⟨hUV, hUπ⟩ => ?_⟩
  have hcomp : U₁.trans U = U₂ :=
    φ.stinespringEquiv_unique π₂ V₂ hφ₂ hmin₂ (U₁.trans U)
      (fun _ => by simp [U₁, hUV]) (fun _ _ => by simp [U₁, hUπ])
  ext x
  simpa [U₁] using LinearIsometryEquiv.congr_fun hcomp (U₁.symm x)

end NonUnital

section Unital

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (φ : D →CP (H →L[ℂ] H)) (π : D →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

/-- Unital form of `CompletelyPositiveMap.existsUnique_stinespringEquiv`. -/
theorem existsUnique_stinespringEquiv_unital
    (hφ : ∀ a, φ a = V.adjoint.comp ((π a).comp V))
    (hmin : (Submodule.span ℂ {x : K | ∃ (a : D) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤) :
    ∃! U : φ.Stinespring ≃ₗᵢ[ℂ] K, (∀ ξ, U (φ.stinespringOp ξ) = V ξ) ∧
      ∀ (a : D) (x : φ.Stinespring), U (φ.stinespringStarAlgHom a x) = π a (U x) := by
  simpa only [coe_stinespringStarAlgHom, StarAlgHom.coe_toNonUnitalStarAlgHom] using
    φ.existsUnique_stinespringEquiv π.toNonUnitalStarAlgHom V hφ hmin

/-- Unital form of `CompletelyPositiveMap.existsUnique_unitary_of_minimal`. -/
theorem existsUnique_unitary_of_minimal_unital
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₂ : D →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (hφ₁ : ∀ a, φ a = V.adjoint.comp ((π a).comp V))
    (hmin₁ : (Submodule.span ℂ {x : K | ∃ (a : D) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤)
    (hφ₂ : ∀ a, φ a = V₂.adjoint.comp ((π₂ a).comp V₂))
    (hmin₂ :
      (Submodule.span ℂ {x : K₂ | ∃ (a : D) (ξ : H), x = π₂ a (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V ξ) = V₂ ξ) ∧ ∀ (a : D) (x : K), U (π a x) = π₂ a (U x) := by
  simpa only [StarAlgHom.coe_toNonUnitalStarAlgHom] using
    φ.existsUnique_unitary_of_minimal π.toNonUnitalStarAlgHom V π₂.toNonUnitalStarAlgHom V₂
      hφ₁ hmin₁ hφ₂ hmin₂

end Unital

end CompletelyPositiveMap

namespace PositiveLinearMap

section Unital

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (ω : D →ₚ[ℂ] ℂ)

/-- `(ω.GNS, ω.gnsStarAlgHom, toSpanSingleton ℂ ω.gnsVector)` dilates
`ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)`. -/
theorem gns_dilation_eq (a : D) :
    (ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)) a =
      (ContinuousLinearMap.toSpanSingleton ℂ ω.gnsVector).adjoint.comp
        ((ω.gnsStarAlgHom a).comp (ContinuousLinearMap.toSpanSingleton ℂ ω.gnsVector)) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp [ContinuousLinearMap.adjoint_toSpanSingleton, innerSL_apply_apply,
    gnsStarAlgHom_apply, gnsNonUnitalStarAlgHom_apply_gnsVector, mul_comm]

/-- `(ω.GNS, ω.gnsStarAlgHom, toSpanSingleton ℂ ω.gnsVector)` is minimal as a Stinespring
dilation. -/
theorem gns_dilation_minimal :
    (Submodule.span ℂ {x : ω.GNS | ∃ (a : D) (z : ℂ),
      x = ω.gnsStarAlgHom a (ContinuousLinearMap.toSpanSingleton ℂ ω.gnsVector z)}
      ).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine ω.denseRange_gnsStarAlgHom_gnsVector.mono ?_
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨a, 1, by simp⟩

/-- The canonical Stinespring dilation of `ω : D →ₚ[ℂ] ℂ` (`H = ℂ`) is unitarily equivalent to
GNS. -/
noncomputable def gnsStinespringEquiv :
    (ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).Stinespring ≃ₗᵢ[ℂ] ω.GNS :=
  (ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).stinespringEquiv
    ω.gnsStarAlgHom.toNonUnitalStarAlgHom (ContinuousLinearMap.toSpanSingleton ℂ ω.gnsVector)
    ω.gns_dilation_eq ω.gns_dilation_minimal

@[simp↓] theorem gnsStinespringEquiv_intertwines (a : D)
    (x : (ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).Stinespring) :
    ω.gnsStinespringEquiv ((ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).stinespringStarAlgHom a x) =
      ω.gnsStarAlgHom a (ω.gnsStinespringEquiv x) := by
  simpa only [gnsStinespringEquiv, CompletelyPositiveMap.coe_stinespringStarAlgHom,
    StarAlgHom.coe_toNonUnitalStarAlgHom] using
    (ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).stinespringEquiv_intertwines
      ω.gnsStarAlgHom.toNonUnitalStarAlgHom (ContinuousLinearMap.toSpanSingleton ℂ ω.gnsVector)
      ω.gns_dilation_eq ω.gns_dilation_minimal a x

@[simp] theorem gnsStinespringEquiv_stinespringOp (z : ℂ) :
    ω.gnsStinespringEquiv ((ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).stinespringOp z) =
      z • ω.gnsVector :=
  (ω.toCompletelyPositiveMapOfId (ℂ →L[ℂ] ℂ)).stinespringEquiv_stinespringOp
    ω.gnsStarAlgHom.toNonUnitalStarAlgHom (ContinuousLinearMap.toSpanSingleton ℂ ω.gnsVector)
    ω.gns_dilation_eq ω.gns_dilation_minimal z

end Unital

end PositiveLinearMap

namespace CompletelyPositiveMap

section IdentityDilation

variable (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `(H, id, 1)` dilates `CompletelyPositiveMap.id (H →L[ℂ] H)`. -/
theorem id_dilation_eq (a : H →L[ℂ] H) :
    CompletelyPositiveMap.id (H →L[ℂ] H) a =
      (ContinuousLinearMap.id ℂ H).adjoint.comp
        ((StarAlgHom.id ℂ (H →L[ℂ] H) a).comp (ContinuousLinearMap.id ℂ H)) := by
  simp [ContinuousLinearMap.adjoint_id]

/-- `(H, id, 1)` is a minimal Stinespring dilation of `CompletelyPositiveMap.id (H →L[ℂ] H)`. -/
theorem id_dilation_minimal :
    (Submodule.span ℂ {x : H | ∃ (a : H →L[ℂ] H) (ξ : H),
      x = StarAlgHom.id ℂ (H →L[ℂ] H) a (ContinuousLinearMap.id ℂ H ξ)}
      ).topologicalClosure = ⊤ :=
  eq_top_iff.mpr fun x _ =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, x, by simp⟩)

/-- The diagonal `⋆`-representation `a ↦ a ⊕ a` of `H →L[ℂ] H` on `WithLp 2 (H × H)`. -/
noncomputable def prodDiagStarAlgHom :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) where
  toFun a := (WithLp.inlL2 ℂ H H).comp (a.comp (WithLp.fstL 2 ℂ H H)) +
    (WithLp.inrL2 ℂ H H).comp (a.comp (WithLp.sndL 2 ℂ H H))
  map_one' := ContinuousLinearMap.ext fun _ => ext_inner_left ℂ fun _ => by simp
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => ext_inner_left ℂ fun _ => by
    simp [ContinuousLinearMap.mul_def]
  map_zero' := by simp
  map_add' _ _ := by simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
  commutes' _ := ContinuousLinearMap.ext fun _ => ext_inner_left ℂ fun _ => by
    simp [Algebra.algebraMap_eq_smul_one, mul_add]
  map_star' _ := by
    simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc]

@[simp] theorem prodDiagStarAlgHom_apply (a : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    prodDiagStarAlgHom H a x = WithLp.toLp 2 (a x.fst, a x.snd) :=
  ext_inner_left ℂ fun _ => by simp [prodDiagStarAlgHom]

/-- `(WithLp 2 (H × H), id ⊕ id, ξ ↦ (ξ, 0))` dilates `CompletelyPositiveMap.id (H →L[ℂ] H)`. -/
theorem prodDiag_dilation_eq (a : H →L[ℂ] H) :
    CompletelyPositiveMap.id (H →L[ℂ] H) a =
      (WithLp.inlL2 ℂ H H).adjoint.comp
        ((prodDiagStarAlgHom H a).comp (WithLp.inlL2 ℂ H H)) := by
  ext; simp

/-- On any nontrivial `H`, the doubled dilation `(WithLp 2 (H × H), id ⊕ id, inlL2 ℂ H H)` is not
minimal. -/
theorem topologicalClosure_span_prodDiag_ne_top [Nontrivial H] :
    (Submodule.span ℂ
      {x : WithLp 2 (H × H) | ∃ (a : H →L[ℂ] H) (ξ : H),
        x = prodDiagStarAlgHom H a (WithLp.inlL2 ℂ H H ξ)}).topologicalClosure ≠ ⊤ := by
  intro htop
  obtain ⟨η, hη⟩ := exists_ne (0 : H)
  have hle : (Submodule.span ℂ
      {x : WithLp 2 (H × H) | ∃ (a : H →L[ℂ] H) (ξ : H),
        x = prodDiagStarAlgHom H a (WithLp.inlL2 ℂ H H ξ)}).topologicalClosure ≤
      (WithLp.sndL 2 ℂ H H).ker :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun _ ⟨a, ξ, h⟩ => by subst h; simp)
      (WithLp.sndL 2 ℂ H H).isClosed_ker
  exact hη (by simpa using (hle (htop ▸ Submodule.mem_top) :
    WithLp.toLp 2 ((0 : H), η) ∈ (WithLp.sndL 2 ℂ H H).ker))

end IdentityDilation

end CompletelyPositiveMap
