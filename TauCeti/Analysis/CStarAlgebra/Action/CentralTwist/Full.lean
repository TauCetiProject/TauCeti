/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Integrated
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Regular
import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Subrepresentation
import TauCeti.Analysis.CStarAlgebra.BoundedProduct
import TauCeti.Analysis.CStarAlgebra.Representation.GNS

/-!
# The full crossed product of a central cocycle

For a continuous central multiplier cocycle `ω` of an action `α`, the full crossed product is the
completion of the cocycle-twisted compact-support algebra in the supremum of its integrated
operator norms. It is realized as a closed ⋆-subalgebra of the bounded product of the operator
algebras of all twisted covariant pairs on Hilbert spaces in the universe of `G × A`.

The full norm dominates the integrated form on every Hilbert space. Each vector lies in a
subrepresentation in the indexing universe, so restricting the family in the supremum does not
change the norm. The regular pair induced by a faithful nondegenerate coefficient representation
separates compactly supported coefficients. Integration on compact support changes only by a
scalar when changing Haar measures, so the regular pair can be built using a regular Haar
measure.

## References

* J. A. Packer and I. Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc. Cambridge
  Philos. Soc. 106 (1989), 293–311, Section 2 and Proposition 2.7.
* D. P. Williams, *Crossed Products of C*-Algebras*, Chapter 2, for the universal norm and the
  untwisted construction.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported ENNReal CStarAlgebra InnerProductSpace

namespace TauCeti.CStarAction

universe u v w

variable {G : Type u} {A : Type v} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A}

private structure SmallPair (ω : CentralCocycle α) where
  H : Type (max u v)
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  pair : CentralCovariantPair H α ω

attribute [local instance] SmallPair.normed SmallPair.inner SmallPair.complete

private instance (ω : CentralCocycle α) : Nonempty (SmallPair ω) := by
  let H := EuclideanSpace ℂ PEmpty.{max u v + 1}
  exact ⟨⟨H,
    { pi := 0
      nondegenerate := NonUnitalStarAlgHom.isNondegenerate_of_subsingleton_space _
      unitaryMap := fun _ ↦ 1
      at_one := rfl
      strong_continuous := fun _ ↦ continuous_const
      covariance := fun _ _ ↦ Subsingleton.elim _ _
      projective := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (ω : CentralCocycle α) (μ : Measure G) [μ.IsHaarMeasure]

private def integratedProduct : ω.ConvolutionAlgebra μ →⋆ₙₐ[ℂ]
    lp (fun i : SmallPair ω ↦ i.H →L[ℂ] i.H) ∞ :=
  lp.piNonUnitalStarAlgHom (fun i ↦ i.pair.integratedStarAlgHom μ) fun f ↦
    memℓp_infty ⟨‖f‖, by
      rintro _ ⟨i, rfl⟩
      exact i.pair.norm_integratedStarAlgHom_le_norm μ f⟩

private def fullAlgebra : NonUnitalStarSubalgebra ℂ
    (lp (fun i : SmallPair ω ↦ i.H →L[ℂ] i.H) ∞) :=
  (integratedProduct ω μ).range.topologicalClosure

/-- The full crossed product of the action `α` twisted by the central cocycle `ω`, for Haar
measure `μ`. The compact-support inclusion is dense and its norm is the supremum of the
integrated operator norms. -/
def CentralCocycle.FullCrossedProduct : Type (max u v + 1) :=
  fullAlgebra ω μ

namespace CentralCocycle.FullCrossedProduct

@[no_expose]
instance : NonUnitalCStarAlgebra (ω.FullCrossedProduct μ) := by
  letI : IsClosed (fullAlgebra ω μ : Set (lp (fun i : SmallPair ω ↦ i.H →L[ℂ] i.H) ∞)) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure (integratedProduct ω μ).range
  exact NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (fullAlgebra ω μ)

/-- The canonical ⋆-homomorphism from the compact-support algebra of a central cocycle to its
full crossed product. -/
def of : ω.ConvolutionAlgebra μ →⋆ₙₐ[ℂ] ω.FullCrossedProduct μ :=
  (integratedProduct ω μ).codRestrict (fullAlgebra ω μ) fun f ↦
    NonUnitalStarSubalgebra.le_topologicalClosure _ ((integratedProduct ω μ).mem_range_self f)

private def coordinate (i : SmallPair ω) : ω.FullCrossedProduct μ →⋆ₙₐ[ℂ] (i.H →L[ℂ] i.H) :=
  (lp.evalNonUnitalStarAlgHom _ i).comp (NonUnitalStarSubalgebraClass.subtype (fullAlgebra ω μ))

private theorem coordinate_apply (i : SmallPair ω) (x : ω.FullCrossedProduct μ) :
    coordinate ω μ i x = (NonUnitalStarSubalgebraClass.subtype (fullAlgebra ω μ) x) i :=
  (NonUnitalStarAlgHom.comp_apply _ _ x).trans (lp.evalNonUnitalStarAlgHom_apply i _)

@[simp]
private theorem coordinate_of (i : SmallPair ω) (f : ω.ConvolutionAlgebra μ) :
    coordinate ω μ i (of ω μ f) = i.pair.integratedStarAlgHom μ f := by
  rw [coordinate_apply]
  exact lp.piNonUnitalStarAlgHom_apply_apply _ _ f i

/-- The compact-support inclusion has dense range. -/
theorem denseRange_of : DenseRange (of ω μ) := by
  let T := integratedProduct ω μ
  have hd : DenseRange (Set.inclusion (s := Set.range T) subset_closure) :=
    (denseRange_inclusion_iff subset_closure).2 subset_rfl
  exact hd.comp Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- The full norm of a compactly supported coefficient is bounded by its `L¹` norm. -/
theorem norm_of_le (f : ω.ConvolutionAlgebra μ) : ‖of ω μ f‖ ≤ ‖f‖ := by
  have h := lp.norm_le_of_forall_le (f := integratedProduct ω μ f) (norm_nonneg f) fun i ↦ by
    simpa only [integratedProduct, lp.piNonUnitalStarAlgHom_apply_apply] using
      i.pair.norm_integratedStarAlgHom_le_norm μ f
  exact h

/-- The compact-support inclusion is continuous for the `L¹` topology. -/
@[fun_prop]
theorem continuous_of : Continuous (of ω μ) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (by simpa only [one_mul] using norm_of_le ω μ)

/-- ⋆-homomorphisms out of the full product are determined by their values on the compact-support
algebra. -/
@[ext]
theorem starAlgHom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : ω.FullCrossedProduct μ →⋆ₙₐ[ℂ] B}
    (h : φ.comp (of ω μ) = ψ.comp (of ω μ)) : φ = ψ :=
  NonUnitalStarAlgHom.ext fun x ↦ (denseRange_of ω μ).induction_on x
    (isClosed_eq (map_continuous φ) (map_continuous ψ)) (DFunLike.congr_fun h)

variable {ω μ}

private theorem norm_eq_iSup_coordinate (x : ω.FullCrossedProduct μ) :
    ‖x‖ = ⨆ i : SmallPair ω, ‖coordinate ω μ i x‖ := by
  simp only [coordinate_apply]
  exact lp.norm_eq_ciSup (NonUnitalStarSubalgebraClass.subtype (fullAlgebra ω μ) x)

/-- The full norm bounds the integrated norm of every twisted covariant pair, on a Hilbert
space in any universe. -/
theorem norm_integratedStarAlgHom_le_norm_of {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : CentralCovariantPair H α ω)
    (f : ω.ConvolutionAlgebra μ) : ‖P.integratedStarAlgHom μ f‖ ≤ ‖of ω μ f‖ := by
  refine (P.integratedStarAlgHom μ f).opNorm_le_bound (norm_nonneg _) fun ξ ↦ ?_
  obtain ⟨K, _, _, _, V, hπ, hU, η, rfl⟩ := P.exists_isometry_mapsTo_mem_range ξ
  let i : SmallPair ω := ⟨K, CentralCovariantPair.restrict hπ hU⟩
  have hi := NonUnitalStarAlgHom.norm_apply_le (coordinate ω μ i) (of ω μ f)
  rw [coordinate_of, CentralCovariantPair.integratedStarAlgHom_apply] at hi
  rw [CentralCovariantPair.integratedStarAlgHom_apply,
    ← CentralCovariantPair.restrict_integratedOperator_apply hπ hU, V.norm_map, V.norm_map]
  exact ((CentralCovariantPair.restrict hπ hU).integratedOperator μ f.ofConv).le_of_opNorm_le hi η

omit [LocallyCompactSpace G] in
private theorem integratedOperator_eq_zero_of_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : CentralCovariantPair H α ω)
    (ν : Measure G) [ν.IsHaarMeasure] (f : C_c(G, A)) (h : P.integratedOperator μ f = 0) :
    P.integratedOperator ν f = 0 := by
  ext ξ
  let y := P.integratedOperator ν f ξ
  let L : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ y).restrictScalars ℝ)
  let F : G → H := fun s ↦ P.pi (f s) ((P.unitaryMap s : H →L[ℂ] H) ξ)
  have hF : Continuous F := P.continuous_integrand f ξ
  have hFc : HasCompactSupport F := P.hasCompactSupport_integrand f ξ
  have hL (τ : Measure G) [τ.IsHaarMeasure] :
      (∫ s, L (F s) ∂τ) = L (P.integratedOperator τ f ξ) := by
    rw [P.integratedOperator_apply]
    exact L.integral_comp_comm (P.integrable_integrand τ f ξ)
  have he := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport ν μ
    (L.continuous.comp hF) (hFc.comp_left (map_zero L))
  simp only [Function.comp_apply] at he
  rw [integral_smul_nnreal_measure, hL ν, hL μ, h, zero_apply,
    map_zero, smul_zero] at he
  have hy₀ : L y = 0 := he
  have hy : ‖y‖ ^ 2 = 0 := by
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      innerSL_apply_apply, Complex.reCLM_apply, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq] using hy₀
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)

/-- The compact-support inclusion is injective for any left Haar measure. -/
theorem of_injective : Function.Injective (of ω μ) := by
  obtain ⟨H, _, _, _, ρ, hρ, hρn⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation A
  let ν : Measure G := Measure.haar
  let P := CentralCovariantPair.regular α ω ρ hρn ν
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  have h := norm_integratedStarAlgHom_le_norm_of (μ := μ) P f
  rw [hf, norm_zero, norm_le_zero_iff, CentralCovariantPair.integratedStarAlgHom_apply] at h
  have hν := integratedOperator_eq_zero_of_eq_zero P ν f.ofConv h
  refine CentralCocycle.ConvolutionAlgebra.ofConv_injective
    (CentralCovariantPair.injective_integratedOperator_regular (α := α) (ω := ω)
      (μ := ν) (hρ := hρn) hρ ?_)
  simpa only [CentralCocycle.ConvolutionAlgebra.ofConv_zero, map_zero] using hν

variable {D : Type*} [NonUnitalCStarAlgebra D]
  (φ : ω.ConvolutionAlgebra μ →⋆ₙₐ[ℂ] D) (hφ : ∀ f, ‖φ f‖ ≤ ‖of ω μ f‖)

private def liftLinear : ω.FullCrossedProduct μ →L[ℂ] D :=
  (LinearMap.ofClass φ).extendOfNorm (LinearMap.ofClass (of ω μ))

include hφ in
private theorem liftLinear_of (f : ω.ConvolutionAlgebra μ) :
    liftLinear φ (of ω μ f) = φ f :=
  LinearMap.extendOfNorm_eq (denseRange_of ω μ)
    ⟨1, fun x ↦ by simpa only [one_mul, LinearMap.coe_ofClass] using hφ x⟩ f

/-- A ⋆-homomorphism from the compact-support algebra bounded by the full norm extends to the full
crossed product. -/
def lift : ω.FullCrossedProduct μ →⋆ₙₐ[ℂ] D where
  toFun := liftLinear φ
  map_zero' := map_zero (liftLinear φ)
  map_add' := map_add (liftLinear φ)
  map_smul' := map_smul (liftLinear φ)
  map_mul' := (denseRange_of ω μ).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (fun f g ↦ by rw [← map_mul, liftLinear_of φ hφ, liftLinear_of φ hφ, liftLinear_of φ hφ,
      map_mul])
  map_star' x := (denseRange_of ω μ).induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
    (fun f ↦ by rw [← map_star, liftLinear_of φ hφ, liftLinear_of φ hφ, map_star])

/-- The extension evaluates on compactly supported coefficients as the original ⋆-homomorphism. -/
@[simp]
theorem lift_of (f : ω.ConvolutionAlgebra μ) : lift φ hφ (of ω μ f) = φ f :=
  liftLinear_of φ hφ f

end CentralCocycle.FullCrossedProduct

namespace CentralCovariantPair

open CentralCocycle.FullCrossedProduct

variable {ω} {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : CentralCovariantPair H α ω)

/-- The integrated form of a central twisted covariant pair on the full crossed product. -/
def integratedFull : ω.FullCrossedProduct μ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  lift (P.integratedStarAlgHom μ) (norm_integratedStarAlgHom_le_norm_of P)

/-- The extended integrated form agrees with the compact-support integrated form. -/
@[simp]
theorem integratedFull_of (f : ω.ConvolutionAlgebra μ) :
    P.integratedFull μ (of ω μ f) = P.integratedStarAlgHom μ f :=
  lift_of _ _ f

/-- The extended integrated form acts on a vector by integration on compactly supported
coefficients. -/
theorem integratedFull_of_apply (f : ω.ConvolutionAlgebra μ) (ξ : H) :
    P.integratedFull μ (of ω μ f) ξ =
      ∫ s, P.pi (f.ofConv s) ((P.unitaryMap s : H →L[ℂ] H) ξ) ∂μ := by
  rw [integratedFull_of, integratedStarAlgHom_apply, integratedOperator_apply]

end CentralCovariantPair

namespace CentralCocycle.FullCrossedProduct

variable {ω μ}

private theorem integratedFull_eq_coordinate (i : SmallPair ω) :
    i.pair.integratedFull μ = coordinate ω μ i :=
  starAlgHom_ext ω μ (NonUnitalStarAlgHom.ext fun f ↦ by simp)

/-- The norm of the full crossed product is the least upper bound of the norms of the extended
integrated forms of the pairs on Hilbert spaces in the universe of `G × A`. -/
theorem norm_le_iff {x : ω.FullCrossedProduct μ} {c : ℝ} :
    ‖x‖ ≤ c ↔
      ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (P : CentralCovariantPair H α ω), ‖P.integratedFull μ x‖ ≤ c := by
  refine ⟨fun h _ _ _ _ P ↦ (NonUnitalStarAlgHom.norm_apply_le _ _).trans h, fun h ↦ ?_⟩
  rw [norm_eq_iSup_coordinate]
  exact ciSup_le fun i ↦ by rw [← integratedFull_eq_coordinate i]; exact h i.H i.pair

end CentralCocycle.FullCrossedProduct

end TauCeti.CStarAction
