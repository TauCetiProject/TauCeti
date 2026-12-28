/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise bounds on finite-dimensional invariant spaces of functions

Let `G` act transitively on a space `X` and preserve a measure `μ` on it, and let `V` be a
finite-dimensional space of square-integrable functions on `X` which is stable under the
translations `f ↦ f (g • ·)`. Every `f ∈ V` satisfies the pointwise bound

`μ(X) * ‖f x‖ ^ 2 ≤ dim V * ∫ ‖f‖ ^ 2`.

The elements of `V` are functions, not classes of functions modulo null sets, and no topology on
`X` is needed: transitivity and finite-dimensionality show that an element of `V` which vanishes
almost everywhere vanishes everywhere. The proof takes a basis `e` of `V` which is orthonormal in
`L²(μ)`. By Cauchy–Schwarz `‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 * S x`, where `S x = ∑ i, ‖e i x‖ ^ 2`, the
function `S` is constant because `V` and `μ` are invariant, and its integral is `dim V`.

## Main results

* `TauCeti.eq_zero_of_ae_eq_zero_of_comp_smul_mem`: an element of such a space `V`, here with
  values in any vector space, which vanishes almost everywhere is zero.
* `TauCeti.measureReal_univ_mul_norm_sq_le_finrank_mul_integral`: the pointwise bound.
-/

public section

open scoped ComplexConjugate
open MeasureTheory

namespace TauCeti

variable {G X 𝕜 : Type*} [RCLike 𝕜] [SMul G X] [MulAction.IsPretransitive G X]
  [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
  {V : Submodule 𝕜 (X → 𝕜)}

omit [RCLike 𝕜] in
/-- Let `G` act transitively on `X` by measurable maps which preserve the nonzero measure `μ`, and
let `V` be a finite-dimensional space of functions on `X` with values in a vector space, stable
under the translations `f ↦ f (g • ·)`. An element of `V` that vanishes almost everywhere is
zero. -/
theorem eq_zero_of_ae_eq_zero_of_comp_smul_mem {E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {V : Submodule 𝕜 (X → E)} [FiniteDimensional 𝕜 V] [NeZero μ]
    (hV : ∀ g : G, ∀ f ∈ V, (fun x ↦ f (g • x)) ∈ V) {f : X → E} (hf : f ∈ V)
    (hf0 : f =ᵐ[μ] 0) : f = 0 := by
  -- The almost everywhere vanishing elements of `V` form a finite-dimensional subspace `N`.
  let A : Submodule 𝕜 (X → E) :=
    { carrier := {v | v =ᵐ[μ] 0}
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        simpa using ha.add hb
      zero_mem' := by simp
      smul_mem' := fun c a ha ↦ by
        rw [Set.mem_ofPred_eq] at ha ⊢
        simpa using ha.const_smul c }
  let N : Submodule 𝕜 (X → E) := V ⊓ A
  -- Its elements have a common zero `x₀`.
  let b := Module.finBasis 𝕜 N
  have hae : ∀ᵐ x ∂μ, ∀ i, (b i : X → E) x = 0 := ae_all_iff.2 fun i ↦ (b i).property.2
  obtain ⟨x₀, hx₀⟩ := hae.exists
  have hN (v : N) : (v : X → E) x₀ = 0 := by
    have h := congrFun (congrArg Subtype.val (b.sum_repr v)) x₀
    rw [← h, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx₀]
  -- Since `N` is stable under translations, its elements vanish everywhere.
  funext x
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  exact hN ⟨_, hV g f hf, (measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf0⟩

/-- A finite-dimensional translation-stable space of square-integrable functions on a transitive
space with a nonzero invariant measure has a basis which is orthonormal in `L²`. -/
private theorem exists_family_integral_norm_sum_sq_eq [FiniteDimensional 𝕜 V] [NeZero μ]
    (hV2 : ∀ f ∈ V, MemLp f 2 μ) (hV : ∀ g : G, ∀ f ∈ V, (fun x ↦ f (g • x)) ∈ V) :
    ∃ e : Fin (Module.finrank 𝕜 V) → X → 𝕜, (∀ i, e i ∈ V) ∧
      (∀ f ∈ V, ∃ c : Fin (Module.finrank 𝕜 V) → 𝕜, f = ∑ i, c i • e i) ∧
      ∀ c : Fin (Module.finrank 𝕜 V) → 𝕜,
        ∫ x, ‖(∑ i, c i • e i) x‖ ^ 2 ∂μ = ∑ i, ‖c i‖ ^ 2 := by
  let L : V →ₗ[𝕜] Lp 𝕜 2 μ :=
    { toFun := fun f ↦ (hV2 f f.property).toLp f
      map_add' := fun f g ↦ (hV2 f f.property).toLp_add (hV2 g g.property)
      map_smul' := fun c f ↦ (hV2 f f.property).toLp_const_smul c }
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f hf ↦
    Subtype.ext (eq_zero_of_ae_eq_zero_of_comp_smul_mem hV f.property
      ((MemLp.toLp_eq_toLp_iff (hV2 f f.property) MemLp.zero').1 hf))
  let φ : V ≃ₗ[𝕜] LinearMap.range L := LinearEquiv.ofInjective L hL
  let b := (stdOrthonormalBasis 𝕜 (LinearMap.range L)).reindex (finCongr φ.symm.finrank_eq)
  have hsum (c : Fin (Module.finrank 𝕜 V) → 𝕜) :
      ((φ.symm (∑ i, c i • b i) : V) : X → 𝕜) = ∑ i, c i • ((φ.symm (b i) : V) : X → 𝕜) := by
    simp
  refine ⟨fun i ↦ φ.symm (b i), fun i ↦ (φ.symm (b i)).property, fun f hf ↦
    ⟨fun i ↦ b.repr (φ ⟨f, hf⟩) i, ?_⟩, fun c ↦ ?_⟩
  · rw [← hsum, b.sum_repr, LinearEquiv.symm_apply_apply]
  · rw [← hsum, ← MemLp.norm_toLp_sq (hV2 _ (φ.symm (∑ i, c i • b i)).property)]
    have h : (hV2 _ (φ.symm (∑ i, c i • b i)).property).toLp _ =
        (∑ i, c i • b i : LinearMap.range L) :=
      congrArg Subtype.val (φ.apply_symm_apply (∑ i, c i • b i))
    rw [h, Submodule.norm_coe, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp [Pi.single_apply]

/-- Let `e` be a finite family in a translation-stable space `V` of square-integrable functions,
which spans `V` and is orthonormal in `L²`. Then `‖f y‖ ^ 2 ≤ (∫ ‖f‖ ^ 2) * ∑ i, ‖e i y‖ ^ 2` for
`f ∈ V`, and the function `∑ i, ‖e i ·‖ ^ 2` is constant. -/
private theorem norm_sq_le_and_sum_norm_sq_le {ι : Type*} [Fintype ι] {e : ι → X → 𝕜}
    (hV2 : ∀ f ∈ V, MemLp f 2 μ) (hV : ∀ g : G, ∀ f ∈ V, (fun x ↦ f (g • x)) ∈ V)
    (heV : ∀ i, e i ∈ V) (hspan : ∀ f ∈ V, ∃ c : ι → 𝕜, f = ∑ i, c i • e i)
    (hint : ∀ c : ι → 𝕜, ∫ x, ‖(∑ i, c i • e i) x‖ ^ 2 ∂μ = ∑ i, ‖c i‖ ^ 2) :
    (∀ f ∈ V, ∀ y, ‖f y‖ ^ 2 ≤ (∫ z, ‖f z‖ ^ 2 ∂μ) * ∑ i, ‖e i y‖ ^ 2) ∧
      ∀ y z, ∑ i, ‖e i z‖ ^ 2 ≤ ∑ i, ‖e i y‖ ^ 2 := by
  -- The Cauchy–Schwarz bound.
  have hCS : ∀ f ∈ V, ∀ y, ‖f y‖ ^ 2 ≤ (∫ z, ‖f z‖ ^ 2 ∂μ) * ∑ i, ‖e i y‖ ^ 2 := by
    intro f hf y
    obtain ⟨c, rfl⟩ := hspan f hf
    rw [hint]
    calc ‖(∑ i, c i • e i) y‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖e i y‖) ^ 2 := by
          gcongr
          simpa [Finset.sum_apply] using norm_sum_le Finset.univ fun i ↦ c i * e i y
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine ⟨hCS, fun y z ↦ ?_⟩
  -- Apply it to the translate by `g` of the kernel function `F` of the point `g • y`.
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y z
  let F : X → 𝕜 := ∑ i, conj (e i (g • y)) • e i
  have hFV : F ∈ V := V.sum_mem fun i _ ↦ V.smul_mem _ (heV i)
  have hS0 : 0 ≤ ∑ i, ‖e i (g • y)‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hFint : ∫ z, ‖F (g • z)‖ ^ 2 ∂μ = ∑ i, ‖e i (g • y)‖ ^ 2 := by
    have hmp := measurePreserving_smul g μ
    rw [← integral_map (φ := (g • · : X → X)) (f := fun z ↦ ‖F z‖ ^ 2) hmp.aemeasurable
      (by rw [hmp.map_eq]; exact (hV2 F hFV).aestronglyMeasurable.norm.pow 2), hmp.map_eq, hint]
    simp
  have hFy : ‖F (g • y)‖ = ∑ i, ‖e i (g • y)‖ ^ 2 := by
    have : F (g • y) = ((∑ i, ‖e i (g • y)‖ ^ 2 : ℝ) : 𝕜) := by
      simp [F, Finset.sum_apply, RCLike.conj_mul]
    rw [this, RCLike.norm_ofReal, abs_of_nonneg hS0]
  have h := hCS _ (hV g F hFV) y
  rw [hFint, hFy, sq] at h
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · exact le_of_mul_le_mul_left h h0

/-- **The square of a function is at most the dimension times its mean square.** Let `G` act
transitively on `X` by measurable maps which preserve the measure `μ`, and let `V` be a
finite-dimensional space of functions on `X`, all square-integrable, which is stable under the
translations `f ↦ f (g • ·)`. Then `μ(X) * ‖f x‖ ^ 2 ≤ dim V * ∫ ‖f‖ ^ 2` for every `f ∈ V` and
every point `x`. If `μ(X)` is infinite the left side is zero by convention. -/
theorem measureReal_univ_mul_norm_sq_le_finrank_mul_integral [FiniteDimensional 𝕜 V]
    (hV2 : ∀ f ∈ V, MemLp f 2 μ) (hV : ∀ g : G, ∀ f ∈ V, (fun x ↦ f (g • x)) ∈ V)
    {f : X → 𝕜} (hf : f ∈ V) (x : X) :
    μ.real Set.univ * ‖f x‖ ^ 2 ≤ Module.finrank 𝕜 V * ∫ y, ‖f y‖ ^ 2 ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨e, heV, hspan, hint⟩ := exists_family_integral_norm_sum_sq_eq hV2 hV
  obtain ⟨hCS, hS⟩ := norm_sq_le_and_sum_norm_sq_le hV2 hV heV hspan hint
  -- The integral of `∑ i, ‖e i ·‖ ^ 2` is the dimension of `V`.
  have hone (i) : ∫ y, ‖e i y‖ ^ 2 ∂μ = 1 := by
    have h := hint (Pi.single i 1)
    rw [Finset.sum_eq_single i (by simp +contextual) (by simp),
      Finset.sum_eq_single i (by simp +contextual) (by simp)] at h
    simpa using h
  have hSint : ∫ y, ∑ i, ‖e i y‖ ^ 2 ∂μ = Module.finrank 𝕜 V := by
    rw [integral_finsetSum _ fun i _ ↦ (hV2 _ (heV i)).integrable_norm_pow two_ne_zero]
    simp [hone]
  have hSx : μ.real Set.univ * ∑ i, ‖e i x‖ ^ 2 = Module.finrank 𝕜 V := by
    rw [← hSint, integral_congr_ae (g := fun _ ↦ ∑ i, ‖e i x‖ ^ 2)
      (.of_forall fun y ↦ (hS x y).antisymm (hS y x)), integral_const, smul_eq_mul]
  calc μ.real Set.univ * ‖f x‖ ^ 2
      ≤ μ.real Set.univ * ((∫ y, ‖f y‖ ^ 2 ∂μ) * ∑ i, ‖e i x‖ ^ 2) := by
        gcongr
        exact hCS f hf x
    _ = _ := by rw [← hSx]; ring

end TauCeti
