/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.NumberTheory.NumberField.Units.TensorProduct

/-!
# The logarithmic map of the units after extending scalars

Let `L` be a number field, `G = Aut(L/K)` for a subfield `K`, and let `k` be a field which is an
`ℝ`-algebra, for instance `ℂ`. The weighted logarithms `w ↦ mult w * log w(u)` of a unit `u` of
`𝓞 L`, read as a vector of the permutation module `k[S_∞(L)]` on the infinite places of `L`, extend
to a `G`-equivariant `k`-linear map

`k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]`

(`TauCeti.NumberField.Units.unitsLog`). Dirichlet's unit theorem says that this map is
injective with image the augmentation submodule of vectors with coefficient sum zero. A fundamental
system of units spans `k ⊗[ℤ] (𝓞 L)ˣ`, which has dimension the rank of the units
(`TauCeti.NumberField.Units.finrank_tensorProduct_eq_rank`), and its images under the logarithmic
map are linearly independent because the logarithmic embeddings of a fundamental system are
linearly independent over `ℝ`.

## Main definitions

* `TauCeti.NumberField.Units.unitsLog`: the logarithmic map
  `k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` as an intertwining map.

## Main results

* `TauCeti.NumberField.Units.coeff_unitsLog_tmul`: the coefficients of the logarithmic map on pure
  tensors.
* `TauCeti.NumberField.Units.unitsLog_injective`: the logarithmic map is injective.
* `TauCeti.NumberField.Units.range_unitsLog`: its image is the augmentation submodule.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §7 (Dirichlet's unit theorem).
-/

public noncomputable section

open Module MonoidAlgebra NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem Representation TensorProduct

namespace TauCeti.NumberField.Units

variable (K L k : Type*) [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] [Algebra ℝ k]

/-! ### The logarithmic map with coefficients in `k` -/

/-- The weighted logarithms `(mult w * log w(x))_w` of a unit (`TauCeti.unitLogEmbedding`), as a
vector of the permutation module `k[S_∞(L)]`. -/
private def logVector : Additive (𝓞 L)ˣ →ₗ[ℤ] k[InfinitePlace L] :=
  (coeffFunLinearEquiv ℤ).symm.toLinearMap ∘ₗ AddMonoidHom.toIntLinearMap
    { toFun x w := algebraMap ℝ k ((unitLogEmbedding L x).val w)
      map_zero' := by ext; simp only [map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
      map_add' x y := by ext; simp only [map_add, Submodule.coe_add, Pi.add_apply] }

variable {L k} in
private theorem coeff_logVector (x : Additive (𝓞 L)ˣ) (w : InfinitePlace L) :
    (logVector L k x).coeff w = algebraMap ℝ k ((unitLogEmbedding L x).val w) :=
  coeff_coeffFunLinearEquiv_symm_apply _ w

/-- The weighted logarithms are equivariant for the Galois action on units and on places. -/
private theorem logVector_ofMulDistribMulAction (σ : L ≃ₐ[K] L) (x : Additive (𝓞 L)ˣ) :
    logVector L k (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ σ x) =
      ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L) σ (logVector L k x) := by
  refine coeff_injective (Finsupp.ext fun w ↦ ?_)
  have hσ : σ • x.toMul = Units.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) x.toMul :=
    Units.ext (RingOfIntegers.ext rfl)
  rw [coeff_ofMulAction, coeff_logVector, coeff_logVector, ofMulDistribMulAction_apply_apply, hσ,
    ← unitLogRepresentation_embedding, unitLogRepresentation_apply, ofMul_toMul]

/-- **The logarithmic map of the units with coefficients in `k`.** For a field `k` which is an
`ℝ`-algebra, the `k`-linear extension `k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` of the map sending a unit `u`
to its weighted logarithms `(mult w * log w(u))_w` at the infinite places of `L`
(`TauCeti.NumberField.Units.coeff_unitsLog_tmul`). It intertwines the Galois action of
`Aut(L/K)` on the units with the permutation of the infinite places. -/
def unitsLog :
    IntertwiningMap ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k)
      (ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ ((logVector L k).liftBaseChange k)
    ((LinearMap.isIntertwiningMap_liftBaseChange_iff _ _ _).2
      (logVector_ofMulDistribMulAction K L k)).isIntertwining

variable {K L k}

private theorem unitsLog_tmul (a : k) (x : Additive (𝓞 L)ˣ) :
    unitsLog K L k (a ⊗ₜ x) = a • logVector L k x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The logarithmic map sends `a ⊗ u` to `a` times the vector of weighted logarithms of `u`. -/
@[simp]
theorem coeff_unitsLog_tmul (a : k) (u : (𝓞 L)ˣ) (w : InfinitePlace L) :
    (unitsLog K L k (a ⊗ₜ Additive.ofMul u)).coeff w =
      a * algebraMap ℝ k (w.mult * Real.log (w u)) := by
  rw [unitsLog_tmul, coeff_smul_apply, coeff_logVector, unitLogEmbedding_apply,
    smul_eq_mul, toMul_ofMul]

/-! ### Dirichlet's unit theorem with coefficients in `k` -/

/-- The weighted logarithms of a fundamental system of units are linearly independent over `k`:
their coordinates away from `w₀` are the images under `ℝ → k` of the logarithmic embeddings,
which are linearly independent over `ℝ`. -/
private theorem linearIndependent_logVector_fundSystem :
    LinearIndependent k fun i ↦ logVector L k (Additive.ofMul (fundSystem L i)) := by
  -- the coordinates away from `w₀`
  let restr : k[InfinitePlace L] →ₗ[k] {w : InfinitePlace L // w ≠ w₀} → k :=
    LinearMap.funLeft k k Subtype.val ∘ₗ (coeffFunLinearEquiv k).toLinearMap
  have hrestr : restr ∘ (fun i ↦ logVector L k (Additive.ofMul (fundSystem L i))) =
      fun i ↦ algebraMap ℝ k ∘ logEmbedding L (Additive.ofMul (fundSystem L i)) := by
    ext i w
    simp [restr, coeff_logVector, ← unitLogCoordinates_embedding]
  exact LinearIndependent.of_comp restr
    (hrestr ▸ linearIndependent_algebraMap_comp_iff.2 (isMaxRank_fundSystem L))

/-- The logarithmic map has image the span of the weighted logarithms of a fundamental system. -/
private theorem range_unitsLog_eq_span :
    LinearMap.range (unitsLog K L k).toLinearMap =
      Submodule.span k (Set.range fun i ↦ logVector L k (Additive.ofMul (fundSystem L i))) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  rw [LinearMap.range_eq_map, ← span_range_one_tmul_fundSystem L k, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  ext i
  simp [unitsLog_tmul]

private theorem finrank_range_unitsLog :
    finrank k (LinearMap.range (unitsLog K L k).toLinearMap) = rank L := by
  rw [range_unitsLog_eq_span, finrank_span_eq_card linearIndependent_logVector_fundSystem,
    Fintype.card_fin]

/-- **Dirichlet's unit theorem with coefficients in `k`, injectivity**: the logarithmic map
`k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` is injective. -/
theorem unitsLog_injective : Function.Injective (unitsLog K L k) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  have hker := (unitsLog K L k).toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_range_unitsLog, finrank_tensorProduct_eq_rank] at hker
  have hbot : LinearMap.ker (unitsLog K L k).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  exact fun x y h ↦ LinearMap.ker_eq_bot.1 hbot <| by
    rwa [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply]

/-- **Dirichlet's unit theorem with coefficients in `k`, image**: the image of the logarithmic
map `k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` is the augmentation submodule of vectors whose coefficients sum to
zero. -/
theorem range_unitsLog :
    LinearMap.range (unitsLog K L k).toLinearMap =
      (augmentationSubrepresentation k (L ≃ₐ[K] L) (InfinitePlace L)).toSubmodule := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [range_unitsLog_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subrepresentation.mem_toSubmodule,
      mem_augmentationSubrepresentation_iff_sum_coeff]
    simp only [coeff_logVector]
    rw [← map_sum, (mem_singleParityCheckCode ℝ _).1 (unitLogEmbedding L _).property, map_zero]
  · rw [finrank_range_unitsLog, finrank_augmentationSubrepresentation,
      NumberField.Units.rank]

end TauCeti.NumberField.Units
