/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.Basic
public import TauCeti.Analysis.Normed.Algebra.Character.ZeroAtInfty
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported

/-!
# Multiplier morphisms between algebras of functions vanishing at infinity

A continuous map `h : X → Y` acts on `C₀(Y, ℂ)` by precomposition `f ↦ f ∘ h`, with values in the
bounded continuous functions on `X`, that is, in the multiplier algebra `𝓜(ℂ, C₀(X, ℂ))`
(`ContinuousMap.compMultiplier h`). For a locally compact regular space `X` and a locally compact
Hausdorff space `Y` these maps are exactly the nondegenerate star homomorphisms
`C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))`:

* `ContinuousMap.isMultiplierNondegenerate_compMultiplier`: `h.compMultiplier` is nondegenerate;
* `NonUnitalStarAlgHom.IsMultiplierNondegenerate.evalCharacter`: for nondegenerate `φ` and
  `x : X`, the map `f ↦ φ f (x)` is a character of `C₀(Y, ℂ)`, and
  `NonUnitalStarAlgHom.IsMultiplierNondegenerate.toContinuousMap` is the continuous map `X → Y`
  sending `x` to the point of `Y` with that evaluation character;
* `ContinuousMap.compMultiplierEquiv X Y`: `h ↦ h.compMultiplier` is a bijection from `C(X, Y)`
  onto the nondegenerate star homomorphisms `C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))`.

The unique extension of `h.compMultiplier` to multiplier algebras
(`NonUnitalStarAlgHom.extendToMultiplier`) is precomposition with `h` on bounded continuous
functions (`ContinuousMap.multiplierStarAlgEquiv_extendToMultiplier_compMultiplier`). Through it
the correspondence is contravariantly functorial: `ContinuousMap.compMultiplier_id` (whose
extension is the identity by `NonUnitalStarAlgHom.extendToMultiplier_coeHom`),
`ContinuousMap.compMultiplier_comp` and `ContinuousMap.extendToMultiplier_compMultiplier_comp`.

`h.compMultiplier` takes values in `C₀(X, ℂ)` exactly when `h` is proper
(`ContinuousMap.range_compMultiplier_subset_range_coe_iff`).
-/

public section

noncomputable section

open Filter Topology WeakDual ZeroAtInftyContinuousMap
open scoped BoundedContinuousFunction CStarAlgebra MultiplierAlgebra ZeroAtInfty

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace ContinuousMap

section CompMultiplier

variable [LocallyCompactSpace X] [RegularSpace X]

/-- Precomposition with a continuous map `h : X → Y`, as a star homomorphism from `C₀(Y, ℂ)` to the
multiplier algebra of `C₀(X, ℂ)`: the multiplier of `f ∘ h` under
`ZeroAtInftyContinuousMap.multiplierStarAlgEquiv X : 𝓜(ℂ, C₀(X, ℂ)) ≃⋆ₐ[ℂ] (X →ᵇ ℂ)`. -/
def compMultiplier (h : C(X, Y)) : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) where
  toFun f := (multiplierStarAlgEquiv X).symm (f.toBCF.compContinuous h)
  map_smul' c f := by
    rw [MonoidHom.id_apply, ← map_smul]
    congr 1
  map_zero' := by
    rw [← map_zero (multiplierStarAlgEquiv X).symm]
    congr 1
  map_add' f g := by
    rw [← map_add]
    congr 1
  map_mul' f g := by
    rw [← map_mul]
    congr 1
  map_star' f := by
    rw [← map_star]
    congr 1

theorem compMultiplier_apply (h : C(X, Y)) (f : C₀(Y, ℂ)) :
    h.compMultiplier f = (multiplierStarAlgEquiv X).symm (f.toBCF.compContinuous h) :=
  (rfl)

/-- The bounded continuous function of `h.compMultiplier f` is `f ∘ h`. -/
@[simp]
theorem multiplierStarAlgEquiv_compMultiplier (h : C(X, Y)) (f : C₀(Y, ℂ)) :
    multiplierStarAlgEquiv X (h.compMultiplier f) = f.toBCF.compContinuous h := by
  rw [compMultiplier_apply, StarAlgEquiv.apply_symm_apply]

@[simp]
theorem compMultiplier_apply_fst_apply (h : C(X, Y)) (f : C₀(Y, ℂ)) (g : C₀(X, ℂ)) (x : X) :
    (h.compMultiplier f).fst g x = f (h x) * g x := by
  rw [compMultiplier_apply, BoundedContinuousFunction.multiplierStarAlgEquiv_symm_apply_fst_apply,
    BoundedContinuousFunction.compContinuous_apply, toBCF_apply]

@[simp]
theorem compMultiplier_apply_snd_apply (h : C(X, Y)) (f : C₀(Y, ℂ)) (g : C₀(X, ℂ)) (x : X) :
    (h.compMultiplier f).snd g x = g x * f (h x) := by
  rw [compMultiplier_apply, BoundedContinuousFunction.multiplierStarAlgEquiv_symm_apply_snd_apply,
    BoundedContinuousFunction.compContinuous_apply, toBCF_apply]

/-- Precomposition with the identity is the inclusion of `C₀(X, ℂ)` into its multiplier
algebra. -/
@[simp]
theorem compMultiplier_id : (ContinuousMap.id X).compMultiplier = DoubleCentralizer.coeHom := by
  ext f : 1
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp

/-- **Nondegeneracy.** If `Y` is locally compact and regular, `h.compMultiplier` is nondegenerate:
the functions `(f ∘ h) * g`, `f ∈ C₀(Y, ℂ)` and `g ∈ C₀(X, ℂ)`, span a dense subspace of
`C₀(X, ℂ)`. -/
theorem isMultiplierNondegenerate_compMultiplier [LocallyCompactSpace Y] [RegularSpace Y]
    (h : C(X, Y)) : h.compMultiplier.IsMultiplierNondegenerate := by
  refine NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.2 fun g =>
    Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨g', hg'⟩ := g.exists_compactlySupported_norm_sub_le (half_pos hε)
  obtain ⟨u, hu, -⟩ := (g'.hasCompactSupport.isCompact.image h.continuous)
    |>.exists_zeroAtInfty_eqOn_one_norm_le_one (R := ℂ)
  let g₀ : C₀(X, ℂ) := ⟨⟨g', map_continuous g'⟩, zero_at_infty g'⟩
  have hg₀ : (h.compMultiplier u).fst g₀ = g₀ := by
    ext x
    rw [compMultiplier_apply_fst_apply]
    by_cases hx : g' x = 0
    · simp [g₀, hx]
    · simp [g₀, hu ⟨x, subset_tsupport _ hx, rfl⟩]
  refine ⟨g₀, ?_, ?_⟩
  · rw [← hg₀]
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨u, g₀, rfl⟩)
  · rw [dist_eq_norm]
    refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).2 fun x => ?_).trans_lt
      (half_lt_self hε)
    simpa [g₀, norm_sub_rev] using hg' x

end CompMultiplier

end ContinuousMap

namespace NonUnitalStarAlgHom.IsMultiplierNondegenerate

variable [LocallyCompactSpace X] [RegularSpace X] {φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))}

/-- For nondegenerate `φ`, at every point `x : X` some `φ f`, viewed as a bounded continuous
function, does not vanish. -/
theorem exists_multiplierStarAlgEquiv_apply_ne_zero (hφ : φ.IsMultiplierNondegenerate) (x : X) :
    ∃ f, multiplierStarAlgEquiv X (φ f) x ≠ 0 := by
  by_contra! H
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one_norm_le_one (R := ℂ) x
  have h0 : evalCLM ℂ x = (0 : C₀(X, ℂ) →L[ℂ] ℂ) :=
    ContinuousLinearMap.ext_on (isMultiplierNondegenerate_iff_dense.1 hφ) fun g hg => by
    obtain ⟨f, g, rfl⟩ := Set.mem_iUnion.1 hg
    rw [evalCLM_apply, ← DoubleCentralizer.multiplierStarAlgEquiv_apply_mul_apply, H, zero_mul]
    simp
  simpa [hu.self_of_nhds] using congr($h0 u)

/-- The evaluation character `f ↦ φ f (x)` of a nondegenerate `φ` at `x : X`, where `φ f` is
viewed as a bounded continuous function on `X`. -/
def evalCharacter (hφ : φ.IsMultiplierNondegenerate) (x : X) : characterSpace ℂ C₀(Y, ℂ) :=
  ⟨StrongDual.toWeakDual
      { toFun f := multiplierStarAlgEquiv X (φ f) x
        map_add' f g := by simp
        map_smul' c f := by simp
        cont := (continuous_eval_const x).comp
          ((map_continuous (multiplierStarAlgEquiv X)).comp (map_continuous φ)) },
    fun h0 => by
      obtain ⟨f, hf⟩ := hφ.exists_multiplierStarAlgEquiv_apply_ne_zero x
      exact hf congr($h0 f),
    fun f g => by simp [StrongDual.toWeakDual_apply]⟩

@[simp]
theorem evalCharacter_apply (hφ : φ.IsMultiplierNondegenerate) (x : X) (f : C₀(Y, ℂ)) :
    hφ.evalCharacter x f = multiplierStarAlgEquiv X (φ f) x :=
  (rfl)

/-- The evaluation characters of a nondegenerate `φ` depend continuously on the point, for the
weak-* topology of the character space. -/
theorem continuous_evalCharacter (hφ : φ.IsMultiplierNondegenerate) :
    Continuous hφ.evalCharacter :=
  continuous_induced_rng.2 <| WeakDual.continuous_of_continuous_eval fun f => by
    simpa [Function.comp_def] using (multiplierStarAlgEquiv X (φ f)).continuous

variable [WeaklyLocallyCompactSpace Y] [T2Space Y]

/-- **Recovery of the map.** The continuous map `X → Y` of a nondegenerate `φ`: it sends `x` to
the point of `Y` whose evaluation character on `C₀(Y, ℂ)` is `hφ.evalCharacter x`. -/
def toContinuousMap (hφ : φ.IsMultiplierNondegenerate) : C(X, Y) where
  toFun x := (CharacterSpace.zeroAtInftyHomeoEval Y ℂ).symm (hφ.evalCharacter x)
  continuous_toFun :=
    (CharacterSpace.zeroAtInftyHomeoEval Y ℂ).symm.continuous.comp hφ.continuous_evalCharacter

@[simp]
theorem zeroAtInftyHomeoEval_toContinuousMap_apply (hφ : φ.IsMultiplierNondegenerate) (x : X) :
    CharacterSpace.zeroAtInftyHomeoEval Y ℂ (hφ.toContinuousMap x) = hφ.evalCharacter x :=
  (CharacterSpace.zeroAtInftyHomeoEval Y ℂ).apply_symm_apply _

/-- The recovered map `hφ.toContinuousMap` satisfies `φ f = f ∘ hφ.toContinuousMap` as bounded
continuous functions. -/
theorem apply_toContinuousMap_apply (hφ : φ.IsMultiplierNondegenerate) (f : C₀(Y, ℂ)) (x : X) :
    f (hφ.toContinuousMap x) = multiplierStarAlgEquiv X (φ f) x := by
  rw [← CharacterSpace.zeroAtInftyHomeoEval_apply Y ℂ (hφ.toContinuousMap x) f,
    zeroAtInftyHomeoEval_toContinuousMap_apply, evalCharacter_apply]

end NonUnitalStarAlgHom.IsMultiplierNondegenerate

namespace ContinuousMap

open NonUnitalStarAlgHom NonUnitalStarAlgHom.IsMultiplierNondegenerate

section Equiv

variable [LocallyCompactSpace X] [RegularSpace X] [LocallyCompactSpace Y] [T2Space Y]

/-- The map recovered from `h.compMultiplier` is `h`. -/
@[simp]
theorem toContinuousMap_compMultiplier (h : C(X, Y)) :
    h.isMultiplierNondegenerate_compMultiplier.toContinuousMap = h := by
  ext x
  refine (CharacterSpace.zeroAtInftyHomeoEval Y ℂ).injective (CharacterSpace.ext fun f => ?_)
  simp

/-- Every nondegenerate `φ` is `h.compMultiplier` for its recovered map `h`. -/
@[simp]
theorem compMultiplier_toContinuousMap {φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))}
    (hφ : φ.IsMultiplierNondegenerate) : hφ.toContinuousMap.compMultiplier = φ := by
  ext f : 1
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp [apply_toContinuousMap_apply]

variable (X Y) in
/-- **Commutative multiplier morphisms.** For a locally compact regular space `X`, for instance a
locally compact Hausdorff one, and a locally compact Hausdorff space `Y`, `h ↦ h.compMultiplier` is
a bijection from the continuous maps `X → Y` onto the nondegenerate star homomorphisms
`C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))`, with inverse the map recovered from the evaluation characters. -/
def compMultiplierEquiv :
    C(X, Y) ≃ {φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) // φ.IsMultiplierNondegenerate} where
  toFun h := ⟨h.compMultiplier, h.isMultiplierNondegenerate_compMultiplier⟩
  invFun φ := φ.property.toContinuousMap
  left_inv := toContinuousMap_compMultiplier
  right_inv φ := Subtype.ext (compMultiplier_toContinuousMap φ.property)

@[simp]
theorem compMultiplierEquiv_apply (h : C(X, Y)) :
    (compMultiplierEquiv X Y h : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))) = h.compMultiplier :=
  (rfl)

@[simp]
theorem compMultiplierEquiv_symm_apply
    (φ : {φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) // φ.IsMultiplierNondegenerate}) :
    (compMultiplierEquiv X Y).symm φ = φ.property.toContinuousMap :=
  (rfl)

/-- **Properness.** `h.compMultiplier` takes values in `C₀(X, ℂ)` exactly when `h` is proper. -/
theorem range_compMultiplier_subset_range_coe_iff (h : C(X, Y)) :
    Set.range h.compMultiplier ⊆ Set.range (DoubleCentralizer.coe ℂ) ↔ IsProperMap h := by
  simp_rw [Set.range_subset_iff, compMultiplier_apply,
    BoundedContinuousFunction.multiplierStarAlgEquiv_symm_mem_range_coe_iff,
    isProperMap_iff_tendsto_cocompact, BoundedContinuousFunction.coe_compContinuous]
  refine ⟨fun H => ⟨h.continuous, hasBasis_cocompact.tendsto_right_iff.2 fun L hL => ?_⟩,
    fun H f => (zero_at_infty f).comp H.2⟩
  obtain ⟨u, hu, -⟩ := hL.exists_zeroAtInfty_eqOn_one_norm_le_one (R := ℂ)
  filter_upwards [(H u).eventually (Metric.ball_mem_nhds 0 one_pos)] with x hx hxL
  simp [hu hxL] at hx

end Equiv

section Functorial

variable [LocallyCompactSpace X] [RegularSpace X] [LocallyCompactSpace Y] [RegularSpace Y]

/-- The extension of `h.compMultiplier` to the multiplier algebra of `C₀(Y, ℂ)` is precomposition
with `h` on bounded continuous functions. -/
@[simp]
theorem multiplierStarAlgEquiv_extendToMultiplier_compMultiplier (h : C(X, Y))
    (m : 𝓜(ℂ, C₀(Y, ℂ))) :
    multiplierStarAlgEquiv X
        (h.compMultiplier.extendToMultiplier h.isMultiplierNondegenerate_compMultiplier m) =
      (multiplierStarAlgEquiv Y m).compContinuous h := by
  rw [← StarAlgEquiv.eq_symm_apply, eq_comm, eq_extendToMultiplier_iff]
  intro f
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp [DoubleCentralizer.multiplierStarAlgEquiv_apply_mul_apply]

/-- **Contravariant composition.** `(k ∘ h).compMultiplier` is `k.compMultiplier` followed by the
multiplier extension of `h.compMultiplier`. -/
theorem compMultiplier_comp (k : C(Y, Z)) (h : C(X, Y)) :
    (k.comp h).compMultiplier =
      (h.compMultiplier.extendToMultiplier
        h.isMultiplierNondegenerate_compMultiplier).toNonUnitalStarAlgHom.comp
          k.compMultiplier := by
  ext f : 1
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp

/-- The multiplier extension of `(k ∘ h).compMultiplier` is the composite of the multiplier
extensions of `h.compMultiplier` and `k.compMultiplier`. -/
theorem extendToMultiplier_compMultiplier_comp [LocallyCompactSpace Z] [RegularSpace Z]
    (k : C(Y, Z)) (h : C(X, Y)) :
    (k.comp h).compMultiplier.extendToMultiplier
        (k.comp h).isMultiplierNondegenerate_compMultiplier =
      (h.compMultiplier.extendToMultiplier h.isMultiplierNondegenerate_compMultiplier).comp
        (k.compMultiplier.extendToMultiplier k.isMultiplierNondegenerate_compMultiplier) := by
  ext m : 1
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp

end Functorial

end ContinuousMap
