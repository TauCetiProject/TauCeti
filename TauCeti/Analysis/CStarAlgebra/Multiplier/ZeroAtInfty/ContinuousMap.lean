/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.Basic
public import TauCeti.Analysis.Normed.Algebra.Character.ZeroAtInfty
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported

/-!
# Multiplier morphisms between algebras of functions vanishing at infinity

A continuous map `h : X → Y` acts on `C₀(Y, ℂ)` by precomposition `f ↦ f ∘ h`, with values in the
multipliers of `C₀(X, ℂ)` given by bounded continuous functions (`ContinuousMap.compMultiplier h`).
For a locally compact regular space `X` and a locally compact Hausdorff space `Y` these maps are
exactly the nondegenerate star homomorphisms `C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))`:

* `ContinuousMap.isMultiplierNondegenerate_compMultiplier`: for locally compact regular `Y`,
  `h.compMultiplier` is nondegenerate;
* `NonUnitalStarAlgHom.IsMultiplierNondegenerate.evalCharacter`: for a nondegenerate
  `φ : A → 𝓜(ℂ, C₀(X, ℂ))` from a C⋆-algebra `A` and `x : X`, the map `a ↦ φ a (x)` is a character
  of `A`, and `NonUnitalStarAlgHom.IsMultiplierNondegenerate.toContinuousMap` is the continuous map
  `X → Y` sending `x` to the point of `Y` with that evaluation character on `C₀(Y, ℂ)`;
* `ContinuousMap.compMultiplierEquiv X Y`: `h ↦ h.compMultiplier` is a bijection from `C(X, Y)`
  onto the nondegenerate star homomorphisms `C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))`.

The unique extension of `h.compMultiplier` to multiplier algebras
(`NonUnitalStarAlgHom.extendToMultiplier`) is precomposition with `h` on bounded continuous
functions (`ContinuousMap.multiplierStarAlgEquiv_extendToMultiplier_compMultiplier`). Through it
the correspondence is contravariantly functorial: `ContinuousMap.compMultiplier_id` (whose
extension is the identity by `NonUnitalStarAlgHom.extendToMultiplier_coeHom`),
`ContinuousMap.compMultiplier_comp` and `ContinuousMap.extendToMultiplier_compMultiplier_comp`.

For a cocompact map `g`, `g.compMultiplier` is precomposition `C₀(Y, ℂ) → C₀(X, ℂ)` followed by
the inclusion into the multiplier algebra (`CocompactMap.compMultiplier_toContinuousMap`), and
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

/-- Precomposition with a continuous map `h : X → Y`, as a star homomorphism from `C₀(Y, ℂ)` to the
multiplier algebra of `C₀(X, ℂ)`: `f` goes to the multiplier of the bounded continuous function
`f ∘ h` (`BoundedContinuousFunction.toMultiplier`). -/
def compMultiplier (h : C(X, Y)) : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) where
  toFun f := (f.toBCF.compContinuous h).toMultiplier
  map_smul' c f := by
    rw [MonoidHom.id_apply, ← map_smul]
    exact congrArg _ (by ext x; simp)
  map_zero' := by
    rw [← map_zero BoundedContinuousFunction.toMultiplier]
    exact congrArg _ (by ext x; simp)
  map_add' f g := by
    rw [← map_add]
    exact congrArg _ (by ext x; simp)
  map_mul' f g := by
    rw [← map_mul]
    exact congrArg _ (by ext x; simp)
  map_star' f := by
    rw [← map_star]
    exact congrArg _ (by ext x; simp)

theorem compMultiplier_apply (h : C(X, Y)) (f : C₀(Y, ℂ)) :
    h.compMultiplier f = (f.toBCF.compContinuous h).toMultiplier :=
  (rfl)

@[simp]
theorem compMultiplier_apply_fst_apply (h : C(X, Y)) (f : C₀(Y, ℂ)) (g : C₀(X, ℂ)) (x : X) :
    (h.compMultiplier f).fst g x = f (h x) * g x := by
  rw [compMultiplier_apply, BoundedContinuousFunction.toMultiplier_apply_fst_apply,
    BoundedContinuousFunction.compContinuous_apply, toBCF_apply]

@[simp]
theorem compMultiplier_apply_snd_apply (h : C(X, Y)) (f : C₀(Y, ℂ)) (g : C₀(X, ℂ)) (x : X) :
    (h.compMultiplier f).snd g x = g x * f (h x) := by
  rw [compMultiplier_apply, BoundedContinuousFunction.toMultiplier_apply_snd_apply,
    BoundedContinuousFunction.compContinuous_apply, toBCF_apply]

/-- Precomposition with the identity is the inclusion of `C₀(X, ℂ)` into its multiplier
algebra. -/
@[simp]
theorem compMultiplier_id : (ContinuousMap.id X).compMultiplier = DoubleCentralizer.coeHom := by
  ext f : 1
  rw [compMultiplier_apply, DoubleCentralizer.coeHom_apply,
    ← BoundedContinuousFunction.toMultiplier_toBCF f]
  exact congrArg _ (by ext x; simp)

/-- For a cocompact map `g`, `g.compMultiplier` is the precomposition `f ↦ f ∘ g` from `C₀(Y, ℂ)`
to `C₀(X, ℂ)`, followed by the inclusion of `C₀(X, ℂ)` into its multiplier algebra. -/
theorem _root_.CocompactMap.compMultiplier_toContinuousMap (g : CocompactMap X Y) :
    g.toContinuousMap.compMultiplier =
      DoubleCentralizer.coeHom.comp (compNonUnitalStarAlgHom ℂ ℂ g) := by
  ext f : 1
  rw [compMultiplier_apply, NonUnitalStarAlgHom.comp_apply, DoubleCentralizer.coeHom_apply,
    compNonUnitalStarAlgHom_apply, ← BoundedContinuousFunction.toMultiplier_toBCF (f.comp g)]
  exact congrArg _ (by ext x; simp)

/-- **Nondegeneracy.** If `Y` is locally compact and regular, `h.compMultiplier` is nondegenerate:
the functions `(f ∘ h) * g`, `f ∈ C₀(Y, ℂ)` and `g ∈ C₀(X, ℂ)`, span a dense subspace of
`C₀(X, ℂ)`. -/
theorem isMultiplierNondegenerate_compMultiplier [LocallyCompactSpace Y] [RegularSpace Y]
    (h : C(X, Y)) : h.compMultiplier.IsMultiplierNondegenerate := by
  refine NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.2 fun g =>
    Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.1 <|
    (zero_at_infty g).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))
  obtain ⟨u, hu, hu1⟩ := (hK.image h.continuous).exists_zeroAtInfty_eqOn_one_norm_le_one (R := ℂ)
  refine ⟨(h.compMultiplier u).fst g, Submodule.subset_span (Set.mem_iUnion.2 ⟨u, g, rfl⟩), ?_⟩
  rw [dist_eq_norm]
  refine ((ZeroAtInftyContinuousMap.norm_le (by positivity : 0 ≤ 2 * (ε / 3))).2 fun x => ?_)
    |>.trans_lt (by linarith)
  rw [_root_.sub_apply, compMultiplier_apply_fst_apply]
  by_cases hx : x ∈ K
  · simp only [hu ⟨x, hx, rfl⟩, Pi.one_apply, one_mul, sub_self, norm_zero]
    positivity
  · have hgx : ‖g x‖ < ε / 3 := by simpa using hKg hx
    have hux : ‖1 - u (h x)‖ ≤ 2 := (norm_sub_le _ _).trans <| by
      linarith [norm_one (α := ℂ), (ZeroAtInftyContinuousMap.norm_coe_le_norm u (h x)).trans hu1]
    calc ‖g x - u (h x) * g x‖ = ‖1 - u (h x)‖ * ‖g x‖ := by rw [← norm_mul, sub_mul, one_mul]
      _ ≤ 2 * (ε / 3) := mul_le_mul hux hgx.le (norm_nonneg _) zero_le_two

variable [LocallyCompactSpace X] [RegularSpace X]

/-- The bounded continuous function of `h.compMultiplier f` is `f ∘ h`. -/
@[simp]
theorem multiplierStarAlgEquiv_compMultiplier (h : C(X, Y)) (f : C₀(Y, ℂ)) :
    multiplierStarAlgEquiv X (h.compMultiplier f) = f.toBCF.compContinuous h := by
  rw [compMultiplier_apply, multiplierStarAlgEquiv_toMultiplier]

/-- Pullback into multipliers is isometric when the underlying map has dense range. -/
theorem isometry_compMultiplier_of_denseRange (h : C(X, Y)) (hd : DenseRange h) :
    Isometry h.compMultiplier :=
  NonUnitalStarAlgHom.isometry h.compMultiplier fun f g hfg =>
    DFunLike.coe_injective (hd.equalizer f.continuous g.continuous (funext fun x => by
      simpa using congrArg (fun m => multiplierStarAlgEquiv X m x) hfg))

end CompMultiplier

end ContinuousMap

namespace DoubleCentralizer

/-- Conjugating a multiplier by reindexing along a homeomorphism reindexes its bounded
continuous function. -/
@[simp]
theorem multiplierStarAlgEquiv_congr_congrLeftStarAlgEquiv_apply [LocallyCompactSpace X]
    [RegularSpace X] [LocallyCompactSpace Y] [RegularSpace Y]
    (e : X ≃ₜ Y) (m : 𝓜(ℂ, C₀(X, ℂ))) (y : Y) :
    multiplierStarAlgEquiv Y (congr (congrLeftStarAlgEquiv ℂ ℂ e) m) y =
      multiplierStarAlgEquiv X m (e.symm y) := by
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one_norm_le_one (R := ℂ) y
  have hy : u y = 1 := hu.self_of_nhds
  have hx : congrLeftStarAlgEquiv ℂ ℂ e.symm u (e.symm y) = 1 := by simpa using hy
  rw [multiplierStarAlgEquiv_apply_eq_fst_apply _ hy,
    multiplierStarAlgEquiv_apply_eq_fst_apply _ hx, congr_apply_fst,
    congrLeftStarAlgEquiv_symm, congrLeftStarAlgEquiv_apply]

end DoubleCentralizer

namespace CocompactMap

variable [LocallyCompactSpace Y] [RegularSpace Y]

/-- Pullback along a cocompact map is nondegenerate as a map into multipliers. -/
theorem isMultiplierNondegenerate_compNonUnitalStarAlgHom (g : CocompactMap X Y) :
    (DoubleCentralizer.coeHom.comp (compNonUnitalStarAlgHom ℂ ℂ g)).IsMultiplierNondegenerate :=
  g.compMultiplier_toContinuousMap ▸ g.toContinuousMap.isMultiplierNondegenerate_compMultiplier

/-- The multiplier pullback along a cocompact map extends the ordinary pullback on
functions vanishing at infinity. -/
theorem extendToMultiplier_compMultiplier_coe (g : CocompactMap X Y) (f : C₀(Y, ℂ)) :
    g.toContinuousMap.compMultiplier.extendToMultiplier
        g.toContinuousMap.isMultiplierNondegenerate_compMultiplier (f : 𝓜(ℂ, C₀(Y, ℂ))) =
      (compNonUnitalStarAlgHom ℂ ℂ g f : 𝓜(ℂ, C₀(X, ℂ))) := by
  rw [NonUnitalStarAlgHom.extendToMultiplier_coe, g.compMultiplier_toContinuousMap,
    NonUnitalStarAlgHom.comp_apply, DoubleCentralizer.coeHom_apply]

end CocompactMap

namespace NonUnitalStarAlgHom.IsMultiplierNondegenerate

variable [LocallyCompactSpace X] [RegularSpace X]

section EvalCharacter

variable {A : Type*} [NonUnitalCStarAlgebra A] {φ : A →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))}

/-- For nondegenerate `φ`, at every point `x : X` some `φ a`, viewed as a bounded continuous
function, does not vanish. -/
theorem exists_multiplierStarAlgEquiv_apply_ne_zero (hφ : φ.IsMultiplierNondegenerate) (x : X) :
    ∃ a, multiplierStarAlgEquiv X (φ a) x ≠ 0 := by
  by_contra! H
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one_norm_le_one (R := ℂ) x
  have h0 : evalCLM ℂ x = (0 : C₀(X, ℂ) →L[ℂ] ℂ) :=
    ContinuousLinearMap.ext_on (isMultiplierNondegenerate_iff_dense.1 hφ) fun g hg => by
    obtain ⟨a, g, rfl⟩ := Set.mem_iUnion.1 hg
    rw [evalCLM_apply, ← DoubleCentralizer.multiplierStarAlgEquiv_apply_mul_apply, H, zero_mul]
    simp
  simpa [hu.self_of_nhds] using congr($h0 u)

/-- The evaluation character `a ↦ φ a (x)` of a nondegenerate `φ` at `x : X`, where `φ a` is
viewed as a bounded continuous function on `X`. -/
def evalCharacter (hφ : φ.IsMultiplierNondegenerate) (x : X) : characterSpace ℂ A :=
  ⟨StrongDual.toWeakDual <| (BoundedContinuousFunction.evalCLM ℂ x).comp
      ((multiplierStarAlgEquiv X).toNonUnitalStarAlgHom.comp φ).toContinuousLinearMap,
    fun h0 => by
      obtain ⟨a, ha⟩ := hφ.exists_multiplierStarAlgEquiv_apply_ne_zero x
      exact ha (by simpa using congr($(StrongDual.toWeakDual.map_eq_zero_iff.1 h0) a)),
    fun a b => by simp [StrongDual.toWeakDual_apply]⟩

@[simp]
theorem evalCharacter_apply (hφ : φ.IsMultiplierNondegenerate) (x : X) (a : A) :
    hφ.evalCharacter x a = multiplierStarAlgEquiv X (φ a) x := by
  rw [← CharacterSpace.coe_coe, evalCharacter]
  simp [StrongDual.toWeakDual_apply]

/-- The evaluation characters of a nondegenerate `φ` depend continuously on the point, for the
weak-* topology of the character space. -/
theorem continuous_evalCharacter (hφ : φ.IsMultiplierNondegenerate) :
    Continuous hφ.evalCharacter :=
  continuous_induced_rng.2 <| WeakDual.continuous_of_continuous_eval fun a => by
    simpa [Function.comp_def] using (multiplierStarAlgEquiv X (φ a)).continuous

end EvalCharacter

variable [WeaklyLocallyCompactSpace Y] [T2Space Y] {φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))}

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
@[simp]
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
  simp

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
  simp_rw [Set.range_subset_iff, compMultiplier_apply, ← multiplierStarAlgEquiv_symm_apply,
    BoundedContinuousFunction.multiplierStarAlgEquiv_symm_mem_range_coe_iff,
    isProperMap_iff_tendsto_cocompact, BoundedContinuousFunction.coe_compContinuous]
  refine ⟨fun H => ⟨h.continuous, hasBasis_cocompact.tendsto_right_iff.2 fun L hL => ?_⟩,
    fun H f => (zero_at_infty f).comp H.2⟩
  obtain ⟨u, hu, -⟩ := hL.exists_zeroAtInfty_eqOn_one_norm_le_one (R := ℂ)
  filter_upwards [(H u).eventually (Metric.ball_mem_nhds 0 one_pos)] with x hx hxL
  simp [hu hxL] at hx

end Equiv

section Functorial

variable [LocallyCompactSpace Y] [RegularSpace Y]

/-- The extension of `h.compMultiplier` to the multiplier algebra of `C₀(Y, ℂ)` is precomposition
with `h` on bounded continuous functions. -/
@[simp]
theorem multiplierStarAlgEquiv_extendToMultiplier_compMultiplier [LocallyCompactSpace X]
    [RegularSpace X] (h : C(X, Y)) (m : 𝓜(ℂ, C₀(Y, ℂ))) :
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
  rw [NonUnitalStarAlgHom.comp_apply, StarAlgHom.coe_toNonUnitalStarAlgHom,
    eq_extendToMultiplier_iff]
  intro a
  simp only [compMultiplier_apply]
  rw [← map_mul]
  exact congrArg _ (by ext x; simp)

/-- The multiplier extension of `(k ∘ h).compMultiplier` is the composite of the multiplier
extensions of `h.compMultiplier` and `k.compMultiplier`. -/
theorem extendToMultiplier_compMultiplier_comp [LocallyCompactSpace Z] [RegularSpace Z]
    (k : C(Y, Z)) (h : C(X, Y)) :
    (k.comp h).compMultiplier.extendToMultiplier
        (k.comp h).isMultiplierNondegenerate_compMultiplier =
      (h.compMultiplier.extendToMultiplier h.isMultiplierNondegenerate_compMultiplier).comp
        (k.compMultiplier.extendToMultiplier k.isMultiplierNondegenerate_compMultiplier) := by
  simpa only [compMultiplier_comp] using NonUnitalStarAlgHom.extendToMultiplier_comp
    h.isMultiplierNondegenerate_compMultiplier k.isMultiplierNondegenerate_compMultiplier

end Functorial

end ContinuousMap
