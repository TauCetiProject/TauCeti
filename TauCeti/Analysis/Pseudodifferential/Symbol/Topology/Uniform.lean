/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete
import TauCeti.Topology.Algebra.Group.Baire

/-!
# The Fréchet space of uniform symbols

The symbols `a` of order `m` on `ℝⁿ × ℝⁿ` whose estimates

`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩^(m - |β|)`

hold uniformly in the position `x ∈ ℝⁿ` (`TauCeti.Symbol.IsUniform`) form a space with its own
topology, `TauCeti.UniformSymbol n V W m`: the seminorm `TauCeti.UniformSymbol.seminorm α β a` is
the best constant `C_{α,β}`. This is the symbol class `S^m(ℝⁿ × ℝⁿ)` of Hörmander, for which the
operators `Op(a)` act on Schwartz space and on Sobolev spaces over all of `ℝⁿ`, with bounds in terms
of finitely many of these constants.

Its topology is finer than the one of the class `TauCeti.Symbol n V W m`, whose seminorms only see
compact sets of positions, so the uniform symbols are a type of their own rather than a subspace of
that class: the map `TauCeti.UniformSymbol.toSymbolCLM` is continuous, but in positive dimension
translating a nonzero symbol with compact spatial support to infinity gives a sequence that tends to
zero in `TauCeti.Symbol n V W m` and not in `TauCeti.UniformSymbol n V W m`.

For complete `W` this is a Fréchet space, so the closed graph theorem and the Banach–Steinhaus
theorem apply to it.

## Main definitions

* `TauCeti.UniformSymbol`: the uniform symbols of order `m`, with their vector space structure and
  the locally convex topology of the seminorms `TauCeti.UniformSymbol.seminorm`.
* `TauCeti.UniformSymbol.toSymbolCLM`, `TauCeti.UniformSymbol.inclusionCLM`: forgetting uniformity
  and raising the order, as continuous linear maps.
* `TauCeti.UniformSymbol.frequencyDeriv`, `TauCeti.UniformSymbol.spatialDeriv`: the derivatives
  `∂_{ξ_j}` and `∂_{x_j}`, also as continuous linear maps `TauCeti.UniformSymbol.frequencyDerivCLM`
  and `TauCeti.UniformSymbol.spatialDerivCLM`.

## Main results

* `TauCeti.UniformSymbol.seminorm_le_iff`: the seminorm is the best constant of the estimate.
* `TauCeti.UniformSymbol.withSeminorms`: the topology is given by these countably many seminorms.
* `TauCeti.UniformSymbol.instCompleteSpace`, `TauCeti.UniformSymbol.instBarrelledSpace`: for
  complete `W` the uniform symbols form a Fréchet space, which is barrelled.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1: the
  symbol space `S^m(ℝⁿ × ℝⁿ)` is a Fréchet space with the best constants of the symbol estimates as
  seminorms.
-/

public section

noncomputable section

open Filter Topology
open TopologicalSpace (Compacts)

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

variable (n V W m) in
/-- The uniform symbols of order `m`: the symbols whose estimates
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` hold with constants independent of the position `x`. They
carry the topology of the best such constants (`TauCeti.UniformSymbol.withSeminorms`), which is
finer than the topology of `TauCeti.Symbol n V W m`. -/
@[ext]
structure UniformSymbol where
  /-- The underlying symbol, whose estimates are only recorded locally uniformly in the position. -/
  toSymbol : Symbol n V W m
  /-- The estimates hold uniformly in the position. -/
  isUniform : toSymbol.IsUniform

namespace UniformSymbol

/-! ### The vector space structure -/

section Module

theorem toSymbol_injective :
    Function.Injective (toSymbol : UniformSymbol n V W m → Symbol n V W m) :=
  fun _ _ ↦ UniformSymbol.ext

instance : Zero (UniformSymbol n V W m) := ⟨⟨0, Symbol.isUniform_zero⟩⟩

instance : Add (UniformSymbol n V W m) :=
  ⟨fun a b ↦ ⟨a.toSymbol + b.toSymbol, a.isUniform.add b.isUniform⟩⟩

instance : Neg (UniformSymbol n V W m) := ⟨fun a ↦ ⟨-a.toSymbol, a.isUniform.neg⟩⟩

instance : Sub (UniformSymbol n V W m) :=
  ⟨fun a b ↦ ⟨a.toSymbol - b.toSymbol, a.isUniform.sub b.isUniform⟩⟩

instance : SMul ℂ (UniformSymbol n V W m) := ⟨fun c a ↦ ⟨c • a.toSymbol, a.isUniform.smul c⟩⟩

instance : SMul ℕ (UniformSymbol n V W m) :=
  ⟨fun k a ↦ ⟨k • a.toSymbol, Nat.cast_smul_eq_nsmul ℂ k a.toSymbol ▸ a.isUniform.smul k⟩⟩

instance : SMul ℤ (UniformSymbol n V W m) :=
  ⟨fun k a ↦ ⟨k • a.toSymbol, Int.cast_smul_eq_zsmul ℂ k a.toSymbol ▸ a.isUniform.smul k⟩⟩

@[simp]
theorem toSymbol_zero : (0 : UniformSymbol n V W m).toSymbol = 0 := (rfl)

@[simp]
theorem toSymbol_add (a b : UniformSymbol n V W m) :
    (a + b).toSymbol = a.toSymbol + b.toSymbol := (rfl)

@[simp]
theorem toSymbol_neg (a : UniformSymbol n V W m) : (-a).toSymbol = -a.toSymbol := (rfl)

@[simp]
theorem toSymbol_sub (a b : UniformSymbol n V W m) :
    (a - b).toSymbol = a.toSymbol - b.toSymbol := (rfl)

@[simp]
theorem toSymbol_smul (c : ℂ) (a : UniformSymbol n V W m) :
    (c • a).toSymbol = c • a.toSymbol := (rfl)

@[simp]
theorem toSymbol_nsmul (k : ℕ) (a : UniformSymbol n V W m) :
    (k • a).toSymbol = k • a.toSymbol := (rfl)

@[simp]
theorem toSymbol_zsmul (k : ℤ) (a : UniformSymbol n V W m) :
    (k • a).toSymbol = k • a.toSymbol := (rfl)

instance : AddCommGroup (UniformSymbol n V W m) :=
  toSymbol_injective.addCommGroup _ toSymbol_zero toSymbol_add toSymbol_neg toSymbol_sub
    (fun a k ↦ toSymbol_nsmul k a) fun a k ↦ toSymbol_zsmul k a

instance : Module ℂ (UniformSymbol n V W m) :=
  toSymbol_injective.module ℂ ⟨⟨toSymbol, toSymbol_zero⟩, toSymbol_add⟩ toSymbol_smul

/-- Forgetting uniformity, as a linear map. -/
private def toSymbolLinearMap : UniformSymbol n V W m →ₗ[ℂ] Symbol n V W m where
  toFun := toSymbol
  map_add' := toSymbol_add
  map_smul' := toSymbol_smul

@[simp]
theorem toSymbol_sum {ι : Type*} (s : Finset ι) (a : ι → UniformSymbol n V W m) :
    (∑ i ∈ s, a i).toSymbol = ∑ i ∈ s, (a i).toSymbol :=
  map_sum toSymbolLinearMap a s

end Module

/-! ### The seminorms -/

section Seminorm

/-- The mixed derivative `a ↦ ∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point, as a linear map. -/
private def mixedDerivLinearMap (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    UniformSymbol n V W m →ₗ[ℂ] V →L[ℂ] W :=
  (Symbol.mixedDerivCLM n V W m α β x ξ).toLinearMap.comp toSymbolLinearMap

private theorem mixedDerivLinearMap_apply (α β : List (Fin n)) (x ξ : CoordinateSpace n)
    (a : UniformSymbol n V W m) :
    mixedDerivLinearMap α β x ξ a = mixedDeriv α β a.toSymbol.coefficient x ξ :=
  Symbol.mixedDerivCLM_apply α β x ξ a.toSymbol

/-- The seminorm `p_{α,β}` on the uniform symbols of order `m`: the best constant `C` in the
estimate `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for all positions `x` and all frequencies `ξ`,
where `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)`. -/
protected def seminorm (α β : List (Fin n)) : Seminorm ℂ (UniformSymbol n V W m) :=
  Seminorm.weightedSup
    (fun i : CoordinateSpace n × CoordinateSpace n ↦ mixedDerivLinearMap α β i.1 i.2)
    (fun i ↦ (1 + ‖i.2‖ ^ 2) ^ ((m - β.length) / 2)) fun i ↦ rpow_weight_pos i.2 _

/-- The seminorm `p_{α,β}(a)` bounds `‖∂_x^α ∂_ξ^β a(x, ξ)‖ / ⟨ξ⟩^(m - |β|)`. -/
theorem le_seminorm (α β : List (Fin n)) (a : UniformSymbol n V W m) (x ξ : CoordinateSpace n) :
    ‖mixedDeriv α β a.toSymbol.coefficient x ξ‖ ≤
      UniformSymbol.seminorm α β a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  rw [← mixedDerivLinearMap_apply]
  refine Seminorm.norm_le_weightedSup
    (fun i : CoordinateSpace n × CoordinateSpace n ↦ mixedDerivLinearMap α β i.1 i.2) _ _
    (fun b ↦ ?_) a (x, ξ)
  obtain ⟨C, _, hC⟩ := Symbol.isUniform_iff.1 b.isUniform α β
  exact ⟨C, fun i ↦ by simpa only [mixedDerivLinearMap_apply] using hC i.1 i.2⟩

/-- A constant in the uniform estimate of `∂_x^α ∂_ξ^β a` bounds the seminorm `p_{α,β}(a)`. -/
theorem seminorm_le_bound (α β : List (Fin n)) (a : UniformSymbol n V W m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ξ, ‖mixedDeriv α β a.toSymbol.coefficient x ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    UniformSymbol.seminorm α β a ≤ C :=
  Seminorm.weightedSup_le _ _ _ hC fun i ↦ by
    simpa only [mixedDerivLinearMap_apply] using h i.1 i.2

/-- The seminorm `p_{α,β}(a)` is at most `C ≥ 0` exactly when `C` is a constant in the uniform
estimate of `∂_x^α ∂_ξ^β a`. -/
theorem seminorm_le_iff {α β : List (Fin n)} {a : UniformSymbol n V W m} {C : ℝ} (hC : 0 ≤ C) :
    UniformSymbol.seminorm α β a ≤ C ↔ ∀ x ξ, ‖mixedDeriv α β a.toSymbol.coefficient x ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
  ⟨fun h x ξ ↦ (le_seminorm α β a x ξ).trans
    (mul_le_mul_of_nonneg_right h (rpow_weight_pos ξ _).le), seminorm_le_bound α β a hC⟩

/-- The seminorm `p_{[],[]}(a)` bounds `‖a(x, ξ)‖ / ⟨ξ⟩^m`. -/
theorem norm_coefficient_le_seminorm (a : UniformSymbol n V W m) (x ξ : CoordinateSpace n) :
    ‖a.toSymbol.coefficient (x, ξ)‖ ≤
      UniformSymbol.seminorm [] [] a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  simpa using le_seminorm [] [] a x ξ

/-- The seminorms over a compact set of positions are bounded by the uniform ones. -/
theorem seminorm_toSymbol_le (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : UniformSymbol n V W m) :
    Symbol.seminorm K α β a.toSymbol ≤ UniformSymbol.seminorm α β a :=
  Symbol.seminorm_le_bound K α β _ (apply_nonneg _ _) fun x _ ξ ↦ le_seminorm α β a x ξ

/-- Viewing a uniform symbol of order `m` as one of order `m' ≥ m`. -/
def inclusion (h : m ≤ m') : UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V W m' where
  toFun a := ⟨Symbol.inclusion h a.toSymbol, a.isUniform.inclusion h⟩
  map_add' a b := UniformSymbol.ext (map_add (Symbol.inclusion h) a.toSymbol b.toSymbol)
  map_smul' c a := UniformSymbol.ext (map_smul (Symbol.inclusion h) c a.toSymbol)

@[simp]
theorem toSymbol_inclusion (h : m ≤ m') (a : UniformSymbol n V W m) :
    (inclusion h a).toSymbol = Symbol.inclusion h a.toSymbol := (rfl)

/-- Viewing a uniform symbol of order `m` as one of order `m' ≥ m` does not increase its
seminorms. -/
theorem seminorm_inclusion_le (h : m ≤ m') (α β : List (Fin n)) (a : UniformSymbol n V W m) :
    UniformSymbol.seminorm α β (inclusion h a) ≤ UniformSymbol.seminorm α β a := by
  refine seminorm_le_bound α β _ (apply_nonneg _ _) fun x ξ ↦ ?_
  rw [toSymbol_inclusion, Symbol.coefficient_inclusion]
  exact (le_seminorm α β a x ξ).trans (mul_le_mul_of_nonneg_left
    (rpow_weight_le_rpow_weight ξ (by linarith)) (apply_nonneg _ _))

@[simp]
theorem inclusion_self (a : UniformSymbol n V W m) : inclusion le_rfl a = a :=
  UniformSymbol.ext <| by rw [toSymbol_inclusion, Symbol.inclusion_self]

theorem inclusion_injective (h : m ≤ m') :
    Function.Injective (inclusion (n := n) (V := V) (W := W) h) := fun a b hab ↦
  toSymbol_injective <| Symbol.inclusion_injective h <| by
    simpa only [toSymbol_inclusion] using congrArg toSymbol hab

end Seminorm

/-! ### Derivatives -/

section Deriv

/-- The frequency derivative `∂_{ξ_j}` of a uniform symbol of order `m`, a uniform symbol of order
`m - 1`. -/
def frequencyDeriv (j : Fin n) : UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V W (m - 1) where
  toFun a := ⟨Symbol.frequencyDeriv j a.toSymbol, a.isUniform.frequencyDeriv j⟩
  map_add' a b := UniformSymbol.ext (map_add (Symbol.frequencyDeriv j) a.toSymbol b.toSymbol)
  map_smul' c a := UniformSymbol.ext (map_smul (Symbol.frequencyDeriv j) c a.toSymbol)

@[simp]
theorem toSymbol_frequencyDeriv (j : Fin n) (a : UniformSymbol n V W m) :
    (frequencyDeriv j a).toSymbol = Symbol.frequencyDeriv j a.toSymbol := (rfl)

/-- The spatial derivative `∂_{x_j}` of a uniform symbol, a uniform symbol of the same order. -/
def spatialDeriv (j : Fin n) : UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V W m where
  toFun a := ⟨Symbol.spatialDeriv j a.toSymbol, a.isUniform.spatialDeriv j⟩
  map_add' a b := UniformSymbol.ext (map_add (Symbol.spatialDeriv j) a.toSymbol b.toSymbol)
  map_smul' c a := UniformSymbol.ext (map_smul (Symbol.spatialDeriv j) c a.toSymbol)

@[simp]
theorem toSymbol_spatialDeriv (j : Fin n) (a : UniformSymbol n V W m) :
    (spatialDeriv j a).toSymbol = Symbol.spatialDeriv j a.toSymbol := (rfl)

/-- Frequency derivatives commute with the order inclusions. -/
@[simp]
theorem frequencyDeriv_inclusion (j : Fin n) (h : m ≤ m') (a : UniformSymbol n V W m) :
    frequencyDeriv j (inclusion h a) = inclusion (by linarith) (frequencyDeriv j a) :=
  UniformSymbol.ext <| by
    simp only [toSymbol_frequencyDeriv, toSymbol_inclusion, Symbol.frequencyDeriv_inclusion]

/-- Spatial derivatives commute with the order inclusions. -/
@[simp]
theorem spatialDeriv_inclusion (j : Fin n) (h : m ≤ m') (a : UniformSymbol n V W m) :
    spatialDeriv j (inclusion h a) = inclusion h (spatialDeriv j a) :=
  UniformSymbol.ext <| by
    simp only [toSymbol_spatialDeriv, toSymbol_inclusion, Symbol.spatialDeriv_inclusion]

/-- The seminorms of the frequency derivative `∂_{ξ_j} a` are seminorms of `a` with one more
frequency derivative. -/
@[simp]
theorem seminorm_frequencyDeriv (j : Fin n) (α β : List (Fin n)) (a : UniformSymbol n V W m) :
    UniformSymbol.seminorm α β (frequencyDeriv j a) = UniformSymbol.seminorm α (β ++ [j]) a := by
  refine le_antisymm (seminorm_le_bound α β _ (apply_nonneg _ _) fun x ξ ↦ ?_)
    (seminorm_le_bound α _ a (apply_nonneg _ _) fun x ξ ↦ ?_)
  · rw [toSymbol_frequencyDeriv, Symbol.mixedDeriv_frequencyDeriv,
      Symbol.order_sub_one_sub_length m β j]
    exact le_seminorm α (β ++ [j]) a x ξ
  · rw [← Symbol.mixedDeriv_frequencyDeriv, ← Symbol.order_sub_one_sub_length m β j,
      ← toSymbol_frequencyDeriv]
    exact le_seminorm α β (frequencyDeriv j a) x ξ

/-- The seminorms of the spatial derivative `∂_{x_j} a` are seminorms of `a` with one more position
derivative. -/
@[simp]
theorem seminorm_spatialDeriv (j : Fin n) (α β : List (Fin n)) (a : UniformSymbol n V W m) :
    UniformSymbol.seminorm α β (spatialDeriv j a) = UniformSymbol.seminorm (α ++ [j]) β a := by
  refine le_antisymm (seminorm_le_bound α β _ (apply_nonneg _ _) fun x ξ ↦ ?_)
    (seminorm_le_bound _ β a (apply_nonneg _ _) fun x ξ ↦ ?_)
  · rw [toSymbol_spatialDeriv, Symbol.mixedDeriv_spatialDeriv]
    exact le_seminorm (α ++ [j]) β a x ξ
  · rw [← Symbol.mixedDeriv_spatialDeriv, ← toSymbol_spatialDeriv]
    exact le_seminorm α β (spatialDeriv j a) x ξ

end Deriv

/-! ### The topology -/

section Topology

variable (n V W m) in
/-- The family of all seminorms `p_{α,β}` on the uniform symbols of order `m`, indexed by the words
`α`, `β` of coordinate indices. -/
def seminormFamily : SeminormFamily ℂ (UniformSymbol n V W m) (List (Fin n) × List (Fin n)) :=
  fun i ↦ UniformSymbol.seminorm i.1 i.2

@[simp]
theorem seminormFamily_apply (α β : List (Fin n)) :
    seminormFamily n V W m (α, β) = UniformSymbol.seminorm α β := (rfl)

/-- A finite supremum of the seminorms `p_{α,β}(a)` is a constant for each of the corresponding
symbol estimates. -/
theorem norm_mixedDeriv_le_finset_sup_seminormFamily (s : Finset (List (Fin n) × List (Fin n)))
    (a : UniformSymbol n V W m) (i : List (Fin n) × List (Fin n)) (hi : i ∈ s)
    (x ξ : CoordinateSpace n) :
    ‖mixedDeriv i.1 i.2 a.toSymbol.coefficient x ξ‖ ≤
      s.sup (seminormFamily n V W m) a * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2) := by
  refine (le_seminorm i.1 i.2 a x ξ).trans ?_
  gcongr
  rw [← seminormFamily_apply]
  exact Seminorm.le_finset_sup_apply hi

/-- The topology of the uniform symbols: the locally convex topology of the seminorms
`p_{α,β}`. -/
instance instTopologicalSpace : TopologicalSpace (UniformSymbol n V W m) :=
  (seminormFamily n V W m).moduleFilterBasis.topology'

/-- The topology of the uniform symbols is induced by the seminorms `p_{α,β}`. -/
theorem withSeminorms : WithSeminorms (seminormFamily n V W m) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (UniformSymbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (UniformSymbol n V W m) :=
  withSeminorms.continuousSMul

instance instUniformSpace : UniformSpace (UniformSymbol n V W m) :=
  fast_instance% (seminormFamily n V W m).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (UniformSymbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isUniformAddGroup

instance instPolynormableSpace : PolynormableSpace ℂ (UniformSymbol n V W m) :=
  withSeminorms.toPolynormableSpace

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (UniformSymbol n V W m) :=
  withSeminorms.toLocallyConvexSpace

instance instFirstCountableTopology : FirstCountableTopology (UniformSymbol n V W m) :=
  withSeminorms.firstCountableTopology

/-- The seminorms `p_{α,β}` are continuous. -/
@[fun_prop]
theorem continuous_seminorm (α β : List (Fin n)) :
    Continuous (UniformSymbol.seminorm α β : UniformSymbol n V W m → ℝ) := by
  simpa using withSeminorms.continuous_seminorm (α, β)

variable (n V W m) in
/-- Forgetting uniformity, as a continuous linear map from the uniform symbols to all symbols of
order `m`: the topology of the uniform symbols is finer than the one induced from
`TauCeti.Symbol n V W m`. -/
def toSymbolCLM : UniformSymbol n V W m →L[ℂ] Symbol n V W m where
  toLinearMap := toSymbolLinearMap
  cont := WithSeminorms.continuous_of_isBounded withSeminorms Symbol.withSeminorms _
    fun ⟨K, α, β⟩ ↦ ⟨{(α, β)}, 1, fun a ↦ by
      simpa [toSymbolLinearMap] using seminorm_toSymbol_le K α β a⟩

@[simp]
theorem toSymbolCLM_apply (a : UniformSymbol n V W m) : toSymbolCLM n V W m a = a.toSymbol := (rfl)

@[fun_prop]
theorem continuous_toSymbol : Continuous (toSymbol : UniformSymbol n V W m → Symbol n V W m) :=
  (toSymbolCLM n V W m).continuous

/-- The uniform symbols form a T1, hence Hausdorff, space. -/
instance instT1Space : T1Space (UniformSymbol n V W m) :=
  t1Space_of_injective_of_continuous toSymbol_injective continuous_toSymbol

/-- Every mixed derivative `∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point is a continuous function of the
uniform symbol `a`. -/
theorem continuous_mixedDeriv (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    Continuous fun a : UniformSymbol n V W m ↦ mixedDeriv α β a.toSymbol.coefficient x ξ :=
  (Symbol.continuous_mixedDeriv α β x ξ).comp continuous_toSymbol

/-- The value `a(x, ξ)` of the coefficient at a fixed point is a continuous function of the uniform
symbol `a`. -/
theorem continuous_coefficient_apply (q : CoordinateSpace n × CoordinateSpace n) :
    Continuous fun a : UniformSymbol n V W m ↦ a.toSymbol.coefficient q :=
  (Symbol.continuous_coefficient_apply q).comp continuous_toSymbol

/-- Raising the order of uniform symbols is continuous. -/
@[fun_prop]
theorem continuous_inclusion (h : m ≤ m') :
    Continuous (inclusion (n := n) (V := V) (W := W) h) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨α, β⟩ ↦ ⟨{(α, β)}, 1, fun a ↦ by simpa using seminorm_inclusion_le h α β a⟩

/-- Raising the order of a uniform symbol, as a continuous linear map. -/
def inclusionCLM (h : m ≤ m') : UniformSymbol n V W m →L[ℂ] UniformSymbol n V W m' where
  toLinearMap := inclusion h
  cont := continuous_inclusion h

@[simp]
theorem inclusionCLM_apply (h : m ≤ m') (a : UniformSymbol n V W m) :
    inclusionCLM h a = inclusion h a := (rfl)

/-- The frequency derivative `∂_{ξ_j}` of uniform symbols is continuous. -/
@[fun_prop]
theorem continuous_frequencyDeriv (j : Fin n) :
    Continuous (frequencyDeriv (n := n) (V := V) (W := W) (m := m) j) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨α, β⟩ ↦ ⟨{(α, β ++ [j])}, 1, fun a ↦ by simp⟩

/-- The frequency derivative `∂_{ξ_j}` of uniform symbols, as a continuous linear map. -/
def frequencyDerivCLM (j : Fin n) : UniformSymbol n V W m →L[ℂ] UniformSymbol n V W (m - 1) where
  toLinearMap := frequencyDeriv j
  cont := continuous_frequencyDeriv j

@[simp]
theorem frequencyDerivCLM_apply (j : Fin n) (a : UniformSymbol n V W m) :
    frequencyDerivCLM j a = frequencyDeriv j a := (rfl)

/-- The spatial derivative `∂_{x_j}` of uniform symbols is continuous. -/
@[fun_prop]
theorem continuous_spatialDeriv (j : Fin n) :
    Continuous (spatialDeriv (n := n) (V := V) (W := W) (m := m) j) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨α, β⟩ ↦ ⟨{(α ++ [j], β)}, 1, fun a ↦ by simp⟩

/-- The spatial derivative `∂_{x_j}` of uniform symbols, as a continuous linear map. -/
def spatialDerivCLM (j : Fin n) : UniformSymbol n V W m →L[ℂ] UniformSymbol n V W m where
  toLinearMap := spatialDeriv j
  cont := continuous_spatialDeriv j

@[simp]
theorem spatialDerivCLM_apply (j : Fin n) (a : UniformSymbol n V W m) :
    spatialDerivCLM j a = spatialDeriv j a := (rfl)

end Topology

/-! ### Completeness -/

section Complete

/-- If a Cauchy sequence `u` of uniform symbols converges to `b` as a sequence of symbols, then
`b - u j` satisfies each of the uniform estimates with an arbitrarily small constant for large
`j`. -/
private theorem exists_forall_norm_mixedDeriv_sub_le {u : ℕ → UniformSymbol n V W m}
    (hu : CauchySeq u) {b : Symbol n V W m}
    (hb : Tendsto (fun j ↦ (u j).toSymbol) atTop (𝓝 b)) (α β : List (Fin n)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, ∀ j ≥ N, ∀ x ξ,
      ‖mixedDeriv α β (b - (u j).toSymbol).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨N, hN⟩ := withSeminorms.cauchySeq_iff.1 hu (α, β) ε hε
  refine ⟨N, fun j hj x ξ ↦ ?_⟩
  have hlim := ((Symbol.continuous_mixedDeriv α β x ξ).tendsto (b - (u j).toSymbol)).comp
    (hb.sub_const (u j).toSymbol)
  refine le_of_tendsto hlim.norm (eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩)
  have h := (hN i hi j hj).le
  rw [seminormFamily_apply, seminorm_le_iff hε.le, toSymbol_sub] at h
  exact h x ξ

variable [CompleteSpace W]

/-- **The uniform symbols are complete.** For a complete `W`, the uniform symbols of order `m` with
values in `V →L[ℂ] W` form a complete space for the seminorms `p_{α,β}`, hence a Fréchet space. -/
instance instCompleteSpace : CompleteSpace (UniformSymbol n V W m) := by
  refine withSeminorms.completeSpace_iff.2 fun u hu ↦ ?_
  replace hu : CauchySeq u := withSeminorms.cauchySeq_iff.2 hu
  -- The sequence converges as a sequence of symbols; the uniform estimates pass to the limit.
  have hu' : CauchySeq fun j ↦ (u j).toSymbol := hu.map (toSymbolCLM n V W m).uniformContinuous
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hu'
  have hbu : b.IsUniform := by
    -- `b - u N` satisfies each single uniform estimate, and so does `u N`.
    refine Symbol.isUniform_iff.2 fun α β ↦ ?_
    obtain ⟨N, hN⟩ := exists_forall_norm_mixedDeriv_sub_le hu hb α β one_pos
    refine ⟨1 + UniformSymbol.seminorm α β (u N), add_nonneg zero_le_one (apply_nonneg _ _),
      fun x ξ ↦ ?_⟩
    rw [← sub_add_cancel b (u N).toSymbol, Symbol.coefficient_add]
    exact norm_mixedDeriv_add_le (Symbol.contDiff_coefficient _) (Symbol.contDiff_coefficient _)
      (hN N le_rfl x ξ) (le_seminorm α β (u N) x ξ)
  let a : UniformSymbol n V W m := ⟨b, hbu⟩
  refine ⟨a, (withSeminorms.tendsto_nhds u a).2 fun ⟨α, β⟩ ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_forall_norm_mixedDeriv_sub_le hu hb α β (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj
  have h : UniformSymbol.seminorm α β (a - u j) ≤ ε / 2 :=
    seminorm_le_bound α β (a - u j) (half_pos hε).le (by simpa only [toSymbol_sub] using hN j hj)
  rw [map_sub_rev, seminormFamily_apply]
  exact h.trans_lt (half_lt_self hε)

/-- The uniform symbols form a barrelled space, so the Banach–Steinhaus theorem applies. -/
instance instBarrelledSpace : BarrelledSpace ℂ (UniformSymbol n V W m) :=
  have : BaireSpace (UniformSymbol n V W m) := baireSpace_of_complete_isUniformAddGroup
  BaireSpace.instBarrelledSpace

end Complete

end UniformSymbol

end TauCeti
