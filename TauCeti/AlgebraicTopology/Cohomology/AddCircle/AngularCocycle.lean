/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# An explicit cocycle for the angular class of `ℝ / pℤ`

Let `p > 0`. A singular simplex `σ` of the circle `ℝ / pℤ` lifts to a continuous map `g` into `ℝ`,
since the standard simplex is simply connected and locally path connected and `ℝ → ℝ / pℤ` is a
covering map, and two lifts differ by a constant multiple of `p`. So on a singular `1`-simplex the
integer

`⌊g(e₁) / p⌋ - ⌊g(e₀) / p⌋`,

the number of times the lift of the edge crosses the lattice `pℤ`, counted with sign, does not
depend on the lift (`AddCircle.angularCochainValue_eq_floor_sub_floor`). These values form the
**angular cocycle** `AddCircle.angularCocycle p`, the cocycle that Hatcher writes `Δy` on the
edges of the torus (Example 3.31). It is a cocycle because on a `2`-simplex with lift `G` the
three edges have the lifts `G` restricted to them, so the alternating sum of the values
telescopes. A constant `1`-simplex has value `0`
(`AddCircle.angularCochainValue_const`), and the circuit simplex `t ↦ [t p]`, whose lift
`t ↦ t p` crosses `pℤ` once, has value `1`
(`AddCircle.angularCochainValue_circuitSimplex`). Hence the class of the angular cocycle pairs to
`1` with the circuit class, and since a class of `H¹(ℝ / pℤ; ℤ)` is determined by its Kronecker
pairings, it is the angular class `θ_p = AddCircle.angularClass p`
(`AddCircle.homologyπ_angularCocycle`).

This makes `θ_p` computable on chains: capping a singular chain with it can be carried out simplex
by simplex, as in Hatcher's direct computation of `[T²] ⌢ β` on the torus (Example 3.31).

## Main definitions

* `AddCircle.angularCochainValue p σ`: the signed number of crossings of `pℤ` by a lift of the
  singular `1`-simplex `σ`.
* `AddCircle.angularCochain p`: the singular `1`-cochain with these values.
* `AddCircle.angularCocycle p`: the same cochain, as a cocycle.

## Main results

* `AddCircle.angularCochainValue_eq_floor_sub_floor`: the value computed through any lift.
* `AddCircle.angularCochainValue_const`, `AddCircle.angularCochainValue_circuitSimplex`: the
  values on constant simplices and on the circuit simplex.
* `AddCircle.homologyπ_angularCocycle`: the class of the angular cocycle is the angular class.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 1.33 (the lifting criterion) and Example 3.31.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Convexity TauCeti
open scoped Simplicial

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace AddCircle

variable (p : ℝ)

/-! ### Lifts of singular simplices -/

/-- **Singular simplices of a circle lift to `ℝ`**: the standard simplex is simply connected and
locally path connected, so every continuous map from it to `ℝ / pℤ` lifts through the covering
map `ℝ → ℝ / pℤ`. -/
private theorem exists_lift_stdSimplex {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), AddCircle p)) :
    ∃ g : C(StdSimplex ℝ (Fin (n + 1)), ℝ), ∀ x, (g x : AddCircle p) = σ x := by
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (σ default)
  obtain ⟨g, ⟨-, hg⟩, -⟩ :=
    (isCoveringMap_coe p).existsUnique_continuousMap_lifts σ default e he
  exact ⟨g, fun x ↦ congrFun hg x⟩

/-- **Two lifts of a singular simplex differ by a constant multiple of `p`.** -/
private theorem exists_eq_add_zsmul_of_lift {n : ℕ} {σ : C(StdSimplex ℝ (Fin (n + 1)), AddCircle p)}
    {g g' : C(StdSimplex ℝ (Fin (n + 1)), ℝ)} (hg : ∀ x, (g x : AddCircle p) = σ x)
    (hg' : ∀ x, (g' x : AddCircle p) = σ x) :
    ∃ m : ℤ, ∀ x, g' x = g x + m * p := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m • p = g' default - g default := by
    rw [← AddSubgroup.mem_zmultiples_iff, ← QuotientAddGroup.eq_iff_sub_mem]
    exact (hg' default).trans (hg default).symm
  refine ⟨m, fun x ↦ ?_⟩
  -- Translating `g` by `m p` gives a lift of `σ` agreeing with `g'` at the base point.
  let g'' : C(StdSimplex ℝ (Fin (n + 1)), ℝ) := g + ContinuousMap.const _ (m * p)
  have hg'' : ∀ y, (g'' y : AddCircle p) = σ y := fun y ↦ by
    simp only [g'', ContinuousMap.add_apply, ContinuousMap.const_apply, QuotientAddGroup.mk_add,
      ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero, hg]
  obtain ⟨F, -, hF⟩ := (isCoveringMap_coe p).existsUnique_continuousMap_lifts σ default
    (g' default) (hg' default)
  have h₁ := hF g' ⟨rfl, funext hg'⟩
  have h₂ := hF g'' ⟨by simp [g'', ← zsmul_eq_mul, hm], funext hg''⟩
  exact congrFun (congrArg DFunLike.coe (h₁.trans h₂.symm)) x

/-! ### The angular cocycle -/

/-- **The angular value of a singular `1`-simplex** `σ` of `ℝ / pℤ`: for a lift `g` of `σ` to
`ℝ`, the number `⌊g(e₁) / p⌋ - ⌊g(e₀) / p⌋` of crossings of `pℤ` by `g`, counted with sign. It
does not depend on the lift (`AddCircle.angularCochainValue_eq_floor_sub_floor`). -/
def angularCochainValue (σ : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋1⦌) : ℤ :=
  let g := (exists_lift_stdSimplex p ((TopCat.of (AddCircle p)).toSSetObjEquiv _ σ)).choose
  ⌊g (.single 1) / p⌋ - ⌊g (.single 0) / p⌋

/-- The angular cochain, as a singular `1`-cochain of `ℝ / pℤ` with integral values. -/
def angularCochain : ((TopCat.of (AddCircle p)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ))).X 1 :=
  (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj (TopCat.of (AddCircle p))) 1).symm
    (angularCochainValue p)

/-- The angular cochain evaluates a singular `1`-simplex to its angular value. -/
@[simp]
theorem cochainValuesEquiv_angularCochain :
    cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj (TopCat.of (AddCircle p))) 1
      (angularCochain p) = angularCochainValue p :=
  LinearEquiv.apply_symm_apply _ _

/-- The angular cochain evaluates the chain `a σ` of a singular `1`-simplex `σ` to `a` times
the angular value of `σ`. -/
@[simp]
theorem angularCochain_apply (σ : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋1⦌) (a : ℤ) :
    (angularCochain p).hom ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) σ a) = a • angularCochainValue p σ :=
  cochainValuesEquiv_symm_apply ℤ (ModuleCat.of ℤ ℤ) _ 1 _ σ a

variable [Fact (0 < p)]

/-- The angular value of a singular `1`-simplex, computed through any of its lifts. -/
theorem angularCochainValue_eq_floor_sub_floor
    {σ : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋1⦌}
    (g : C(StdSimplex ℝ (Fin 2), ℝ))
    (hg : ∀ x, (g x : AddCircle p) = (TopCat.of (AddCircle p)).toSSetObjEquiv _ σ x) :
    angularCochainValue p σ = ⌊g (.single 1) / p⌋ - ⌊g (.single 0) / p⌋ := by
  have hg₀ := (exists_lift_stdSimplex p ((TopCat.of (AddCircle p)).toSSetObjEquiv _ σ)).choose_spec
  obtain ⟨m, hm⟩ := exists_eq_add_zsmul_of_lift p hg₀ hg
  have hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  simp only [angularCochainValue, hm, add_div, mul_div_cancel_right₀ _ hp, Int.floor_add_intCast]
  ring

/-- A constant singular `1`-simplex has angular value `0`: a constant lift crosses nothing. -/
theorem angularCochainValue_const {σ : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋1⦌}
    (x : AddCircle p) (hσ : ∀ w, (TopCat.of (AddCircle p)).toSSetObjEquiv _ σ w = x) :
    angularCochainValue p σ = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [angularCochainValue_eq_floor_sub_floor p (ContinuousMap.const _ y) fun w ↦ (hσ w).symm]
  simp

/-- **The circuit simplex has angular value `1`**: its lift `t ↦ t p` crosses `pℤ` once. -/
theorem angularCochainValue_circuitSimplex : angularCochainValue p (circuitSimplex p) = 1 := by
  have hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  let g : C(StdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun t ↦ p * (StdSimplex.homeomorphI t : ℝ), by fun_prop⟩
  rw [angularCochainValue_eq_floor_sub_floor p g fun t ↦
    (toSSetObjEquiv_circuitSimplex_apply p t).symm]
  simp [g, StdSimplex.homeomorphI_single_one, StdSimplex.homeomorphI_single_zero, hp]

/-- The angular value of the `i`-th edge of a singular `2`-simplex with lift `G` is the
difference of the floors of `G / p` at the two vertices of that edge. -/
private lemma angularCochainValue_δ (τ : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋2⦌)
    (G : C(StdSimplex ℝ (Fin 3), ℝ))
    (hG : ∀ x, (G x : AddCircle p) = (TopCat.of (AddCircle p)).toSSetObjEquiv _ τ x) (i : Fin 3) :
    angularCochainValue p ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).δ i τ) =
      ⌊G (.single (i.succAbove 1)) / p⌋ - ⌊G (.single (i.succAbove 0)) / p⌋ := by
  let g : C(StdSimplex ℝ (Fin 2), ℝ) := G.comp ⟨StdSimplex.map i.succAbove, by fun_prop⟩
  rw [angularCochainValue_eq_floor_sub_floor p g fun x ↦ by
    rw [ContinuousMap.comp_apply, hG]
    exact (TopCat.toSSetObjEquiv_δ_apply τ i x).symm]
  simp [g, StdSimplex.map_single]

/-- **The angular cochain is a cocycle**: on a singular `2`-simplex with lift `G`, the alternating
sum of the angular values of the three edges telescopes in the floors of `G / p` at the three
vertices. -/
private theorem angularCochainValue_δ_sub_add
    (τ : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋2⦌) :
    angularCochainValue p ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).δ 0 τ) -
        angularCochainValue p ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).δ 1 τ) +
        angularCochainValue p ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).δ 2 τ) = 0 := by
  obtain ⟨G, hG⟩ := exists_lift_stdSimplex p ((TopCat.of (AddCircle p)).toSSetObjEquiv _ τ)
  simp only [angularCochainValue_δ p τ G hG]
  simp [Fin.succAbove]

/-- **The angular cocycle** of `ℝ / pℤ`: the singular `1`-cocycle whose value on a singular
`1`-simplex is the signed number of crossings of `pℤ` by a lift of it to `ℝ`. -/
def angularCocycle :
    ((TopCat.of (AddCircle p)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ))).cycles 1 :=
  HomologicalComplex.moduleCatCyclesMk _ (angularCochain p) 2 (by simp) <| by
    refine (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) _ 2).injective (funext fun τ ↦ ?_)
    refine (cochainValuesEquiv_linearYonedaObj_d_one_two ℤ (ModuleCat.of ℤ ℤ) _
      (angularCochain p) τ).trans ?_
    rw [cochainValuesEquiv_angularCochain, angularCochainValue_δ_sub_add, map_zero]
    rfl

/-- The angular cocycle is the angular cochain. -/
theorem iCycles_angularCocycle :
    ((TopCat.of (AddCircle p)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ))).iCycles 1 (angularCocycle p) = angularCochain p :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- **The angular cocycle represents the angular class** `θ_p`. Both pair to `1` with the circuit
class: the circuit class is represented by the circuit simplex, of angular value `1`. -/
theorem homologyπ_angularCocycle :
    ((TopCat.of (AddCircle p)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ))).homologyπ 1 (angularCocycle p) = angularClass p := by
  -- Every class of `H₁` is a multiple of the circuit class, so it suffices to compare the two
  -- pairings with the circuit class.
  have key : ∀ c : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).homology 1,
      (TopCat.of (AddCircle p)).singularKronecker ℤ 1
          (((TopCat.of (AddCircle p)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ))).homologyπ 1 (angularCocycle p)) c =
        (TopCat.of (AddCircle p)).singularKronecker ℤ 1 (angularClass p) c := by
    intro c
    have hz := HomologicalComplex.iCycles_moduleCatCyclesMk (hm := ChainComplex.next_nat_succ 0)
      (hx := singularChains_d_circuitSimplex p)
    rw [eq_firstHomologyAddEquiv_zsmul_fundamentalClass p c]
    -- Both pairings are additive, and they agree on the circuit class.
    refine (map_zsmul (ConcreteCategory.hom ((TopCat.of (AddCircle p)).singularKronecker ℤ 1
      (((TopCat.of (AddCircle p)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ))).homologyπ 1 (angularCocycle p)))) _ _).trans
      (Eq.trans ?_ (map_zsmul (ConcreteCategory.hom ((TopCat.of (AddCircle p)).singularKronecker ℤ 1
        (angularClass p))) _ _).symm)
    rw [singularKronecker_angularClass_fundamentalClass, fundamentalClass_eq_homologyπ p _ hz]
    congr 1
    refine (ConcreteCategory.congr_hom (TopCat.singularKronecker_homologyπ
      (TopCat.of (AddCircle p)) ℤ 1 (angularCocycle p)) _).trans ?_
    -- The circuit cycle lives in `singularChains ℤ`, which is the singular chain complex with
    -- coefficients in `𝟙_ (ModuleCat ℤ)` only after unfolding, so its defining equation is
    -- rewritten with `erw`.
    erw [ModuleCat.comp_apply, hz, iCycles_angularCocycle, angularCochain_apply,
      angularCochainValue_circuitSimplex]
    rfl
  exact (TopCat.of (AddCircle p)).singularCohomology_one_ext key

end AddCircle
