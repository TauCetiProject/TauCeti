/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.AngularCocycle
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Values
public import TauCeti.Geometry.Manifold.PontryaginThom.Torus

/-!
# Hatcher's direct computation of `[T²] ⌢ β = -a` on the torus

Let `T² = ℝ/ℤ × ℝ/ℤ` with coordinates `(x, y)`, let `a = [S¹ × pt]` be the class of the circle
`x ↦ (x, 0)` (`TauCeti.torusCore 0`), and let `β = pr₂^* θ` be the pull-back of the angular class
`θ ∈ H¹(ℝ/ℤ; ℤ)` along the second projection, the class dual to `b = [pt × S¹]`. Hatcher computes
`[T²] ⌢ β = -a` by hand (Example 3.31): cut the unit square along its diagonal, so that

`[T²] = [v₀₀, v₁₀, v₁₁] - [v₀₀, v₀₁, v₁₁]`,

and represent `β` by the cocycle `Δy` on edges. The cap product of a `2`-simplex with a
`1`-cocycle is the value of the cocycle on its front edge times its back edge. The front edge
`[v₀₀, v₁₀]` of the first triangle is horizontal, so `Δy = 0` there, while the front edge
`[v₀₀, v₀₁]` of the second triangle is vertical, with `Δy = 1`. So only the second simplex
contributes, and its back edge `[v₀₁, v₁₁]` is a copy of `a`, with the sign of that simplex.

This file carries out that computation on singular chains. The fundamental class of the torus is
represented by the shuffle product of the circuit simplex of `ℝ/ℤ` with itself
(`TauCeti.addCircleProdFundamentalClass_eq_homologyπ`), which is exactly the difference of the two
triangles above (`TopCat.shuffleChainOneOne`). The cocycle `Δy` is the pull-back along the second
projection of the angular cocycle of `ℝ/ℤ` (`AddCircle.angularCocycle`), whose value on a singular
edge is the signed number of times a lift of its `y`-coordinate crosses `ℤ`; it represents `β`
(`AddCircle.homologyπ_angularCocycle`). On chains the cap product of the two triangles with it is
minus the back edge of the second triangle, which is the singular simplex of the circle
`x ↦ (x, 0)` (`TauCeti.capChain_shuffleChainOneOne_torusAngularCocycle`). In homology this is
Hatcher's

`[T²] ⌢ β = -a`

(`TauCeti.singularCap_addCircleProdFundamentalClass_singularCohomologyMap_snd_angularClass`), the
same sign as the Pontryagin–Thom cap formula `[T²] ⌢ c^* u = -i_*[S¹]` for the collapse `c` onto
the circle `S¹ × {0}` framed by `∂_y` (`TauCeti.singularCap_pontryaginThomCollapse_torusTube`),
which is the sign `(-1)^(n k)` with `n = k = 1` of the general formula.

## Main definitions

* `TauCeti.torusAngularCocycle`: the cocycle `Δy`, the pull-back of the angular cocycle of the
  second circle. Its value on a singular edge is the angular value of the edge's `y`-coordinate
  (`TauCeti.cochainValuesEquiv_torusAngularCocycle`).

## Main results

* `TauCeti.capChain_shuffleChainOneOne_torusAngularCocycle`: on chains, the two triangles capped
  with `Δy` give minus the edge `x ↦ (x, 0)`.
* `TauCeti.singularCap_addCircleProdFundamentalClass_singularCohomologyMap_snd_angularClass`:
  `[T²] ⌢ β = -a` in homology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Example 3.31 (the cap product on the torus).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Convexity
open scoped Simplicial

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

/-- The circle of period `1`. -/
local notation "𝕋" => AddCircle (1 : ℝ)

/-- The projection `T² → S¹` onto the second circle, the coordinate `y`. -/
local notation "torusSnd" => TopCat.ofHom (ContinuousMap.snd : C(𝕋 × 𝕋, 𝕋))

/-- **Hatcher's cocycle `Δy` on the torus**: the pull-back along the second projection of the
angular cocycle of `ℝ/ℤ`. Its value on a singular edge is the signed number of times a lift of its
`y`-coordinate to `ℝ` crosses `ℤ`. -/
def torusAngularCocycle :
    ((TopCat.of (𝕋 × 𝕋)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ))).cycles 1 :=
  HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap torusSnd) 1
    (AddCircle.angularCocycle 1)

/-- The class of `Δy` is `β = pr₂^* θ`, the pull-back of the angular class of the second circle. -/
theorem homologyπ_torusAngularCocycle :
    ((TopCat.of (𝕋 × 𝕋)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ))).homologyπ 1 torusAngularCocycle =
      TopCat.singularCohomologyMap torusSnd 1 (AddCircle.angularClass 1) := by
  rw [← AddCircle.homologyπ_angularCocycle, torusAngularCocycle, ← ModuleCat.comp_apply,
    ← HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]

/-- The value of `Δy` on a singular edge of the torus is the angular value of its `y`-coordinate. -/
-- Not a simp lemma: `TauCeti.cochainValuesEquiv_apply` rewrites the left-hand side first, so the
-- `simpNF` linter rejects it.
theorem cochainValuesEquiv_torusAngularCocycle
    (σ : (TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))) _⦋1⦌) :
    cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))) 1
        (((TopCat.of (𝕋 × 𝕋)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (𝟙_ (ModuleCat.{0} ℤ))).iCycles 1 torusAngularCocycle) σ =
      AddCircle.angularCochainValue 1 ((TopCat.toSSet.map torusSnd).app _ σ) := by
  rw [torusAngularCocycle, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,
    ModuleCat.comp_apply, AddCircle.iCycles_angularCocycle,
    TopCat.singularCochainComplexMap_f_apply]
  -- The cochains have coefficients in `𝟙_ (ModuleCat ℤ)`, which is `ModuleCat.of ℤ ℤ` only after
  -- unfolding, so the pull-back formula is applied as a term.
  refine (cochainValuesEquiv_chainComplexMap ℤ (ModuleCat.of ℤ ℤ) _ _ 1 _ σ).trans ?_
  rw [AddCircle.cochainValuesEquiv_angularCochain]

/-- The circle `x ↦ (x, 0)` of the torus, whose class is `a = [S¹ × pt]`. -/
local notation "torusCore₀" =>
  TopCat.ofHom (ContinuousMap.mk (torusCore 0) (IsFramedTube.continuous (isFramedTube_torusTube 0)))

/-- A face of the product `(s_j x, s_k y)` of two degenerate edges of `ℝ/ℤ`: at a point `w` of the
standard simplex, its two coordinates are `x` and `y` at the images of `w` under the composites
`s_j ∘ d_i` and `s_k ∘ d_i` on vertices. -/
private theorem toSSetObjEquiv_δ_μ_σ_σ (i : Fin 3) (j k : Fin 2)
    (x y : (TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋1⦌) (w : StdSimplex ℝ (Fin 2)) :
    (TopCat.of (𝕋 × 𝕋)).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))).δ i
        ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of 𝕋) (TopCat.of 𝕋)).app _
          (((TopCat.toSSet.obj (TopCat.of 𝕋)).σ j x, (TopCat.toSSet.obj (TopCat.of 𝕋)).σ k y) :
            (TopCat.toSSet.obj (TopCat.of 𝕋) ⊗ TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋2⦌))) w =
      ((TopCat.of 𝕋).toSSetObjEquiv _ x (w.map fun v ↦ j.predAbove (i.succAbove v)),
        (TopCat.of 𝕋).toSSetObjEquiv _ y (w.map fun v ↦ k.predAbove (i.succAbove v))) := by
  -- The singular simplices of `T²` are those of the monoidal product `ℝ/ℤ ⊗ ℝ/ℤ` only after
  -- unfolding, so their evaluation lemmas are rewritten with `erw`.
  erw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_μ_apply]
  rw [TopCat.toSSetObjEquiv_σ_apply, TopCat.toSSetObjEquiv_σ_apply, StdSimplex.map_map,
    StdSimplex.map_map]

/-- The `y`-coordinate of the front edge `[v₀₀, v₁₀]` of the first triangle `(s₁ x, s₀ y)` is
constant. -/
private theorem toSSetObjEquiv_snd_δ_two_μ_σ_one_σ_zero
    (x y : (TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋1⦌) (w : StdSimplex ℝ (Fin 2)) :
    (TopCat.of 𝕋).toSSetObjEquiv _ ((TopCat.toSSet.map torusSnd).app _
      ((TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))).δ 2
        ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of 𝕋) (TopCat.of 𝕋)).app _
          (((TopCat.toSSet.obj (TopCat.of 𝕋)).σ 1 x, (TopCat.toSSet.obj (TopCat.of 𝕋)).σ 0 y) :
            (TopCat.toSSet.obj (TopCat.of 𝕋) ⊗ TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋2⦌)))) w =
      (TopCat.of 𝕋).toSSetObjEquiv _ y (.single 0) := by
  have h : (fun v : Fin 2 ↦ (0 : Fin 2).predAbove ((2 : Fin 3).succAbove v)) = fun _ ↦ 0 := by
    decide
  rw [TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, toSSetObjEquiv_δ_μ_σ_σ, h,
    StdSimplex.map_const]
  simp

/-- The `y`-coordinate of the front edge `[v₀₀, v₀₁]` of the second triangle `(s₀ x, s₁ y)` is the
edge `y`. -/
private theorem toSSet_map_snd_δ_two_μ_σ_zero_σ_one
    (x y : (TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋1⦌) :
    (TopCat.toSSet.map torusSnd).app _
      ((TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))).δ 2
        ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of 𝕋) (TopCat.of 𝕋)).app _
          (((TopCat.toSSet.obj (TopCat.of 𝕋)).σ 0 x, (TopCat.toSSet.obj (TopCat.of 𝕋)).σ 1 y) :
            (TopCat.toSSet.obj (TopCat.of 𝕋) ⊗ TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋2⦌))) = y := by
  have h : (fun v : Fin 2 ↦ (1 : Fin 2).predAbove ((2 : Fin 3).succAbove v)) = id := by decide
  refine ((TopCat.of 𝕋).toSSetObjEquiv _).injective (ContinuousMap.ext fun w ↦ ?_)
  rw [TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, toSSetObjEquiv_δ_μ_σ_σ, h,
    StdSimplex.map_id]
  simp

/-- The back edge `[v₀₁, v₁₁]` of the second triangle `(s₀ x, s₁ x)` of the torus, for the circuit
simplex `x` of `ℝ/ℤ`, is the edge `x ↦ (x, 0)`: a copy of `a`. -/
private theorem δ_zero_μ_σ_zero_σ_one_circuitSimplex :
    (TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))).δ 0
        ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of 𝕋) (TopCat.of 𝕋)).app _
          (((TopCat.toSSet.obj (TopCat.of 𝕋)).σ 0 (AddCircle.circuitSimplex 1),
            (TopCat.toSSet.obj (TopCat.of 𝕋)).σ 1 (AddCircle.circuitSimplex 1)) :
            (TopCat.toSSet.obj (TopCat.of 𝕋) ⊗ TopCat.toSSet.obj (TopCat.of 𝕋)) _⦋2⦌)) =
      (TopCat.toSSet.map torusCore₀).app _ (AddCircle.circuitSimplex 1) := by
  have h₀ : (fun v : Fin 2 ↦ (0 : Fin 2).predAbove ((0 : Fin 3).succAbove v)) = id := by decide
  have h₁ : (fun v : Fin 2 ↦ (1 : Fin 2).predAbove ((0 : Fin 3).succAbove v)) = fun _ ↦ 1 := by
    decide
  refine ((TopCat.of (𝕋 × 𝕋)).toSSetObjEquiv _).injective (ContinuousMap.ext fun w ↦ ?_)
  rw [TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, toSSetObjEquiv_δ_μ_σ_σ, h₀,
    h₁, StdSimplex.map_id, StdSimplex.map_const,
    AddCircle.toSSetObjEquiv_circuitSimplex_apply 1 (.single 1), StdSimplex.homeomorphI_single_one]
  simp [torusCore_apply]

/-- **Hatcher's computation of `[T²] ⌢ β` on chains** (Example 3.31). The fundamental cycle of the
torus is the difference of the two triangles `[v₀₀, v₁₀, v₁₁]` and `[v₀₀, v₀₁, v₁₁]` of the unit
square (`TopCat.shuffleChainOneOne` of the circuit simplex with itself). Capping a triangle with
the cocycle `Δy` multiplies its back edge by the value of `Δy` on its front edge: `0` on the
horizontal front edge of the first triangle and `1` on the vertical front edge of the second.
So the cap product is minus the back edge `[v₀₁, v₁₁]` of the second triangle, the singular
simplex of the circle `x ↦ (x, 0)`. -/
theorem capChain_shuffleChainOneOne_torusAngularCocycle :
    (TauCeti.ChainComplex.capChain ℤ
        ((TopCat.of (𝕋 × 𝕋)).alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv)
        ((TopCat.toSSet.obj (TopCat.of (𝕋 × 𝕋))).chainComplexPairing
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom) 1 1 2 rfl
        (((TopCat.of (𝕋 × 𝕋)).singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (𝟙_ (ModuleCat.{0} ℤ))).iCycles 1 torusAngularCocycle)).hom
        (TopCat.shuffleChainOneOne (AddCircle.circuitSimplex 1) (AddCircle.circuitSimplex 1)) =
      -simplexChain ((TopCat.toSSet.map torusCore₀).app _ (AddCircle.circuitSimplex 1)) 1 := by
  -- The front and back edges of a `2`-simplex.
  have h₀ : SimplexCategory.subinterval (n := 2) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have h₁ : SimplexCategory.subinterval (n := 2) 1 1 (by omega) = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  rw [TopCat.shuffleChainOneOne_def]
  -- `simplexChain` has coefficients in `ModuleCat.of ℤ ℤ`, the monoidal unit after unfolding.
  erw [map_sub, TopCat.capChain_ιChainComplex_one, TopCat.capChain_ιChainComplex_one]
  rw [h₀, h₁, ← SimplicialObject.δ_def, ← SimplicialObject.δ_def]
  -- The values of `Δy` on the two front edges.
  rw [cochainValuesEquiv_torusAngularCocycle, cochainValuesEquiv_torusAngularCocycle,
    AddCircle.angularCochainValue_const 1 _ (toSSetObjEquiv_snd_δ_two_μ_σ_one_σ_zero _ _),
    toSSet_map_snd_δ_two_μ_σ_zero_σ_one, AddCircle.angularCochainValue_circuitSimplex,
    δ_zero_μ_σ_zero_σ_one_circuitSimplex, map_zero, zero_sub]
  -- `simplexChain σ 1` is the chain of `σ` with coefficients in `ModuleCat.of ℤ ℤ`, which is the
  -- monoidal unit `𝟙_ (ModuleCat ℤ)` by definition.
  rfl

/-- **Hatcher's `[T²] ⌢ β = -a`** (Example 3.31), read in homology from the computation on chains
`TauCeti.capChain_shuffleChainOneOne_torusAngularCocycle`: capping the fundamental class
`[S¹] × [S¹]` of the torus with `β = pr₂^* θ` gives minus the class of the circle `x ↦ (x, 0)`. -/
theorem singularCap_addCircleProdFundamentalClass_singularCohomologyMap_snd_angularClass :
    (TopCat.of (𝕋 × 𝕋)).singularCap ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
        (TopCat.singularCohomologyMap torusSnd 1 (AddCircle.angularClass 1))
        (addCircleProdFundamentalClass 1 1) =
      -((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map torusCore₀
        (AddCircle.fundamentalClass 1) := by
  have hz := HomologicalComplex.iCycles_moduleCatCyclesMk (hm := ChainComplex.next_nat_succ 0)
    (hx := AddCircle.singularChains_d_circuitSimplex 1)
  have hc := HomologicalComplex.iCycles_moduleCatCyclesMk (hm := ChainComplex.next_nat_succ 1)
    (hx := singularChains_d_shuffleChainOneOne_circuitSimplex 1 1)
  rw [AddCircle.fundamentalClass_eq_homologyπ 1 _ hz,
    addCircleProdFundamentalClass_eq_homologyπ 1 1 _ hc, ← homologyπ_torusAngularCocycle,
    singularHomologyFunctor_obj_map_eq_homologyMap]
  -- The singular chains `singularChains ℤ` are those with coefficients in `𝟙_ (ModuleCat ℤ)` only
  -- after unfolding, so the class formulas are rewritten with `erw`.
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk, ← ModuleCat.comp_apply,
    TopCat.singularCap_homologyπ, ModuleCat.comp_apply, ← map_neg]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [← ModuleCat.comp_apply, TauCeti.ChainComplex.capCycles_i, ModuleCat.comp_apply, hc,
    capChain_shuffleChainOneOne_torusAngularCocycle, map_neg,
    HomologicalComplex.iCycles_moduleCatCyclesMk, singularChains_map_f_simplexChain]
  -- As above, the two sides differ only in writing the monoidal unit as `ModuleCat.of ℤ ℤ`.
  rfl

end TauCeti
