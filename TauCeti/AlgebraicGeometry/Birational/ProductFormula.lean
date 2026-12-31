/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.CyclePullback
public import TauCeti.AlgebraicGeometry.Birational.MixedDegree
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Total
public import TauCeti.AlgebraicGeometry.Chow.FundamentalClass
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Numerical
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# The product formula for mixed degrees

The graph `Γ_f` of a rational map `f : X ⤏ Y` is constructed as a closed subscheme of the product
over the terminal scheme. When `f` is defined over a separated base `S`, for instance over a field,
it is also a closed subscheme of `X ×_S Y`, through the morphism `graphOverι`. For a `K`-rational
map `f` the mixed degree of `f` is therefore an intersection number on `X ×_K Y` along the graph:

`deg(f; ω₁, …, ω_p | η₁, …, η_k) = (∏ᵢ pr₁^* ωᵢ · ∏ⱼ pr₂^* ηⱼ · Γ_f)`,

where the intersection number along a closed subscheme is the one of the restrictions. For line
bundles it is the degree of a product of first Chern classes on `X ×_K Y`, applied to the class
`[Γ_f] ∈ CH_d(X ×_K Y)`.

## Main declarations

In the namespace `AlgebraicGeometry.Scheme.RationalMap`:

* `graphOverι`: the closed immersion `Γ_f ⟶ X ×_S Y`.
* `mixedDegreeForm_eq_formalEulerIntersectionForm_pullback_graphOverι`: the product formula, for
  real classes.
* `degree_c1Prod_properPushforward_graphOverι`: the product formula, for line bundles and the class
  `[Γ_f] ∈ CH_d(X ×_K Y)`.

## References

* N.-B. Dang and C. Favre, *Spectral interpretations of dynamical degrees and applications*, Ann. of
  Math. 194 (2021), Section 1.3.
-/

public section

open CategoryTheory Limits DirectSum
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X Y : Scheme.{u}}

/-! ### The graph in the fibre product -/

section Graph

variable {S : Scheme.{u}} [S.IsSeparated] [IsReduced X] (f : X ⤏ Y) (sX : X ⟶ S) (sY : Y ⟶ S)
  [f.IsOver sX sY]

/-- The inclusion `Γ_f ⟶ X ×_S Y` of the graph of an `S`-rational map `f : X ⤏ Y`, for a separated
base `S`, with components the two projections of the graph. It is a closed immersion. -/
def graphOverι : graph f ⟶ pullback sX sY :=
  pullback.lift (graphFst f) (graphSnd f) (graphFst_comp_eq_graphSnd_comp f sX sY)

/-- The first component of `Γ_f ⟶ X ×_S Y` is the first projection of the graph. -/
@[reassoc (attr := simp)]
theorem graphOverι_fst : graphOverι f sX sY ≫ pullback.fst sX sY = graphFst f :=
  pullback.lift_fst _ _ _

/-- The second component of `Γ_f ⟶ X ×_S Y` is the second projection of the graph. -/
@[reassoc (attr := simp)]
theorem graphOverι_snd : graphOverι f sX sY ≫ pullback.snd sX sY = graphSnd f :=
  pullback.lift_snd _ _ _

/-- The graph of an `S`-rational map is closed in `X ×_S Y`. -/
instance isClosedImmersion_graphOverι : IsClosedImmersion (graphOverι f sX sY) := by
  have h : graphOverι f sX sY ≫ pullbackToProd sX sY = graphι f := by
    apply pullback.hom_ext <;> simp [graphFst, graphSnd, graphClosureFst_def, graphClosureSnd_def]
  have : IsClosedImmersion (graphOverι f sX sY ≫ pullbackToProd sX sY) := h ▸ inferInstance
  exact .of_comp _ (pullbackToProd sX sY)

end Graph

/-! ### The product formula -/

variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] (f : X ⤏ Y)
  [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

/-- **The product formula.** The mixed degree of a `K`-rational map `f : X ⤏ Y` with respect to real
classes `ωᵢ` on `X` and `ηⱼ` on `Y` is the intersection number `(∏ᵢ pr₁^* ωᵢ · ∏ⱼ pr₂^* ηⱼ · Γ_f)`
on `X ×_K Y`, computed by restricting the classes to the closed subscheme `Γ_f`. -/
theorem mixedDegreeForm_eq_formalEulerIntersectionForm_pullback_graphOverι [IsReduced X]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [(graph f).Over (Spec (.of K))]
    [(graphFst f).IsOver (Spec (.of K))] (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K f ω η = formalEulerIntersectionForm K fun x ↦
      (Sum.elim
        (fun i ↦ (ω i).mapDomain
          (LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))))
        (fun j ↦ (η j).mapDomain
          (LineBundleClass.pullback
            (pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))) x).mapDomain
          (LineBundleClass.pullback (graphOverι f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))) := by
  rw [mixedDegreeForm_def, formalMixedIntersectionForm_apply]
  congr 1
  funext x
  rcases x with i | j
  · rw [Sum.elim_inl, Sum.elim_inl, ← mapDomain_pullback_comp, graphOverι_fst]
  · rw [Sum.elim_inr, Sum.elim_inr, ← mapDomain_pullback_comp, graphOverι_snd]

/-- **The product formula in the Chow group of `X ×_K Y`.** Let `f : X ⤏ Y` be a `K`-rational map
between proper schemes over `K`, with `X` integral of dimension `d = p + k`. For line bundles `Lᵢ`
on `X` and `Mⱼ` on `Y`, the product of the first Chern classes of the `pr₁^* Lᵢ` and `pr₂^* Mⱼ`,
applied to the class `[Γ_f] ∈ CH_d(X ×_K Y)`, has degree the mixed degree
`deg(f; L₁, …, L_p | M₁, …, M_k)`. -/
theorem degree_c1Prod_properPushforward_graphOverι [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [(graph f).Over (Spec (.of K))]
    [(graphFst f).IsOver (Spec (.of K))]
    [LocallyOfFiniteType (graph f ↘ Spec (.of K))] [IsLocallyNoetherian (graph f)]
    [(pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Over (Spec (.of K))]
    [(graphOverι f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).IsOver (Spec (.of K))]
    [IsProper (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ↘ Spec (.of K))]
    [IsLocallyNoetherian (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))]
    {d : ℤ} {p k : ℕ} (hd : d = (p + k : ℕ)) (hX : genericPoint X ∈ pointsOfDimension X d)
    (L : Fin p → Additive (LineBundleClass X)) (M : Fin k → Additive (LineBundleClass Y)) :
    (TotalChowGroup.degree K (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))
      (TotalChowGroup.c1Prod K (p + k)
        (Fin.append
          (fun i ↦ (pullback.fst (X ↘ Spec (.of K))
            (Y ↘ Spec (.of K))).picardPullbackLinearMap (L i))
          fun j ↦ (pullback.snd (X ↘ Spec (.of K))
            (Y ↘ Spec (.of K))).picardPullbackLinearMap (M j))
        (of _ d (ChowGroup.properPushforward K (graphOverι f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))
          (fundamentalClass (genericPoint_graph_mem_pointsOfDimension K f hX))))) : ℝ) =
      mixedDegreeForm K f (fun i ↦ .single (L i).toMul 1) fun j ↦ .single (M j).toMul 1 := by
  have : IsProper (graph f ↘ Spec (.of K)) := by
    rw [← comp_over (graphFst f) (Spec (.of K))]
    exact isProper_graphFst_comp_over K f
  rw [← TotalChowGroup.properPushforward_of, ← TotalChowGroup.properPushforward_c1Prod,
    TotalChowGroup.degree_properPushforward, degree_c1Prod_fundamentalClass K hd,
    mixedDegreeForm_single, ← eulerIntersectionNumber_comp_equiv K _ finSumFinEquiv]
  simp only [Finset.prod_const_one, one_mul]
  congr 2
  funext x
  rcases x with i | j
  · simp [LineBundleClass.pullback_comp]
  · simp [LineBundleClass.pullback_comp]

end AlgebraicGeometry.Scheme.RationalMap
