/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.MixedDegree
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Total
public import TauCeti.AlgebraicGeometry.Chow.FundamentalClass
import TauCeti.AlgebraicGeometry.Birational.Graph.Degree
import TauCeti.AlgebraicGeometry.Birational.Graph.Map
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Numerical
import TauCeti.LinearAlgebra.Multilinear.Finsupp

/-!
# Pullback of cycles along a rational map

Let `f : X ⤏ Y` be a `K`-rational map over a field `K`, with `X` integral of dimension `d` and
locally of finite type over `K`, and `Y` proper over `K`. Let `π₁ : Γ_f ⟶ X` and `π₂ : Γ_f ⟶ Y` be
the projections of its graph. For line bundles `M₁, …, M_k` on `Y` the *cycle pullback* is

`f^*(M₁ ⋯ M_k) = π₁_* (c₁(π₂^* M₁) ∩ ⋯ ∩ c₁(π₂^* M_k) ∩ [Γ_f]) ∈ CH_{d - k}(X)`.

It is multilinear and symmetric in the `Mⱼ`. If `X` is proper over `K`, it represents the mixed
degrees of `f`: for `d = p + k` and line bundles `L₁, …, L_p` on `X`,

`deg(c₁(L₁) ∩ ⋯ ∩ c₁(L_p) ∩ f^*(M₁ ⋯ M_k)) = deg(f; L₁, …, L_p | M₁, …, M_k)`.

For a commutative ring `R`, the pullback extends `R`-multilinearly to classes `Mⱼ` in `R ⊗ Pic(Y)`,
with values in `R ⊗ CH_{d - k}(X)`. For `R = ℝ` this represents the mixed degrees with respect to
real classes, which need not be integers, so that no integral cycle class can represent them.

## Main declarations

In the namespace `AlgebraicGeometry.Scheme.RationalMap`:

* `cyclePullback`: the cycle pullback `f^*(M₁ ⋯ M_k)`, a multilinear map.
* `of_topologicalDegree_nsmul_cyclePullback`: any model of the graph computes the cycle pullback. If
  `q₁ : W ⟶ X` is dominant of degree `e` and `q₂ = f ∘ q₁`, the formula on `W` gives `e` times the
  cycle pullback. `of_cyclePullback` is the formula on the graph.
* `of_cyclePullback_toRationalMap`: for a morphism `g`, the cycle pullback is
  `c₁(g^* M₁) ∩ ⋯ ∩ c₁(g^* M_k) ∩ [X]`.
* `cyclePullbackBaseChange`: the extension of scalars, with the graph formula
  `baseChange_lof_cyclePullbackBaseChange`, model independence
  `baseChange_lof_topologicalDegree_nsmul_cyclePullbackBaseChange` and the formula for a morphism
  `baseChange_lof_cyclePullbackBaseChange_toRationalMap`.
* `degree_c1Prod_append_graph`: the mixed degree as the degree of a product of first Chern classes
  on the graph.
* `degree_c1Prod_cyclePullback`: the degree formula for the cycle pullback, and
  `degreeBaseChange_c1ProdBaseChange_cyclePullbackBaseChange`: the one for real classes.

## References

* N.-B. Dang and C. Favre, *Spectral interpretations of dynamical degrees and applications*, Ann. of
  Math. 194 (2021), Section 1.3.
* W. Fulton, *Intersection Theory*, 2nd ed., Theorem 1.4 and Proposition 2.5.
-/

public section

open CategoryTheory DirectSum TensorProduct TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [IsIntegral X] (f : X ⤏ Y) [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))] {d : ℤ}

/-! ### The class of the graph and the cycle pullback -/

section LocallyOfFiniteType

variable [LocallyOfFiniteType (X ↘ Spec (.of K))]

include K in
/-- The generic point of the graph of `f : X ⤏ Y` has the dimension of `X`. -/
theorem genericPoint_graph_mem_pointsOfDimension [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (hX : genericPoint X ∈ pointsOfDimension X d) :
    genericPoint (graph f) ∈ pointsOfDimension (graph f) d :=
  genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq
    (topologicalKrullDim_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) hX

/-- **The mixed degree on the graph.** For `d = p + k` and line bundles `Lᵢ` on `X` and `Mⱼ` on `Y`,
if the graph `Γ_f` is proper over `K`, the product of the first Chern classes of the `π₁^* Lᵢ` and
`π₂^* Mⱼ`, applied to `[Γ_f]`, has degree the mixed degree `deg(f; L₁, …, L_p | M₁, …, M_k)`. -/
theorem degree_c1Prod_append_graph [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [(graph f).Over (Spec (.of K))] [(graphFst f).IsOver (Spec (.of K))]
    [IsProper (graph f ↘ Spec (.of K))] [IsLocallyNoetherian (graph f)] {p k : ℕ}
    (hd : d = (p + k : ℕ)) (hX : genericPoint X ∈ pointsOfDimension X d)
    (L : Fin p → Additive (LineBundleClass X)) (M : Fin k → Additive (LineBundleClass Y)) :
    (TotalChowGroup.degree K (graph f) (TotalChowGroup.c1Prod K (p + k)
        (Fin.append (fun i ↦ (graphFst f).picardPullbackLinearMap (L i))
          fun j ↦ (graphSnd f).picardPullbackLinearMap (M j))
        (of (ChowGroup (graph f)) d
          (fundamentalClass (genericPoint_graph_mem_pointsOfDimension K f hX)))) : ℝ) =
      mixedDegreeForm K f (fun i ↦ .single (L i).toMul 1) fun j ↦ .single (M j).toMul 1 := by
  rw [degree_c1Prod_fundamentalClass K hd, mixedDegreeForm_single]
  simp only [Finset.prod_const_one, one_mul]
  rw [← LineBundleClass.eulerIntersectionNumber_comp_equiv K _ finSumFinEquiv]
  congr 2
  funext x
  rcases x with _ | _ <;> simp

variable [IsProper (Y ↘ Spec (.of K))] [IsLocallyNoetherian X]

/-- The **cycle pullback** `f^*(M₁ ⋯ M_k) = π₁_* (c₁(π₂^* M₁) ∩ ⋯ ∩ c₁(π₂^* M_k) ∩ [Γ_f])` in
`CH_{d - k}(X)` of line bundles `Mⱼ` on `Y` along a `K`-rational map `f : X ⤏ Y`, with `X` integral
of dimension `d` and locally of finite type over `K`, and `Y` proper over `K`. It is multilinear in
the `Mⱼ`. -/
def cyclePullback (hX : genericPoint X ∈ pointsOfDimension X d) (k : ℕ) :
    (Fin k → Additive (LineBundleClass Y)) →ₘₗ[ℤ] ChowGroup X (d - k) :=
  letI := graphOver (Spec (.of K)) f
  haveI := isOver_graphFst_graphOver (Spec (.of K)) f
  haveI := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  haveI := locallyOfFiniteType_graphOver (Spec (.of K)) f
  haveI := isLocallyNoetherian_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  (component ℤ ℤ (ChowGroup X) (d - k) ∘ₗ TotalChowGroup.properPushforward K (graphFst f) ∘ₗ
    LinearMap.applyₗ (of (ChowGroup (graph f)) d
      (fundamentalClass (genericPoint_graph_mem_pointsOfDimension K f hX)))).compMultilinearMap
        ((TotalChowGroup.c1Prod K k).compLinearMap fun _ ↦ (graphSnd f).picardPullbackLinearMap)

/-- **The graph formula.** In the total Chow group, the cycle pullback is
`π₁_* (c₁(π₂^* M₁) ∩ ⋯ ∩ c₁(π₂^* M_k) ∩ [Γ_f])`, for the structure of a scheme over `K` on the graph
that makes `π₁` a morphism over `K`. -/
theorem of_cyclePullback [hG : (graph f).Over (Spec (.of K))] [(graphFst f).IsOver (Spec (.of K))]
    [IsProper (graphFst f)] [LocallyOfFiniteType (graph f ↘ Spec (.of K))]
    [IsLocallyNoetherian (graph f)] (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → Additive (LineBundleClass Y)) :
    of (ChowGroup X) (d - k) (cyclePullback K f hX k M) =
      TotalChowGroup.properPushforward K (graphFst f)
        (TotalChowGroup.c1Prod K k (fun j ↦ (graphSnd f).picardPullbackLinearMap (M j))
          (of (ChowGroup (graph f)) d
            (fundamentalClass (genericPoint_graph_mem_pointsOfDimension K f hX)))) := by
  -- the structure on the graph is determined by its structure morphism
  obtain rfl : hG = graphOver (Spec (.of K)) f :=
    congrArg OverClass.ofHom (comp_over (graphFst f) (Spec (.of K))).symm
  let := graphOver (Spec (.of K)) f
  obtain ⟨β, hβ⟩ := TotalChowGroup.exists_c1Prod_of_eq_of K
    (fun j ↦ (graphSnd f).picardPullbackLinearMap (M j)) (sub_add_cancel d k).symm
    (fundamentalClass (genericPoint_graph_mem_pointsOfDimension K f hX))
  rw [hβ, TotalChowGroup.properPushforward_of]
  congr 1
  simp only [cyclePullback, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hβ, TotalChowGroup.properPushforward_of]
  rw [← lof_eq_of ℤ, component.lof_self]

/-- **Symmetry.** Permuting the line bundles does not change the cycle pullback. -/
theorem cyclePullback_comp_perm (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → Additive (LineBundleClass Y)) (σ : Equiv.Perm (Fin k)) :
    cyclePullback K f hX k (fun j ↦ M (σ j)) = cyclePullback K f hX k M := by
  let := graphOver (Spec (.of K)) f
  have := isOver_graphFst_graphOver (Spec (.of K)) f
  have := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have := locallyOfFiniteType_graphOver (Spec (.of K)) f
  have := isLocallyNoetherian_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  refine of_injective (d - k) ?_
  rw [of_cyclePullback, of_cyclePullback,
    TotalChowGroup.c1Prod_comp_perm K fun j ↦ (graphSnd f).picardPullbackLinearMap (M j)]

/-- **Model independence.** Let `W` be integral of dimension `d` and locally of finite type over
`K`, let `q₁ : W ⟶ X` be a proper dominant morphism over `K` and `q₂ : W ⟶ Y` a morphism with
`q₂ = f ∘ q₁` as rational maps. Then `q₁_* (c₁(q₂^* M₁) ∩ ⋯ ∩ c₁(q₂^* M_k) ∩ [W])` is the
topological degree of `q₁` times the cycle pullback along `f`. In particular every proper birational
model of the graph, such as its normalization, computes the cycle pullback. -/
theorem of_topologicalDegree_nsmul_cyclePullback {W : Scheme.{u}} [W.Over (Spec (.of K))]
    [LocallyOfFiniteType (W ↘ Spec (.of K))] [IsIntegral W] [IsLocallyNoetherian W]
    (hX : genericPoint X ∈ pointsOfDimension X d) (hW : genericPoint W ∈ pointsOfDimension W d)
    (q₁ : W ⟶ X) [IsDominant q₁] [IsProper q₁] [q₁.IsOver (Spec (.of K))] (q₂ : W ⟶ Y)
    (h : q₂.toRationalMap = q₁.toRationalMap.comp f) {k : ℕ}
    (M : Fin k → Additive (LineBundleClass Y)) :
    of (ChowGroup X) (d - k)
        (q₁.toRationalMap.topologicalDegree • cyclePullback K f hX k M) =
      TotalChowGroup.properPushforward K q₁
        (TotalChowGroup.c1Prod K k (fun j ↦ q₂.picardPullbackLinearMap (M j))
          (of (ChowGroup W) d (fundamentalClass hW))) := by
  have : Y.IsSeparated := .of_isSeparated (Y ↘ Spec (.of K))
  let := graphOver (Spec (.of K)) f
  have := isOver_graphFst_graphOver (Spec (.of K)) f
  have := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have := locallyOfFiniteType_graphOver (Spec (.of K)) f
  have := isLocallyNoetherian_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  -- `(q₁, q₂)` factors through a dominant morphism to the graph, of the same degree as `q₁`
  obtain ⟨e, rfl, rfl, _, _⟩ :=
    exists_isDominant_hom_graph_of_toRationalMap_eq_comp (Spec (.of K)) f q₁ q₂ h
  have : IsProper e := .of_comp e (graphFst f)
  rw [map_nsmul, of_cyclePullback, TotalChowGroup.properPushforward_comp, LinearMap.comp_apply,
    Hom.topologicalDegree_comp, topologicalDegree_graphFst, mul_one]
  simp only [Hom.picardPullbackLinearMap_comp, LinearMap.comp_apply]
  rw [TotalChowGroup.properPushforward_c1Prod, TotalChowGroup.properPushforward_of,
    properPushforward_fundamentalClass K e hW (genericPoint_graph_mem_pointsOfDimension K f hX)]
  simp only [map_nsmul]

/-- **The cycle pullback along a morphism** `g : X ⟶ Y` over `K` is
`c₁(g^* M₁) ∩ ⋯ ∩ c₁(g^* M_k) ∩ [X]`. -/
theorem of_cyclePullback_toRationalMap (g : X ⟶ Y) [g.IsOver (Spec (.of K))]
    (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → Additive (LineBundleClass Y)) :
    of (ChowGroup X) (d - k) (cyclePullback K g.toRationalMap hX k M) =
      TotalChowGroup.c1Prod K k (fun j ↦ g.picardPullbackLinearMap (M j))
        (of (ChowGroup X) d (fundamentalClass hX)) := by
  have h := of_topologicalDegree_nsmul_cyclePullback K g.toRationalMap hX hX (𝟙 X) g
    (id_comp _).symm M
  rwa [topologicalDegree_id, one_nsmul, TotalChowGroup.properPushforward_id,
    LinearMap.id_apply] at h

/-- Without line bundles, the cycle pullback is the fundamental class `[X]`. -/
theorem of_cyclePullback_zero (hX : genericPoint X ∈ pointsOfDimension X d)
    (M : Fin 0 → Additive (LineBundleClass Y)) :
    of (ChowGroup X) (d - (0 : ℕ)) (cyclePullback K f hX 0 M) =
      of (ChowGroup X) d (fundamentalClass hX) := by
  let := graphOver (Spec (.of K)) f
  have := isOver_graphFst_graphOver (Spec (.of K)) f
  have := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have := locallyOfFiniteType_graphOver (Spec (.of K)) f
  have := isLocallyNoetherian_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  rw [of_cyclePullback, TotalChowGroup.c1Prod_zero, one_apply_eq_self,
    TotalChowGroup.properPushforward_of, properPushforward_fundamentalClass K _ _ hX,
    topologicalDegree_graphFst, one_nsmul]

/-! ### Extension of scalars -/

section BaseChange

variable (R : Type*) [CommRing R]

/-- The **cycle pullback with coefficients** in a commutative ring `R`, for instance `R = ℝ`: the
`R`-multilinear extension of the cycle pullback to classes in `R ⊗ Pic(Y)`, with values in
`R ⊗ CH_{d - k}(X)`. -/
def cyclePullbackBaseChange (hX : genericPoint X ∈ pointsOfDimension X d) (k : ℕ) :
    (Fin k → R ⊗[ℤ] Additive (LineBundleClass Y)) →ₘₗ[R] R ⊗[ℤ] ChowGroup X (d - k) :=
  ((TensorProduct.mk ℤ R (ChowGroup X (d - k)) 1).compMultilinearMap
    (cyclePullback K f hX k)).liftBaseChange R

/-- For line bundles, the cycle pullback with coefficients is the image of the integral one. -/
@[simp]
theorem cyclePullbackBaseChange_one_tmul (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → Additive (LineBundleClass Y)) :
    cyclePullbackBaseChange K f R hX k (fun j ↦ 1 ⊗ₜ M j) = 1 ⊗ₜ cyclePullback K f hX k M := by
  rw [cyclePullbackBaseChange, MultilinearMap.liftBaseChange_one_tmul,
    LinearMap.compMultilinearMap_apply, TensorProduct.mk_apply]

/-- **Symmetry.** Permuting the classes does not change the cycle pullback with coefficients. -/
theorem cyclePullbackBaseChange_comp_perm (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → R ⊗[ℤ] Additive (LineBundleClass Y)) (σ : Equiv.Perm (Fin k)) :
    cyclePullbackBaseChange K f R hX k (fun j ↦ M (σ j)) =
      cyclePullbackBaseChange K f R hX k M := by
  suffices h : (cyclePullbackBaseChange K f R hX k).domDomCongr σ =
      cyclePullbackBaseChange K f R hX k from congrArg (fun φ ↦ φ M) h
  exact MultilinearMap.ext_one_tmul fun M ↦ by
    rw [MultilinearMap.domDomCongr_apply, cyclePullbackBaseChange_one_tmul,
      cyclePullbackBaseChange_one_tmul, cyclePullback_comp_perm]

/-- A formula `n f^*(M₁ ⋯ M_k) = q₁_* (c₁(q₂^* M₁) ∩ ⋯ ∩ c₁(q₂^* M_k) ∩ α)` for line bundles extends
to classes in `R ⊗ Pic(Y)`, since both sides are multilinear. -/
private theorem baseChange_lof_nsmul_cyclePullbackBaseChange {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [LocallyOfFiniteType (W ↘ Spec (.of K))] [IsLocallyNoetherian W]
    (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ} (q₁ : W ⟶ X) [IsProper q₁]
    [q₁.IsOver (Spec (.of K))] (q₂ : W ⟶ Y) (α : TotalChowGroup W) (n : ℕ)
    (h : ∀ M : Fin k → Additive (LineBundleClass Y),
      of (ChowGroup X) (d - k) (n • cyclePullback K f hX k M) =
        TotalChowGroup.properPushforward K q₁
          (TotalChowGroup.c1Prod K k (fun j ↦ q₂.picardPullbackLinearMap (M j)) α))
    (M : Fin k → R ⊗[ℤ] Additive (LineBundleClass Y)) :
    (lof ℤ ℤ (ChowGroup X) (d - k)).baseChange R (n • cyclePullbackBaseChange K f R hX k M) =
      (TotalChowGroup.properPushforward K q₁).baseChange R
        (TotalChowGroup.c1ProdBaseChange K R k
          (fun j ↦ q₂.picardPullbackLinearMap.baseChange R (M j)) (1 ⊗ₜ α)) := by
  suffices H : ((lof ℤ ℤ (ChowGroup X) (d - k)).baseChange R).compMultilinearMap
      (n • cyclePullbackBaseChange K f R hX k) =
        ((TotalChowGroup.properPushforward K q₁).baseChange R ∘ₗ
          LinearMap.applyₗ (1 ⊗ₜ α)).compMultilinearMap
            ((TotalChowGroup.c1ProdBaseChange K R k).compLinearMap fun _ ↦
              q₂.picardPullbackLinearMap.baseChange R) from
    congrArg (fun φ ↦ φ M) H
  refine MultilinearMap.ext_one_tmul fun M ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, _root_.smul_apply,
    cyclePullbackBaseChange_one_tmul, ← TensorProduct.tmul_smul, LinearMap.baseChange_tmul,
    lof_eq_of, h, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    MultilinearMap.compLinearMap_apply, TotalChowGroup.c1ProdBaseChange_one_tmul]

/-- **The graph formula with coefficients.** In the total Chow group with coefficients in `R`, the
cycle pullback of classes `Mⱼ` in `R ⊗ Pic(Y)` is
`π₁_* (c₁(π₂^* M₁) ∩ ⋯ ∩ c₁(π₂^* M_k) ∩ [Γ_f])`, with the `R`-linear extensions of the first Chern
classes and of `π₁_*`. -/
theorem baseChange_lof_cyclePullbackBaseChange [(graph f).Over (Spec (.of K))]
    [(graphFst f).IsOver (Spec (.of K))] [IsProper (graphFst f)]
    [LocallyOfFiniteType (graph f ↘ Spec (.of K))] [IsLocallyNoetherian (graph f)]
    (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → R ⊗[ℤ] Additive (LineBundleClass Y)) :
    (lof ℤ ℤ (ChowGroup X) (d - k)).baseChange R (cyclePullbackBaseChange K f R hX k M) =
      (TotalChowGroup.properPushforward K (graphFst f)).baseChange R
        (TotalChowGroup.c1ProdBaseChange K R k
          (fun j ↦ (graphSnd f).picardPullbackLinearMap.baseChange R (M j))
          (1 ⊗ₜ of (ChowGroup (graph f)) d
            (fundamentalClass (genericPoint_graph_mem_pointsOfDimension K f hX)))) := by
  have h := baseChange_lof_nsmul_cyclePullbackBaseChange K f R hX (graphFst f) (graphSnd f) _ 1
    (fun M ↦ by rw [one_nsmul, of_cyclePullback]) M
  rwa [one_nsmul] at h

/-- **Model independence with coefficients.** Let `W` be integral of dimension `d` and locally of
finite type over `K`, let `q₁ : W ⟶ X` be a proper dominant morphism over `K` and `q₂ : W ⟶ Y` a
morphism with `q₂ = f ∘ q₁` as rational maps. Then `q₁_* (c₁(q₂^* M₁) ∩ ⋯ ∩ c₁(q₂^* M_k) ∩ [W])` is
the topological degree of `q₁` times the cycle pullback along `f` of the classes `Mⱼ` in
`R ⊗ Pic(Y)`. -/
theorem baseChange_lof_topologicalDegree_nsmul_cyclePullbackBaseChange {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [LocallyOfFiniteType (W ↘ Spec (.of K))] [IsIntegral W]
    [IsLocallyNoetherian W] (hX : genericPoint X ∈ pointsOfDimension X d)
    (hW : genericPoint W ∈ pointsOfDimension W d) (q₁ : W ⟶ X) [IsDominant q₁] [IsProper q₁]
    [q₁.IsOver (Spec (.of K))] (q₂ : W ⟶ Y) (h : q₂.toRationalMap = q₁.toRationalMap.comp f)
    {k : ℕ} (M : Fin k → R ⊗[ℤ] Additive (LineBundleClass Y)) :
    (lof ℤ ℤ (ChowGroup X) (d - k)).baseChange R
        (q₁.toRationalMap.topologicalDegree • cyclePullbackBaseChange K f R hX k M) =
      (TotalChowGroup.properPushforward K q₁).baseChange R
        (TotalChowGroup.c1ProdBaseChange K R k
          (fun j ↦ q₂.picardPullbackLinearMap.baseChange R (M j))
          (1 ⊗ₜ of (ChowGroup W) d (fundamentalClass hW))) :=
  baseChange_lof_nsmul_cyclePullbackBaseChange K f R hX q₁ q₂ _ _
    (of_topologicalDegree_nsmul_cyclePullback K f hX hW q₁ q₂ h) M

/-- **The cycle pullback with coefficients along a morphism** `g : X ⟶ Y` over `K` is
`c₁(g^* M₁) ∩ ⋯ ∩ c₁(g^* M_k) ∩ [X]`, for classes `Mⱼ` in `R ⊗ Pic(Y)`. -/
theorem baseChange_lof_cyclePullbackBaseChange_toRationalMap (g : X ⟶ Y)
    [g.IsOver (Spec (.of K))] (hX : genericPoint X ∈ pointsOfDimension X d) {k : ℕ}
    (M : Fin k → R ⊗[ℤ] Additive (LineBundleClass Y)) :
    (lof ℤ ℤ (ChowGroup X) (d - k)).baseChange R
        (cyclePullbackBaseChange K g.toRationalMap R hX k M) =
      TotalChowGroup.c1ProdBaseChange K R k
        (fun j ↦ g.picardPullbackLinearMap.baseChange R (M j))
        (1 ⊗ₜ of (ChowGroup X) d (fundamentalClass hX)) := by
  have h := baseChange_lof_topologicalDegree_nsmul_cyclePullbackBaseChange K g.toRationalMap R
    hX hX (𝟙 X) g (id_comp _).symm M
  rwa [topologicalDegree_id, one_nsmul, TotalChowGroup.properPushforward_id,
    LinearMap.baseChange_id, LinearMap.id_apply] at h

/-- Without classes, the cycle pullback with coefficients is the fundamental class `[X]`. -/
theorem baseChange_lof_cyclePullbackBaseChange_zero (hX : genericPoint X ∈ pointsOfDimension X d)
    (M : Fin 0 → R ⊗[ℤ] Additive (LineBundleClass Y)) :
    (lof ℤ ℤ (ChowGroup X) (d - (0 : ℕ))).baseChange R (cyclePullbackBaseChange K f R hX 0 M) =
      1 ⊗ₜ of (ChowGroup X) d (fundamentalClass hX) := by
  obtain rfl : M = fun j ↦ 1 ⊗ₜ j.elim0 := Subsingleton.elim _ _
  rw [cyclePullbackBaseChange_one_tmul, LinearMap.baseChange_tmul, lof_eq_of,
    of_cyclePullback_zero]

end BaseChange

end LocallyOfFiniteType

/-! ### Degrees -/

section Proper

variable [IsProper (X ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))] [IsLocallyNoetherian X]

/-- **The degree formula.** For `d = p + k` and line bundles `Lᵢ` on `X` and `Mⱼ` on `Y`, the
zero-cycle class `c₁(L₁) ∩ ⋯ ∩ c₁(L_p) ∩ f^*(M₁ ⋯ M_k)` has degree the mixed degree
`deg(f; L₁, …, L_p | M₁, …, M_k)`. -/
theorem degree_c1Prod_cyclePullback {p k : ℕ} (hd : d = (p + k : ℕ))
    (hX : genericPoint X ∈ pointsOfDimension X d) (L : Fin p → Additive (LineBundleClass X))
    (M : Fin k → Additive (LineBundleClass Y)) :
    (TotalChowGroup.degree K X (TotalChowGroup.c1Prod K p L
        (of (ChowGroup X) (d - k) (cyclePullback K f hX k M))) : ℝ) =
      mixedDegreeForm K f (fun i ↦ .single (L i).toMul 1) fun j ↦ .single (M j).toMul 1 := by
  let := graphOver (Spec (.of K)) f
  have := isOver_graphFst_graphOver (Spec (.of K)) f
  have := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have := locallyOfFiniteType_graphOver (Spec (.of K)) f
  have := isLocallyNoetherian_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have : IsProper (graph f ↘ Spec (.of K)) := isProper_graphFst_comp_over (Spec (.of K)) f
  rw [of_cyclePullback, ← TotalChowGroup.properPushforward_c1Prod,
    TotalChowGroup.degree_properPushforward, ← mul_apply_eq_comp, ← TotalChowGroup.c1Prod_append,
    degree_c1Prod_append_graph K f hd hX]

/-- **The degree of a full pullback.** For a dominant `K`-rational map `f : X ⤏ Y` of topological
degree `e(f)`, with `Y` integral and `d = dim X`, the zero-cycle class `f^*(M₁ ⋯ M_d)` has degree
`e(f) (M₁ ⋯ M_d)_Y`. -/
theorem degree_cyclePullback_eq_topologicalDegree_mul [IsIntegral Y] [f.IsDominant] {k : ℕ}
    (hd : d = k) (hX : genericPoint X ∈ pointsOfDimension X d)
    (M : Fin k → Additive (LineBundleClass Y)) :
    TotalChowGroup.degree K X (of (ChowGroup X) (d - k) (cyclePullback K f hX k M)) =
      f.topologicalDegree * LineBundleClass.eulerIntersectionNumber K fun j ↦ (M j).toMul := by
  have h := degree_c1Prod_cyclePullback K f (p := 0) (by simpa using hd) hX Fin.elim0 M
  rw [TotalChowGroup.c1Prod_zero, one_apply_eq_self, mixedDegreeForm_of_isEmpty_left K f ?_,
    LineBundleClass.formalEulerIntersectionForm_single] at h
  · simp only [Finset.prod_const_one, one_mul] at h
    exact_mod_cast h
  · rw [Fintype.card_fin]
    exact (genericPoint_mem_pointsOfDimension_iff.mp (by rwa [hd] at hX)).le

/-- **The degree formula for real classes.** For `d = p + k` and real classes `ωᵢ` on `X` and `ηⱼ`
on `Y`, given by formal real combinations of line bundles, the real zero-cycle class
`c₁(ω₁) ∩ ⋯ ∩ c₁(ω_p) ∩ f^*(η₁ ⋯ η_k)` has degree the mixed degree
`deg(f; ω₁, …, ω_p | η₁, …, η_k)`. -/
theorem degreeBaseChange_c1ProdBaseChange_cyclePullbackBaseChange {p k : ℕ} (hd : d = (p + k : ℕ))
    (hX : genericPoint X ∈ pointsOfDimension X d) (ω : Fin p → LineBundleClass X →₀ ℝ)
    (η : Fin k → LineBundleClass Y →₀ ℝ) :
    TotalChowGroup.degreeBaseChange K X ℝ
        (TotalChowGroup.c1ProdBaseChange K ℝ p (fun i ↦ X.formalToRealPicard (ω i))
          ((lof ℤ ℤ (ChowGroup X) (d - k)).baseChange ℝ
            (cyclePullbackBaseChange K f ℝ hX k fun j ↦ Y.formalToRealPicard (η j)))) =
      mixedDegreeForm K f ω η := by
  -- For line bundles this is the integral degree formula.
  have h₀ (a : Fin p → LineBundleClass X) (b : Fin k → LineBundleClass Y) :
      TotalChowGroup.degreeBaseChange K X ℝ
        (TotalChowGroup.c1ProdBaseChange K ℝ p (fun i ↦ X.formalToRealPicard (.single (a i) 1))
          ((lof ℤ ℤ (ChowGroup X) (d - k)).baseChange ℝ
            (cyclePullbackBaseChange K f ℝ hX k fun j ↦ Y.formalToRealPicard (.single (b j) 1)))) =
        mixedDegreeForm K f (fun i ↦ .single (a i) 1) fun j ↦ .single (b j) 1 := by
    simp only [LineBundleClass.formalToRealPicard_single]
    rw [cyclePullbackBaseChange_one_tmul K f ℝ hX fun j ↦ Additive.ofMul (b j),
      TotalChowGroup.c1ProdBaseChange_one_tmul K (fun i ↦ Additive.ofMul (a i)),
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      TotalChowGroup.degreeBaseChange_tmul, one_mul, lof_eq_of]
    exact degree_c1Prod_cyclePullback K f hd hX _ _
  -- Both sides are multilinear in the `ωᵢ`, and then in the `ηⱼ`.
  -- (`ev b` is evaluation at the `bⱼ`; it is linear by the pointwise definition of `+` and `•`.)
  let ev (b : Fin k → LineBundleClass Y) :
      ((Fin k → LineBundleClass Y →₀ ℝ) →ₘₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun φ := φ fun j ↦ .single (b j) 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h₁ (b : Fin k → LineBundleClass Y) :
      ((TotalChowGroup.degreeBaseChange K X ℝ ∘ₗ LinearMap.applyₗ
        ((lof ℤ ℤ (ChowGroup X) (d - k)).baseChange ℝ (cyclePullbackBaseChange K f ℝ hX k
          fun j ↦ Y.formalToRealPicard (.single (b j) 1)))).compMultilinearMap
            (TotalChowGroup.c1ProdBaseChange K ℝ p)).compLinearMap
              (fun _ ↦ X.formalToRealPicard) =
        (ev b).compMultilinearMap (mixedDegreeForm K f) :=
    Finsupp.multilinearMap_ext fun a ↦ h₀ a b
  have h₂ : ((TotalChowGroup.degreeBaseChange K X ℝ ∘ₗ
      TotalChowGroup.c1ProdBaseChange K ℝ p (fun i ↦ X.formalToRealPicard (ω i)) ∘ₗ
        (lof ℤ ℤ (ChowGroup X) (d - k)).baseChange ℝ).compMultilinearMap
          (cyclePullbackBaseChange K f ℝ hX k)).compLinearMap (fun _ ↦ Y.formalToRealPicard) =
      mixedDegreeForm K f ω :=
    Finsupp.multilinearMap_ext fun b ↦ congrArg (fun φ ↦ φ ω) (h₁ b)
  exact congrArg (fun φ ↦ φ η) h₂

end Proper

end AlgebraicGeometry.Scheme.RationalMap
