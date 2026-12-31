/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Inverse
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Mixed
import TauCeti.AlgebraicGeometry.Birational.Graph.Degree
import TauCeti.AlgebraicGeometry.Birational.Graph.Map
import TauCeti.AlgebraicGeometry.Birational.Graph.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Mixed degrees of rational maps

Let `f : X ⤏ Y` be a rational map, `X` a scheme over a field `K`, and let `π_1 : Γ_f → X` and
`π_2 : Γ_f → Y` be the projections of its graph. The *mixed degree* of `f` with respect to real
classes `ω₁, …, ω_p` on `X` and `η₁, …, η_q` on `Y` is the intersection number

`deg(f; ω₁, …, ω_p | η₁, …, η_q) = (π_1^* ω₁ ⋯ π_1^* ω_p · π_2^* η₁ ⋯ π_2^* η_q)_{Γ_f}`,

computed on `Γ_f` as a scheme over `K` through `π_1`. Real classes are given by formal combinations
of line bundles. `RationalMap.mixedDegreeForm` is this number as a multilinear form in the `ωᵢ` and
in the `ηⱼ`, and `RationalMap.mixedDegree K f ω η p q` is its value with all `ωᵢ = ω` and all
`ηⱼ = η`. For `dim X = dim Y = d` the `k`-th degree `deg_k(f; ω, η)` is
`mixedDegree K f ω η (d - k) k`: the index `k` counts the classes pulled back from the target.

## Main declarations

* `AlgebraicGeometry.Scheme.RationalMap.mixedDegreeForm` and
  `AlgebraicGeometry.Scheme.RationalMap.mixedDegree`: the definitions.
* `mixedDegreeForm_comp_equiv`: symmetry within each group; multilinearity is part of the type.
* `mixedDegreeForm_congr`, `mixedDegree_congr`: for `X` and `Y` proper over `K`, `X` reduced and
  irreducible, and `f` over `K`, the mixed degrees depend only on the classes in `Pic(X) ⊗ ℝ` and
  `Pic(Y) ⊗ ℝ`, if there are at least `dim X` of them.
* `exists_intCast_eq_mixedDegree_single`: mixed degrees with respect to line bundles are integers.
* `exists_isDominant_hom_graph_of_toRationalMap_eq_comp`: if `q_1 : W ⟶ X` is dominant and
  `q_2 = f ∘ q_1`, then `(q_1, q_2)` factors through a dominant morphism to the graph over `K`.
* `formalMixedIntersectionForm_eq_topologicalDegree_mul_mixedDegreeForm`: model independence. If
  `q_1 : W ⟶ X` is dominant of degree `e` and `q_2 = f ∘ q_1`, the number computed on `W` is `e`
  times the mixed degree.
* `mixedDegree_zero_right`, `mixedDegree_zero_left`: the boundary values `deg_0(f) = (ω^d)_X` and
  `deg_d(f) = e(f) (η^d)_Y`, for `e(f)` the topological degree.
* `mixedDegreeForm_toRationalMap`: for a morphism `g : X ⟶ Y`, the mixed degree is
  `(∏ᵢ ωᵢ · ∏ⱼ g^* ηⱼ)_X`; `mixedDegree_id_self` is the case of the identity. Here and in the next
  two items `X` is reduced and `Y` is separated.
* `mixedDegree_toRationalMap_of_baseChange_eq_smul`: if `g^* η = t ω` in `Pic(X) ⊗ ℝ`, then
  `deg(g; ω^p | η^q) = t^q (ω^{p+q})`, for `X` proper over `K` of dimension at most `p + q`.
* `mixedDegreeForm_toRationalMap_of_isEmpty_left`, `mixedDegree_toRationalMap_zero_left`: for `g`
  finite flat over `K` and `Y` irreducible and proper over `K` of dimension at most `q`,
  `deg(g; ω⁰ | η₁, …, η_q)` is the rank of `g` times `(η₁ ⋯ η_q)_Y`.
* `mixedDegreeForm_symm_toRationalMap`: inverting a birational map exchanges the two groups.

## References

* N.-B. Dang and C. Favre, *Spectral interpretations of dynamical degrees and applications*, Ann. of
  Math. 194 (2021), Section 1.3.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))]

/-- The graph of a rational map `f : X ⤏ Y` as a scheme over `K`, through its first projection. This
is not an instance. If `X` is reduced and `f` is a `K`-rational map, the second projection gives the
same structure (`AlgebraicGeometry.Scheme.RationalMap.graphFst_comp_eq_graphSnd_comp`). For
nonreduced `X` this can fail, since the graph can depend on the chosen representative of `f`. -/
abbrev graphOver (f : X ⤏ Y) : (graph f).Over (Spec (.of K)) :=
  ⟨graphFst f ≫ X ↘ Spec (.of K)⟩

/-- The **mixed degree form** of a rational map `f : X ⤏ Y`: the intersection number
`(∏ᵢ π_1^* ωᵢ · ∏ⱼ π_2^* ηⱼ)_{Γ_f}` on the graph of `f`, a scheme over `K` through `π_1`, as a
multilinear form in the real classes `ωᵢ` on `X` with values in multilinear forms in the real
classes `ηⱼ` on `Y`. -/
def mixedDegreeForm (f : X ⤏ Y) :
    (ι → LineBundleClass X →₀ ℝ) →ₘₗ[ℝ] (κ → LineBundleClass Y →₀ ℝ) →ₘₗ[ℝ] ℝ :=
  letI := graphOver K f
  formalMixedIntersectionForm K (graphFst f) (graphSnd f)

/-- The **mixed degree** `deg(f; ω^p | η^q) = (π_1^* ω^p · π_2^* η^q)_{Γ_f}` of a rational map
`f : X ⤏ Y`, with respect to `p` copies of the real class `ω` on `X` and `q` copies of the real
class `η` on `Y`. For `dim X = dim Y = d`, the `k`-th degree of `f` is the one with `p = d - k` and
`q = k`. -/
def mixedDegree (f : X ⤏ Y) (ω : LineBundleClass X →₀ ℝ) (η : LineBundleClass Y →₀ ℝ)
    (p q : ℕ) : ℝ :=
  mixedDegreeForm K f (fun _ : Fin p ↦ ω) fun _ : Fin q ↦ η

variable (f : X ⤏ Y)

theorem mixedDegree_def (ω : LineBundleClass X →₀ ℝ) (η : LineBundleClass Y →₀ ℝ) (p q : ℕ) :
    mixedDegree K f ω η p q = mixedDegreeForm K f (fun _ : Fin p ↦ ω) fun _ : Fin q ↦ η :=
  (rfl)

/-- The mixed degree form is the mixed intersection form of the two projections of the graph, for
the structure of a scheme over `K` on the graph that makes `π_1` a morphism over `K`. -/
theorem mixedDegreeForm_def [hG : (graph f).Over (Spec (.of K))]
    [(graphFst f).IsOver (Spec (.of K))] :
    mixedDegreeForm (ι := ι) (κ := κ) K f =
      formalMixedIntersectionForm K (graphFst f) (graphSnd f) := by
  -- the structure on the graph is determined by its structure morphism
  obtain rfl : hG = graphOver K f :=
    congrArg OverClass.ofHom (comp_over (graphFst f) (Spec (.of K))).symm
  rfl

/-- The mixed degree as the intersection number on the graph of one family indexed by
`Fin (p + q)`: first `p` copies of `π_1^* ω`, then `q` copies of `π_2^* η`. -/
theorem mixedDegree_eq_formalEulerIntersectionForm_append [(graph f).Over (Spec (.of K))]
    [(graphFst f).IsOver (Spec (.of K))] (ω : LineBundleClass X →₀ ℝ)
    (η : LineBundleClass Y →₀ ℝ) (p q : ℕ) :
    mixedDegree K f ω η p q =
      formalEulerIntersectionForm K
        (Fin.append (fun _ : Fin p ↦ ω.mapDomain (LineBundleClass.pullback (graphFst f)))
          fun _ : Fin q ↦ η.mapDomain (LineBundleClass.pullback (graphSnd f))) := by
  rw [mixedDegree_def, mixedDegreeForm_def, formalMixedIntersectionForm_apply,
    ← formalEulerIntersectionForm_comp_equiv K (Fin.append _ _) finSumFinEquiv]
  congr 1
  funext x
  rcases x with _ | _ <;> simp

/-- At multiples of single line bundles the mixed degree is a numerical intersection number on the
graph, times the product of the coefficients. -/
theorem mixedDegreeForm_single [(graph f).Over (Spec (.of K))]
    [(graphFst f).IsOver (Spec (.of K))] (a : ι → LineBundleClass X) (s : ι → ℝ)
    (b : κ → LineBundleClass Y) (t : κ → ℝ) :
    mixedDegreeForm K f (fun i ↦ .single (a i) (s i)) (fun j ↦ .single (b j) (t j)) =
      (∏ i, s i) * (∏ j, t j) *
        (eulerIntersectionNumber K
          (Sum.elim (fun i ↦ LineBundleClass.pullback (graphFst f) (a i))
            fun j ↦ LineBundleClass.pullback (graphSnd f) (b j)) : ℝ) := by
  rw [mixedDegreeForm_def, formalMixedIntersectionForm_single]

/-- **Integrality.** The mixed degrees with respect to line bundles are integers. -/
theorem exists_intCast_eq_mixedDegree_single (a : LineBundleClass X) (b : LineBundleClass Y)
    (p q : ℕ) : ∃ n : ℤ, mixedDegree K f (.single a 1) (.single b 1) p q = n := by
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  exact ⟨eulerIntersectionNumber K
    (Sum.elim (fun _ : Fin p ↦ LineBundleClass.pullback (graphFst f) a)
      fun _ : Fin q ↦ LineBundleClass.pullback (graphSnd f) b),
    (mixedDegreeForm_single K f (fun _ ↦ a) (fun _ ↦ 1) (fun _ ↦ b) fun _ ↦ 1).trans (by simp)⟩

/-- **Symmetry.** Reindexing the classes on `X` and those on `Y` does not change the mixed
degree. -/
theorem mixedDegreeForm_comp_equiv (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    mixedDegreeForm K f (fun i ↦ ω (e i)) (fun j ↦ η (e' j)) = mixedDegreeForm K f ω η := by
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  rw [mixedDegreeForm_def, mixedDegreeForm_def, formalMixedIntersectionForm_comp_equiv]

/-- Scaling the classes: `deg(f; (s ω)^p | (t η)^q) = s^p t^q deg(f; ω^p | η^q)`. -/
theorem mixedDegree_smul_smul (ω : LineBundleClass X →₀ ℝ) (η : LineBundleClass Y →₀ ℝ) (s t : ℝ)
    (p q : ℕ) : mixedDegree K f (s • ω) (t • η) p q = s ^ p * t ^ q * mixedDegree K f ω η p q := by
  have hω := (mixedDegreeForm (κ := Fin q) K f).map_smul_univ (fun _ : Fin p ↦ s) fun _ ↦ ω
  have hη := (mixedDegreeForm K f fun _ : Fin p ↦ ω).map_smul_univ (fun _ : Fin q ↦ t) fun _ ↦ η
  simp only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hω hη
  rw [mixedDegree_def, mixedDegree_def, hω, smul_apply, hη, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-! ### Schemes locally of finite type over the ground field -/

section LocallyOfFiniteType

variable [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

include K in
/-- The graph of a `K`-rational map between schemes locally of finite type over `K`, with reduced
source, is locally Noetherian. -/
theorem isLocallyNoetherian_graph [LocallyOfFiniteType (Y ↘ Spec (.of K))] [IsReduced X] :
    IsLocallyNoetherian (graph f) := by
  have : LocallyOfFiniteType (graphFst f) := by
    rw [← graphOverι_fst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]
    infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian (graphFst f ≫ X ↘ Spec (.of K))

/-- **Models of the graph.** Let `f : X ⤏ Y` be a `K`-rational map with `X` integral and locally of
finite type and `Y` proper over `K`. Let `q₁ : W ⟶ X` be a dominant morphism over `K` with `W`
integral, and `q₂ : W ⟶ Y` a morphism with `q₂ = f ∘ q₁` as rational maps. Then `(q₁, q₂)` factors
through a dominant morphism `W ⟶ Γ_f` over `K`. -/
theorem exists_isDominant_hom_graph_of_toRationalMap_eq_comp [IsProper (Y ↘ Spec (.of K))]
    [IsIntegral X] {W : Scheme.{u}} [W.Over (Spec (.of K))] [IsIntegral W] (q₁ : W ⟶ X)
    [IsDominant q₁] [q₁.IsOver (Spec (.of K))] (q₂ : W ⟶ Y)
    (h : q₂.toRationalMap = q₁.toRationalMap.comp f) :
    letI := graphOver K f
    ∃ e : W ⟶ graph f, e ≫ graphFst f = q₁ ∧ e ≫ graphSnd f = q₂ ∧ IsDominant e ∧
      e.IsOver (Spec (.of K)) := by
  have : Y.IsSeparated := .of_isSeparated (Y ↘ Spec (.of K))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have := isModification_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  obtain ⟨e, rfl, rfl⟩ := exists_hom_graph_of_toRationalMap_eq_comp f q₁ q₂ h
  exact ⟨e, rfl, rfl, IsModification.isDominant_of_isDominant_comp (graphFst f) e,
    homIsOver_of_comp_eq (S := Spec (.of K)) (graphFst f) (f := e ≫ graphFst f) rfl⟩

end LocallyOfFiniteType

/-! ### Proper schemes over the ground field -/

section Proper

variable [Y.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
  [IsReduced X] [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

/-- For a `K`-rational map between proper schemes over `K`, with reduced source, the graph is proper
over `K`. -/
theorem isProper_graphFst_comp_over : IsProper (graphFst f ≫ X ↘ Spec (.of K)) := by
  have := isProper_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  infer_instance

variable [IrreducibleSpace X]

/-- **The mixed degree depends only on the real classes**, for a `K`-rational map between proper
schemes over `K`, with `X` reduced and irreducible, and at least `dim X` classes. -/
theorem mixedDegreeForm_congr
    (hX : topologicalKrullDim X ≤ (Fintype.card ι + Fintype.card κ : ℕ))
    {ω ω' : ι → LineBundleClass X →₀ ℝ} {η η' : κ → LineBundleClass Y →₀ ℝ}
    (hω : ∀ i, X.formalToRealPicard (ω i) = X.formalToRealPicard (ω' i))
    (hη : ∀ j, Y.formalToRealPicard (η j) = Y.formalToRealPicard (η' j)) :
    mixedDegreeForm K f ω η = mixedDegreeForm K f ω' η' := by
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (graph f ↘ Spec (.of K)) := isProper_graphFst_comp_over K f
  rw [mixedDegreeForm_def]
  refine formalMixedIntersectionForm_congr K _ _ ?_ hω hη
  rwa [topologicalKrullDim_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

/-- `deg(f; ω^p | η^q)` depends only on the classes of `ω` and `η` in `Pic(X) ⊗ ℝ` and
`Pic(Y) ⊗ ℝ`, if `X` and `Y` are proper over `K`, `X` is reduced and irreducible, `f` is
`K`-rational and `dim X ≤ p + q`. -/
theorem mixedDegree_congr {p q : ℕ} (hX : topologicalKrullDim X ≤ (p + q : ℕ))
    {ω ω' : LineBundleClass X →₀ ℝ} {η η' : LineBundleClass Y →₀ ℝ}
    (hω : X.formalToRealPicard ω = X.formalToRealPicard ω')
    (hη : Y.formalToRealPicard η = Y.formalToRealPicard η') :
    mixedDegree K f ω η p q = mixedDegree K f ω' η' p q :=
  mixedDegreeForm_congr K f (by simpa only [Fintype.card_fin] using hX) (fun _ ↦ hω) fun _ ↦ hη

/-- The mixed degree with respect to more classes than the dimension of `X` is zero, for a
`K`-rational map between proper schemes over `K` with `X` reduced and irreducible. -/
theorem mixedDegreeForm_eq_zero_of_lt
    (hX : topologicalKrullDim X < (Fintype.card ι + Fintype.card κ : ℕ))
    (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K f ω η = 0 := by
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (graph f ↘ Spec (.of K)) := isProper_graphFst_comp_over K f
  rw [mixedDegreeForm_def]
  refine formalMixedIntersectionForm_eq_zero_of_lt K _ _ ?_ ω η
  rwa [topologicalKrullDim_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

end Proper

/-! ### Other models of the graph, and the boundary values -/

section Integral

variable [Y.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
  [IsIntegral X] [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]

/-- **Model independence.** Let `X`, `Y` and `W` be proper over `K`, `X` and `W` integral and
`f : X ⤏ Y` a `K`-rational map. Let `q₁ : W ⟶ X` be a dominant morphism over `K` and `q₂ : W ⟶ Y` a
morphism with `q₂ = f ∘ q₁` as rational maps. If `W` has dimension at most the number of classes,
`(∏ᵢ q₁^* ωᵢ · ∏ⱼ q₂^* ηⱼ)_W` is the topological degree of `q₁` times the mixed degree of `f`. In
particular every proper birational model of the graph, such as its normalization, computes the mixed
degree. If `q₁` is not generically finite its degree is `0` by convention, and both sides vanish. -/
theorem formalMixedIntersectionForm_eq_topologicalDegree_mul_mixedDegreeForm {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [IsProper (W ↘ Spec (.of K))] [IsIntegral W]
    (hW : topologicalKrullDim W ≤ (Fintype.card ι + Fintype.card κ : ℕ)) (q₁ : W ⟶ X)
    [IsDominant q₁] [q₁.IsOver (Spec (.of K))] (q₂ : W ⟶ Y)
    (h : q₂.toRationalMap = q₁.toRationalMap.comp f) (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm K q₁ q₂ ω η =
      q₁.toRationalMap.topologicalDegree * mixedDegreeForm K f ω η := by
  have : Y.IsSeparated := .of_isSeparated (Y ↘ Spec (.of K))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (graph f ↘ Spec (.of K)) := isProper_graphFst_comp_over K f
  -- `(q₁, q₂)` factors through a dominant morphism to the graph, of the same degree as `q₁`
  obtain ⟨e, rfl, rfl, _, _⟩ := exists_isDominant_hom_graph_of_toRationalMap_eq_comp K f q₁ q₂ h
  rw [mixedDegreeForm_def, formalMixedIntersectionForm_comp_eq_topologicalDegree_mul K _ _ e hW,
    Hom.topologicalDegree_comp, topologicalDegree_graphFst, mul_one]

/-- Without classes on `Y`, the mixed degree is the intersection number `(∏ᵢ ωᵢ)_X`, if there are at
least `dim X` classes. -/
theorem mixedDegreeForm_of_isEmpty_right [IsEmpty κ]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K f ω η = formalEulerIntersectionForm K ω := by
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (graph f ↘ Spec (.of K)) := isProper_graphFst_comp_over K f
  rw [mixedDegreeForm_def, formalMixedIntersectionForm_of_isEmpty_right,
    formalEulerIntersectionForm_mapDomain_pullback_eq_topologicalDegree_mul K (graphFst f)
      (by rwa [topologicalKrullDim_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]),
    topologicalDegree_graphFst, Nat.cast_one, one_mul]

/-- Without classes on `X`, the mixed degree of a dominant rational map `f` is the topological
degree of `f` times the intersection number `(∏ⱼ ηⱼ)_Y`, if there are at least `dim X` classes. -/
theorem mixedDegreeForm_of_isEmpty_left [IsIntegral Y] [f.IsDominant] [IsEmpty ι]
    (hX : topologicalKrullDim X ≤ Fintype.card κ) (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K f ω η = f.topologicalDegree * formalEulerIntersectionForm K η := by
  let := graphOver K f
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : (graphSnd f).IsOver (Spec (.of K)) :=
    ⟨(graphFst_comp_eq_graphSnd_comp f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).symm⟩
  have : IsProper (graph f ↘ Spec (.of K)) := isProper_graphFst_comp_over K f
  rw [mixedDegreeForm_def, formalMixedIntersectionForm_of_isEmpty_left,
    formalEulerIntersectionForm_mapDomain_pullback_eq_topologicalDegree_mul K (graphSnd f)
      (by rwa [topologicalKrullDim_graph f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]),
    topologicalDegree_graphSnd]

/-- **The lower boundary value**: `deg(f; ω^d | η⁰) = (ω^d)_X` for `dim X ≤ d`. -/
theorem mixedDegree_zero_right {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    (ω : LineBundleClass X →₀ ℝ) (η : LineBundleClass Y →₀ ℝ) :
    mixedDegree K f ω η d 0 = formalEulerIntersectionForm K fun _ : Fin d ↦ ω :=
  mixedDegreeForm_of_isEmpty_right K f (by rwa [Fintype.card_fin]) _ _

/-- **The upper boundary value**: `deg(f; ω⁰ | η^d) = e(f) (η^d)_Y` for a dominant rational map `f`
of topological degree `e(f)` and `dim X ≤ d`. -/
theorem mixedDegree_zero_left [IsIntegral Y] [f.IsDominant] {d : ℕ}
    (hX : topologicalKrullDim X ≤ d) (ω : LineBundleClass X →₀ ℝ) (η : LineBundleClass Y →₀ ℝ) :
    mixedDegree K f ω η 0 d =
      f.topologicalDegree * formalEulerIntersectionForm K fun _ : Fin d ↦ η :=
  mixedDegreeForm_of_isEmpty_left K f (by rwa [Fintype.card_fin]) _ _

end Integral

/-! ### Morphisms -/

section Morphism

variable [IsReduced X]

/-- **The mixed degree of a morphism** `g : X ⟶ Y`, for `X` reduced and `Y` separated, is
`(∏ᵢ ωᵢ · ∏ⱼ g^* ηⱼ)_X`: the first projection of the graph is an isomorphism, and the second is `g`
after it. -/
theorem mixedDegreeForm_toRationalMap [Y.IsSeparated] (g : X ⟶ Y)
    (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K g.toRationalMap ω η =
      formalEulerIntersectionForm K
        (Sum.elim ω fun j ↦ (η j).mapDomain (LineBundleClass.pullback g)) := by
  let := graphOver K g.toRationalMap
  have : (graphFst g.toRationalMap).IsOver (Spec (.of K)) := ⟨rfl⟩
  rw [mixedDegreeForm_def, Hom.graphSnd_toRationalMap,
    formalMixedIntersectionForm_comp_right_of_isIso]

/-- `deg(g; ω^p | η^q) = (ω^p · (g^* η)^q)_X` for a morphism `g : X ⟶ Y`, with `X` reduced and `Y`
separated. -/
theorem mixedDegree_toRationalMap [Y.IsSeparated] (g : X ⟶ Y) (ω : LineBundleClass X →₀ ℝ)
    (η : LineBundleClass Y →₀ ℝ) (p q : ℕ) :
    mixedDegree K g.toRationalMap ω η p q =
      formalEulerIntersectionForm K (Sum.elim (fun _ : Fin p ↦ ω)
        fun _ : Fin q ↦ η.mapDomain (LineBundleClass.pullback g)) :=
  mixedDegreeForm_toRationalMap K g _ _

/-- **The mixed degree of the identity** of a reduced separated scheme `X` is
`(∏ᵢ ωᵢ · ∏ⱼ ηⱼ)_X`. -/
theorem mixedDegreeForm_id [X.IsSeparated] (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass X →₀ ℝ) :
    mixedDegreeForm K (RationalMap.id X) ω η = formalEulerIntersectionForm K (Sum.elim ω η) := by
  -- `RationalMap.id X` is by definition the rational map of `𝟙 X`
  refine (mixedDegreeForm_toRationalMap K (𝟙 X) ω η).trans ?_
  simp only [mapDomain_pullback_id]

/-- `deg(id; ω^p | ω^q) = (ω^d)_X` for `p + q = d`, if `X` is reduced and separated. -/
theorem mixedDegree_id_self [X.IsSeparated] {p q d : ℕ} (h : p + q = d)
    (ω : LineBundleClass X →₀ ℝ) :
    mixedDegree K (RationalMap.id X) ω ω p q =
      formalEulerIntersectionForm K fun _ : Fin d ↦ ω := by
  rw [mixedDegree_def, mixedDegreeForm_id, formalEulerIntersectionForm_sumElim_const K h]

/-- **Morphisms scaling a real class.** Let `X` be reduced and proper over `K` of dimension at most
`d = p + q`, `Y` separated and `g : X ⟶ Y` a morphism with `g^* η = t ω` in `Pic(X) ⊗ ℝ`. Then
`deg(g; ω^p | η^q) = t^q (ω^d)_X`. -/
theorem mixedDegree_toRationalMap_of_baseChange_eq_smul [IsProper (X ↘ Spec (.of K))]
    [Y.IsSeparated] {p q d : ℕ} (hX : topologicalKrullDim X ≤ d) (h : p + q = d) (g : X ⟶ Y)
    {ω : LineBundleClass X →₀ ℝ} {η : LineBundleClass Y →₀ ℝ} {t : ℝ}
    (hη : g.picardPullbackLinearMap.baseChange ℝ (Y.formalToRealPicard η) =
      t • X.formalToRealPicard ω) :
    mixedDegree K g.toRationalMap ω η p q =
      t ^ q * formalEulerIntersectionForm K fun _ : Fin d ↦ ω := by
  have hd : topologicalKrullDim X ≤ Fintype.card (Fin p ⊕ Fin q) := by
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, h]
  -- the last `q` arguments have the classes of `t • ω`, and `t` comes out by multilinearity
  let c : Fin p ⊕ Fin q → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ t
  have hc : ∏ x, c x = t ^ q := by simp [c, Fintype.prod_sum_type]
  rw [mixedDegree_toRationalMap, formalEulerIntersectionForm_eq_of_formalToRealPicard_eq K hd
      (η := fun x ↦ c x • Sum.elim (fun _ : Fin p ↦ ω) (fun _ : Fin q ↦ ω) x) ?_,
    MultilinearMap.map_smul_univ, formalEulerIntersectionForm_sumElim_const K h]
  · simp only [RingHom.id_apply, hc, smul_eq_mul]
  · rintro (i | j)
    · simp [c]
    · simp only [Sum.elim_inr, Scheme.Hom.formalToRealPicard_mapDomain_pullback, hη, map_smul, c]

/-- Let `X` be reduced and proper over `K` of dimension at most `d = p + q`, `Y` separated and
`g : X ⟶ Y` a morphism with `g^* M = L^n` for line-bundle classes `L` on `X` and `M` on `Y` and an
integer `n`. Then `deg(g; L^p | M^q) = n^q (L^d)_X`. -/
theorem mixedDegree_toRationalMap_single_of_pullback_eq_zpow [IsProper (X ↘ Spec (.of K))]
    [Y.IsSeparated] {p q d : ℕ} (hX : topologicalKrullDim X ≤ d) (h : p + q = d) (g : X ⟶ Y)
    {a : LineBundleClass X} {b : LineBundleClass Y} {n : ℤ}
    (hb : LineBundleClass.pullback g b = a ^ n) :
    mixedDegree K g.toRationalMap (.single a 1) (.single b 1) p q =
      (n : ℝ) ^ q * (eulerIntersectionNumber K fun _ : Fin d ↦ a) := by
  rw [mixedDegree_toRationalMap_of_baseChange_eq_smul K hX h g
      (baseChange_picardPullbackLinearMap_formalToRealPicard_single_of_pullback_eq_zpow hb),
    formalEulerIntersectionForm_single]
  simp

/-- Without classes on `X`, the mixed degree of a finite flat morphism `g : X ⟶ Y` over `K` is the
rank of `g`, at any point, times the intersection number `(∏ⱼ ηⱼ)_Y`, for `X` reduced, `Y`
irreducible and proper over `K`, and at least `dim Y` classes. -/
theorem mixedDegreeForm_toRationalMap_of_isEmpty_left [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [IrreducibleSpace Y] [IsEmpty ι]
    (hY : topologicalKrullDim Y ≤ Fintype.card κ) (g : X ⟶ Y) [IsFinite g] [Flat g]
    [g.IsOver (Spec (.of K))] (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ)
    (y : Y) :
    mixedDegreeForm K g.toRationalMap ω η = g.finrank y * formalEulerIntersectionForm K η := by
  have : Y.IsSeparated := .of_isSeparated (Y ↘ Spec (.of K))
  rw [mixedDegreeForm_toRationalMap,
    ← formalEulerIntersectionForm_mapDomain_pullback_eq_finrank_mul K hY g η y,
    ← formalEulerIntersectionForm_comp_equiv K _ (Equiv.emptySum ι κ).symm]
  simp

/-- **The top degree of a finite flat morphism** `g : X ⟶ Y` over `K`, for `X` reduced and `Y`
irreducible and proper over `K` of dimension at most `q`: `deg(g; ω⁰ | η^q)` is the rank of `g`, at
any point, times `(η^q)_Y`. -/
theorem mixedDegree_toRationalMap_zero_left [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    [IrreducibleSpace Y] {q : ℕ} (hY : topologicalKrullDim Y ≤ q) (g : X ⟶ Y) [IsFinite g] [Flat g]
    [g.IsOver (Spec (.of K))] (ω : LineBundleClass X →₀ ℝ) (η : LineBundleClass Y →₀ ℝ) (y : Y) :
    mixedDegree K g.toRationalMap ω η 0 q =
      g.finrank y * formalEulerIntersectionForm K fun _ : Fin q ↦ η :=
  mixedDegreeForm_toRationalMap_of_isEmpty_left K (by rwa [Fintype.card_fin]) g _ _ y

end Morphism

/-! ### Inverses -/

section Inverse

variable [Y.Over (Spec (.of K))] [IsReduced X]

open Limits in
/-- If the exchange of factors maps the graph of the `K`-rational map `f : X ⤏ Y` onto the graph of
`g : Y ⤏ X`, the mixed degrees of `g` are those of `f` with the two groups of classes exchanged. -/
theorem mixedDegreeForm_eq_of_ker_eq {f : X ⤏ Y} {g : Y ⤏ X}
    [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]
    (hk : (graphLift f ≫ (pullbackSymmetry _ _).hom).ker = (graphLift g).ker)
    (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K g η ω = mixedDegreeForm K f ω η := by
  let := graphOver K f
  let := graphOver K g
  have : (graphFst f).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : (graphFst g).IsOver (Spec (.of K)) := ⟨rfl⟩
  have : (graphSnd f).IsOver (Spec (.of K)) :=
    ⟨(graphFst_comp_eq_graphSnd_comp f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).symm⟩
  have : (graphSwapIso hk).hom.IsOver (Spec (.of K)) :=
    homIsOver_of_comp_eq (S := Spec (.of K)) (graphFst g) (graphSwapIso_hom_graphFst hk)
  rw [mixedDegreeForm_def K g, mixedDegreeForm_def K f,
    ← formalMixedIntersectionForm_comp_of_isIso K (graphFst g) (graphSnd g) (graphSwapIso hk).hom,
    graphSwapIso_hom_graphFst, graphSwapIso_hom_graphSnd, formalMixedIntersectionForm_swap]

/-- **The mixed degrees of the inverse of a birational map.** For a partial isomorphism `φ` over `K`
of reduced schemes, the mixed degrees of `φ⁻¹` are those of `φ` with the two groups of classes
exchanged. -/
theorem mixedDegreeForm_symm_toRationalMap [IsReduced Y] (φ : X.PartialIso Y)
    (hφ : φ.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    mixedDegreeForm K φ.symm.toRationalMap η ω = mixedDegreeForm K φ.toRationalMap ω η :=
  have := hφ.toRationalMap
  mixedDegreeForm_eq_of_ker_eq K φ.ker_graphLift_comp_pullbackSymmetry_hom ω η

/-- `deg(φ⁻¹; η^q | ω^p) = deg(φ; ω^p | η^q)` for a partial isomorphism `φ` over `K` of reduced
schemes. In dimension `d` this is `deg_{d-k}(φ⁻¹) = deg_k(φ)`. -/
theorem mixedDegree_symm_toRationalMap [IsReduced Y] (φ : X.PartialIso Y)
    (hφ : φ.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) (ω : LineBundleClass X →₀ ℝ)
    (η : LineBundleClass Y →₀ ℝ) (p q : ℕ) :
    mixedDegree K φ.symm.toRationalMap η ω q p = mixedDegree K φ.toRationalMap ω η p q :=
  mixedDegreeForm_symm_toRationalMap K φ hφ _ _

end Inverse

end AlgebraicGeometry.Scheme.RationalMap
