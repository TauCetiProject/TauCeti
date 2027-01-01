/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.AsymptoticMorphism.Basic
public import TauCeti.Topology.ContinuousMap.Star
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.Path

/-!
# Homotopy of asymptotic morphisms

A homotopy between asymptotic morphisms `φ` and `ψ` from `A` to `B` is an asymptotic morphism from
`A` to `C([0, 1], B)` restricting to `φ` at `0` and to `ψ` at `1`, so the defects are uniform in
the homotopy parameter. Homotopy is an equivalence relation, asymptotically equivalent morphisms
are homotopic, and reparametrizing an asymptotic morphism does not change its homotopy class.

## Main declarations

* `TauCeti.AsymptoticMorphism.Homotopic`: homotopy of asymptotic morphisms.
* `TauCeti.AsymptoticMorphism.Equivalent.homotopic`: equivalent morphisms are homotopic.
* `TauCeti.AsymptoticMorphism.reparam` and `TauCeti.AsymptoticMorphism.homotopic_reparam`:
  invariance under reparametrization.
* `TauCeti.AsymptoticMorphism.HomotopyClasses`: the set of homotopy classes.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, §25.1.
-/

public section

open Filter Topology ContinuousMap
open scoped CStarAlgebra unitInterval

namespace TauCeti.AsymptoticMorphism

variable {A B C A' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A']

/-- Homotopy of asymptotic morphisms: there is an asymptotic morphism into `C(I, B)` restricting
to `φ` at `0` and to `ψ` at `1`. -/
def Homotopic (φ ψ : AsymptoticMorphism A B) : Prop :=
  ∃ Φ : AsymptoticMorphism A C(I, B), (∀ t a, Φ t a 0 = φ t a) ∧ ∀ t a, Φ t a 1 = ψ t a

theorem homotopic_def {φ ψ : AsymptoticMorphism A B} : φ.Homotopic ψ ↔
    ∃ Φ : AsymptoticMorphism A C(I, B), (∀ t a, Φ t a 0 = φ t a) ∧ ∀ t a, Φ t a 1 = ψ t a :=
  Iff.rfl

variable {φ ψ χ : AsymptoticMorphism A B}

/-- Asymptotically equivalent morphisms are homotopic, by the straight line between them. -/
theorem Equivalent.homotopic (h : φ.Equivalent ψ) : φ.Homotopic ψ := by
  let f (t : Set.Ici (1 : ℝ)) (a : A) : C(I, B) :=
    ⟨fun s ↦ φ t a + (s : ℝ) • (ψ t a - φ t a), by fun_prop⟩
  have hf (a : A) : Continuous fun t ↦ f t a := by
    have hφ := φ.continuous a
    have hψ := ψ.continuous a
    exact (ContinuousMap.curry ⟨fun p : Set.Ici (1 : ℝ) × I ↦
      φ p.1 a + (p.2 : ℝ) • (ψ p.1 a - φ p.1 a), by fun_prop⟩).continuous
  have hsub (a : A) : Tendsto (fun t ↦ f t a -
      φ.postcomp (constNonUnitalStarAlgHom ℂ I B) t a) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_)
      (by simpa using ((equivalent_def _ _).1 h.symm a).norm)
    simp only [f, postcomp_apply, constNonUnitalStarAlgHom_apply, sub_apply,
      ContinuousMap.coe_mk, ContinuousMap.const_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg s.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.property.2
  exact ⟨(φ.postcomp (constNonUnitalStarAlgHom ℂ I B)).ofTendstoSub f hf hsub,
    fun t a ↦ by simp [f], fun t a ↦ by simp [f]⟩

@[refl]
protected theorem Homotopic.refl (φ : AsymptoticMorphism A B) : φ.Homotopic φ :=
  (Equivalent.refl φ).homotopic

@[symm]
protected theorem Homotopic.symm (h : φ.Homotopic ψ) : ψ.Homotopic φ := by
  obtain ⟨Φ, h0, h1⟩ := h
  let rev : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  exact ⟨Φ.postcomp (compNonUnitalStarAlgHom' ℂ B rev), fun t a ↦ by simp [rev, h1],
    fun t a ↦ by simp [rev, h0]⟩

/-- A family in `C(X, B)` whose value at each point is a value of one of two families tending to
`0`, tends to `0`. -/
private theorem tendsto_zero_of_forall_apply_eq_or {ι X Y Z E : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]
    [SeminormedAddCommGroup E] {l : Filter ι} {F : ι → C(X, E)} {G : ι → C(Y, E)}
    {H : ι → C(Z, E)} (h : ∀ x, (∃ y, ∀ i, F i x = G i y) ∨ ∃ z, ∀ i, F i x = H i z)
    (hG : Tendsto G l (𝓝 0)) (hH : Tendsto H l (𝓝 0)) : Tendsto F l (𝓝 0) := by
  refine squeeze_zero_norm (a := fun i ↦ ‖G i‖ + ‖H i‖) (fun i ↦ ?_)
    (by simpa using hG.norm.add hH.norm)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rcases h x with ⟨y, hy⟩ | ⟨z, hz⟩
  · rw [hy]
    exact ((G i).norm_coe_le_norm y).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [hz]
    exact ((H i).norm_coe_le_norm z).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Concatenation of two homotopies which agree at the matching endpoints. -/
private theorem exists_concat (Φ Ψ : AsymptoticMorphism A C(I, B))
    (h : ∀ t a, Φ t a 1 = Ψ t a 0) : ∃ Θ : AsymptoticMorphism A C(I, B),
      (∀ t a, Θ t a 0 = Φ t a 0) ∧ ∀ t a, Θ t a 1 = Ψ t a 1 := by
  let γ (a : A) (t : Set.Ici (1 : ℝ)) : Path (Φ t a 0) (Φ t a 1) := ⟨Φ t a, rfl, rfl⟩
  let δ (a : A) (t : Set.Ici (1 : ℝ)) : Path (Φ t a 1) (Ψ t a 1) := ⟨Ψ t a, (h t a).symm, rfl⟩
  let θ (t : Set.Ici (1 : ℝ)) (a : A) : C(I, B) := ((γ a t).trans (δ a t)).toContinuousMap
  have hθ (a : A) : Continuous fun t ↦ θ t a :=
    ContinuousMap.continuous_of_continuous_uncurry _ <| Path.trans_continuous_family (γ a)
      (continuous_eval.comp ((Φ.continuous a).prodMap continuous_id)) (δ a)
      (continuous_eval.comp ((Ψ.continuous a).prodMap continuous_id))
  have key (s : I) : (∃ y, ∀ t a, θ t a s = Φ t a y) ∨ ∃ z, ∀ t a, θ t a s = Ψ t a z := by
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · refine .inl ⟨⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩,
        fun t a ↦ ?_⟩
      exact ((γ a t).trans_apply (δ a t) s).trans (dite_eq_left hs)
    · have h2 : 2 * (s : ℝ) - 1 ∈ I :=
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩
      refine .inr ⟨⟨_, h2⟩, fun t a ↦ ?_⟩
      exact ((γ a t).trans_apply (δ a t) s).trans (dite_eq_right hs)
  refine ⟨⟨θ, hθ, fun a b ↦ ?_, fun z a ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩,
    fun t a ↦ ((γ a t).trans (δ a t)).source, fun t a ↦ ((γ a t).trans (δ a t)).target⟩
  · refine tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_) (Φ.tendsto_add a b)
      (Ψ.tendsto_add a b)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩
  · refine tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_) (Φ.tendsto_smul z a)
      (Ψ.tendsto_smul z a)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩
  · refine tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_) (Φ.tendsto_mul a b)
      (Ψ.tendsto_mul a b)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩
  · refine tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_) (Φ.tendsto_star a)
      (Ψ.tendsto_star a)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩

@[trans]
protected theorem Homotopic.trans (h : φ.Homotopic ψ) (h' : ψ.Homotopic χ) : φ.Homotopic χ := by
  obtain ⟨Φ, h0, h1⟩ := h
  obtain ⟨Ψ, k0, k1⟩ := h'
  obtain ⟨Θ, e0, e1⟩ := exists_concat Φ Ψ fun t a ↦ (h1 t a).trans (k0 t a).symm
  exact ⟨Θ, fun t a ↦ (e0 t a).trans (h0 t a), fun t a ↦ (e1 t a).trans (k1 t a)⟩

theorem Homotopic.postcomp (h : φ.Homotopic ψ) (g : B →⋆ₙₐ[ℂ] C) :
    (φ.postcomp g).Homotopic (ψ.postcomp g) := by
  obtain ⟨Φ, h0, h1⟩ := h
  exact ⟨Φ.postcomp (compNonUnitalStarAlgHom I g (map_continuous g)),
    fun t a ↦ by simp [h0], fun t a ↦ by simp [h1]⟩

theorem Homotopic.precomp (h : φ.Homotopic ψ) (g : A' →⋆ₙₐ[ℂ] A) :
    (φ.precomp g).Homotopic (ψ.precomp g) := by
  obtain ⟨Φ, h0, h1⟩ := h
  exact ⟨Φ.precomp g, fun t a ↦ by simp [h0], fun t a ↦ by simp [h1]⟩

/-- Reparametrization of an asymptotic morphism along `r` tending to infinity. -/
def reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) : AsymptoticMorphism A B where
  toFun t a := φ (r t) a
  continuous_toFun a := (φ.continuous a).comp r.continuous
  tendsto_add_toFun a b := (φ.tendsto_add a b).comp hr
  tendsto_smul_toFun z a := (φ.tendsto_smul z a).comp hr
  tendsto_mul_toFun a b := (φ.tendsto_mul a b).comp hr
  tendsto_star_toFun a := (φ.tendsto_star a).comp hr

@[simp]
theorem reparam_apply (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) (t : Set.Ici (1 : ℝ)) (a : A) :
    φ.reparam r hr t a = φ (r t) a := (rfl)

/-- A family in `C(X, E)` obtained from a function tending to `0` by evaluating at times which go
to infinity uniformly in `X`, tends to `0`. -/
private theorem tendsto_zero_of_forall_apply_eq_comp {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup E] {d : Set.Ici (1 : ℝ) → E}
    {τ : Set.Ici (1 : ℝ) → X → Set.Ici (1 : ℝ)} (hτ : ∀ T, ∀ᶠ t in atTop, ∀ x, T ≤ τ t x)
    {F : Set.Ici (1 : ℝ) → C(X, E)} (hF : ∀ t x, F t x = d (τ t x))
    (hd : Tendsto d atTop (𝓝 0)) : Tendsto F atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hd (ε / 2) (half_pos hε))
  simp only [dist_zero_right] at hT ⊢
  filter_upwards [hτ T] with t ht
  refine ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
  rw [hF]
  exact (hT _ (ht x)).le

/-- Reparametrizing does not change the homotopy class (Blackadar, Proposition 25.1.5). -/
theorem homotopic_reparam (φ : AsymptoticMorphism A B)
    (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ))) (hr : Tendsto r atTop atTop) :
    φ.Homotopic (φ.reparam r hr) := by
  let τ : C(Set.Ici (1 : ℝ) × I, Set.Ici (1 : ℝ)) :=
    ⟨fun p ↦ ⟨(1 - (p.2 : ℝ)) * p.1 + p.2 * r p.1, by
      have h1 : (1 : ℝ) ≤ p.1 := p.1.property
      have h2 : (1 : ℝ) ≤ r p.1 := (r p.1).property
      exact Set.mem_Ici.2 (by nlinarith [p.2.property.1, p.2.property.2])⟩, by fun_prop⟩
  have hτ (T : Set.Ici (1 : ℝ)) : ∀ᶠ t in atTop, ∀ s : I, T ≤ τ (t, s) := by
    filter_upwards [eventually_ge_atTop T, hr.eventually_ge_atTop T] with t h1 h2 s
    have h1' : (T : ℝ) ≤ t := h1
    have h2' : (T : ℝ) ≤ r t := h2
    change (T : ℝ) ≤ (1 - (s : ℝ)) * t + s * r t
    nlinarith [s.property.1, s.property.2]
  let F (a : A) : C(Set.Ici (1 : ℝ) × I, B) :=
    ⟨fun p ↦ φ (τ p) a, (φ.continuous a).comp τ.continuous⟩
  have hF {d : Set.Ici (1 : ℝ) → B} {G : Set.Ici (1 : ℝ) → C(I, B)}
      (hG : ∀ t s, G t s = d (τ (t, s))) (hd : Tendsto d atTop (𝓝 0)) : Tendsto G atTop (𝓝 0) :=
    tendsto_zero_of_forall_apply_eq_comp hτ hG hd
  refine ⟨⟨fun t a ↦ (F a).curry t, fun a ↦ (F a).curry.continuous,
    fun a b ↦ hF (fun _ _ ↦ rfl) (φ.tendsto_add a b),
    fun z a ↦ hF (fun _ _ ↦ rfl) (φ.tendsto_smul z a),
    fun a b ↦ hF (fun _ _ ↦ rfl) (φ.tendsto_mul a b),
    fun a ↦ hF (fun _ _ ↦ rfl) (φ.tendsto_star a)⟩, fun t a ↦ ?_, fun t a ↦ ?_⟩
  · exact congrArg (φ · a) (Subtype.ext (by simp [τ]))
  · exact congrArg (φ · a) (Subtype.ext (by simp [τ]))

variable (A B) in
/-- The setoid of homotopy of asymptotic morphisms. -/
def homotopySetoid : Setoid (AsymptoticMorphism A B) where
  r := Homotopic
  iseqv := ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

@[simp]
theorem homotopySetoid_r : homotopySetoid A B φ ψ ↔ φ.Homotopic ψ := Iff.rfl

variable (A B) in
/-- Homotopy classes of asymptotic morphisms. -/
abbrev HomotopyClasses : Type _ := Quotient (homotopySetoid A B)

@[simp]
theorem mk_reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) :
    (Quotient.mk _ (φ.reparam r hr) : HomotopyClasses A B) = Quotient.mk _ φ :=
  Quotient.sound (φ.homotopic_reparam r hr).symm

end TauCeti.AsymptoticMorphism
