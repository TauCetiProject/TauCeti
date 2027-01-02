/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.AsymptoticMorphism.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.Basic
public import TauCeti.Topology.ContinuousMap.Star
import TauCeti.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Segment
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
      simp only [θ, Path.coe_toContinuousMap, Path.trans_apply, dite_eq_left hs]
      simp [γ]
    · have h2 : 2 * (s : ℝ) - 1 ∈ I :=
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩
      refine .inr ⟨⟨_, h2⟩, fun t a ↦ ?_⟩
      simp only [θ, Path.coe_toContinuousMap, Path.trans_apply, dite_eq_right hs]
      simp [δ]
  refine ⟨⟨θ, hθ, fun a b ↦ ?_, fun z a ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩,
    fun t a ↦ by simp [θ], fun t a ↦ by simp [θ]⟩
  · refine ContinuousMap.tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_)
      (Φ.tendsto_add a b) (Ψ.tendsto_add a b)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩
  · refine ContinuousMap.tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_)
      (Φ.tendsto_smul z a) (Ψ.tendsto_smul z a)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩
  · refine ContinuousMap.tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_)
      (Φ.tendsto_mul a b) (Ψ.tendsto_mul a b)
    all_goals exact fun ⟨y, hy⟩ ↦ ⟨y, fun t ↦ by simp [hy]⟩
  · refine ContinuousMap.tendsto_zero_of_forall_apply_eq_or (fun s ↦ (key s).imp ?_ ?_)
      (Φ.tendsto_star a) (Ψ.tendsto_star a)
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

/-- Homotopic `⋆`-homomorphisms give homotopic asymptotic morphisms. -/
theorem _root_.NonUnitalStarAlgHom.Homotopic.toAsymptoticMorphism {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : φ₀.Homotopic φ₁) :
    φ₀.toAsymptoticMorphism.Homotopic φ₁.toAsymptoticMorphism := by
  obtain ⟨H⟩ := h
  exact ⟨H.toHom.toAsymptoticMorphism, fun _ a ↦ by simp, fun _ a ↦ by simp⟩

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

@[simp]
theorem reparam_id (φ : AsymptoticMorphism A B) :
    φ.reparam (ContinuousMap.id _) (by simpa only [ContinuousMap.coe_id] using tendsto_id) =
      φ := by
  ext
  simp

theorem reparam_reparam (φ : AsymptoticMorphism A B)
    (r r' : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ))) (hr : Tendsto r atTop atTop)
    (hr' : Tendsto r' atTop atTop) :
    (φ.reparam r hr).reparam r' hr' =
      φ.reparam (r.comp r') (by simpa only [ContinuousMap.coe_comp] using hr.comp hr') := by
  ext
  simp

theorem postcomp_reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) (g : B →⋆ₙₐ[ℂ] C) :
    (φ.reparam r hr).postcomp g = (φ.postcomp g).reparam r hr := by
  ext
  simp

theorem precomp_reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) (g : A' →⋆ₙₐ[ℂ] A) :
    (φ.reparam r hr).precomp g = (φ.precomp g).reparam r hr := by
  ext
  simp

/-- Reparametrizing does not change the homotopy class (Blackadar, Proposition 25.1.5). -/
theorem homotopic_reparam (φ : AsymptoticMorphism A B)
    (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ))) (hr : Tendsto r atTop atTop) :
    φ.Homotopic (φ.reparam r hr) := by
  let τ : C(Set.Ici (1 : ℝ) × I, Set.Ici (1 : ℝ)) :=
    ⟨fun p ↦ ⟨AffineMap.lineMap (p.1 : ℝ) (r p.1 : ℝ) (p.2 : ℝ),
      (convex_Ici 1).lineMap_mem p.1.property (r p.1).property p.2.property⟩, by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop⟩
  have hτ : Tendsto (Function.uncurry fun t s ↦ τ (t, s)) (atTop ×ˢ ⊤) atTop := by
    refine tendsto_atTop.2 fun T ↦ mem_prod_top.2 ?_
    filter_upwards [eventually_ge_atTop T, hr.eventually_ge_atTop T] with t h1 h2 s
    rw [← Subtype.coe_le_coe] at h1 h2 ⊢
    exact (convex_Ici (T : ℝ)).lineMap_mem h1 h2 s.property
  let F (a : A) : C(Set.Ici (1 : ℝ) × I, B) :=
    ⟨fun p ↦ φ (τ p) a, (φ.continuous a).comp τ.continuous⟩
  have hF {d : Set.Ici (1 : ℝ) → B} {G : Set.Ici (1 : ℝ) → C(I, B)}
      (hG : ∀ t s, G t s = d (τ (t, s))) (hd : Tendsto d atTop (𝓝 0)) : Tendsto G atTop (𝓝 0) :=
    ContinuousMap.tendsto_const_of_forall_apply_eq_comp hτ hG hd
  refine ⟨⟨fun t a ↦ (F a).curry t, fun a ↦ (F a).curry.continuous,
    fun a b ↦ hF (fun _ _ ↦ by simp [F]) (φ.tendsto_add a b),
    fun z a ↦ hF (fun _ _ ↦ by simp [F]) (φ.tendsto_smul z a),
    fun a b ↦ hF (fun _ _ ↦ by simp [F]) (φ.tendsto_mul a b),
    fun a ↦ hF (fun _ _ ↦ by simp [F]) (φ.tendsto_star a)⟩, fun t a ↦ ?_, fun t a ↦ ?_⟩
  · have h0 : τ (t, 0) = t := Subtype.ext (by simp [τ])
    simp [F, h0]
  · have h1 : τ (t, 1) = r t := Subtype.ext (by simp [τ])
    simp [F, h1]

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
