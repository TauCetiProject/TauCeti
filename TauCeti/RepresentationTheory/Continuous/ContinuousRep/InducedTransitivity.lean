/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# Transitivity of continuous induction

Let `K ≤ H` be subgroups of a locally compact group `Γ`, with `H` locally compact, and `σ` a
continuous representation of `K` on `U`. Inducing `σ` first to `H` (along `K` viewed as a subgroup
of `H`, `K.subgroupOf H`) and then to `Γ` gives the representation induced from `K` to `Γ` directly:

`Ind_H^Γ Ind_K^H σ ≅ Ind_K^Γ σ`

as continuous representations, ArithmeticGaloisRepresentations §1.3 *transitivity*. A vector of
the left side is a continuous `F : Γ → C(H, U)` with `F (h * x) = F x (· * h)` and
`F x (k * h) = σ k (F x h)`; the isomorphism sends it to `x ↦ F x 1`, with inverse
`f ↦ (x ↦ (h ↦ f (h * x)))`. Both maps are continuous for the compact-open topologies because
evaluation `C(Γ, -) × Γ → -` is continuous for locally compact `Γ`.

## Main definitions

* `TauCeti.ContinuousRep.subgroupOfHom`: the identification of `K.subgroupOf H` with `K`, as a
  continuous homomorphism.
* `TauCeti.ContinuousRep.indIndIso`: transitivity `Ind_H^Γ Ind_K^H σ ≅ Ind_K^Γ σ`.

## Main results

* `TauCeti.ContinuousRep.indIndIso_apply_apply`: the isomorphism is `F ↦ (x ↦ F x 1)`.
* `TauCeti.ContinuousRep.indIndIso_symm_apply_apply_apply`: its inverse is
  `f ↦ (x ↦ (h ↦ f (h * x)))`.
-/

public section

namespace TauCeti

namespace ContinuousRep

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {K H : Subgroup Γ}

/-- The subgroup `K.subgroupOf H` of `H` is `K`, for `K ≤ H`, as a continuous isomorphism onto
`K`, used to restrict representations of `K` to `K.subgroupOf H`. -/
def subgroupOfHom (hKH : K ≤ H) : K.subgroupOf H →ₜ* K where
  toMonoidHom := (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_subgroupOfHom_apply (hKH : K ≤ H) (k : K.subgroupOf H) :
    (subgroupOfHom hKH k : Γ) = (k : H) :=
  (rfl)

variable [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [LocallyCompactSpace H]
  {A U : Type*} [Ring A] [TopologicalSpace A] [AddCommGroup U] [Module A U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul A U]

/-- The vector `h ↦ f (h * x)` of `Ind_K^H σ` attached to `f ∈ Ind_K^Γ σ` and `x : Γ`. -/
private def indIndInv (hKH : K ≤ H) (σ : ContinuousRep K A U) (f : indV K σ) (x : Γ) :
    indV (K.subgroupOf H) (σ.res (subgroupOfHom hKH)) :=
  ⟨⟨fun h => (f : C(Γ, U)) (h * x),
    (f : C(Γ, U)).continuous.comp ((continuous_subtypeVal.mul continuous_const))⟩,
    (mem_indV _).2 fun k h => by
      have := (mem_indV _).1 f.property (subgroupOfHom hKH k) (h * x)
      simpa [mul_assoc] using this⟩

omit [LocallyCompactSpace H] in
private theorem continuous_indIndInv_uncurry (hKH : K ≤ H) (σ : ContinuousRep K A U) :
    Continuous fun p : indV K σ × Γ => indIndInv hKH σ p.1 p.2 := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact continuous_eval.comp
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_subtypeVal.comp continuous_snd).mul (continuous_snd.comp continuous_fst)))

/-- The vector `x ↦ (h ↦ f (h * x))` of `Ind_H^Γ Ind_K^H σ` attached to `f ∈ Ind_K^Γ σ`. -/
private def indIndSymm (hKH : K ≤ H) (σ : ContinuousRep K A U) (f : indV K σ) :
    indV H (ind (K.subgroupOf H) (σ.res (subgroupOfHom hKH))) :=
  ⟨⟨indIndInv hKH σ f, (continuous_indIndInv_uncurry hKH σ).comp
      (continuous_const.prodMk continuous_id)⟩,
    (mem_indV _).2 fun h x => Subtype.ext <| ContinuousMap.ext fun h' => by
      simp [indIndInv, mul_assoc]⟩

/-- **Transitivity of continuous induction.** For `K ≤ H ≤ Γ`, `Ind_H^Γ Ind_K^H σ ≅ Ind_K^Γ σ`
by `F ↦ (x ↦ F x 1)`, with inverse `f ↦ (x ↦ (h ↦ f (h * x)))`. -/
noncomputable def indIndIso (hKH : K ≤ H) (σ : ContinuousRep K A U) :
    Iso (ind H (ind (K.subgroupOf H) (σ.res (subgroupOfHom hKH)))) (ind K σ) where
  toFun F := ⟨⟨fun x => (F.val x).val 1,
      (continuous_eval_const (1 : H)).comp (continuous_subtypeVal.comp F.val.continuous)⟩,
    (mem_indV _).2 fun k x => by
      have h1 := congrArg (fun φ : indV (K.subgroupOf H) (σ.res (subgroupOfHom hKH)) =>
        (φ : C(H, U)) 1) ((mem_indV _).1 F.property ⟨k, hKH k.property⟩ x)
      have h2 := (mem_indV _).1 (F.val x).property
        ⟨⟨k, hKH k.property⟩, k.property⟩ 1
      simp only [ind_apply_apply, one_mul, mul_one] at h1 h2
      simp only [ContinuousMap.coe_mk] at h1 ⊢
      rw [h1, h2, res_apply]
      rfl⟩
  invFun := indIndSymm hKH σ
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv F := Subtype.ext <| ContinuousMap.ext fun x => Subtype.ext <| ContinuousMap.ext
    fun h => by
      have h1 := congrArg (fun φ : indV (K.subgroupOf H) (σ.res (subgroupOfHom hKH)) =>
        (φ : C(H, U)) 1) ((mem_indV _).1 F.property h x)
      simp only [ind_apply_apply, one_mul] at h1
      simpa [indIndSymm, indIndInv] using h1
  right_inv f := Subtype.ext <| ContinuousMap.ext fun x => by
    simp [indIndSymm, indIndInv]
  isIntertwining' g := LinearMap.ext fun F => Subtype.ext <| ContinuousMap.ext fun x => by
    simp
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have hF : Continuous fun p : indV H (ind (K.subgroupOf H) (σ.res (subgroupOfHom hKH))) × Γ =>
        ((p.1.val p.2).val : C(H, U)) :=
      continuous_subtypeVal.comp
        (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
    exact (continuous_eval_const (1 : H)).comp hF
  continuous_invFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact continuous_indIndInv_uncurry hKH σ

@[simp]
theorem indIndIso_apply_apply (hKH : K ≤ H) (σ : ContinuousRep K A U)
    (F : indV H (ind (K.subgroupOf H) (σ.res (subgroupOfHom hKH)))) (x : Γ) :
    (indIndIso hKH σ F : C(Γ, U)) x = (F.val x).val 1 :=
  (rfl)

@[simp]
theorem indIndIso_symm_apply_apply_apply (hKH : K ≤ H) (σ : ContinuousRep K A U)
    (f : indV K σ) (x : Γ) (h : H) :
    (((indIndIso hKH σ).symm f).val x).val h = (f : C(Γ, U)) (h * x) := by
  have e : (indIndIso hKH σ).symm f = indIndSymm hKH σ f := by
    apply EquivLike.injective (indIndIso hKH σ)
    rw [Iso.apply_symm_apply]
    exact ((indIndIso hKH σ).right_inv f).symm
  rw [e]
  rfl

end ContinuousRep

end TauCeti
