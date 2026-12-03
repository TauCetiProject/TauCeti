/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# Transitivity of continuous induction

Let `K ≤ H` be subgroups of a locally compact group `Γ`, with `H` locally compact, and `σ` a
continuous representation of `K` on `U`. Inducing `σ` first to `H` (along `K` viewed as a subgroup
of `H`, `K.subgroupOf H`) and then to `Γ` gives the representation induced from `K` to `Γ` directly:

`Ind_H^Γ Ind_K^H σ ≅ Ind_K^Γ σ`

as continuous representations. A vector of the left side is a continuous `F : Γ → C(H, U)` with
`F (h * x) = F x (· * h)` and `F x (k * h) = σ k (F x h)`; the isomorphism sends it to
`x ↦ F x 1`, with inverse `f ↦ (x ↦ (h ↦ f (h * x)))`. Both maps are continuous for the
compact-open topologies because evaluation `C(Γ, -) × Γ → -` is continuous for locally compact
`Γ`.

## Main definitions

* `TauCeti.ContinuousRep.indIndIso`: transitivity `Ind_H^Γ Ind_K^H σ ≅ Ind_K^Γ σ`.

## Main results

* `TauCeti.ContinuousRep.indIndIso_apply_apply`: the isomorphism is `F ↦ (x ↦ F x 1)`.
* `TauCeti.ContinuousRep.indIndIso_symm_apply_apply_apply`: its inverse is
  `f ↦ (x ↦ (h ↦ f (h * x)))`.
-/

public section

namespace TauCeti

namespace ContinuousRep

open Subgroup (subgroupOfContinuousMulEquivOfLe)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {K H : Subgroup Γ}
  [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [LocallyCompactSpace H]
  {A U : Type*} [Ring A] [TopologicalSpace A] [AddCommGroup U] [Module A U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul A U]

/-- The vector `h ↦ f (h * x)` of `Ind_K^H σ` attached to `f ∈ Ind_K^Γ σ` and `x : Γ`. -/
private def indIndInv (hKH : K ≤ H) (σ : ContinuousRep K A U) (f : indV K σ) (x : Γ) :
    indV (K.subgroupOf H) (σ.res (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom) :=
  ⟨⟨fun h => (f : C(Γ, U)) (h * x),
    (f : C(Γ, U)).continuous.comp ((continuous_subtypeVal.mul continuous_const))⟩,
    (mem_indV _).2 fun k h => by
      have := (mem_indV _).1 f.property (subgroupOfContinuousMulEquivOfLe hKH k) (h * x)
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
    indV H (ind (K.subgroupOf H) (σ.res
        (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom)) :=
  ⟨⟨indIndInv hKH σ f, (continuous_indIndInv_uncurry hKH σ).comp
      (continuous_const.prodMk continuous_id)⟩,
    (mem_indV _).2 fun h x => Subtype.ext <| ContinuousMap.ext fun h' => by
      simp [indIndInv, mul_assoc]⟩

omit [LocallyCompactSpace Γ] in
/-- A vector `F` of `Ind_H^Γ Ind_K^H σ` satisfies `F (h * x) 1 = F x h`. -/
private theorem indInd_apply_mul_one (hKH : K ≤ H) (σ : ContinuousRep K A U)
    (F : indV H (ind (K.subgroupOf H) (σ.res
        (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom)))
    (h : H) (x : Γ) :
    ((F.val (h * x)).val : C(H, U)) 1 = ((F.val x).val : C(H, U)) h := by
  have := congrArg (fun φ : indV (K.subgroupOf H)
      (σ.res (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom) => (φ : C(H, U)) 1)
    ((mem_indV _).1 F.property h x)
  simpa only [ind_apply_apply, one_mul] using this

omit [LocallyCompactSpace Γ] in
/-- A vector `F` of `Ind_H^Γ Ind_K^H σ` satisfies `F (k * x) 1 = σ k (F x 1)`. -/
private theorem indInd_apply_one_mul (hKH : K ≤ H) (σ : ContinuousRep K A U)
    (F : indV H (ind (K.subgroupOf H) (σ.res
        (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom)))
    (k : K) (x : Γ) :
    ((F.val (k * x)).val : C(H, U)) 1 = σ k (((F.val x).val : C(H, U)) 1) := by
  have hk : subgroupOfContinuousMulEquivOfLe hKH ⟨⟨k, hKH k.property⟩, k.property⟩ = k :=
    Subtype.ext (by simp)
  simpa [indInd_apply_mul_one hKH σ F ⟨k, hKH k.property⟩ x, res_apply, hk] using
    (mem_indV _).1 (F.val x).property ⟨⟨k, hKH k.property⟩, k.property⟩ 1

/-- **Transitivity of continuous induction.** For `K ≤ H ≤ Γ`, `Ind_H^Γ Ind_K^H σ ≅ Ind_K^Γ σ`
by `F ↦ (x ↦ F x 1)`, with inverse `f ↦ (x ↦ (h ↦ f (h * x)))`. -/
noncomputable def indIndIso (hKH : K ≤ H) (σ : ContinuousRep K A U) :
    Iso (ind H (ind (K.subgroupOf H) (σ.res
        (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom)))
      (ind K σ) where
  toFun F := ⟨⟨fun x => (F.val x).val 1,
      (continuous_eval_const (1 : H)).comp (continuous_subtypeVal.comp F.val.continuous)⟩,
    (mem_indV _).2 (indInd_apply_one_mul hKH σ F)⟩
  invFun := indIndSymm hKH σ
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv F := Subtype.ext <| ContinuousMap.ext fun x => Subtype.ext <| ContinuousMap.ext
    fun h => by
      simp [indIndSymm, indIndInv, indInd_apply_mul_one]
  right_inv f := Subtype.ext <| ContinuousMap.ext fun x => by
    simp [indIndSymm, indIndInv]
  isIntertwining' g := LinearMap.ext fun F => Subtype.ext <| ContinuousMap.ext fun x => by
    simp
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have hF : Continuous fun p : indV H (ind (K.subgroupOf H)
        (σ.res (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom)) × Γ =>
        ((p.1.val p.2).val : C(H, U)) :=
      continuous_subtypeVal.comp
        (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
    exact (continuous_eval_const (1 : H)).comp hF
  continuous_invFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact continuous_indIndInv_uncurry hKH σ

@[simp]
theorem indIndIso_apply_apply (hKH : K ≤ H) (σ : ContinuousRep K A U)
    (F : indV H (ind (K.subgroupOf H) (σ.res
        (subgroupOfContinuousMulEquivOfLe hKH).toContinuousMonoidHom)))
    (x : Γ) :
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
  simp [e, indIndSymm, indIndInv]

end ContinuousRep

end TauCeti
