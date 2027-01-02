/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.IsKerConj
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Relative
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Relative.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.GroupTheory.GroupExtension.Cohomology.Hom
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.LocalFundamentalClass
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SubgroupCohomology

/-!
# The local Weil maps of a relative global Weil group

Let `L/K` be a finite Galois extension of number fields, `v` a finite place of `K` and `w` a place
of `L` above `v`. The local fundamental class of `L_w/K_v` and the restriction of the global
fundamental class of `L/K` agree in `H²(Gal(L_w/K_v), C_L)`. So there is a homomorphism of
extensions

```text
1 → L_wˣ → W_{L_w/K_v} → Gal(L_w/K_v) → 1
      ↓          ↓             ↓
1 → C_L  →   W_{L/K}   →   Gal(L/K)   → 1
```

over the inclusion of the decomposition group, in which `L_wˣ → C_L` sends a unit to the class of
the idele with that component at `w` and `1` elsewhere. It is unique up to conjugation by `C_L`,
because `H¹(Gal(L_w/K_v), C_L) = 0`. The square on the right commutes as soon as the left one does.
This file constructs one such homomorphism.

The composite with `W_{K_v} → W_{L_w/K_v}` is studied in
`TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Relative`, and the passage to the
limit over `L` in `TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute`.

The place `v` is finite, and the maps are homomorphisms of abstract groups: no topology on the
relative Weil groups is used.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeLocalWeilMap K L v w`: a local Weil map
  `W_{L_w/K_v} → W_{L/K}`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `relativeLocalWeilMap_inl`, `rightHom_relativeLocalWeilMap`: the map is a homomorphism of
  extensions.
* `rightHom_relativeGlobalWeilExtension_apply_of_forall_apply_inl_eq`: a homomorphism
  `W_{L_w/K_v} → W_{L/K}` that restricts to `L_wˣ → C_L` lies over the inclusion of the
  decomposition group.
* `isKerConj_relativeLocalWeilMap_of_forall_apply_inl_eq`: every such homomorphism is conjugate to
  the local Weil map by an element of `C_L`.
* `relativeLocalWeilMap_injective`: it is injective.
* `map_rightHom_range_relativeLocalWeilMap`: its image in `Gal(L/K)` is the decomposition group
  of `w`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GroupExtension
open scoped AdicCompletionExtension AdeleGaloisAction Pointwise

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

/-- Existence of a local Weil map: the obstruction is the difference of the local fundamental class
and the restriction of the global one. -/
private theorem exists_relativeLocalWeilMap :
    ∃ φ : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
        RelativeGlobalWeilGroup K L,
      φ.comp (relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl =
          (relativeGlobalWeilExtension K L).inl.comp (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w) ∧
        (relativeGlobalWeilExtension K L).rightHom.comp φ =
          ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)).comp
            (relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).rightHom := by
  let q : Gal(w.adicCompletion L/v.adicCompletion K) →* (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  -- `Gal(L_w/K_v)` acts on `C_L` through its restriction to `L`.
  let := MulDistribMulAction.compHom (IdeleClassGroup (𝓞 L) L) q
  have hq (σ : Gal(w.adicCompletion L/v.adicCompletion K)) (c : IdeleClassGroup (𝓞 L) L) :
      σ • c = q σ • c := MulAction.compHom_smul_def q σ c
  let l : (w.adicCompletion L)ˣ →*[Gal(w.adicCompletion L/v.adicCompletion K)]
      IdeleClassGroup (𝓞 L) L :=
    { IdeleClassGroup.ofAdicCompletion (𝓞 L) L w with
      map_smul' := fun σ b ↦ ((hq σ _).trans
        (IdeleClassGroup.restrictNormalHom_smul_ofAdicCompletion w σ b)).symm }
  let σ := normalizeSection
    (relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).surjInvRightHom
  let τ := normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom
  refine (exists_hom_over_iff_map_cohomologyClass_eq (N := IdeleClassGroup (𝓞 L) L)
    (T := relativeGlobalWeilExtension K L) q hq l σ τ
    (normalizeSection_one _) (normalizeSection_one _)
    (inducesAction_relativeLocalWeilExtension _ _)
    (inducesAction_relativeGlobalWeilExtension K L)).2 ?_
  rw [cohomologyClass_factorSet_relativeLocalWeilExtension,
    cohomologyClass_factorSet_relativeGlobalWeilExtension]
  -- `l` is by definition the map `L_wˣ → C_L`.
  exact map_unitsFundamentalClass_eq_map_ideleClassFundamentalClass v w hq l
    fun _ ↦ rfl

/-- A **local Weil map** `W_{L_w/K_v} → W_{L/K}` at a place `w` of `L` above the finite place `v` of
`K`: a homomorphism of extensions over the inclusion `Gal(L_w/K_v) → Gal(L/K)` of the decomposition
group and the map `L_wˣ → C_L`. It is a choice, unique up to conjugation by `C_L`
(`isKerConj_relativeLocalWeilMap_of_forall_apply_inl_eq`). -/
def relativeLocalWeilMap :
    RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
      RelativeGlobalWeilGroup K L :=
  (exists_relativeLocalWeilMap K L v w).choose

/-- On `L_wˣ`, the local Weil map is the map onto the classes of the ideles concentrated at `w`. -/
@[simp]
theorem relativeLocalWeilMap_inl (b : (w.adicCompletion L)ˣ) :
    relativeLocalWeilMap K L v w
        ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
      (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b) :=
  DFunLike.congr_fun (exists_relativeLocalWeilMap K L v w).choose_spec.1 b

/-- On Galois groups, the local Weil map is restriction to `L`. -/
@[simp]
theorem rightHom_relativeLocalWeilMap
    (x : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L)) :
    (relativeGlobalWeilExtension K L).rightHom (relativeLocalWeilMap K L v w x) =
      (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
        ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).rightHom x) :=
  DFunLike.congr_fun (exists_relativeLocalWeilMap K L v w).choose_spec.2 x

variable {K L v w} in
/-- A homomorphism `φ : W_{L_w/K_v} → W_{L/K}` that restricts to `L_wˣ → C_L` lies over the
inclusion of the decomposition group: the image of `φ x` in `Gal(L/K)` is the restriction to `L` of
the image of `x` in `Gal(L_w/K_v)`. -/
theorem rightHom_relativeGlobalWeilExtension_apply_of_forall_apply_inl_eq
    {φ : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
      RelativeGlobalWeilGroup K L}
    (hφ : ∀ b, φ ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
      (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b))
    (x : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L)) :
    (relativeGlobalWeilExtension K L).rightHom (φ x) =
      (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
        ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).rightHom x) := by
  -- Conjugation by `φ x` acts on the classes concentrated at `w` as `x` does, and an element of
  -- `Gal(L/K)` is determined by its action on them.
  refine (inv_mul_eq_one.1
    (IdeleClassGroup.eq_one_of_forall_smul_ofAdicCompletion_eq w _ fun b ↦ ?_)).symm
  rw [mul_smul, inv_smul_eq_iff]
  refine Eq.trans ?_ (IdeleClassGroup.restrictNormalHom_smul_ofAdicCompletion w _ b).symm
  refine (relativeGlobalWeilExtension K L).inl_injective ?_
  rw [← GroupExtension.inducesAction_iff.1 (inducesAction_relativeGlobalWeilExtension K L),
    GroupExtension.inl_conjAct_comm, ← hφ, ← map_mul, ← map_inv, ← map_mul,
    ← GroupExtension.inl_conjAct_comm,
    GroupExtension.inducesAction_iff.1 (inducesAction_relativeLocalWeilExtension _ _)]
  exact hφ _

/-- **The local Weil map is unique up to conjugation by `C_L`.** Every homomorphism
`W_{L_w/K_v} → W_{L/K}` that restricts to the map `L_wˣ → C_L` is conjugate to
`relativeLocalWeilMap` by an element of `C_L`. It lies over the inclusion of the decomposition group
by `rightHom_relativeGlobalWeilExtension_apply_of_forall_apply_inl_eq`. -/
theorem isKerConj_relativeLocalWeilMap_of_forall_apply_inl_eq
    (φ : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
      RelativeGlobalWeilGroup K L)
    (hφ : ∀ b, φ ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
      (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b)) :
    (relativeGlobalWeilExtension K L).IsKerConj φ (relativeLocalWeilMap K L v w) := by
  let q : Gal(w.adicCompletion L/v.adicCompletion K) →* (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  let := MulDistribMulAction.compHom (IdeleClassGroup (𝓞 L) L) q
  have hq (σ : Gal(w.adicCompletion L/v.adicCompletion K)) (c : IdeleClassGroup (𝓞 L) L) :
      σ • c = q σ • c := MulAction.compHom_smul_def q σ c
  have := subsingleton_groupCohomology_one_ideleClassGroup_of_injective (q := q)
    (HeightOneSpectrum.restrictNormalHom_comp_restrictScalarsHom_injective v w) hq
  exact GroupExtension.InducesAction.isKerConj_of_comp_inl_eq (N := IdeleClassGroup (𝓞 L) L)
    (T := relativeGlobalWeilExtension K L) (inducesAction_relativeGlobalWeilExtension K L) q hq
    (fun u hu ↦ groupCohomology.isMulCoboundary₁_of_mem_coboundaries₁ _ <|
      (groupCohomology.H1π_eq_zero_iff (groupCohomology.cocyclesOfIsMulCocycle₁ hu)).1
        (Subsingleton.elim _ _)) (relativeLocalWeilMap K L v w) φ
    (MonoidHom.ext fun b ↦ (relativeLocalWeilMap_inl K L v w b).trans (hφ b).symm)
    (MonoidHom.ext (rightHom_relativeLocalWeilMap K L v w))
    (MonoidHom.ext (rightHom_relativeGlobalWeilExtension_apply_of_forall_apply_inl_eq hφ))

/-- The local Weil maps are injective. -/
theorem relativeLocalWeilMap_injective : Function.Injective (relativeLocalWeilMap K L v w) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  have h1 : (relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).rightHom x = 1 :=
    HeightOneSpectrum.restrictNormalHom_comp_restrictScalarsHom_injective v w (by
      rw [← rightHom_relativeLocalWeilMap, hx, map_one, map_one])
  obtain ⟨b, rfl⟩ := (GroupExtension.rightHom_eq_one_iff _).1 h1
  rw [relativeLocalWeilMap_inl] at hx
  rw [(injective_iff_map_eq_one _).1 (IdeleClassGroup.ofAdicCompletion_injective w) b
    ((injective_iff_map_eq_one _).1 (relativeGlobalWeilExtension K L).inl_injective _ hx), map_one]

/-- **The local Weil map lies over the decomposition group**: its image in `Gal(L/K)` is the
decomposition group of `w`. -/
theorem map_rightHom_range_relativeLocalWeilMap :
    (relativeLocalWeilMap K L v w).range.map (relativeGlobalWeilExtension K L).rightHom =
      MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal := by
  have h : (relativeGlobalWeilExtension K L).rightHom.comp (relativeLocalWeilMap K L v w) =
      ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)).comp
        (relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).rightHom :=
    MonoidHom.ext (rightHom_relativeLocalWeilMap K L v w)
  rw [MonoidHom.map_range, h, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 (GroupExtension.rightHom_surjective _), ← MonoidHom.range_eq_map,
    HeightOneSpectrum.range_restrictNormalHom_comp_restrictScalarsHom]

end TauCeti.ClassFieldTheory
