/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.ChowRing.Augmented
public import TauCeti.Combinatorics.Matroid.Flat.Interval
public import TauCeti.LinearAlgebra.Graded.LinearMap

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Contraction maps of augmented Chow rings

Let `M` be a matroid with finitely many flats, `R` a commutative ring and `F` a flat of `M`. The
flats of the contraction `M ／ F` are the sets `G \ F` for the flats `G ⊇ F` of `M`
(`Matroid.Flat.iciOrderIso`). This file builds the two maps between the augmented Chow rings
`C(M)` and `C(M ／ F)` attached to `F`.

The *pullback* `φ = Matroid.AugmentedChowRing.contractPullback F : C(M) → C(M ／ F)` is the graded
algebra map sending `x_G` to `x_{G \ F}` when `F ≤ G` and to `0` otherwise, and `y_e` to `y_e`;
the latter is `0` for `e ∈ F`, which is not in the ground set of `M ／ F`. It is surjective, and it
sends the monomial `y_G` to `y_{(G ⊔ F) \ F}` when the ranks of `G` and `F` add up to the rank of
`G ⊔ F`, and to `0` otherwise. In particular it kills `y_F` unless `F` is the flat of loops.

The *pushforward* `ψ = Matroid.AugmentedChowRing.contractPushforward F : C(M ／ F) → C(M)` is the
`R`-linear map that lifts a class along the pullback and multiplies the lift by `y_F`. It is
well defined because `y_F` kills every `x_G` with `F ≰ G` and every `y_e` with `e ∈ F`, which is
what the pullback forgets. It raises degrees by the rank of `F`, and it satisfies:

* `ψ(φ(a)) = y_F a`, which characterizes it since `φ` is surjective;
* the projection formula `ψ(φ(a) b) = a ψ(b)`, making it `C(M)`-linear for the module structure
  on `C(M ／ F)` given by the pullback;
* `φ(ψ(b)) = φ(y_F) b`, so that `φ ∘ ψ = 0` when `F` has positive rank.

For the flat of loops `⊥`, `y_⊥ = 1`, and the two maps are mutually inverse
(`Matroid.AugmentedChowRing.contractPushforward_bot_contractPullback` and
`Matroid.AugmentedChowRing.contractPullback_bot_contractPushforward`).

No looplessness is needed. These are the pullback and Gysin pushforward attached to a flat by
Braden–Huh–Matherne–Proudfoot–Wang, through which the augmented Chow rings of the contractions of
`M`, and later their intersection cohomology modules, enter the inductive arguments about `C(M)`.
The pushforward is injective once `C(M ／ F)` satisfies Poincaré duality, and it is adjoint to the
pullback for the degree maps; neither statement is proved here.

## Main definitions

* `Matroid.AugmentedChowRing.contractPullback F`: the graded algebra map `C(M) → C(M ／ F)`.
* `Matroid.AugmentedChowRing.contractPushforward F`: the linear map `C(M ／ F) → C(M)`.

## Main results

* `Matroid.AugmentedChowRing.contractPullback_x_of_le`,
  `Matroid.AugmentedChowRing.contractPullback_x_eq_zero_of_not_le`,
  `Matroid.AugmentedChowRing.contractPullback_y`: the values of the pullback on generators.
* `Matroid.AugmentedChowRing.contractPullback_surjective`: the pullback is surjective.
* `Matroid.AugmentedChowRing.contractPullback_yFlat_of_eRk_add_eq`,
  `Matroid.AugmentedChowRing.contractPullback_yFlat_eq_zero_of_eRk_add_ne`: the pullback of `y_G`.
* `Matroid.AugmentedChowRing.contractPushforward_contractPullback`: `ψ(φ(a)) = y_F a`, and
  `Matroid.AugmentedChowRing.contractPushforward_unique`: this characterizes the pushforward.
* `Matroid.AugmentedChowRing.contractPushforward_contractPullback_mul`: the projection formula.
* `Matroid.AugmentedChowRing.contractPullback_contractPushforward`: `φ(ψ(b)) = φ(y_F) b`, and
  `Matroid.AugmentedChowRing.contractPullback_contractPushforward_eq_zero_of_ne_bot`:
  `φ ∘ ψ = 0` for `F ≠ ⊥`.
* `Matroid.AugmentedChowRing.isHomogeneous_contractPushforward`: the pushforward raises degrees
  by the rank of `F`.
* `Matroid.AugmentedChowRing.contractPushforward_bot_contractPullback`,
  `Matroid.AugmentedChowRing.contractPullback_bot_contractPushforward` and
  `Matroid.AugmentedChowRing.contractPullback_bot_bijective`: for the flat of loops, the pullback
  is bijective, with inverse the pushforward.

## References

* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
  the Chow ring of a matroid*, arXiv:2002.03341, §2 (the maps attached to the contraction by a
  flat).
* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *Singular Hodge theory for
  combinatorial geometries*, arXiv:2010.06088, §2.
-/

public section

open MvPolynomial Set

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Matroid

namespace AugmentedChowRing

open Flat (iciOrderIso)

variable {α : Type*} {M : Matroid α} {R : Type*} [CommRing R] (F : M.Flat)

private theorem mem_ground_of_mem_contract {e : α} (he : e ∈ (M ／ (F : Set α)).E) :
    e ∈ M.E ∧ e ∉ F := by
  simpa using he

/-- Reindexing a sum over the flats of `M` not containing an element `e ∉ F` by the flats of
`M ／ F`, for a summand vanishing on the flats not above `F`. -/
private theorem finsum_mem_notMem_eq_finsum_mem_contract {N : Type*} [AddCommMonoid N] {e : α}
    (he : e ∉ F) (f : M.Flat → N) (hf : ∀ G, ¬F ≤ G → f G = 0) :
    ∑ᶠ G ∈ {G : M.Flat | e ∉ G}, f G =
      ∑ᶠ G ∈ {G : (M ／ (F : Set α)).Flat | e ∉ G}, f ((iciOrderIso F).symm G) := by
  rw [← finsum_mem_image (g := fun G ↦ ((iciOrderIso F).symm G : M.Flat))
    (fun G _ G' _ h ↦ (iciOrderIso F).symm.injective (Subtype.ext h))]
  refine finsum_mem_inter_support_eq' _ _ _ fun G hG ↦ ?_
  have hFG : F ≤ G := by_contra fun h ↦ hG (hf G h)
  simp only [mem_ofPred_eq, mem_image]
  refine ⟨fun h ↦ ⟨iciOrderIso F ⟨G, hFG⟩, fun h' ↦ h (Flat.mem_iciOrderIso.1 h').1, by simp⟩, ?_⟩
  rintro ⟨G', hG', rfl⟩ h
  rcases Flat.mem_iciOrderIso_symm.1 h with h | h
  exacts [hG' h, he h]

/-! ### The pullback -/

open scoped Classical in
/-- The value of the pullback on `x_G`: `x_{G \ F}` when `F ≤ G`, and `0` otherwise. -/
private noncomputable def contractPullbackX (G : M.Flat) :
    (M ／ (F : Set α)).AugmentedChowRing R :=
  if h : F ≤ G then x (iciOrderIso F ⟨G, h⟩) else 0

private theorem contractPullbackX_of_le {G : M.Flat} (h : F ≤ G) :
    (contractPullbackX F G : (M ／ (F : Set α)).AugmentedChowRing R) =
      x (iciOrderIso F ⟨G, h⟩) := by
  simp [contractPullbackX, h]

private theorem contractPullbackX_of_not_le {G : M.Flat} (h : ¬F ≤ G) :
    (contractPullbackX F G : (M ／ (F : Set α)).AugmentedChowRing R) = 0 := by
  simp [contractPullbackX, h]

variable [Finite M.Flat]

/-- The underlying algebra map of `Matroid.AugmentedChowRing.contractPullback`. -/
private noncomputable def contractPullbackAlgHom :
    M.AugmentedChowRing R →ₐ[R] (M ／ (F : Set α)).AugmentedChowRing R :=
  lift (contractPullbackX F) y
    (fun e he ↦ by
      by_cases heF : e ∈ F
      · -- Both sides vanish: `e` is not in the ground set of `M ／ F`, and no flat containing
        -- `F` avoids `e`.
        rw [y_of_notMem fun h ↦ (mem_ground_of_mem_contract F h).2 heF,
          finsum_mem_eq_zero_of_forall_eq_zero fun G (hG : e ∉ G) ↦
          contractPullbackX_of_not_le F fun hFG ↦ hG (hFG heF)]
      · rw [y_eq_finsum (by rw [contract_ground]; exact ⟨he, heF⟩),
          finsum_mem_notMem_eq_finsum_mem_contract F heF _ fun G ↦ contractPullbackX_of_not_le F]
        refine finsum_mem_congr rfl fun G _ ↦ ?_
        rw [contractPullbackX_of_le F ((iciOrderIso F).symm G).property]
        simp)
    (fun G G' hGG' hG'G ↦ by
      by_cases hG : F ≤ G
      · by_cases hG' : F ≤ G'
        · rw [contractPullbackX_of_le F hG, contractPullbackX_of_le F hG']
          refine x_mul_x_eq_zero_of_not_le_of_not_le ?_ ?_ <;> rwa [OrderIso.le_iff_le]
        · rw [contractPullbackX_of_not_le F hG', mul_zero]
      · rw [contractPullbackX_of_not_le F hG, zero_mul])
    (fun e _ G heG ↦ by
      by_cases hG : F ≤ G
      · rw [contractPullbackX_of_le F hG]
        exact y_mul_x_eq_zero_of_notMem fun h ↦ heG (Flat.mem_iciOrderIso.1 h).1
      · rw [contractPullbackX_of_not_le F hG, mul_zero])

private theorem contractPullbackAlgHom_x (G : M.Flat) :
    contractPullbackAlgHom F (x G) =
      (contractPullbackX F G : (M ／ (F : Set α)).AugmentedChowRing R) := by
  by_cases hG : G = ⊤
  · subst hG
    rw [x_top, map_zero, contractPullbackX_of_le F le_top,
      show iciOrderIso F ⟨⊤, mem_Ici.2 le_top⟩ = ⊤ by
        rw [← (iciOrderIso F).map_top]
        exact congrArg _ (Subtype.ext (Ici.coe_top F).symm), x_top]
  · exact lift_x hG

private theorem contractPullbackAlgHom_y (e : α) :
    contractPullbackAlgHom F (y e : M.AugmentedChowRing R) = y e := by
  by_cases he : e ∈ M.E
  · exact lift_y he
  · rw [y_of_notMem he, map_zero, y_of_notMem fun h ↦ he (mem_ground_of_mem_contract F h).1]

variable (R) in
/-- The pullback along the contraction by a flat `F`: the graded algebra map
`C(M) → C(M ／ F)` sending `x_G` to `x_{G \ F}` when `F ≤ G` and to `0` otherwise, and `y_e` to
`y_e` (which is `0` for `e ∈ F`). -/
noncomputable def contractPullback :
    M.augmentedChowGrading R →ₐᵍ[R] (M ／ (F : Set α)).augmentedChowGrading R where
  toAlgHom := contractPullbackAlgHom F
  map_mem := map_mem_of_x_mem_of_y_mem _
    (fun G ↦ by
      rw [contractPullbackAlgHom_x]
      by_cases hG : F ≤ G
      · rw [contractPullbackX_of_le F hG]
        exact x_mem_augmentedChowGrading _
      · rw [contractPullbackX_of_not_le F hG]
        exact zero_mem _)
    fun e ↦ by
      rw [contractPullbackAlgHom_y]
      exact y_mem_augmentedChowGrading e

@[simp]
theorem contractPullback_x_of_le {G : M.Flat} (h : F ≤ G) :
    contractPullback R F (x G) = x (iciOrderIso F ⟨G, h⟩) :=
  (contractPullbackAlgHom_x F G).trans (contractPullbackX_of_le F h)

@[simp]
theorem contractPullback_x_eq_zero_of_not_le {G : M.Flat} (h : ¬F ≤ G) :
    contractPullback R F (x G) = 0 :=
  (contractPullbackAlgHom_x F G).trans (contractPullbackX_of_not_le F h)

/-- The pullback sends the class `x_{G ∪ F}` of the flat of `M` corresponding to a flat `G` of
`M ／ F` to `x_G`. -/
@[simp]
theorem contractPullback_x_iciOrderIso_symm (G : (M ／ (F : Set α)).Flat) :
    contractPullback R F (x ((iciOrderIso F).symm G)) = x G := by
  rw [contractPullback_x_of_le F ((iciOrderIso F).symm G).property]
  simp

@[simp]
theorem contractPullback_y (e : α) : contractPullback R F (y e) = y e :=
  contractPullbackAlgHom_y F e

/-- The algebra map from the polynomial ring presenting `C(M ／ F)` to `C(M)` sending `x_G` to
`x_{G ∪ F}` and `y_e` to `y_e`; it is a section of the pullback on the polynomial level. -/
private noncomputable def liftPoly :
    MvPolynomial ({G : (M ／ (F : Set α)).Flat // G ≠ ⊤} ⊕ (M ／ (F : Set α)).E) R →ₐ[R]
      M.AugmentedChowRing R :=
  aeval (Sum.elim (fun G ↦ x ((iciOrderIso F).symm G.val : M.Flat)) fun e ↦ y e.val)

private theorem contractPullback_liftPoly
    (p : MvPolynomial ({G : (M ／ (F : Set α)).Flat // G ≠ ⊤} ⊕ (M ／ (F : Set α)).E) R) :
    contractPullback R F (liftPoly F p) = Ideal.Quotient.mk _ p := by
  have : (contractPullback R F).toAlgHom.comp (liftPoly F) = Ideal.Quotient.mkₐ R _ :=
    MvPolynomial.algHom_ext fun v ↦ by
      rcases v with G | e <;>
        simp only [AlgHom.comp_apply, liftPoly, aeval_X, Sum.elim_inl, Sum.elim_inr,
          GradedAlgHom.coe_toAlgHom, contractPullback_x_iciOrderIso_symm, contractPullback_y,
          Ideal.Quotient.mkₐ_eq_mk, mk_X_inl, mk_X_inr]
  exact DFunLike.congr_fun this p

/-- The pullback along a contraction is surjective. -/
theorem contractPullback_surjective : Function.Surjective (contractPullback R F) := fun b ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨liftPoly F p, contractPullback_liftPoly F p⟩

/-- When the ranks of `G` and `F` add up to the rank of `G ⊔ F`, the pullback sends `y_G` to
`y_{(G ⊔ F) \ F}`. -/
theorem contractPullback_yFlat_of_eRk_add_eq {G : M.Flat}
    (h : M.eRk G + M.eRk F = M.eRk (G ⊔ F : M.Flat)) :
    contractPullback R F (yFlat G) = yFlat (iciOrderIso F ⟨G ⊔ F, mem_Ici.2 le_sup_right⟩) := by
  classical
  obtain ⟨I, hI⟩ := (M.isRkFinite_set (G : Set α)).exists_finset_isBasis'
  obtain ⟨J, hJ⟩ := (M.isRkFinite_set (F : Set α)).exists_finset_isBasis'
  obtain ⟨hdisj, hind⟩ := (Flat.eRk_add_eRk_eq_eRk_sup_iff hI hJ).1 h
  -- `I` is independent in `M ／ F`: it is disjoint from `F`, since `I ∪ J` is independent and
  -- `J` spans `F`.
  have hIF : Disjoint (F : Set α) ↑I := by
    refine disjoint_left.2 fun e heF heI ↦ ?_
    have heJ : e ∉ (J : Set α) := fun heJ ↦ Finset.disjoint_left.1 hdisj heI heJ
    have hins : M.Indep (insert e ↑J) := hind.subset <| by
      rw [Finset.coe_union]
      exact insert_subset (Or.inl heI) subset_union_right
    refine ((hJ.indep.insert_indep_iff_of_notMem heJ).1 hins).2 ?_
    rwa [hJ.closure_eq_closure, F.isFlat.closure]
  have hIN : (M ／ (F : Set α)).Indep ↑I :=
    (hJ.isBasis F.coe_subset_ground).contract_indep_iff.2 ⟨by rwa [← Finset.coe_union], hIF⟩
  have hcl : (M ／ (F : Set α)).closure ↑I =
      (iciOrderIso F ⟨G ⊔ F, mem_Ici.2 le_sup_right⟩ : Set α) := by
    rw [contract_closure_eq, Flat.coe_iciOrderIso, ← Flat.closure_union_eq_sup_of_isBasis' hI hJ,
      closure_union_congr_right hJ.closure_eq_closure]
  rw [yFlat_eq_prod (hI.isBasis G.coe_subset_ground), map_prod]
  simp only [contractPullback_y]
  rw [yFlat_eq_prod (hcl ▸ hIN.isBasis_closure)]

/-- When the ranks of `G` and `F` do not add up to the rank of `G ⊔ F`, the pullback kills
`y_G`. -/
theorem contractPullback_yFlat_eq_zero_of_eRk_add_ne {G : M.Flat}
    (h : M.eRk G + M.eRk F ≠ M.eRk (G ⊔ F : M.Flat)) :
    contractPullback R F (yFlat G) = 0 := by
  classical
  obtain ⟨I, hI⟩ := (M.isRkFinite_set (G : Set α)).exists_finset_isBasis'
  obtain ⟨J, hJ⟩ := (M.isRkFinite_set (F : Set α)).exists_finset_isBasis'
  rw [yFlat_eq_prod (hI.isBasis G.coe_subset_ground), map_prod]
  simp only [contractPullback_y]
  refine prod_y_eq_zero_of_not_indep fun hIN ↦ h ?_
  obtain ⟨hind, hIF⟩ := (hJ.isBasis F.coe_subset_ground).contract_indep_iff.1 hIN
  refine (Flat.eRk_add_eRk_eq_eRk_sup_iff hI hJ).2 ⟨?_, by rwa [Finset.coe_union]⟩
  exact Finset.disjoint_coe.1 (hIF.mono_left hJ.subset).symm

/-- The pullback kills `y_F` unless `F` is the flat of loops. -/
theorem contractPullback_yFlat_self_eq_zero_of_ne_bot (hF : F ≠ ⊥) :
    contractPullback R F (yFlat F) = 0 := by
  refine contractPullback_yFlat_eq_zero_of_eRk_add_ne F fun h ↦ hF (Flat.eRk_eq_zero_iff.1 ?_)
  rw [sup_idem] at h
  have htop : M.eRk F ≠ ⊤ := (M.isRkFinite_set (F : Set α)).eRk_lt_top.ne
  lift M.eRk F to ℕ using htop with r
  norm_cast at h ⊢
  omega

/-! ### The pushforward -/

/-- The ideal of classes killed by `y_F`. -/
private noncomputable abbrev annYFlat : Ideal (M.AugmentedChowRing R) :=
  LinearMap.ker (LinearMap.mulLeft (M.AugmentedChowRing R) (yFlat F))

private theorem mk_x_eq_zero_of_not_le {G : M.Flat} (h : ¬F ≤ G) :
    Ideal.Quotient.mk (annYFlat (R := R) F) (x G) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 <| LinearMap.mem_ker.2 <| by
    rw [LinearMap.mulLeft_apply]
    exact yFlat_mul_x_eq_zero_of_not_le h

/-- The algebra map `C(M ／ F) → C(M) / ann(y_F)` sending `x_G` to the class of `x_{G ∪ F}` and
`y_e` to the class of `y_e`. -/
private noncomputable def contractSection :
    (M ／ (F : Set α)).AugmentedChowRing R →ₐ[R] M.AugmentedChowRing R ⧸ annYFlat (R := R) F :=
  lift (fun G ↦ Ideal.Quotient.mk _ (x ((iciOrderIso F).symm G : M.Flat)))
    (fun e ↦ Ideal.Quotient.mk _ (y e))
    (fun e he ↦ by
      obtain ⟨he, heF⟩ := mem_ground_of_mem_contract F he
      rw [y_eq_finsum he, TauCeti.map_finsum_mem _ _ (toFinite _),
        finsum_mem_notMem_eq_finsum_mem_contract F heF _ fun G ↦ mk_x_eq_zero_of_not_le F])
    (fun G G' hGG' hG'G ↦ by
      rw [← map_mul, x_mul_x_eq_zero_of_not_le_of_not_le, map_zero] <;>
        rwa [Subtype.coe_le_coe, OrderIso.le_iff_le])
    (fun e he G heG ↦ by
      rw [← map_mul, y_mul_x_eq_zero_of_notMem, map_zero]
      exact fun h ↦ (Flat.mem_iciOrderIso_symm.1 h).elim heG (mem_ground_of_mem_contract F he).2)

private theorem contractSection_x (G : (M ／ (F : Set α)).Flat) :
    contractSection F (x G) =
      Ideal.Quotient.mk (annYFlat (R := R) F) (x ((iciOrderIso F).symm G : M.Flat)) := by
  by_cases hG : G = ⊤
  · subst hG
    rw [x_top, map_zero, show ((iciOrderIso F).symm ⊤ : M.Flat) = ⊤ by
      rw [(iciOrderIso F).symm.map_top, Ici.coe_top], x_top, map_zero]
  · exact lift_x hG

private theorem contractSection_contractPullback (a : M.AugmentedChowRing R) :
    contractSection F (contractPullback R F a) = Ideal.Quotient.mk _ a := by
  have : (contractSection F).comp (contractPullback R F).toAlgHom = Ideal.Quotient.mkₐ R _ :=
    algHom_ext fun G ↦ by
      by_cases hG : F ≤ G
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, GradedAlgHom.coe_toAlgHom,
          contractPullback_x_of_le F hG, contractSection_x, OrderIso.symm_apply_apply]
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, GradedAlgHom.coe_toAlgHom,
          contractPullback_x_eq_zero_of_not_le F hG, map_zero, mk_x_eq_zero_of_not_le F hG]
  exact DFunLike.congr_fun this a

variable (R) in
/-- The pushforward along the contraction by a flat `F`: the linear map `C(M ／ F) → C(M)` sending
the pullback `φ(a)` of a class `a` to `y_F a`
(`Matroid.AugmentedChowRing.contractPushforward_contractPullback`). On a lifted monomial it is
multiplication by `y_F`. -/
noncomputable def contractPushforward :
    (M ／ (F : Set α)).AugmentedChowRing R →ₗ[R] M.AugmentedChowRing R :=
  ((annYFlat F).liftQ (LinearMap.mulLeft (M.AugmentedChowRing R) (yFlat F)) le_rfl).restrictScalars
    R ∘ₗ (contractSection F).toLinearMap

/-- The pushforward of the pullback of `a` is `y_F a`. Since the pullback is surjective, this
characterizes the pushforward. -/
@[simp]
theorem contractPushforward_contractPullback (a : M.AugmentedChowRing R) :
    contractPushforward R F (contractPullback R F a) = yFlat F * a := by
  rw [contractPushforward, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    contractSection_contractPullback, ← Ideal.Quotient.mk_eq_mk, LinearMap.restrictScalars_apply,
    Submodule.liftQ_apply, LinearMap.mulLeft_apply]

/-- The pushforward is the only linear map sending the pullback of each class `a` to `y_F a`. -/
theorem contractPushforward_unique
    {f : (M ／ (F : Set α)).AugmentedChowRing R →ₗ[R] M.AugmentedChowRing R}
    (hf : ∀ a, f (contractPullback R F a) = yFlat F * a) : f = contractPushforward R F :=
  LinearMap.ext fun b ↦ by
    obtain ⟨a, rfl⟩ := contractPullback_surjective F b
    rw [hf, contractPushforward_contractPullback]

@[simp]
theorem contractPushforward_one :
    contractPushforward R F 1 = (yFlat F : M.AugmentedChowRing R) := by
  simpa using contractPushforward_contractPullback F (R := R) 1

/-- The projection formula: the pushforward is linear over `C(M)`, acting on `C(M ／ F)` through
the pullback. -/
theorem contractPushforward_contractPullback_mul (a : M.AugmentedChowRing R)
    (b : (M ／ (F : Set α)).AugmentedChowRing R) :
    contractPushforward R F (contractPullback R F a * b) = a * contractPushforward R F b := by
  obtain ⟨b, rfl⟩ := contractPullback_surjective F b
  rw [← map_mul, contractPushforward_contractPullback, contractPushforward_contractPullback,
    mul_left_comm]

/-- The pullback of the pushforward of `b` is `φ(y_F) b`. -/
theorem contractPullback_contractPushforward (b : (M ／ (F : Set α)).AugmentedChowRing R) :
    contractPullback R F (contractPushforward R F b) = contractPullback R F (yFlat F) * b := by
  obtain ⟨a, rfl⟩ := contractPullback_surjective F b
  rw [contractPushforward_contractPullback, map_mul]

/-- For a flat `F` other than the flat of loops, the pushforward followed by the pullback is
zero. -/
theorem contractPullback_contractPushforward_eq_zero_of_ne_bot (hF : F ≠ ⊥)
    (b : (M ／ (F : Set α)).AugmentedChowRing R) :
    contractPullback R F (contractPushforward R F b) = 0 := by
  rw [contractPullback_contractPushforward, contractPullback_yFlat_self_eq_zero_of_ne_bot F hF,
    zero_mul]

/-- The pushforward raises degrees by the rank of `F`. -/
theorem isHomogeneous_contractPushforward :
    (contractPushforward R F).IsHomogeneous ((M ／ (F : Set α)).augmentedChowGrading R)
      (M.augmentedChowGrading R) (M.eRk F).toNat := by
  refine LinearMap.isHomogeneous_def.2 fun k b hb ↦ ?_
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 hb
  rw [← contractPullback_liftPoly, contractPushforward_contractPullback, add_comm]
  refine SetLike.GradedMul.mul_mem (yFlat_mem_augmentedChowGrading F) ?_
  -- `IsHomogeneous` is by definition `IsWeightedHomogeneous 1`.
  have hw : p.IsWeightedHomogeneous 1 k := (mem_homogeneousSubmodule _ _).1 hp
  rw [liftPoly]
  refine hw.aeval_mem fun v ↦ ?_
  rcases v with G | e
  exacts [x_mem_augmentedChowGrading _, y_mem_augmentedChowGrading _]

/-- For the flat of loops `⊥`, the pushforward is a left inverse of the pullback, as
`y_⊥ = 1`. -/
theorem contractPushforward_bot_contractPullback (a : M.AugmentedChowRing R) :
    contractPushforward R ⊥ (contractPullback R (⊥ : M.Flat) a) = a := by
  rw [contractPushforward_contractPullback, yFlat_bot, one_mul]

/-- For the flat of loops `⊥`, the pushforward is a right inverse of the pullback, as
`y_⊥ = 1`. -/
theorem contractPullback_bot_contractPushforward
    (b : (M ／ ((⊥ : M.Flat) : Set α)).AugmentedChowRing R) :
    contractPullback R (⊥ : M.Flat) (contractPushforward R ⊥ b) = b := by
  rw [contractPullback_contractPushforward, yFlat_bot, map_one, one_mul]

/-- For the flat of loops `⊥`, the pullback `C(M) → C(M ／ ⊥)` is bijective, with inverse the
pushforward. -/
theorem contractPullback_bot_bijective :
    Function.Bijective (contractPullback R (⊥ : M.Flat)) :=
  Function.bijective_iff_has_inverse.2 ⟨contractPushforward R ⊥,
    contractPushforward_bot_contractPullback, contractPullback_bot_contractPushforward⟩

end AugmentedChowRing

end Matroid
