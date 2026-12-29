/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Transfer
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule
import Mathlib.RingTheory.Ideal.Int
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.SplittingModule
import TauCeti.RepresentationTheory.NormInvariants

/-!
# The abelianization of a group extension under Tate's hypotheses

Let `1 → M → E → G → 1` be an extension of a finite group `G` by a `G`-module `M`, with class
`u ∈ H²(G, M)`. The transfer `E → M` induces a homomorphism from the abelianization of `E` to the
fixed points `Mᴳ` (`GroupExtension.InducesAction.abelianizationTransfer`). This file proves that it
is an isomorphism when `M` and `u` satisfy Tate's hypotheses: `H¹(T, M) = 0` and `#H²(T, M) = #T` on
the subgroups `T` of prime-power order, and `u` has order `#G`. These are the hypotheses satisfied
by the fundamental classes of class field theory, for which `E` is a relative Weil group.

## Proof

Let `B` be the splitting module of `u` (`Rep.splittingModule`), an extension of the augmentation
ideal `I_G` by `M`. Fix a section `σ` with `σ 1 = 1`. Its factor set is, in `B`, the coboundary of
a cochain `ψ` that lifts `g ↦ [g] - [1]`, and

`φ (m * σ g) = m + ψ g`

defines a map `φ : E → B` with `φ (e * e') = φ e + e • φ e'`. Two facts are proved about it.

* It induces an isomorphism from the abelianization of `E` to the coinvariants `B_G`. The inverse
  is induced by the linear map on `B` that takes `m` to the class of `m`, and `ψ g` to that of
  `σ g`.
* The norm of `φ e` is the transfer of `e`.

So the map induced by the transfer is the norm `B_G → Bᴳ`, with values in `Mᴳ`. Its kernel is the
Tate cohomology group `H⁻¹_T(G, B)`, and it is onto `Mᴳ` when `H⁰_T(G, B) = 0`. Under Tate's
hypotheses the module `B` is cohomologically trivial
(`TauCeti.TateCohomology.isZero_res_splittingModule`), and both groups vanish.

## Main definitions

* `GroupExtension.Section.toSplittingModule`: the map `φ`.
* `GroupExtension.Section.abelianizationEquivCoinvariants`: the isomorphism from the abelianization
  of `E` to the coinvariants of the splitting module.

## Main results

* `GroupExtension.Section.norm_toSplittingModule`: the norm of `φ e` is the transfer of `e`.
* `GroupExtension.InducesAction.bijective_abelianizationTransfer`: under Tate's hypotheses the
  transfer identifies the abelianization of `E` with `Mᴳ`.
* `GroupExtension.InducesAction.ker_transfer_eq_commutator`,
  `GroupExtension.InducesAction.exists_transfer_eq_prod_smul_iff`: if the induced map is injective,
  the kernel of the transfer is the commutator subgroup, and the transfer of `e` is a norm from `M`
  exactly when the image of `e` in `G` is a product of commutators.

## Implementation notes

Integral representations are taken in universe `0`, so `M` and `G` live in `Type`, as for
`TauCeti.FactorSet.cohomologyClass`. The cochain `ψ` is a choice, and so is `φ`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIII and XIV.
* J.-P. Serre, *Local Fields*, Chapter XI, Section 3.
* J. S. Milne, *Class Field Theory*, Chapter II, proof of Theorem 3.11, for the splitting module.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.GroupExtension

namespace GroupExtension

section SplittingModule

variable {M G : Type} {E : Type*} [CommGroup M] [Group E] [Group G] [MulDistribMulAction G M]
  {S : GroupExtension M E G}

namespace Section

variable (σ : S.Section) (hσ : σ 1 = 1) (hS : S.InducesAction)

/-- The splitting module of the class of a group extension with abelian kernel, read off a
normalized section. -/
abbrev splittingModule : Rep ℤ G :=
  Rep.splittingModule (Rep.ofMulDistribMulAction G M) (factorSet σ hσ hS).cohomologyClass

/-- The inclusion of the kernel of a group extension in its splitting module, written on the
multiplicative group `M`. -/
abbrev splittingModuleIncl (m : M) : σ.splittingModule hσ hS :=
  Rep.splittingModuleIncl (Rep.ofMulDistribMulAction G M) (factorSet σ hσ hS).cohomologyClass
    (Additive.ofMul m)

/-- The inclusion of the kernel in the splitting module turns products into sums. -/
theorem splittingModuleIncl_mul (m n : M) : σ.splittingModuleIncl hσ hS (m * n) =
    σ.splittingModuleIncl hσ hS m + σ.splittingModuleIncl hσ hS n :=
  map_add _ _ _

/-- The inclusion of the kernel in the splitting module takes `1` to `0`. -/
theorem splittingModuleIncl_one : σ.splittingModuleIncl hσ hS 1 = 0 :=
  map_zero _

/-- The inclusion of the kernel in the splitting module is equivariant. -/
theorem splittingModuleIncl_smul (g : G) (m : M) : σ.splittingModuleIncl hσ hS (g • m) =
    (σ.splittingModule hσ hS).ρ g (σ.splittingModuleIncl hσ hS m) :=
  Rep.hom_comm_apply (Rep.splittingModuleIncl _ (factorSet σ hσ hS).cohomologyClass) g _

/-- The inclusion of the kernel in the splitting module is injective. -/
theorem splittingModuleIncl_injective : Function.Injective (σ.splittingModuleIncl hσ hS) :=
  (Rep.splittingModuleIncl_injective _ _).comp Additive.ofMul.injective

private theorem exists_cochain :
    ∃ ψ : G → σ.splittingModule hσ hS,
      (∀ g, Rep.splittingModuleProj _ _ (ψ g) = TauCeti.AugmentationIdeal.singleSub ℤ G 1 g) ∧
      ∀ g h, (σ.splittingModule hσ hS).ρ g (ψ h) - ψ (g * h) + ψ g =
        σ.splittingModuleIncl hσ hS (factorSetFun σ (g, h)) := by
  obtain ⟨ψ, h1, h2⟩ := Rep.exists_cochain_splittingModule (Rep.ofMulDistribMulAction G M)
    (factorSet σ hσ hS).toCocycles₂ (factorSet σ hσ hS).cohomologyClass_def.symm
  refine ⟨ψ, h1, fun g h ↦ (h2 g h).trans ?_⟩
  simp only [TauCeti.FactorSet.coe_toCocycles₂, coe_factorSet]
  -- The two sides differ by the abbreviation `splittingModuleIncl`.
  rfl

/-- A cochain of the splitting module that lifts `g ↦ [g] - [1]` and whose coboundary is the factor
set of `σ`. -/
private def cochain : G → σ.splittingModule hσ hS := (σ.exists_cochain hσ hS).choose

private theorem proj_cochain (g : G) : Rep.splittingModuleProj _ _ (σ.cochain hσ hS g) =
    TauCeti.AugmentationIdeal.singleSub ℤ G 1 g :=
  (σ.exists_cochain hσ hS).choose_spec.1 g

private theorem ρ_cochain (g h : G) :
    (σ.splittingModule hσ hS).ρ g (σ.cochain hσ hS h) =
      σ.splittingModuleIncl hσ hS (factorSetFun σ (g, h)) + σ.cochain hσ hS (g * h) -
        σ.cochain hσ hS g := by
  rw [← (σ.exists_cochain hσ hS).choose_spec.2 g h]
  simp only [cochain]
  abel

private theorem cochain_one : σ.cochain hσ hS 1 = 0 := by
  have h := σ.ρ_cochain hσ hS 1 1
  have hf : factorSetFun σ (1, 1) = 1 := σ.factorSetFun_one_left hσ 1
  rw [map_one, one_apply_eq_self, mul_one, add_sub_cancel_right, hf, splittingModuleIncl_one] at h
  exact h

/-- The map from a group extension to its splitting module that takes `m * σ g`, for `m` in the
kernel, to `m + ψ g`, where `ψ` is a chosen cochain that lifts `g ↦ [g] - [1]` and whose coboundary
is the factor set of `σ`. It is a crossed homomorphism (`toSplittingModule_mul`). -/
def toSplittingModule (e : E) : σ.splittingModule hσ hS :=
  σ.splittingModuleIncl hσ hS ((factorSetToGroupExtensionEquiv σ hσ hS).symm e).left +
    σ.cochain hσ hS (S.rightHom e)

private theorem toSplittingModule_inl_mul (m : M) (g : G) :
    σ.toSplittingModule hσ hS (S.inl m * σ g) =
      σ.splittingModuleIncl hσ hS m + σ.cochain hσ hS g := by
  rw [toSplittingModule, factorSetToGroupExtensionEquiv_symm_inl_mul]
  simp

private theorem toSplittingModule_section (g : G) :
    σ.toSplittingModule hσ hS (σ g) = σ.cochain hσ hS g := by
  have h := σ.toSplittingModule_inl_mul hσ hS 1 g
  rwa [map_one, one_mul, splittingModuleIncl_one, zero_add] at h

/-- On the kernel, the map to the splitting module is the inclusion. -/
@[simp]
theorem toSplittingModule_inl (m : M) :
    σ.toSplittingModule hσ hS (S.inl m) = σ.splittingModuleIncl hσ hS m := by
  have h := σ.toSplittingModule_inl_mul hσ hS m 1
  rwa [hσ, mul_one, cochain_one, add_zero] at h

/-- The map from a group extension to its splitting module is a crossed homomorphism. -/
theorem toSplittingModule_mul (e e' : E) :
    σ.toSplittingModule hσ hS (e * e') = σ.toSplittingModule hσ hS e +
      (σ.splittingModule hσ hS).ρ (S.rightHom e) (σ.toSplittingModule hσ hS e') := by
  obtain ⟨m, g, rfl⟩ : ∃ m g, e = S.inl m * σ g :=
    ⟨_, _, (inl_factorSetToGroupExtensionEquiv_symm_left_mul σ hσ hS e).symm⟩
  obtain ⟨n, h, rfl⟩ : ∃ m g, e' = S.inl m * σ g :=
    ⟨_, _, (inl_factorSetToGroupExtensionEquiv_symm_left_mul σ hσ hS e').symm⟩
  have hmul : S.inl m * σ g * (S.inl n * σ h) =
      S.inl (m * g • n * factorSetFun σ (g, h)) * σ (g * h) := by
    rw [map_mul, map_mul, σ.inl_smul hS, inl_factorSetFun]
    group
  have hr : S.rightHom (S.inl m * σ g) = g := by simp
  rw [hmul, hr, toSplittingModule_inl_mul, toSplittingModule_inl_mul, toSplittingModule_inl_mul,
    splittingModuleIncl_mul, splittingModuleIncl_mul, splittingModuleIncl_smul, map_add, ρ_cochain]
  abel

/-- The map from a group extension to its splitting module lifts the map `e ↦ [ē] - [1]` to the
augmentation ideal, for `ē` the image of `e` in `G`. -/
theorem splittingModuleProj_toSplittingModule (e : E) :
    Rep.splittingModuleProj _ _ (σ.toSplittingModule hσ hS e) =
      TauCeti.AugmentationIdeal.singleSub ℤ G 1 (S.rightHom e) := by
  have h (m : M) : Rep.splittingModuleProj _ _ (σ.splittingModuleIncl hσ hS m) = 0 :=
    ConcreteCategory.congr_hom (Rep.splittingModuleIncl_comp_splittingModuleProj _ _) _
  rw [toSplittingModule, map_add, proj_cochain, h, zero_add]

/-- **The norm of the splitting module computes the transfer** of a group extension of a finite
group. -/
theorem norm_toSplittingModule [Fintype G] (e : E) :
    (σ.splittingModule hσ hS).ρ.norm (σ.toSplittingModule hσ hS e) =
      σ.splittingModuleIncl hσ hS (S.transfer e) := by
  have key (g : G) : ∃ m, σ g * e = S.inl m * σ (g * S.rightHom e) :=
    S.exists_eq_inl_mul_of_rightHom_eq (by simp)
  choose m hm using key
  have h (g : G) : (σ.splittingModule hσ hS).ρ g (σ.toSplittingModule hσ hS e) =
      σ.splittingModuleIncl hσ hS (m g) + σ.cochain hσ hS (g * S.rightHom e) -
        σ.cochain hσ hS g := by
    have := σ.toSplittingModule_mul hσ hS (σ g) e
    rw [hm, toSplittingModule_inl_mul, toSplittingModule_section, σ.rightHom_section] at this
    rw [this, add_sub_cancel_left]
  have hsum : σ.splittingModuleIncl hσ hS (∏ g, m g) = ∑ g, σ.splittingModuleIncl hσ hS (m g) :=
    map_sum (Rep.splittingModuleIncl (Rep.ofMulDistribMulAction G M)
      (factorSet σ hσ hS).cohomologyClass).hom (fun g ↦ Additive.ofMul (m g)) Finset.univ
  rw [σ.transfer_eq_prod hm, hsum, Representation.norm, LinearMap.sum_apply]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- The cochain terms cancel, because `g ↦ g * ē` permutes `G`.
  rw [Fintype.sum_equiv (Equiv.mulRight (S.rightHom e)) (fun g ↦ σ.cochain hσ hS
    (g * S.rightHom e)) (σ.cochain hσ hS) fun _ ↦ rfl, add_sub_cancel_right]

/-- The map to the splitting module induces a homomorphism from the abelianization to the
coinvariants. -/
private def toCoinvariants : Additive (Group.Abelianization E) →+
    (σ.splittingModule hσ hS).ρ.Coinvariants :=
  (Group.Abelianization.lift (MonoidHom.mk' (M := E)
    (G := Multiplicative (σ.splittingModule hσ hS).ρ.Coinvariants)
    (fun e ↦ .ofAdd (Representation.Coinvariants.mk _ (σ.toSplittingModule hσ hS e)))
    fun e e' ↦ by
      rw [toSplittingModule_mul, map_add, Representation.Coinvariants.mk_self_apply, ofAdd_add])
    ).toAdditiveLeft

private theorem toCoinvariants_of (e : E) :
    σ.toCoinvariants hσ hS (.ofMul (Group.Abelianization.of e)) =
      Representation.Coinvariants.mk _ (σ.toSplittingModule hσ hS e) := by
  simp [toCoinvariants]

/-- The linear map on the splitting module that induces the inverse of `toCoinvariants`. -/
private theorem exists_linearMap_abelianization :
    ∃ θ : σ.splittingModule hσ hS →ₗ[ℤ] Additive (Group.Abelianization E),
      (∀ m, θ (σ.splittingModuleIncl hσ hS m) = .ofMul (Group.Abelianization.of (S.inl m))) ∧
      (∀ g, θ (σ.cochain hσ hS g) = .ofMul (Group.Abelianization.of (σ g))) ∧
      ∀ g, θ ∘ₗ (σ.splittingModule hσ hS).ρ g = θ := by
  obtain ⟨θ, hθ, hθ'⟩ := Rep.exists_linearMap_splittingModule (σ.proj_cochain hσ hS)
    (σ.cochain_one hσ hS) (Group.Abelianization.of.comp S.inl).toAdditive.toIntLinearMap
    (w := fun g ↦ .ofMul (Group.Abelianization.of (σ g))) (by rw [hσ, map_one, ofMul_one])
  have hθi (m : M) : θ (σ.splittingModuleIncl hσ hS m) =
      .ofMul (Group.Abelianization.of (S.inl m)) := hθ _
  -- Conjugate elements have the same class in the abelianization.
  have hinl (g : G) (m : M) :
      θ ((σ.splittingModule hσ hS).ρ g (σ.splittingModuleIncl hσ hS m)) =
        θ (σ.splittingModuleIncl hσ hS m) := by
    rw [← splittingModuleIncl_smul, hθi, hθi, σ.inl_smul hS]
    simp
  refine ⟨θ, hθi, hθ', fun g ↦ LinearMap.ext_on
    (Rep.span_range_splittingModuleIncl_union_eq_top (σ.proj_cochain hσ hS)) ?_⟩
  rintro _ (⟨m, rfl⟩ | ⟨h, rfl⟩)
  · exact hinl g m.toMul
  · rw [LinearMap.comp_apply, ρ_cochain, map_sub, map_add, hθi, hθ', hθ', hθ',
      ← ofMul_mul, ← map_mul, ← section_mul, map_mul, ofMul_mul, add_sub_cancel_left]

private theorem bijective_toCoinvariants : Function.Bijective (σ.toCoinvariants hσ hS) := by
  obtain ⟨θ, hθi, hθ', hinv⟩ := σ.exists_linearMap_abelianization hσ hS
  have hleft (x : Additive (Group.Abelianization E)) :
      Representation.Coinvariants.lift _ θ hinv (σ.toCoinvariants hσ hS x) = x := by
    induction x using Additive.rec with | ofMul x => ?_
    obtain ⟨e, rfl⟩ : ∃ e, Group.Abelianization.of e = x := QuotientGroup.mk_surjective x
    rw [toCoinvariants_of, Representation.Coinvariants.lift_mk, toSplittingModule, map_add, hθi,
      hθ', ← ofMul_mul, ← map_mul, inl_factorSetToGroupExtensionEquiv_symm_left_mul]
  have hinl (m : M) : σ.toCoinvariants hσ hS (θ (σ.splittingModuleIncl hσ hS m)) =
      Representation.Coinvariants.mk _ (σ.splittingModuleIncl hσ hS m) := by
    rw [hθi, toCoinvariants_of, toSplittingModule_inl]
  have hright (b : σ.splittingModule hσ hS) :
      σ.toCoinvariants hσ hS (θ b) = Representation.Coinvariants.mk _ b := by
    have hb : b ∈ Submodule.span ℤ _ := Rep.span_range_splittingModuleIncl_union_eq_top
      (σ.proj_cochain hσ hS) ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m, rfl⟩ | ⟨h, rfl⟩ := hb
      · exact hinl m.toMul
      · rw [hθ', toCoinvariants_of, toSplittingModule_section]
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul n x _ hx =>
      -- The `ℤ`-module structures of the modules involved are only propositionally equal.
      refine (congrArg _ (θ.map_smul n x)).trans ((map_zsmul _ n _).trans ?_)
      rw [hx]
      exact (map_zsmul (Representation.Coinvariants.mk _).toAddMonoidHom n x).symm.trans
        (congrArg _ (int_smul_eq_zsmul _ n x).symm)
  refine ⟨Function.LeftInverse.injective hleft, fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  exact ⟨θ b, hright b⟩

/-- **The abelianization of a group extension is the group of coinvariants of its splitting
module.** The isomorphism is induced by `toSplittingModule`. -/
def abelianizationEquivCoinvariants : Additive (Group.Abelianization E) ≃+
    (σ.splittingModule hσ hS).ρ.Coinvariants :=
  AddEquiv.ofBijective _ (σ.bijective_toCoinvariants hσ hS)

@[simp]
theorem abelianizationEquivCoinvariants_of (e : E) :
    σ.abelianizationEquivCoinvariants hσ hS (.ofMul (Group.Abelianization.of e)) =
      Representation.Coinvariants.mk _ (σ.toSplittingModule hσ hS e) :=
  σ.toCoinvariants_of hσ hS e

end Section

/-- If the Tate cohomology group `H⁻¹_T(G, B)` vanishes for the splitting module `B` of a group
extension, the transfer is injective on the abelianization. -/
theorem InducesAction.injective_abelianizationTransfer_of_isZero [Fintype G]
    (hS : S.InducesAction) (σ : S.Section) (hσ : σ 1 = 1)
    (h : IsZero (tateCohomology (σ.splittingModule hσ hS) (-1))) :
    Function.Injective hS.abelianizationTransfer := by
  have := ModuleCat.subsingleton_of_isZero h
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨e, rfl⟩ : ∃ e, Group.Abelianization.of e = x := QuotientGroup.mk_surjective x
  have he : S.transfer e = 1 := by
    rw [← hS.coe_abelianizationTransfer_of, hx, OneMemClass.coe_one]
  have hn : σ.toSplittingModule hσ hS e ∈ LinearMap.ker (σ.splittingModule hσ hS).ρ.norm := by
    rw [LinearMap.mem_ker, σ.norm_toSplittingModule, he, σ.splittingModuleIncl_one]
  have hk := (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff ⟨_, hn⟩).1 (Subsingleton.elim _ _)
  refine Additive.ofMul.injective ((σ.abelianizationEquivCoinvariants hσ hS).injective ?_)
  rw [σ.abelianizationEquivCoinvariants_of, ofMul_one, map_zero]
  exact (Representation.Coinvariants.mk_eq_zero _).2 hk

/-- If the Tate cohomology group `H⁰_T(G, B)` vanishes for the splitting module `B` of a group
extension, every fixed point of the kernel is a value of the transfer. -/
theorem InducesAction.surjective_abelianizationTransfer_of_isZero [Fintype G]
    (hS : S.InducesAction) (σ : S.Section) (hσ : σ 1 = 1)
    (h : IsZero (tateCohomology (σ.splittingModule hσ hS) 0)) :
    Function.Surjective hS.abelianizationTransfer := by
  have := ModuleCat.subsingleton_of_isZero h
  rintro ⟨a, ha⟩
  have hinv : σ.splittingModuleIncl hσ hS a ∈ (σ.splittingModule hσ hS).ρ.invariants := fun g ↦ by
    rw [← σ.splittingModuleIncl_smul, ha g]
  obtain ⟨b, hb⟩ := (TauCeti.TateCohomology.H0π_eq_zero_iff ⟨_, hinv⟩).1 (Subsingleton.elim _ _)
  -- `b` has the class of some `φ e` in the coinvariants, so the two have the same norm.
  obtain ⟨x, hx⟩ := (σ.abelianizationEquivCoinvariants hσ hS).surjective
    (Representation.Coinvariants.mk _ b)
  obtain ⟨e, he⟩ : ∃ e, Group.Abelianization.of e = x.toMul := QuotientGroup.mk_surjective x.toMul
  obtain rfl : Additive.ofMul (Group.Abelianization.of e) = x := congrArg Additive.ofMul he
  refine ⟨Group.Abelianization.of e, Subtype.ext (σ.splittingModuleIncl_injective hσ hS ?_)⟩
  rw [hS.coe_abelianizationTransfer_of, ← σ.norm_toSplittingModule, ← sub_eq_zero]
  refine Eq.trans ?_ (LinearMap.mem_ker.1 (Representation.Coinvariants.ker_le_ker_norm _
    ((Representation.Coinvariants.mk_eq_iff _).1
      ((σ.abelianizationEquivCoinvariants_of hσ hS e).symm.trans hx))))
  rw [map_sub, hb, Submodule.subtype_apply]

/-- **The abelianization of a group extension under Tate's hypotheses.** Let
`1 → M → E → G → 1` be an extension of a finite group `G` by a `G`-module `M`. Suppose that
`H¹(T, M) = 0` and that `H²(T, M)` has `#T` elements for every subgroup `T` of `G` of prime-power
order, and that `#G` divides the order of the class of the extension. Then the transfer induces an
isomorphism from the abelianization of `E` to the fixed points of `G` in `M`.

The class of the factor set does not depend on the normalized section `σ`
(`TauCeti.GroupExtension.cohomologyClass_factorSet_eq`). -/
theorem InducesAction.bijective_abelianizationTransfer [Finite G] (hS : S.InducesAction)
    (σ : S.Section) (hσ : σ 1 = 1)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (T : Subgroup G), IsPGroup p T →
      IsZero (groupCohomology (Rep.res T.subtype (Rep.ofMulDistribMulAction G M)) 1))
    (h2 : ∀ (p : ℕ) [Fact p.Prime] (T : Subgroup G), IsPGroup p T →
      Nat.card (groupCohomology (Rep.res T.subtype (Rep.ofMulDistribMulAction G M)) 2) =
        Nat.card T)
    (hu : Nat.card G ∣ addOrderOf (factorSet σ hσ hS).cohomologyClass) :
    Function.Bijective hS.abelianizationTransfer := by
  let _ := Fintype.ofFinite G
  have hB (n : ℤ) : IsZero (tateCohomology (σ.splittingModule hσ hS) n) := by
    refine TauCeti.TateCohomology.isZero_of_forall_isZero_res _ (fun T _ n ↦ ?_) n
    refine TauCeti.TateCohomology.isZero_res_splittingModule _ _ h1 (fun p _ T hT x ↦ ?_)
      (fun _ _ T _ ↦ .of_equiv _ (Int.quotientSpanNatEquivZMod (Nat.card T)).symm.toEquiv)
      (fun p _ T hT ↦ (h2 p T hT).trans (Int.card_ideal_quot _).symm) T n
    have hp : p ^ padicValNat p (Nat.card G) ∣ Nat.card G := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    have hx := groupCohomology.zmultiples_map_subtype_eq_top (hp.trans hu) hT (h2 p T hT)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hx ▸ AddSubgroup.mem_top x)
    exact ⟨m, (int_smul_eq_zsmul _ m _).trans hm⟩
  exact ⟨hS.injective_abelianizationTransfer_of_isZero σ hσ (hB _),
    hS.surjective_abelianizationTransfer_of_isZero σ hσ (hB _)⟩

end SplittingModule

/-! ### Consequences of the injectivity of the induced map -/

section Injective

variable {M E G : Type*} [CommGroup M] [Group E] [Group G] [MulDistribMulAction G M]
  {S : GroupExtension M E G}

/-- If the transfer is injective on the abelianization, its kernel is the commutator subgroup. -/
theorem InducesAction.ker_transfer_eq_commutator [Finite G] (hS : S.InducesAction)
    (h : Function.Injective hS.abelianizationTransfer) : S.transfer.ker = commutator E := by
  ext e
  rw [MonoidHom.mem_ker, ← hS.coe_abelianizationTransfer_of, OneMemClass.coe_eq_one,
    map_eq_one_iff _ h, Group.Abelianization.of_eq_one_iff]

/-- If the transfer is injective on the abelianization, the transfer of `e` is a norm from the
kernel exactly when the image of `e` in the quotient lies in the commutator subgroup. So the
transfer identifies the abelianization of `G` with the quotient of its image by the norms. -/
theorem InducesAction.exists_transfer_eq_prod_smul_iff [Fintype G] (hS : S.InducesAction)
    (h : Function.Injective hS.abelianizationTransfer) (e : E) :
    (∃ m : M, S.transfer e = ∏ g : G, g • m) ↔ S.rightHom e ∈ commutator G := by
  rw [← map_commutator_of_surjective S.rightHom_surjective, ← hS.ker_transfer_eq_commutator h]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(S.inl m)⁻¹ * e, ?_, by simp⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hS.transfer_inl, hm, inv_mul_cancel]
  · rintro ⟨k, hk, hke⟩
    obtain ⟨m, hm⟩ := hS.exists_transfer_eq_prod_smul_mul hke.symm
    exact ⟨m, by rw [hm, MonoidHom.mem_ker.1 hk, mul_one]⟩

end Injective

end GroupExtension
