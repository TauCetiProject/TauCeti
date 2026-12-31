/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Localization.Away.LinearMap

/-!
# Group-like elements of flat coalgebras over a discrete valuation ring

Let `C` be a flat coalgebra over a unique factorization domain `R` with fraction field `K`, for
instance the coordinate algebra of a flat affine group scheme over `R`. Every group-like element of
`K ⊗[R] C` comes from a group-like element of `C`: characters of the generic fibre extend to the
model. Indeed, if `x` is group-like with `d • x = 1 ⊗ a`, then `d • Δ a = a ⊗ a`, so `a` is
divisible by every prime factor of `d`. Hence a morphism of generic fibres `K ⊗[R] D → K ⊗[R] C`
is integral as soon as `D` is spanned by group-like elements.

Now let `R` be a discrete valuation ring and `F` a field over its residue field. If `F ⊗[R] C` is
spanned by group-like elements and `C` is separated for the maximal ideal, distinct group-like
elements of `C` stay distinct in `F ⊗[R] C`: if `a` and `b` agree there, then `a - b = ϖⁿ y` makes
`y` skew-primitive on the special fibre, hence zero there. It follows that `C` is spanned by
group-like elements as soon as both `K ⊗[R] C` and `F ⊗[R] C` are. In terms of groups, a flat affine
group scheme over `R` with separated coordinate algebra, whose generic and special fibres are
diagonalizable, is diagonalizable.

The separation hypothesis cannot be dropped: `C` may be the subring of `K[t, t⁻¹]` consisting of the
`f` with `f(1) ∈ R`, whose special fibre is trivial.

## Main results

* `IsGroupLikeElem.exists_one_tmul_eq`: group-like elements of the generic fibre are integral.
* `TauCeti.Subcoalgebra.exists_one_tmul_eq_apply_one_tmul`: morphisms of generic fibres out of a
  coalgebra spanned by group-like elements are integral.
* `IsGroupLikeElem.eq_of_one_tmul_eq_one_tmul`: group-like elements are determined by their
  reductions.
* `TauCeti.Subcoalgebra.groupLikeSetSpan_eq_top_of_baseChange`: a coalgebra whose generic and
  special fibres are spanned by group-like elements is spanned by group-like elements.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé X, for the rigidity of groups
  of multiplicative type.
-/

public section

open Coalgebra IsLocalRing
open scoped TensorProduct nonZeroDivisors

section UniqueFactorizationMonoid

variable {R C K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Characters extend to a flat model.** Every group-like element of the generic fibre
`K ⊗[R] C` of a flat coalgebra `C` over a unique factorization domain `R` comes from a group-like
element of `C`. -/
theorem IsGroupLikeElem.exists_one_tmul_eq {x : K ⊗[R] C} (hx : IsGroupLikeElem K x) :
    ∃ a : C, IsGroupLikeElem R a ∧ 1 ⊗ₜ[R] a = x := by
  obtain ⟨⟨a, d, hd⟩, hda⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K C 1) x
  replace hda : algebraMap R K d • x = 1 ⊗ₜ[R] a := by
    simpa only [Submonoid.mk_smul, TensorProduct.mk_apply, algebraMap_smul] using hda
  replace hd : d ≠ 0 := nonZeroDivisors.ne_zero hd
  -- It suffices to find `a` with `1 ⊗ a = x`: it is then group-like by flatness.
  suffices h : ∃ a : C, 1 ⊗ₜ[R] a = x by
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, (TauCeti.isGroupLikeElem_one_tmul_iff_of_flat a).1 hx, rfl⟩
  induction d using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact absurd rfl hd
  | h₂ u hu =>
    obtain ⟨u, rfl⟩ := hu
    exact ⟨(↑u⁻¹ : R) • a, by
      rw [TensorProduct.tmul_smul, ← hda, algebraMap_smul, smul_smul, u.inv_mul, one_smul]⟩
  | h₃ d p hd0 hp ih =>
    -- Compare the comultiplications of `(p * d) • x` and `1 ⊗ a`.
    have key : (p * d) • comul (R := R) a = a ⊗ₜ[R] a := by
      apply Module.Flat.tensorProduct_mk_injective (R := R) (S := K) (M := C ⊗[R] C)
      let e := TensorProduct.AlgebraTensorModule.distribBaseChange R K C C
      apply e.injective
      have h : e (1 ⊗ₜ[R] comul a) = algebraMap R K (p * d) • x ⊗ₜ[K] x := by
        rw [← TauCeti.Coalgebra.baseChange_comul_tmul, ← hda, map_smul, hx.comul_eq_tmul_self]
      calc e (1 ⊗ₜ[R] ((p * d) • comul a))
          = algebraMap R K (p * d) • e (1 ⊗ₜ[R] comul a) := by
            rw [TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul]
        _ = (algebraMap R K (p * d) • x) ⊗ₜ[K] (algebraMap R K (p * d) • x) := by
            rw [h, TensorProduct.smul_tmul_smul, smul_smul]
        _ = e (1 ⊗ₜ[R] (a ⊗ₜ[R] a)) := by
            rw [hda, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    obtain ⟨b, rfl⟩ := Module.Flat.exists_smul_eq_of_tmul_self_eq_smul
      ((Ideal.span_singleton_prime hp.ne_zero).2 hp) (key.symm.trans (mul_smul ..))
    refine ih b ?_ hd0
    rw [TensorProduct.tmul_smul, map_mul, mul_smul, algebraMap_smul] at hda
    have : Module.IsTorsionFree R (K ⊗[R] C) := .trans_faithfulSMul R K _
    exact smul_right_injective _ hp.ne_zero hda

/-- **Morphisms to a diagonalizable group extend to flat models.** Let `C` and `D` be coalgebras
over a unique factorization domain `R` with fraction field `K`, with `C` flat and `D` spanned by
group-like elements. Every morphism `K ⊗[R] D → K ⊗[R] C` of coalgebras carries `D` into `C`. -/
theorem TauCeti.Subcoalgebra.exists_one_tmul_eq_apply_one_tmul {D F : Type*} [AddCommGroup D]
    [Module R D] [Coalgebra R D] (hD : groupLikeSetSpan (R := R) (C := D) Set.univ = ⊤)
    [FunLike F (K ⊗[R] D) (K ⊗[R] C)] [CoalgHomClass F K (K ⊗[R] D) (K ⊗[R] C)] (φ : F) (d : D) :
    ∃ c : C, 1 ⊗ₜ[R] c = φ (1 ⊗ₜ[R] d) := by
  let f : D →ₗ[R] K ⊗[R] C :=
    (φ : K ⊗[R] D →ₗ[K] K ⊗[R] C).restrictScalars R ∘ₗ TensorProduct.mk R K D 1
  suffices h : f.range ≤ (TensorProduct.mk R K C 1).range from h ⟨d, rfl⟩
  rw [LinearMap.range_eq_map, ← groupLikeSetSpan_eq_top_iff_span_eq_top.1 hD,
    Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨c, -, hc⟩ := ((g.isGroupLikeElem_val.one_tmul K).map φ).exists_one_tmul_eq
  exact ⟨c, hc⟩

end UniqueFactorizationMonoid

section DiscreteValuationRing

variable {R C : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup C]
  [Module R C] [Coalgebra R C] [Module.Flat R C] [IsHausdorff (maximalIdeal R) C]
  {F : Type*} [Field F] [Algebra R F] [IsLocalHom (algebraMap R F)]

/-- **Group-like elements are determined by their reductions.** Let `C` be a flat separated
coalgebra over a discrete valuation ring `R`, and `F` a field over the residue field of `R` such
that `F ⊗[R] C` is spanned by group-like elements. Two group-like elements of `C` with the same
image in `F ⊗[R] C` are equal. -/
theorem IsGroupLikeElem.eq_of_one_tmul_eq_one_tmul
    (hF : TauCeti.Subcoalgebra.groupLikeSetSpan (R := F) (C := F ⊗[R] C) Set.univ = ⊤)
    {a b : C} (ha : IsGroupLikeElem R a) (hb : IsGroupLikeElem R b)
    (h : (1 : F) ⊗ₜ[R] a = 1 ⊗ₜ[R] b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : (maximalIdeal R).map (algebraMap R F) = ⊥ := by
    simpa only [maximalIdeal_eq_bot, le_bot_iff] using map_maximalIdeal_le (algebraMap R F)
  -- If `a - b = ϖⁿ y`, then `y` reduces to a skew-primitive element, so it is divisible by `ϖ`.
  have step (n : ℕ) : ∃ y : C, ϖ ^ n • y = a - b := by
    induction n with
    | zero => exact ⟨a - b, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have hy' : comul (R := R) y = y ⊗ₜ[R] a + b ⊗ₜ[R] y := by
        apply smul_right_injective _ (pow_ne_zero n hϖ.ne_zero)
        have h₁ : ϖ ^ n • comul (R := R) y = a ⊗ₜ[R] a - b ⊗ₜ[R] b := by
          rw [← map_smul, hy, map_sub, ha.comul_eq_tmul_self, hb.comul_eq_tmul_self]
        have h₂ : ϖ ^ n • y ⊗ₜ[R] a = (a - b) ⊗ₜ[R] a := by rw [TensorProduct.smul_tmul', hy]
        have h₃ : ϖ ^ n • b ⊗ₜ[R] y = b ⊗ₜ[R] (a - b) := by rw [← TensorProduct.tmul_smul, hy]
        simp only [smul_add, h₁, h₂, h₃, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
        abel
      have hy0 : (1 : F) ⊗ₜ[R] y = 0 := by
        refine TauCeti.Subcoalgebra.eq_zero_of_groupLikeSetSpan_eq_top_of_comul_eq_tmul_add_tmul hF
          (hb.one_tmul F).comul_eq_tmul_self ?_
        rw [TauCeti.Coalgebra.baseChange_comul_tmul, hy', TensorProduct.tmul_add, map_add,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, h]
      have hyϖ : y ∈ maximalIdeal R • (⊤ : Submodule R C) :=
        Module.Flat.mem_smul_top_of_one_tmul_mem (S := F)
          (by rw [hm, ← maximalIdeal_eq_bot, maximalIdeal_comap])
          (by rw [hy0]; exact zero_mem _)
      rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at hyϖ
      obtain ⟨z, -, rfl⟩ := hyϖ
      exact ⟨z, by rw [← hy, smul_smul, pow_succ]⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal R) _ fun n ↦ ?_
  obtain ⟨y, hy⟩ := step n
  rw [SModEq.zero, ← hy]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ((mem_maximalIdeal _).2 hϖ.not_isUnit) n) trivial

namespace TauCeti.Subcoalgebra

/-- The linear combinations of group-like elements stay independent over a field `L`, as long as
distinct group-like elements stay distinct. -/
private theorem injective_lTensor_linearCombination_groupLikeVal {R C : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] (L : Type*) [Field L] [Algebra R L]
    (h : Function.Injective fun g : GroupLike R C ↦ (1 : L) ⊗ₜ[R] g.val) :
    Function.Injective
      ((Finsupp.linearCombination R (GroupLike.val (R := R) (A := C))).lTensor L) := by
  have hli : LinearIndependent L fun g : GroupLike R C ↦ (1 : L) ⊗ₜ[R] g.val :=
    (linearIndep_groupLikeVal (R := L) (A := L ⊗[R] C)).comp
      (fun g : GroupLike R C ↦ ⟨_, g.isGroupLikeElem_val.one_tmul L⟩) fun _ _ hgh ↦
        h (congrArg GroupLike.val hgh)
  classical
  rw [LinearIndependent, ← LinearMap.coe_restrictScalars R, Finsupp.linearCombination_one_tmul,
    LinearMap.coe_comp] at hli
  exact (Function.Injective.of_comp_iff' _ (LinearEquiv.bijective _)).1 hli

/-- **Diagonalizability can be checked on the fibres.** Let `C` be a flat separated coalgebra over a
discrete valuation ring `R` with fraction field `K`, and `F` a field over the residue field of `R`.
If `K ⊗[R] C` and `F ⊗[R] C` are spanned by group-like elements, then so is `C`. -/
theorem groupLikeSetSpan_eq_top_of_baseChange {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (hK : groupLikeSetSpan (R := K) (C := K ⊗[R] C) Set.univ = ⊤)
    (hF : groupLikeSetSpan (R := F) (C := F ⊗[R] C) Set.univ = ⊤) :
    groupLikeSetSpan (R := R) (C := C) Set.univ = ⊤ := by
  rw [groupLikeSetSpan_eq_top_iff_span_eq_top] at hK ⊢
  let f := Finsupp.linearCombination R (GroupLike.val (R := R) (A := C))
  suffices h : Function.Bijective f by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top.2 h.surjective]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away ϖ K := hϖ.isLocalizationAway_fractionRing
  have hker : RingHom.ker (algebraMap R F) = Ideal.span {ϖ} := by
    rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot, maximalIdeal_comap, hϖ.maximalIdeal_eq]
  -- It suffices that `f` is injective over `F` and bijective over `K`.
  refine LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat K
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
    (LinearMap.injective_lTensor_quotient_of_injective_lTensor F hker <|
      injective_lTensor_linearCombination_groupLikeVal F fun g h hgh ↦ GroupLike.val_injective <|
        g.isGroupLikeElem_val.eq_of_one_tmul_eq_one_tmul hF h.isGroupLikeElem_val hgh)
    ⟨injective_lTensor_linearCombination_groupLikeVal K <|
      (Module.Flat.tensorProduct_mk_injective (R := R) (S := K) C).comp GroupLike.val_injective, ?_⟩
  -- Every character of the generic fibre is integral.
  rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.range_eq_top, eq_top_iff, ← hK,
    Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, hc, hcx⟩ := x.isGroupLikeElem_val.exists_one_tmul_eq
  exact ⟨1 ⊗ₜ Finsupp.single ⟨c, hc⟩ 1, by simp [f, hcx]⟩

end TauCeti.Subcoalgebra

end DiscreteValuationRing
