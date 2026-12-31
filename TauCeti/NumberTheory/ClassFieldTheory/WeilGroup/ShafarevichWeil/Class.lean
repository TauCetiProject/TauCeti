/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Relative.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ShafarevichWeil.Basic
public import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.GroupTheory.GroupExtension.Cohomology.Map

/-!
# The theorem of Shafarevich and Weil

Let `L/K` be a finite Galois extension of nonarchimedean local fields, embedded in `Kˢ` by `ι`. The
quotient of the Weil group `W_K` by the closed commutator subgroup of `W_L` is an extension

`1 → Lˣ → W_K / closure [W_L, W_L] → Gal(L/K) → 1`

(`weilQuotientExtension K L ι`). The theorem of Shafarevich and Weil says that its class in
`H²(Gal(L/K), Lˣ)` is the fundamental class of `L/K`: the class whose local invariant is `1/[L:K]`.
The sign is that of the arithmetic normalization of the Artin map, in which uniformizers correspond
to arithmetic Frobenius lifts.

## The proof

* For `L/K` unramified of degree `n`, let `φ ∈ W_K` have degree `1`. Then `φ ^ n` lies in `W_L`, and
  it represents the Artin symbol of a uniformizer of `K`. This determines the class.
* For a tower `K ⊆ L ⊆ M` the projection of the extension of `M` to that of `L` is the norm on the
  kernels. So the class of `L` inflates to `[M:L]` times the class of `M`.
* In general, compare `L` with the unramified extension of the same degree in their compositum.

## Main results

* `TauCeti.ClassFieldTheory.invMap_relBrInfl_cohomologyClass_factorSet_weilQuotientExtension`: the
  class of the extension has invariant `1/[L:K]`.
* `TauCeti.ClassFieldTheory.nonempty_equiv_weilQuotientExtension_iff`: an extension of `Gal(L/K)` by
  `Lˣ` with the Galois action is equivalent to it exactly when its class has invariant `1/[L:K]`.
* `TauCeti.ClassFieldTheory.nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension`: the
  extension is equivalent to the relative Weil group of `L/K`.
* `relBrInfl_cohomologyClass_factorSet_weilQuotientExtension_eq_finrank_nsmul`:
  the classes of the layers of a tower.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
* A. Weil, *Sur la théorie du corps de classes*, J. Math. Soc. Japan 3 (1951).
-/

public section

noncomputable section

open TauCeti.GroupExtension

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

/-! ### Towers -/

section Tower

variable [Normal K L]
variable {M : Type} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [Normal K M] [FiniteDimensional K M] [Algebra L M]
  [IsScalarTower K L M] (κ : M →ₐ[K] SeparableClosure K)

/-- **The classes of the layers of a tower.** For `K ⊆ L ⊆ M` with `L/K` and `M/K` normal, the
class of `W_K / closure [W_L, W_L]` is `[M:L]` times the class of `W_K / closure [W_M, W_M]` in the
Brauer group of `K`. -/
theorem relBrInfl_cohomologyClass_factorSet_weilQuotientExtension_eq_finrank_nsmul
    (σ : (weilQuotientExtension K L (κ.comp (IsScalarTower.toAlgHom K L M))).Section) (hσ : σ 1 = 1)
    (τ : (weilQuotientExtension K M κ).Section) (hτ : τ 1 = 1) :
    relBrInfl K L (κ.comp (IsScalarTower.toAlgHom K L M))
        (factorSet σ hσ (inducesAction_weilQuotientExtension _)).cohomologyClass =
      Module.finrank L M • relBrInfl K M κ
        (factorSet τ hτ (inducesAction_weilQuotientExtension κ)).cohomologyClass := by
  classical
  have : Algebra.IsSeparable K M := .of_algHom K (SeparableClosure K) κ
  have : IsGalois K M := {}
  have : IsGalois L M := .tower_top_of_isGalois K L M
  -- `N_{M/L}` is the product over the kernel of `Gal(M/K) → Gal(L/K)`
  have hnorm (x : Mˣ) : Units.map (algebraMap L M : L →* M) (Algebra.normUnits L x) =
      ∏ k : (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker, (k : Gal(M/K)) • x := by
    have h := MonoidHom.prod_fiber_smul_eq_unitsMap_smul_normUnits
      (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))
      (fun g y ↦ AlgEquiv.restrictNormal_commutes g L y) 1 x
    rw [one_smul] at h
    exact h.symm.trans (Finset.prod_subtype _ (by simp [MonoidHom.mem_ker]) _)
  have hdeg : Module.finrank L M =
      Nat.card (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker :=
    MonoidHom.finrank_eq_natCard_ker_of_restrictNormalHom _ (MulEquiv.refl _) (MonoidHom.id _)
      Function.injective_id fun _ ↦ rfl
  rw [← relBrInfl_map K L M κ, unitsInflationHom_eq_mapOfMulDistribMulAction,
    map_cohomologyClass_factorSet_eq_natCard_nsmul (AlgEquiv.restrictNormalHom L)
      (Algebra.normUnits L) _ _ hnorm (QuotientGroup.mapOfLE (weilCommutatorSubgroup_le K L M κ))
      (MonoidHom.ext fun x ↦ mapOfLE_weilQuotientExtension_inl κ x)
      (MonoidHom.ext fun e ↦ weilQuotientExtension_rightHom_mapOfLE κ e)
      (inducesAction_weilQuotientExtension κ) _ τ hτ, map_nsmul, hdeg]

/-- If the layers `L` and `L'` of `M` have the same degree over `K`, then the classes of
`W_K / closure [W_L, W_L]` and `W_K / closure [W_L', W_L']` agree in the Brauer group of `K`. -/
private theorem relBrInfl_cohomologyClass_factorSet_eq_of_finrank_eq {L' : Type} [Field L']
    [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [Algebra K L']
    [ValuativeExtension K L'] [FiniteDimensional K L'] [Normal K L'] [Algebra L' M]
    [IsScalarTower K L' M] (hdeg : Module.finrank K L = Module.finrank K L')
    (σ : (weilQuotientExtension K L (κ.comp (IsScalarTower.toAlgHom K L M))).Section) (hσ : σ 1 = 1)
    (σ' : (weilQuotientExtension K L' (κ.comp (IsScalarTower.toAlgHom K L' M))).Section)
    (hσ' : σ' 1 = 1) :
    relBrInfl K L (κ.comp (IsScalarTower.toAlgHom K L M))
        (factorSet σ hσ (inducesAction_weilQuotientExtension _)).cohomologyClass =
      relBrInfl K L' (κ.comp (IsScalarTower.toAlgHom K L' M))
        (factorSet σ' hσ' (inducesAction_weilQuotientExtension _)).cohomologyClass := by
  have hM : Module.finrank L M = Module.finrank L' M := by
    refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := L)) ?_
    rw [Module.finrank_mul_finrank, hdeg, Module.finrank_mul_finrank]
  let τ := normalizeSection (weilQuotientExtension K M κ).surjInvRightHom
  rw [relBrInfl_cohomologyClass_factorSet_weilQuotientExtension_eq_finrank_nsmul κ σ hσ τ
      (normalizeSection_one _), hM,
    ← relBrInfl_cohomologyClass_factorSet_weilQuotientExtension_eq_finrank_nsmul κ σ' hσ']

end Tower

/-! ### The invariant of the class -/

variable (ι : L →ₐ[K] SeparableClosure K)

/-- The theorem of Shafarevich and Weil for an unramified extension, in terms of the invariant of
the unramified layer. -/
private theorem unramifiedInv_cohomologyClass_factorSet_weilQuotientExtension [IsGalois K L]
    [IsUnramified K L] (σ : (weilQuotientExtension K L ι).Section) (hσ : σ 1 = 1) :
    unramifiedInv K L
        (factorSet σ hσ (inducesAction_weilQuotientExtension ι)).cohomologyClass =
      ((1 / Module.finrank K L : ℚ) : AddCircle (1 : ℚ)) := by
  let S := weilQuotientExtension K L ι
  have hS : S.InducesAction := inducesAction_weilQuotientExtension ι
  have hg := mem_zpowers_frobeniusAlgEquiv K L
  set g := frobeniusAlgEquiv (K := K) (L := L)
  obtain ⟨φ, hφ⟩ := surjective_weilDegree K (Multiplicative.ofAdd 1)
  have hφg : weilRestrict K L ι φ = g := by
    rw [weilRestrict_eq_frobeniusAlgEquiv_zpow, hφ, toAdd_ofAdd, zpow_one]
  -- the `n`-th power of `φ` lies in `W_L`, where it represents the Artin symbol of some `y ∈ Lˣ`
  obtain ⟨v, hv⟩ : φ ^ orderOf g ∈ (weilTransfer K L ι).range := by
    rw [range_weilTransfer_eq_ker_weilRestrict, MonoidHom.mem_ker, map_pow, hφg,
      pow_orderOf_eq_one]
  obtain ⟨y, hy⟩ := surjective_weilArtinMap L v
  have hinl : (φ : WeilQuotient K L ι) ^ orderOf g = S.inl y := by
    rw [weilQuotientExtension_inl_eq_mk ι hy.symm, hv, QuotientGroup.mk_pow]
  -- `y` is a uniformizer of `L`, by comparison of degrees
  have hvdeg : weilDegree L v = Multiplicative.ofAdd 1 := by
    have h := weilDegree_weilTransfer ι v
    rw [hv, map_pow, hφ, orderOf_frobeniusAlgEquiv] at h
    exact (pow_left_injective (inertiaDegree_pos (K := K) (L := L)).ne' h).symm
  have hyval : normalizedValuation L y = Multiplicative.ofAdd 1 := by
    rw [← weilDegreeAbelianization_weilArtinMap, hy, weilDegreeAbelianization_mk, hvdeg]
  -- `y` commutes with `φ`, so it lies in `Kˣ`
  have hfix : g • y = y := by
    have hφ' : S.rightHom (φ : WeilQuotient K L ι) = g :=
      (weilQuotientExtension_rightHom_mk ι φ).trans hφg
    apply S.inl_injective
    rw [← hφ', hS.inl_smul, ← hinl, ← pow_succ', pow_succ, mul_inv_cancel_right]
  obtain ⟨a, rfl⟩ := exists_unitsMap_eq_of_smul_eq hg hfix
  rw [IsUnramified.normalizedValuation_algebraMap] at hyval
  rw [cohomologyClass_factorSet_eq_cyclicClass hg hS σ hσ
    ((weilQuotientExtension_rightHom_mk ι φ).trans hφg) hinl, ← unramifiedClass_eq_cyclicClass,
    unramifiedInv_unramifiedClass_of_isUniformizer ((isUniformizer_def a).2 hyval)]

variable [Normal K L]

/-- **The theorem of Shafarevich and Weil.** For a finite Galois extension `L/K` of nonarchimedean
local fields, the class of `1 → Lˣ → W_K / closure [W_L, W_L] → Gal(L/K) → 1` has local invariant
`1/[L:K]`: it is the fundamental class of `L/K`. Normality is enough as a hypothesis, since the
embedding `ι` of `L` in `Kˢ` makes `L/K` separable. -/
theorem invMap_relBrInfl_cohomologyClass_factorSet_weilQuotientExtension
    (σ : (weilQuotientExtension K L ι).Section) (hσ : σ 1 = 1) :
    invMap K (relBrInfl K L ι
        (factorSet σ hσ (inducesAction_weilQuotientExtension ι)).cohomologyClass) =
      ((1 / Module.finrank K L : ℚ) : AddCircle (1 : ℚ)) := by
  -- the unramified extension `L'` of the degree of `L`, and the compositum `M` of `L` and `L'`
  let L' := unramifiedExtension K (SeparableClosure K) (Module.finrank K L)
  let M := ι.fieldRange ⊔ L'
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : Normal K ι.fieldRange := .of_algEquiv ι.equivFieldRange
  let i : L →ₐ[K] M := (IntermediateField.inclusion le_sup_left).comp ι.equivFieldRange.toAlgHom
  let i' : L' →ₐ[K] M := IntermediateField.inclusion le_sup_right
  let _ : Algebra L M := i.toAlgebra
  let _ : Algebra L' M := i'.toAlgebra
  have : IsScalarTower K L M := .of_algHom i
  have : IsScalarTower K L' M := .of_algHom i'
  let _ := algebraicExtensionValuativeRel K L'
  let _ := algebraicExtensionNormedFieldTopology K L'
  have := finiteExtension_isNonarchimedeanLocalField K L'
  have := algebraicExtension_valuativeExtension K L'
  have : IsUnramified K L' := isUnramified_unramifiedExtension
  let _ := algebraicExtensionValuativeRel K M
  let _ := algebraicExtensionNormedFieldTopology K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have := algebraicExtension_valuativeExtension K M
  have hdeg : Module.finrank K L' = Module.finrank K L :=
    finrank_unramifiedExtension Module.finrank_pos.ne'
  have hι : M.val.comp (IsScalarTower.toAlgHom K L M) = ι :=
    AlgHom.ext fun x ↦ by simp [i, RingHom.algebraMap_toAlgebra]
  revert σ
  rw [← hι]
  intro σ hσ
  rw [relBrInfl_cohomologyClass_factorSet_eq_of_finrank_eq M.val hdeg.symm σ hσ _
    (normalizeSection_one (weilQuotientExtension K L' _).surjInvRightHom),
    invMap_relBrInfl_unramified, unramifiedInv_cohomologyClass_factorSet_weilQuotientExtension,
    hdeg]

/-- **Uniqueness.** An extension of `Gal(L/K)` by `Lˣ` that induces the Galois action is equivalent
to `W_K / closure [W_L, W_L]` exactly when its class has local invariant `1/[L:K]`. -/
theorem nonempty_equiv_weilQuotientExtension_iff {E : Type*} [Group E]
    {S : GroupExtension Lˣ E Gal(L/K)} (hS : S.InducesAction) (σ : S.Section) (hσ : σ 1 = 1) :
    Nonempty (S.Equiv (weilQuotientExtension K L ι)) ↔
      invMap K (relBrInfl K L ι (factorSet σ hσ hS).cohomologyClass) =
        ((1 / Module.finrank K L : ℚ) : AddCircle (1 : ℚ)) := by
  let τ := normalizeSection (weilQuotientExtension K L ι).surjInvRightHom
  rw [nonempty_equiv_iff_cohomologyClass_factorSet_eq σ τ hσ (normalizeSection_one _) hS
      (inducesAction_weilQuotientExtension ι),
    ← invMap_relBrInfl_cohomologyClass_factorSet_weilQuotientExtension ι τ (normalizeSection_one _),
    (invMap K).injective.eq_iff, (relBrInfl_injective K L ι).eq_iff]

/-- **The extension `W_K / closure [W_L, W_L]` is the relative Weil group of `L/K`**: it is
equivalent to the extension `relativeLocalWeilExtension K L`, which is defined by the fundamental
class of `L/K`. -/
theorem nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension [IsGalois K L] :
    Nonempty ((weilQuotientExtension K L ι).Equiv (relativeLocalWeilExtension K L)) := by
  let σ := GroupExtension.normalizeSection (weilQuotientExtension K L ι).surjInvRightHom
  refine (nonempty_equiv_relativeLocalWeilExtension_iff (inducesAction_weilQuotientExtension ι) σ
    (GroupExtension.normalizeSection_one _)).2 ?_
  rw [unitsInv_eq ι]
  exact invMap_relBrInfl_cohomologyClass_factorSet_weilQuotientExtension ι σ _

end TauCeti.ClassFieldTheory
