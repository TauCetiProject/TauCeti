/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.LinearAlgebra.FreeModule.Smith.Subquotient
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Hom-cokernel decomposition from Smith normal form

Given `snf : Basis.SmithNormalForm S ι r` of a submodule `S ⊆ N` over a commutative ring `R`, the
cokernel `(S →ₗ[R] M) ⧸ range (S.subtype.lcomp R M)` decomposes as `∏_{¬ IsUnit a_i} M ⧸ a_i M`.
Over `R = ℤ` and a commutative group `G` (viewed as `Additive G`), the cokernel of
`(Multiplicative N →* G) →* (Multiplicative S →* G)` decomposes as `∏_{1 < |a_i|} G ⧸ G ^ |a_i|`,
and vanishes when `G` is divisible by those exponents or when `N ⧸ S` is torsion-free.
-/

public section

open Module Submodule
open scoped Pointwise

section CharacterComparison

universe u

variable {N : Type u} [AddCommGroup N] {G : Type*} [CommGroup G]

/-- Passing from multiplicative characters to integer-linear maps identifies the two
cokernels of restriction to a submodule. -/
noncomputable def Submodule.mulHomCokernelAddEquiv (S : Submodule ℤ N) (G : Type*) [CommGroup G] :
    Additive ((Multiplicative S →* G) ⧸
        (MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative :
          (Multiplicative N →* G) →* (Multiplicative S →* G)).range) ≃+
      ((S →ₗ[ℤ] Additive G) ⧸ LinearMap.range (S.subtype.lcomp ℤ (Additive G))) :=
  let e (M : Type u) [AddCommGroup M] :
      Additive (Multiplicative M →* G) ≃+ (M →ₗ[ℤ] Additive G) :=
    AddMonoidHom.toMultiplicativeLeftAddEquiv.symm.trans (addMonoidHomLequivInt ℤ).toAddEquiv
  let res : (Multiplicative N →* G) →* Multiplicative S →* G :=
    MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative
  have hres (φ : Multiplicative N →* G) :
      e S (Additive.ofMul (res φ)) = S.subtype.lcomp ℤ (Additive G) (e N (Additive.ofMul φ)) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.lcomp_apply, Submodule.subtype_apply]
    change Additive.ofMul (res φ (Multiplicative.ofAdd x)) =
      Additive.ofMul (φ (Multiplicative.ofAdd x.val))
    simp only [res, MonoidHom.compHom'_apply_apply, AddMonoidHom.coe_toMultiplicative,
      Function.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply,
      toAdd_ofAdd]
  let L := LinearMap.range (S.subtype.lcomp ℤ (Additive G))
  let C := QuotientAddGroup.congr res.range.toAddSubgroup L.toAddSubgroup (e S) (by
    ext h
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨e N (Additive.ofMul φ), (hres φ).symm⟩
    · rintro ⟨φ, rfl⟩
      let ψ := Additive.toMul ((e N).symm φ)
      refine ⟨Additive.ofMul (res ψ), ⟨ψ, rfl⟩, ?_⟩
      exact (hres ψ).trans <| congrArg (S.subtype.lcomp ℤ (Additive G))
        ((congrArg (e N) (ofMul_toMul ((e N).symm φ))).trans
          ((e N).apply_symm_apply φ)))
  ((QuotientGroup.additiveQuotientEquiv res.range).trans C).trans L.quotientAddSubgroupEquiv

/-- The comparison takes the class of a character to the class of its integer-linear map. -/
@[simp] theorem Submodule.mulHomCokernelAddEquiv_mk (S : Submodule ℤ N)
    (φ : Multiplicative S →* G) :
    S.mulHomCokernelAddEquiv G (Additive.ofMul (QuotientGroup.mk φ)) =
      Submodule.Quotient.mk φ.toAdditiveRight.toIntLinearMap := by
  simp only [Submodule.mulHomCokernelAddEquiv, AddEquiv.trans_apply,
    QuotientGroup.additiveQuotientEquiv_mk, QuotientAddGroup.congr_mk, quotientAddSubgroupEquiv_mk,
    LinearEquiv.coe_toAddEquiv]
  -- Both conversions to a linear map act on the underlying additive homomorphism.
  congr 1

end CharacterComparison

namespace Module.Basis.SmithNormalForm

section Linear

variable {R N M ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M] {S : Submodule R N} {r : ℕ}

/-- In Smith coordinates, restrictions of maps from the ambient module are the tuples
whose entries are multiples of the corresponding Smith coefficients. -/
theorem map_range_subtype_lcomp_constr_symm (snf : Basis.SmithNormalForm S ι r) :
    (LinearMap.range (S.subtype.lcomp R M)).map (snf.bN.constr R).symm.toLinearMap =
      LinearMap.range (LinearMap.piMap fun i ↦ LinearMap.lsmul R M (snf.a i)) := by
  classical
  rw [← LinearMap.range_comp]
  ext v
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨fun i ↦ ψ (snf.bM (snf.f i)), funext fun i ↦ ?_⟩
    simp only [LinearMap.coe_piMap, Pi.map_apply, LinearMap.lsmul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Basis.constr_symm_apply, LinearMap.lcomp_apply,
      Submodule.subtype_apply, snf.snf, map_smul]
  · rintro ⟨w, rfl⟩
    refine ⟨snf.bM.constr R (Function.extend snf.f w 0), funext fun i ↦ ?_⟩
    simp only [LinearMap.coe_piMap, Pi.map_apply, LinearMap.lsmul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Basis.constr_symm_apply, LinearMap.lcomp_apply,
      Submodule.subtype_apply, snf.snf, map_smul, Basis.constr_basis, snf.f.injective.extend_apply]

private noncomputable def smithCokernelRestrictPi (snf : Basis.SmithNormalForm S ι r)
    (M : Type*) [AddCommGroup M] [Module R M] :
    (∀ i : Fin r, M ⧸ (snf.a i • (⊤ : Submodule R M))) ≃ₗ[R]
      (∀ i : {i : Fin r // ¬ IsUnit (snf.a i)}, M ⧸ (snf.a i.val • (⊤ : Submodule R M))) :=
  let Q (i : Fin r) := M ⧸ (snf.a i • (⊤ : Submodule R M))
  (LinearEquiv.piCongrLeft R Q (Equiv.Set.univ (Fin r))).symm ≪≫ₗ
    LinearEquiv.piRestrictOfSubsingleton R Q (Set.subset_univ {i | ¬ IsUnit (snf.a i)})
      (fun _ _ hi ↦ QuotSMulTop.subsingleton_of_isUnit (M := M) (not_not.mp hi))

private theorem smithCokernelRestrictPi_apply (snf : Basis.SmithNormalForm S ι r)
    (M : Type*) [AddCommGroup M] [Module R M]
    (x : ∀ i : Fin r, M ⧸ (snf.a i • (⊤ : Submodule R M)))
    (i : {i : Fin r // ¬ IsUnit (snf.a i)}) :
    smithCokernelRestrictPi snf M x i = x i.val := by
  unfold smithCokernelRestrictPi
  -- The intermediate dependent product is reindexed along `Equiv.Set.univ`.
  erw [LinearEquiv.trans_apply, LinearEquiv.piRestrictOfSubsingleton_apply,
    LinearEquiv.piCongrLeft_symm_apply]
  -- The equivalence from the universal set evaluates at the underlying index.
  rfl

/-- **Smith normal form decomposition of the Hom-cokernel.** `(S →ₗ[R] M) ⧸ range (S.subtype.lcomp
R M)` is isomorphic to `∏_{¬ IsUnit a_i} M ⧸ a_i M`. -/
noncomputable def homCokernelEquiv (snf : Basis.SmithNormalForm S ι r)
    (M : Type*) [AddCommGroup M] [Module R M] :
    ((S →ₗ[R] M) ⧸ LinearMap.range (S.subtype.lcomp R M)) ≃ₗ[R]
      ∀ i : {i : Fin r // ¬ IsUnit (snf.a i)}, M ⧸ (snf.a i.val • (⊤ : Submodule R M)) :=
  Submodule.Quotient.equiv _ _ (snf.bN.constr R).symm snf.map_range_subtype_lcomp_constr_symm ≪≫ₗ
    LinearMap.cokerPiMapEquiv (fun i ↦ LinearMap.lsmul R M (snf.a i)) ≪≫ₗ
    LinearEquiv.piCongrRight
      (fun i ↦ Submodule.quotEquivOfEq _ _ (TauCeti.range_lsmul_eq_smul_top (M := M) (snf.a i))) ≪≫ₗ
    smithCokernelRestrictPi snf M

/-- Evaluation of `homCokernelEquiv` on the class of `φ : S →ₗ[R] M`. -/
@[simp]
theorem homCokernelEquiv_mk_apply (snf : Basis.SmithNormalForm S ι r)
    (M : Type*) [AddCommGroup M] [Module R M] (φ : S →ₗ[R] M)
    (i : {i : Fin r // ¬ IsUnit (snf.a i)}) :
    snf.homCokernelEquiv M (Submodule.Quotient.mk φ) i =
      Submodule.Quotient.mk (φ (snf.bN i.val)) := by
  simp only [homCokernelEquiv, LinearEquiv.trans_apply, smithCokernelRestrictPi_apply,
    LinearEquiv.piCongrRight_apply, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearMap.cokerPiMapEquiv_mk, Submodule.quotEquivOfEq_mk, LinearEquiv.coe_toLinearMap,
    Basis.constr_symm_apply]

end Linear

section Multiplicative

variable {N G ι : Type*} [AddCommGroup N] [CommGroup G] {S : Submodule ℤ N} {r : ℕ}

private def smithNatAbsIndexEquiv (snf : Basis.SmithNormalForm S ι r) :
    {i : Fin r // 1 < (snf.a i).natAbs} ≃ {i : Fin r // ¬ IsUnit (snf.a i)} :=
  Equiv.subtypeEquivRight fun i ↦ (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero i)).symm

private noncomputable def smithCokernelReindex (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] :
    (∀ i : {i : Fin r // ¬ IsUnit (snf.a i)},
      Additive G ⧸ (snf.a i.val • (⊤ : Submodule ℤ (Additive G)))) ≃+
    (∀ i : {i : Fin r // 1 < (snf.a i).natAbs},
      Additive G ⧸ (snf.a i.val • (⊤ : Submodule ℤ (Additive G)))) :=
  (LinearEquiv.piCongrLeft ℤ (fun i : {i : Fin r // ¬ IsUnit (snf.a i)} ↦
    Additive G ⧸ (snf.a i.val • (⊤ : Submodule ℤ (Additive G))))
    (smithNatAbsIndexEquiv snf)).symm.toAddEquiv

private theorem smithCokernelReindex_apply (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] (x : ∀ i : {i : Fin r // ¬ IsUnit (snf.a i)},
      Additive G ⧸ (snf.a i.val • (⊤ : Submodule ℤ (Additive G))))
    (i : {i : Fin r // 1 < (snf.a i).natAbs}) :
    smithCokernelReindex snf G x i = x ⟨i.val,
      (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero _)).mpr i.property⟩ := rfl

/-- **Multiplicative Smith normal form decomposition.** The cokernel of restriction
`(Multiplicative N →* G) →* (Multiplicative S →* G)` is isomorphic to
`∏_{1 < |a_i|} G ⧸ G ^ |a_i|`. -/
noncomputable def mulHomCokernelEquiv (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] :
    ((Multiplicative S →* G) ⧸
        (MonoidHom.compHom' (S.subtype.toAddMonoidHom.toMultiplicative) :
          (Multiplicative N →* G) →* (Multiplicative S →* G)).range) ≃*
      ∀ i : {i : Fin r // 1 < (snf.a i).natAbs},
        G ⧸ (powMonoidHom (snf.a i.val).natAbs : G →* G).range :=
  let P (i : {i : Fin r // 1 < (snf.a i).natAbs}) :=
    G ⧸ (powMonoidHom (snf.a i.val).natAbs : G →* G).range
  let L := (S.mulHomCokernelAddEquiv G).trans (snf.homCokernelEquiv (Additive G)).toAddEquiv
  let D := AddEquiv.piCongrRight (fun i : {i : Fin r // 1 < (snf.a i).natAbs} ↦
    TauCeti.quotSMulTopPowerClassEquivInt (snf.a i.val) G)
  MulEquiv.toAdditive.symm
    (((L.trans (smithCokernelReindex snf G)).trans D).trans (AddEquiv.piAdditive P).symm)

/-- Evaluation of `mulHomCokernelEquiv` on the class of `φ : Multiplicative S →* G`. -/
@[simp]
theorem mulHomCokernelEquiv_mk_apply (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] (φ : Multiplicative S →* G)
    (i : {i : Fin r // 1 < (snf.a i).natAbs}) :
    snf.mulHomCokernelEquiv G (QuotientGroup.mk φ) i =
      QuotientGroup.mk (φ (Multiplicative.ofAdd (snf.bN i.val))) := by
  simp only [mulHomCokernelEquiv, MulEquiv.toAdditive_symm_apply_apply, AddEquiv.trans_apply,
    AddEquiv.piAdditive_symm_apply, toMul_ofMul, AddEquiv.piCongrRight_apply,
    smithCokernelReindex_apply, Submodule.mulHomCokernelAddEquiv_mk, LinearEquiv.coe_toAddEquiv]
  have h := homCokernelEquiv_mk_apply snf (Additive G) φ.toAdditiveRight.toIntLinearMap
    ⟨i.val, (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero _)).mpr i.property⟩
  refine (congrArg (fun y ↦ (TauCeti.quotSMulTopPowerClassEquivInt (snf.a i.val) G y).toMul)
    h).trans ?_
  simp only [TauCeti.quotSMulTopPowerClassEquivInt_mk, toMul_ofMul,
    AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditiveRight, Function.comp_apply]

/-- If every elementary divisor `d = |snf.a i| > 1` has surjective `d`-th power map on `G`, then
the multiplicative Hom-cokernel is trivial. -/
theorem subsingleton_mulHomCokernel_of_surjective_pow (snf : Basis.SmithNormalForm S ι r)
    (hpow : ∀ i : Fin r, 1 < (snf.a i).natAbs →
      Function.Surjective (powMonoidHom (snf.a i).natAbs : G →* G)) :
    Subsingleton ((Multiplicative S →* G) ⧸
      (MonoidHom.compHom' (S.subtype.toAddMonoidHom.toMultiplicative) :
        (Multiplicative N →* G) →* (Multiplicative S →* G)).range) := by
  have : ∀ i : {i : Fin r // 1 < (snf.a i).natAbs},
      Subsingleton (G ⧸ (powMonoidHom (snf.a i.val).natAbs : G →* G).range) := fun i ↦
    QuotientGroup.subsingleton_iff.mpr (MonoidHom.range_eq_top.mpr (hpow i.val i.property))
  exact (snf.mulHomCokernelEquiv G).toEquiv.subsingleton_congr.mpr inferInstance

/-- If `N ⧸ S` is torsion-free (`S` saturated in `N`), no elementary divisor exceeds `1`. -/
theorem isEmpty_one_lt_natAbs_of_isTorsionFree_quotient (snf : Basis.SmithNormalForm S ι r)
    [Module.IsTorsionFree ℤ (N ⧸ S)] : IsEmpty {i : Fin r // 1 < (snf.a i).natAbs} :=
  ⟨fun ⟨i, hi⟩ ↦ by
    exact (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero i)).mpr hi
      (snf.isTorsionFree_quotient_iff.mp inferInstance i)⟩

/-- If `N ⧸ S` is torsion-free, the multiplicative Hom-cokernel vanishes for every `G`. -/
theorem subsingleton_mulHomCokernel_of_isTorsionFree_quotient (snf : Basis.SmithNormalForm S ι r)
    [Module.IsTorsionFree ℤ (N ⧸ S)] :
    Subsingleton ((Multiplicative S →* G) ⧸
      (MonoidHom.compHom' (S.subtype.toAddMonoidHom.toMultiplicative) :
        (Multiplicative N →* G) →* (Multiplicative S →* G)).range) := by
  have := snf.isEmpty_one_lt_natAbs_of_isTorsionFree_quotient
  exact snf.subsingleton_mulHomCokernel_of_surjective_pow fun i hi ↦
    isEmptyElim (⟨i, hi⟩ : {i : Fin r // 1 < (snf.a i).natAbs})

end Multiplicative

end Module.Basis.SmithNormalForm
