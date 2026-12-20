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
import Mathlib.LinearAlgebra.Isomorphisms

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

namespace Module.Basis.SmithNormalForm

section Linear

variable {R N M ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M] {S : Submodule R N} {r : ℕ}

/-- Every diagonal entry of a Smith normal form is nonzero when `R` is nontrivial. -/
theorem a_ne_zero [Nontrivial R] (snf : Basis.SmithNormalForm S ι r) (i : Fin r) :
    snf.a i ≠ 0 := fun h ↦
  snf.bN.ne_zero i (Subtype.ext (by simpa [h] using snf.snf i))

/-- Evaluation of `φ : S →ₗ[R] M` on the non-unit Smith normal form basis vectors, modulo the
corresponding diagonal multiples of `M`. -/
noncomputable def homCokernelMap (snf : Basis.SmithNormalForm S ι r) (M : Type*)
    [AddCommGroup M] [Module R M] :
    (S →ₗ[R] M) →ₗ[R]
      ∀ i : {i : Fin r // ¬ IsUnit (snf.a i)}, M ⧸ (snf.a i.val • (⊤ : Submodule R M)) where
  toFun φ i := Submodule.Quotient.mk (φ (snf.bN i.val))
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

private theorem homCokernelMap_surjective (snf : Basis.SmithNormalForm S ι r) :
    Function.Surjective (snf.homCokernelMap M) := by
  classical
  intro q
  choose m hm using fun i ↦ Submodule.Quotient.mk_surjective _ (q i)
  refine ⟨snf.bN.constr R fun i ↦ if hi : ¬ IsUnit (snf.a i) then m ⟨i, hi⟩ else 0, ?_⟩
  funext ⟨i, hi⟩
  change Submodule.Quotient.mk ((snf.bN.constr R _) (snf.bN i)) = _
  rw [Basis.constr_basis, dite_eq_left hi]; exact hm ⟨i, hi⟩

private theorem ker_homCokernelMap (snf : Basis.SmithNormalForm S ι r) :
    LinearMap.ker (snf.homCokernelMap M) = LinearMap.range (S.subtype.lcomp R M) := by
  classical
  ext φ
  simp only [LinearMap.mem_ker, LinearMap.mem_range, funext_iff, Pi.zero_apply, homCokernelMap,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ ⟨i, _⟩ ↦
    ⟨ψ (snf.bM (snf.f i)), by rw [← hψ]; simp [LinearMap.lcomp_apply, snf.snf]⟩⟩
  have hex : ∀ i : Fin r, ∃ y : M, snf.a i • y = φ (snf.bN i) := fun i ↦ by
    by_cases hi : IsUnit (snf.a i)
    · obtain ⟨u, hu⟩ := hi
      exact ⟨((u⁻¹ : Rˣ) : R) • φ (snf.bN i), by
        rw [smul_smul, ← hu]; change ((u * u⁻¹ : Rˣ) : R) • φ (snf.bN i) = _; simp⟩
    · exact h ⟨i, hi⟩
  choose y hy using hex
  refine ⟨snf.bM.constr R fun j ↦ if hj : ∃ i, snf.f i = j then y hj.choose else 0,
    snf.bN.ext fun i ↦ ?_⟩
  simp only [LinearMap.lcomp_apply, Submodule.coe_subtype, snf.snf, map_smul, Basis.constr_basis]
  have h : ∃ k : Fin r, snf.f k = snf.f i := ⟨i, rfl⟩
  rw [dite_eq_left h, congrArg y (snf.f.injective h.choose_spec), hy i]

/-- **Smith normal form decomposition of the Hom-cokernel.** `(S →ₗ[R] M) ⧸ range (S.subtype.lcomp
R M)` is isomorphic to `∏_{¬ IsUnit a_i} M ⧸ a_i M`. -/
noncomputable def homCokernelEquiv (snf : Basis.SmithNormalForm S ι r)
    (M : Type*) [AddCommGroup M] [Module R M] :
    ((S →ₗ[R] M) ⧸ LinearMap.range (S.subtype.lcomp R M)) ≃ₗ[R]
      ∀ i : {i : Fin r // ¬ IsUnit (snf.a i)}, M ⧸ (snf.a i.val • (⊤ : Submodule R M)) :=
  (Submodule.quotEquivOfEq _ _ (snf.ker_homCokernelMap (M := M)).symm).trans
    ((snf.homCokernelMap M).quotKerEquivOfSurjective (snf.homCokernelMap_surjective (M := M)))

/-- Evaluation of `homCokernelEquiv` on the class of `φ : S →ₗ[R] M`. -/
@[simp]
theorem homCokernelEquiv_mk_apply (snf : Basis.SmithNormalForm S ι r)
    (M : Type*) [AddCommGroup M] [Module R M] (φ : S →ₗ[R] M)
    (i : {i : Fin r // ¬ IsUnit (snf.a i)}) :
    snf.homCokernelEquiv M (Submodule.Quotient.mk φ) i = Submodule.Quotient.mk (φ (snf.bN i.val)) :=
  (rfl)

end Linear

section Multiplicative

variable {N G ι : Type*} [AddCommGroup N] [CommGroup G] {S : Submodule ℤ N} {r : ℕ}

private theorem not_isUnit_int_iff_one_lt_natAbs {a : ℤ} (ha : a ≠ 0) :
    ¬ IsUnit a ↔ 1 < a.natAbs := by
  rw [Int.isUnit_iff_natAbs_eq]; have := Int.natAbs_pos.mpr ha; omega

private theorem mem_zsmul_top_additive_iff {a : ℤ} {x : Additive G} :
    x ∈ a • (⊤ : Submodule ℤ (Additive G)) ↔ x.toMul ∈ (powMonoidHom a.natAbs : G →* G).range := by
  rw [Submodule.mem_smul_pointwise_iff_exists, MonoidHom.mem_range]
  refine ⟨fun ⟨y, _, hy⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rcases Int.natAbs_eq a with ha | ha
    · exact ⟨y.toMul, by
        change y.toMul ^ a.natAbs = _; rw [← zpow_natCast, ← ha, ← toMul_zsmul, hy]⟩
    · exact ⟨y.toMul⁻¹, by
        change (y.toMul⁻¹) ^ a.natAbs = _
        rw [← zpow_natCast, inv_zpow, ← zpow_neg, ← ha, ← toMul_zsmul, hy]⟩
  · rcases Int.natAbs_eq a with ha | ha
    · exact ⟨Additive.ofMul g, trivial, Additive.toMul.injective (by
        change g ^ a = _; rw [ha, zpow_natCast]; exact hg)⟩
    · exact ⟨Additive.ofMul g⁻¹, trivial, Additive.toMul.injective (by
        change (g⁻¹) ^ a = _; rw [ha, zpow_neg, zpow_natCast, inv_pow, inv_inv]; exact hg)⟩

private noncomputable def mulHomCokernelMap (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] :
    (Multiplicative S →* G) →*
      ∀ i : {i : Fin r // 1 < (snf.a i).natAbs},
        G ⧸ (powMonoidHom (snf.a i.val).natAbs : G →* G).range where
  toFun φ i := QuotientGroup.mk (φ (Multiplicative.ofAdd (snf.bN i.val)))
  map_one' := funext fun _ ↦ rfl
  map_mul' _ _ := funext fun _ ↦ rfl

private theorem mulHomCokernelMap_surjective (snf : Basis.SmithNormalForm S ι r) :
    Function.Surjective (snf.mulHomCokernelMap G) := by
  classical
  intro q
  choose g hg using fun i ↦ QuotientGroup.mk_surjective (q i)
  let φ : S →ₗ[ℤ] Additive G :=
    snf.bN.constr ℤ fun i ↦ if hi : 1 < (snf.a i).natAbs then Additive.ofMul (g ⟨i, hi⟩) else 0
  refine ⟨φ.toAddMonoidHom.toMultiplicative, funext fun ⟨i, hi⟩ ↦ ?_⟩
  change QuotientGroup.mk (Additive.toMul (φ (snf.bN i))) = _
  rw [Basis.constr_basis, dite_eq_left hi]; exact hg ⟨i, hi⟩

private theorem ker_mulHomCokernelMap (snf : Basis.SmithNormalForm S ι r) :
    (snf.mulHomCokernelMap G).ker =
      (MonoidHom.compHom' (S.subtype.toAddMonoidHom.toMultiplicative) :
        (Multiplicative N →* G) →* (Multiplicative S →* G)).range := by
  ext φ
  let φlin : S →ₗ[ℤ] Additive G := φ.toAdditive.toIntLinearMap
  have hker := congrArg (φlin ∈ ·) (snf.ker_homCokernelMap (M := Additive G))
  simp only [LinearMap.mem_ker, LinearMap.mem_range, funext_iff, Pi.zero_apply, homCokernelMap,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero] at hker
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, funext_iff, Pi.one_apply, mulHomCokernelMap,
    MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.eq_one_iff]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := hker.mp fun ⟨i, hi⟩ ↦ mem_zsmul_top_additive_iff.mpr
      (h ⟨i, (not_isUnit_int_iff_one_lt_natAbs (snf.a_ne_zero i)).mp hi⟩)
    exact ⟨ψ.toAddMonoidHom.toMultiplicative, MonoidHom.ext fun x ↦
      congrArg (fun f : S →ₗ[ℤ] Additive G ↦ Additive.toMul (f x.toAdd)) hψ⟩
  · rintro ⟨ψ, rfl⟩ ⟨i, hi⟩
    exact mem_zsmul_top_additive_iff.mp
      (hker.mpr ⟨ψ.toAdditive.toIntLinearMap, LinearMap.ext fun _ ↦ rfl⟩
        ⟨i, (not_isUnit_int_iff_one_lt_natAbs (snf.a_ne_zero i)).mpr hi⟩)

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
  (QuotientGroup.quotientMulEquivOfEq (snf.ker_mulHomCokernelMap (G := G)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (snf.mulHomCokernelMap G)
      (snf.mulHomCokernelMap_surjective (G := G)))

/-- Evaluation of `mulHomCokernelEquiv` on the class of `φ : Multiplicative S →* G`. -/
@[simp]
theorem mulHomCokernelEquiv_mk_apply (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] (φ : Multiplicative S →* G)
    (i : {i : Fin r // 1 < (snf.a i).natAbs}) :
    snf.mulHomCokernelEquiv G (QuotientGroup.mk φ) i =
      QuotientGroup.mk (φ (Multiplicative.ofAdd (snf.bN i.val))) := (rfl)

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
    ⟨fun a b ↦ by
      obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.mpr ((MonoidHom.range_eq_top.mpr (hpow i.val i.property)).symm ▸
        Subgroup.mem_top _)⟩
  exact (snf.mulHomCokernelEquiv G).toEquiv.subsingleton_congr.mpr inferInstance

/-- If `N ⧸ S` is torsion-free (`S` saturated in `N`), no elementary divisor exceeds `1`. -/
theorem isEmpty_one_lt_natAbs_of_isTorsionFree_quotient (snf : Basis.SmithNormalForm S ι r)
    [Module.IsTorsionFree ℤ (N ⧸ S)] : IsEmpty {i : Fin r // 1 < (snf.a i).natAbs} :=
  ⟨fun ⟨i, hi⟩ ↦ by
    have hsmul : snf.a i • (Submodule.Quotient.mk (snf.bM (snf.f i)) : N ⧸ S) = 0 := by
      rw [← Submodule.Quotient.mk_smul, ← snf.snf i, Submodule.Quotient.mk_eq_zero]
      exact (snf.bN i).property
    have hmem : snf.bM (snf.f i) ∈ S := (Submodule.Quotient.mk_eq_zero _).mp
      ((smul_eq_zero.mp hsmul).resolve_left (snf.a_ne_zero i))
    have hrepr := snf.repr_apply_embedding_eq_repr_smul ⟨snf.bM (snf.f i), hmem⟩ (i := i)
    rw [Basis.repr_self, Finsupp.single_eq_same, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hrepr
    exact (not_isUnit_int_iff_one_lt_natAbs (snf.a_ne_zero i)).mpr hi
      (isUnit_of_dvd_one ⟨_, hrepr⟩)⟩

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
