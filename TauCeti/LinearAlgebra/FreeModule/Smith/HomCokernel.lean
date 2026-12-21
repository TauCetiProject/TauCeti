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
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Module.Submodule.Int
import TauCeti.Algebra.Ring.Int.Units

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

/-- Evaluation of `φ : S →ₗ[R] M` on the non-unit Smith normal form basis vectors, modulo the
corresponding diagonal multiples of `M`. -/
noncomputable def homCokernelMap (snf : Basis.SmithNormalForm S ι r) (M : Type*)
    [AddCommGroup M] [Module R M] :
    (S →ₗ[R] M) →ₗ[R]
      ∀ i : {i : Fin r // ¬ IsUnit (snf.a i)}, M ⧸ (snf.a i.val • (⊤ : Submodule R M)) where
  toFun φ i := Submodule.Quotient.mk (φ (snf.bN i.val))
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

/-- The non-unit Smith coordinate of the Hom-cokernel map evaluates at the corresponding basis
vector and takes its quotient class. -/
@[simp] theorem homCokernelMap_apply (snf : Basis.SmithNormalForm S ι r) (φ : S →ₗ[R] M)
    (i : {i : Fin r // ¬ IsUnit (snf.a i)}) :
    snf.homCokernelMap M φ i = Submodule.Quotient.mk (φ (snf.bN i.val)) := (rfl)

/-- Every tuple of non-unit Smith coordinate classes lifts to a linear map. -/
theorem homCokernelMap_surjective (snf : Basis.SmithNormalForm S ι r) :
    Function.Surjective (snf.homCokernelMap M) := by
  classical
  intro q
  choose m hm using fun i ↦ Submodule.Quotient.mk_surjective _ (q i)
  refine ⟨snf.bN.constr R fun i ↦ if hi : ¬ IsUnit (snf.a i) then m ⟨i, hi⟩ else 0, ?_⟩
  funext ⟨i, hi⟩
  rw [homCokernelMap_apply, Basis.constr_basis, dite_eq_left hi]
  exact hm ⟨i, hi⟩

/-- The kernel of the Smith coordinate map is the image of restriction. -/
theorem ker_homCokernelMap (snf : Basis.SmithNormalForm S ι r) :
    LinearMap.ker (snf.homCokernelMap M) = LinearMap.range (S.subtype.lcomp R M) := by
  classical
  ext φ
  simp only [LinearMap.mem_ker, LinearMap.mem_range, funext_iff, Pi.zero_apply,
    homCokernelMap_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ ⟨i, _⟩ ↦
    ⟨ψ (snf.bM (snf.f i)), by rw [← hψ]; simp [LinearMap.lcomp_apply, snf.snf]⟩⟩
  have hex : ∀ i : Fin r, ∃ y : M, snf.a i • y = φ (snf.bN i) := fun i ↦ by
    by_cases hi : IsUnit (snf.a i)
    · exact hi.smul_bijective.surjective _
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
  (LinearMap.exact_iff.mpr (snf.ker_homCokernelMap (M := M))).linearEquivOfSurjective
    (snf.homCokernelMap_surjective (M := M))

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

private noncomputable def mulHomCokernelMap (snf : Basis.SmithNormalForm S ι r)
    (G : Type*) [CommGroup G] :
    (Multiplicative S →* G) →*
      ∀ i : {i : Fin r // 1 < (snf.a i).natAbs},
        G ⧸ (powMonoidHom (snf.a i.val).natAbs : G →* G).range where
  toFun φ i := QuotientGroup.mk (φ (Multiplicative.ofAdd (snf.bN i.val)))
  map_one' := funext fun _ ↦ rfl
  map_mul' _ _ := funext fun _ ↦ rfl

private theorem mulHomCokernelMap_apply (snf : Basis.SmithNormalForm S ι r)
    (φ : Multiplicative S →* G) (i : {i : Fin r // 1 < (snf.a i).natAbs}) :
    snf.mulHomCokernelMap G φ i =
      QuotientGroup.mk (φ (Multiplicative.ofAdd (snf.bN i.val))) := (rfl)

private theorem mulHomCokernelMap_surjective (snf : Basis.SmithNormalForm S ι r) :
    Function.Surjective (snf.mulHomCokernelMap G) := by
  classical
  intro q
  choose g hg using fun i ↦ QuotientGroup.mk_surjective (q i)
  let j : {i : Fin r // ¬ IsUnit (snf.a i)} → {i : Fin r // 1 < (snf.a i).natAbs} :=
    fun i ↦ ⟨i.val, (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero i.val)).mp i.property⟩
  obtain ⟨φ, hφ⟩ := snf.homCokernelMap_surjective (M := Additive G)
    (fun i ↦ Submodule.Quotient.mk (Additive.ofMul (g (j i))))
  refine ⟨φ.toAddMonoidHom.toMultiplicative, funext fun ⟨i, hi⟩ ↦ ?_⟩
  have h := congrFun hφ ⟨i, (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero i)).mpr hi⟩
  rw [homCokernelMap_apply] at h
  refine (snf.mulHomCokernelMap_apply (G := G) φ.toAddMonoidHom.toMultiplicative
    ⟨i, hi⟩).trans (Eq.trans ?_ (hg ⟨i, hi⟩))
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact Submodule.mem_zsmul_top_additive_iff.mp ((Submodule.Quotient.eq _).mp h)

private theorem ker_mulHomCokernelMap (snf : Basis.SmithNormalForm S ι r) :
    (snf.mulHomCokernelMap G).ker =
      (MonoidHom.compHom' (S.subtype.toAddMonoidHom.toMultiplicative) :
        (Multiplicative N →* G) →* (Multiplicative S →* G)).range := by
  ext φ
  let φlin : S →ₗ[ℤ] Additive G := φ.toAdditive.toIntLinearMap
  have hker := congrArg (φlin ∈ ·) (snf.ker_homCokernelMap (M := Additive G))
  simp only [LinearMap.mem_ker, LinearMap.mem_range, funext_iff, Pi.zero_apply,
    homCokernelMap_apply, Submodule.Quotient.mk_eq_zero] at hker
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, funext_iff, Pi.one_apply,
    mulHomCokernelMap_apply, QuotientGroup.eq_one_iff]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := hker.mp fun ⟨i, hi⟩ ↦ Submodule.mem_zsmul_top_additive_iff.mpr
      (h ⟨i, (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero i)).mp hi⟩)
    exact ⟨ψ.toAddMonoidHom.toMultiplicative, MonoidHom.ext fun x ↦
      congrArg (fun f : S →ₗ[ℤ] Additive G ↦ Additive.toMul (f x.toAdd)) hψ⟩
  · rintro ⟨ψ, rfl⟩ ⟨i, hi⟩
    exact Submodule.mem_zsmul_top_additive_iff.mp
      (hker.mpr ⟨ψ.toAdditive.toIntLinearMap, LinearMap.ext fun _ ↦ rfl⟩
        ⟨i, (Int.not_isUnit_iff_one_lt_natAbs (snf.a_ne_zero i)).mpr hi⟩)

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
  QuotientGroup.liftEquiv _ (snf.mulHomCokernelMap_surjective (G := G))
    (snf.ker_mulHomCokernelMap (G := G)).symm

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
