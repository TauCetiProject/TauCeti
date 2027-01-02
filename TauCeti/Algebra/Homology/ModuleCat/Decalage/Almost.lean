/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Almost comparison for principal décalage

Bhatt–Morrow–Scholze, Lemma 8.11, for an arbitrary ideal. If a linear map has
kernel and cokernel killed by an ideal containing `f`, and neither the source nor
its reduction modulo `f` has elements killed by that ideal except zero, the map
identifies the multiples of `f` on both sides. Applied to cohomology, this gives a
quasi-isomorphism after décalage. Idempotence of the ideal is unnecessary.
-/

public section

open scoped Pointwise
open CategoryTheory HomologicalComplex Submodule

universe v u

variable {R : Type u} [CommRing R] {I : Ideal R} {f : R}

namespace LinearMap

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (g : M →ₗ[R] N)

/-- The almost kernel vanishes when the source has no elements killed by the ideal. -/
lemma injective_of_ker_isTorsionBySet (hk : Module.IsTorsionBySet R (ker g) I)
    (hM : torsionBySet R M I = ⊥) : Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun x hx ↦ ?_
  change x ∈ (⊥ : Submodule R M)
  rw [← hM, mem_torsionBySet_iff]
  exact fun a ↦ congrArg Subtype.val (@hk ⟨x, hx⟩ a)

/-- If `g` embeds `M` in `N` with cokernel killed by `I`, and `M/f` has no
`I`-torsion, every multiple of `f ∈ I` in `N` lifts to a multiple of `f` in `M`. -/
lemma exists_smul_eq_of_coker_isTorsionBySet (hf : f ∈ I) (hg : Function.Injective g)
    (hc : Module.IsTorsionBySet R (N ⧸ range g) I)
    (hQ : torsionBySet R (QuotSMulTop f M) I = ⊥) (y : N) :
    ∃ x, f • g x = f • y := by
  have lift (a : I) : ∃ x, g x = (a : R) • y :=
    (Quotient.mk_eq_zero (range g)).mp ((Quotient.mk_smul _ _ _).trans
      (@hc (Submodule.Quotient.mk y) a))
  obtain ⟨x, hx⟩ := lift ⟨f, hf⟩
  change g x = f • y at hx
  have hx' : x ∈ f • (⊤ : Submodule R M) := by
    rw [← Quotient.mk_eq_zero]
    change Submodule.Quotient.mk x ∈ (⊥ : Submodule R (QuotSMulTop f M))
    rw [← hQ, mem_torsionBySet_iff]
    intro a
    obtain ⟨z, hz⟩ := lift a
    rw [← Quotient.mk_smul, Quotient.mk_eq_zero, mem_smul_pointwise_iff_exists]
    refine ⟨z, mem_top, hg ?_⟩
    change g (f • z) = g ((a : R) • x)
    rw [map_smul, map_smul, hx, hz, smul_comm]
  obtain ⟨z, _, hz⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx'
  exact ⟨z, (g.map_smul f z).symm.trans ((congrArg g hz).trans hx)⟩

end LinearMap

namespace CochainComplex

variable {C D : CochainComplex (ModuleCat.{v} R) ℤ} (hC : ∀ n, IsSMulRegular (C.X n) f)
  (hD : ∀ n, IsSMulRegular (D.X n) f) (φ : C ⟶ D)

/-- Degreewise almost comparison. The two torsion-freeness assumptions are solely
on the cohomology of the source and its reduction. -/
lemma quasiIsoAt_principalDecalageMap_of_isTorsionBySet (n : ℤ) (hf : f ∈ I)
    (hk : Module.IsTorsionBySet R (LinearMap.ker (homologyMap φ n).hom) I)
    (hc : Module.IsTorsionBySet R (D.homology n ⧸ LinearMap.range (homologyMap φ n).hom) I)
    (hM : torsionBySet R (C.homology n) I = ⊥)
    (hQ : torsionBySet R (QuotSMulTop f (C.homology n)) I = ⊥) :
    QuasiIsoAt (principalDecalageMap hC hD φ) n := by
  have hg := (homologyMap φ n).hom.injective_of_ker_isTorsionBySet hk hM
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := C.homologyToPrincipalDecalage_surjective hC n x
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply,
      homologyToPrincipalDecalage_apply_eq_zero_iff, ← map_smul] at hx
    rw [homologyToPrincipalDecalage_apply_eq_zero_iff]
    exact hg (hx.trans (map_zero _).symm)
  · obtain ⟨y, rfl⟩ := D.homologyToPrincipalDecalage_surjective hD n y
    obtain ⟨x, hx⟩ := (homologyMap φ n).hom.exists_smul_eq_of_coker_isTorsionBySet hf hg hc hQ y
    refine ⟨C.homologyToPrincipalDecalage f hC n x, ?_⟩
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply, ← sub_eq_zero, ← map_sub,
      homologyToPrincipalDecalage_apply_eq_zero_iff, smul_sub, sub_eq_zero]
    exact hx

/-- Almost-to-honest comparison for principal décalage (BMS1, Lemma 8.11). -/
lemma quasiIso_principalDecalageMap_of_isTorsionBySet (hf : f ∈ I)
    (hk : ∀ n, Module.IsTorsionBySet R (LinearMap.ker (homologyMap φ n).hom) I)
    (hc : ∀ n, Module.IsTorsionBySet R (D.homology n ⧸ LinearMap.range (homologyMap φ n).hom) I)
    (hM : ∀ n, torsionBySet R (C.homology n) I = ⊥)
    (hQ : ∀ n, torsionBySet R (QuotSMulTop f (C.homology n)) I = ⊥) :
    QuasiIso (principalDecalageMap hC hD φ) where
  quasiIsoAt n := quasiIsoAt_principalDecalageMap_of_isTorsionBySet hC hD φ n hf
    (hk n) (hc n) (hM n) (hQ n)

end CochainComplex
