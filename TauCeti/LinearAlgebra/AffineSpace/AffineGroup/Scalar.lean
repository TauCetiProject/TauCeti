/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Subgroups
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.LinearAlgebra.SemilinearGroup.Scalar
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.SemidirectProduct
import TauCeti.LinearAlgebra.SemilinearGroup.OneDimensional

/-!
# Affine maps with scalar linear part

Over a ring `K`, the action of `TauCeti.AffineGroup K` identifies it with the
ℤ-affine automorphisms of `K` whose linear part is multiplication on the
left by a unit. The identification uses `TauCeti.affineEquivSemidirectProductMulEquiv`
at the origin.

On an affine line over a division ring, the preimage of `TauCeti.scalarInt` under
the linear-part homomorphism acts sharply doubly transitively. Freeness on distinct
ordered pairs holds in any dimension over a ring without zero divisors when the
module is torsion-free.
-/

public section

open AffineEquiv DistribMulAction MulAction

namespace TauCeti.AffineGroup

/-- Identify the one-dimensional affine group with the ℤ-affine
automorphisms whose linear parts are left multiplications by units. For the
identification with affine automorphisms over a commutative ring itself, see
`TauCeti.AffineGroup.mulEquivAffineEquiv`. -/
noncomputable def mulEquivComapLinearHom (K : Type*) [Ring K] :
    AffineGroup K ≃* (scalarInt K K).comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K) := by
  let e := affineEquivSemidirectProductMulEquiv ℤ (0 : K)
  let ψ : AffineGroup K →* Multiplicative K ⋊[
      MulDistribMulAction.toMulAut (K ≃ₗ[ℤ] K) (Multiplicative K)] (K ≃ₗ[ℤ] K) :=
    SemidirectProduct.map (MonoidHom.id _) (toModuleAut ℤ K) fun u ↦
      MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective (by simp [Units.smul_def])
  have hinj : Function.Injective (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)) := by
    intro a b h
    exact eq_of_smul_eq_smul fun x : K ↦ DFunLike.congr_fun h x
  have hψ : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    simp [ψ, SemidirectProduct.ker_map_of_injective_right _ _ hinj]
  refine (MonoidHom.ofInjective (f := e.symm.toMonoidHom.comp ψ)
    (e.symm.injective.comp hψ)).trans (MulEquiv.subgroupCongr ?_)
  rw [← range_toModuleAut_eq_scalarInt]
  ext f
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq, Subgroup.mem_comap, linearHom_apply, SemidirectProduct.ext_iff,
    ψ, SemidirectProduct.map_right, e, affineEquivSemidirectProductMulEquiv_right]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.right, hg.2⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨(e f).left, u⟩, rfl, hu⟩

/-- The underlying affine equivalence has translation part `g.left` and
linear part given by the action of `g.right`. -/
@[simp] theorem coe_mulEquivComapLinearHom_apply {K : Type*} [Ring K] (g : AffineGroup K) :
    (mulEquivComapLinearHom K g : K ≃ᵃ[ℤ] K) =
      ofLinearEquiv (toModuleAut ℤ K g.right) 0 g.left.toAdd := by
  unfold mulEquivComapLinearHom
  rw [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
  refine (MonoidHom.ofInjective_apply _).trans ?_
  ext x
  simp [ofLinearEquiv_apply, add_comm]

/-- The identification intertwines the actions on the ring via the identity. -/
@[simp] theorem mulEquivComapLinearHom_smul {K : Type*} [Ring K] (g : AffineGroup K) (x : K) :
    mulEquivComapLinearHom K g • x = g • x := by
  simp [Subgroup.smul_def, AffineEquiv.smul_def,
    ofLinearEquiv_apply, AffineGroup.smul_def, Units.smul_def, add_comm]

/-- The inverse identification preserves evaluation. -/
@[simp] theorem mulEquivComapLinearHom_symm_smul {K : Type*} [Ring K]
    (f : (scalarInt K K).comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) (x : K) :
    (mulEquivComapLinearHom K).symm f • x = f • x := by
  rw [← mulEquivComapLinearHom_smul, MulEquiv.apply_symm_apply]

/-- The translation coordinate of the inverse identification is the image of zero. -/
@[simp] theorem toAdd_mulEquivComapLinearHom_symm_left {K : Type*} [Ring K]
    (f : (scalarInt K K).comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) :
    ((mulEquivComapLinearHom K).symm f).left.toAdd = (f : K ≃ᵃ[ℤ] K) 0 := by
  rw [← smul_zero_eq_toAdd_left, mulEquivComapLinearHom_symm_smul, Subgroup.smul_def,
    AffineEquiv.smul_def]

/-- The unit coordinate of the inverse identification is the linear part evaluated at one. -/
@[simp] theorem coe_mulEquivComapLinearHom_symm_right {K : Type*} [Ring K]
    (f : (scalarInt K K).comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) :
    (((mulEquivComapLinearHom K).symm f).right : K) = (f : K ≃ᵃ[ℤ] K).linear 1 := by
  rw [coe_right_eq_smul_one_sub_smul_zero, mulEquivComapLinearHom_symm_smul,
    mulEquivComapLinearHom_symm_smul]
  simpa [Subgroup.smul_def, AffineEquiv.smul_def] using
    (f.val.toAffineMap.linear_apply_vsub 1 0).symm

end TauCeti.AffineGroup

namespace TauCeti

/-- If a group `H` of additive automorphisms of a line contains all nonzero scalar
multiplications, then the group of all ℤ-affine automorphisms with linear part in `H`
acts doubly transitively on any affine space over that line. -/
theorem isMultiplyPretransitive_two_comap_linearHom_of_scalarInt_le
    {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (hV : Module.finrank K V = 1) {H : Subgroup (V ≃ₗ[ℤ] V)} (hH : scalarInt K V ≤ H) :
    IsMultiplyPretransitive (H.comap (linearHom : (P ≃ᵃ[ℤ] P) →* V ≃ₗ[ℤ] V)) P 2 :=
  Subgroup.isMultiplyPretransitive_two_comap_linearHom_iff.mpr fun _ _ hv hw ↦
    exists_mem_apply_eq_of_scalarInt_le hV hH hv hw

/-- Affine maps over ℤ with nonzero scalar linear part act doubly transitively. -/
instance isMultiplyPretransitive_two_comap_linearHom_scalarInt (K : Type*) [DivisionRing K] :
    IsMultiplyPretransitive ((scalarInt K K).comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) K 2 :=
  isMultiplyPretransitive_two_comap_linearHom_of_scalarInt_le (Module.finrank_self K) le_rfl

/-- Over a ring without zero divisors, an affine automorphism of a torsor over a torsion-free
module with scalar linear part fixing two distinct points is the identity. -/
instance isCancelSMul_embedding_two_comap_linearHom_scalarInt (K V P : Type*)
    [Ring K] [NoZeroDivisors K] [AddCommGroup V] [Module K V] [Module.IsTorsionFree K V]
    [AddTorsor V P] :
    IsCancelSMul ((scalarInt K V).comap
      (linearHom : (P ≃ᵃ[ℤ] P) →* V ≃ₗ[ℤ] V)) (Fin 2 ↪ P) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g e he ↦ ?_
  have hfix (i : Fin 2) : g.val (e i) = e i := by
    simpa only [smul_apply, Subgroup.smul_def, AffineEquiv.smul_def] using DFunLike.congr_fun he i
  have hg := g.property
  rw [Subgroup.mem_comap, linearHom_apply, mem_scalarInt_iff] at hg
  obtain ⟨u, hu⟩ := hg
  have hu1 : (u : K) = 1 := by
    have hne : e 0 -ᵥ e 1 ≠ 0 := vsub_ne_zero.mpr (e.injective.ne (by decide))
    apply smul_left_injective K hne
    simpa [hfix, hu, Units.smul_def] using g.val.toAffineMap.linear_apply_vsub (e 0) (e 1)
  refine Subtype.ext (AffineEquiv.ext fun x ↦ ?_)
  rw [g.val.apply_eq_linear_vsub_vadd (e 0) x, hu, Units.smul_def, hu1, one_smul, hfix,
    vsub_vadd]
  rw [Subgroup.coe_one, AffineEquiv.coe_one, id_eq]

end TauCeti
