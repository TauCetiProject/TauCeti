/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Product
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Relative ray class kernels

When `𝔮` and `𝔣` have coprime finite parts and `𝔮` adds no real places to `𝔣`,
the kernel of forgetting `𝔮` is the group of
residue units at `𝔮` modulo the image of the global units congruent to one at `𝔣`.
A nonzero simultaneous lift positive at the real places of `𝔣` computes the class.
For `𝔮 * 𝔣 ∣ 𝔯 * 𝔣` with coprime finite parts of `𝔯` and `𝔣`,
`classMap_relativeResidueRayClass` commutes with reduction even if real places change.
See Milne, *Class Field Theory*, V, Theorem 1.7.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔮 𝔣 𝔯 : Modulus K}

namespace IsCoprime

variable (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)

/-- The residue ray class of a unit extended by one at `𝔣`. -/
def relativeResidueRayClass (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ →* RayClassGroup (𝔮 * 𝔣) :=
  (residueRayClass _).comp (extendResidueUnit hc)

theorem relativeResidueRayClass_apply (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    relativeResidueRayClass hc u = residueRayClass _ (extendResidueUnit hc u) :=
  MonoidHom.comp_apply _ _ _

variable (hm : (𝔮 * 𝔣).infinitePart = 𝔣.infinitePart)

include hm in
/-- When the product adds no real places, the residue and signs of a global unit
are determined by its residue at `𝔮` and its residue and signs at `𝔣`. -/
theorem unitsResidueSignHom_mul_eq_iff (v : (𝓞 K)ˣ) (w : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ)
    (s : (𝔮 * 𝔣).infinitePart → ℤˣ) :
    unitsResidueSignHom (𝔮 * 𝔣) v = (w, s) ↔
      Units.map (Ideal.Quotient.mk 𝔮.finitePart) v = (hc.finiteUnitsMulEquiv w).1 ∧
        unitsResidueSignHom 𝔣 v = ((hc.finiteUnitsMulEquiv w).2,
          fun i ↦ s ⟨i.val, (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).2 i.property⟩) := by
  have hfin : (unitsResidueSignHom (𝔮 * 𝔣) v).1 = w ↔
      Units.map (Ideal.Quotient.mk 𝔮.finitePart) v = (hc.finiteUnitsMulEquiv w).1 ∧
      (unitsResidueSignHom 𝔣 v).1 = (hc.finiteUnitsMulEquiv w).2 := by
    refine hc.finiteUnitsMulEquiv.injective.eq_iff.symm.trans ?_
    simp only [unitsResidueSignHom_fst, finiteUnitsMulEquiv_apply, finiteUnitsMap_unitsMap_mk,
      Prod.mk.injEq]
  rw [Prod.ext_iff, hfin, and_assoc, Prod.ext_iff (x := unitsResidueSignHom 𝔣 v)]
  refine and_congr_right' (and_congr_right' ?_)
  simp only [unitsResidueSignHom_apply, residueSignHom_snd, coe_unitsToPrimeToSubgroup,
    funext_iff, modulusSignHom_apply]
  exact ⟨fun h i ↦ h ⟨i.val, (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).2 i.property⟩,
    fun h i ↦ h ⟨i.val, hm ▸ i.property⟩⟩

include hm in
/-- For coprime finite parts and unchanged real places the kernel consists of reductions
of global units congruent to one at `𝔣`. -/
theorem ker_relativeResidueRayClass :
    (relativeResidueRayClass hc).ker =
      (unitsCongruenceSubgroup 𝔣).map (Units.map (Ideal.Quotient.mk 𝔮.finitePart)) := by
  ext u
  rw [MonoidHom.mem_ker, relativeResidueRayClass_apply, residueRayClass_apply,
    mulExact_unitsResidueSignHom_residueSignRayClass, Subgroup.mem_map,
    ← ker_unitsResidueSignHom]
  refine exists_congr fun v ↦ ?_
  rw [hc.unitsResidueSignHom_mul_eq_iff hm, extendResidueUnit_apply,
    MulEquiv.apply_symm_apply, MonoidHom.mem_ker, and_comm]
  simp only [Prod.ext_iff, Prod.fst_one, Prod.snd_one, funext_iff, Pi.one_apply]

@[simp] theorem classMap_relativeResidueRayClass_left (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    classMap (𝔮.dvd_mul_right 𝔣) (hc.relativeResidueRayClass u) = residueRayClass 𝔮 u := by
  rw [relativeResidueRayClass_apply, classMap_residueRayClass,
    finiteUnitsMap_extendResidueUnit_left]

@[simp] theorem classMap_relativeResidueRayClass_right (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    classMap (𝔣.dvd_mul_left 𝔮) (hc.relativeResidueRayClass u) = 1 := by
  rw [relativeResidueRayClass_apply, classMap_residueRayClass,
    finiteUnitsMap_extendResidueUnit_right, map_one]

include hm in
/-- For coprime finite parts and unchanged real places, forgetting `𝔮` kills exactly
the relative residue classes. -/
theorem range_relativeResidueRayClass :
    (relativeResidueRayClass hc).range = (classMap (𝔣.dvd_mul_left 𝔮)).ker := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact MonoidHom.mem_ker.mpr (hc.classMap_relativeResidueRayClass_right u)
  · intro h
    obtain ⟨⟨w, s⟩, rfl⟩ := ker_classMap_le_range_residueSignRayClass _ h
    rw [MonoidHom.mem_ker, classMap_residueSignRayClass,
      mulExact_unitsResidueSignHom_residueSignRayClass] at h
    obtain ⟨v, hv⟩ := h
    -- Dividing out this global unit cancels both the base residue and all the signs.
    let u := (hc.finiteUnitsMulEquiv w).1 / Units.map (Ideal.Quotient.mk 𝔮.finitePart) v
    refine ⟨u, ?_⟩
    rw [relativeResidueRayClass_apply, residueRayClass_apply, eq_comm,
      ← MonoidHom.div_mem_ker_iff, ker_residueSignRayClass, MonoidHom.mem_range]
    refine ⟨v, ?_⟩
    rw [Prod.div_def, div_one, hc.unitsResidueSignHom_mul_eq_iff hm]
    simp only [map_div, extendResidueUnit_apply, MulEquiv.apply_symm_apply, Prod.fst_div,
      Prod.snd_div, div_one]
    exact ⟨(div_div_cancel _ _).symm, by rw [snd_finiteUnitsMulEquiv]; exact hv⟩

/-- For coprime finite parts and unchanged real places, relative residue units modulo
congruence units identify with the kernel of projection. -/
def relativeResidueEquivKerClassMap (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)
    (hm : (𝔮 * 𝔣).infinitePart = 𝔣.infinitePart) :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ ⧸
        (unitsCongruenceSubgroup 𝔣).map (Units.map (Ideal.Quotient.mk 𝔮.finitePart)) ≃*
      (classMap (𝔣.dvd_mul_left 𝔮)).ker :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_relativeResidueRayClass hc hm).symm).trans
    (QuotientGroup.quotientKerEquivRange _)).trans
    (MulEquiv.subgroupCongr (range_relativeResidueRayClass hc hm))

@[simp] theorem coe_relativeResidueEquivKerClassMap_mk (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    (relativeResidueEquivKerClassMap hc hm u : RayClassGroup (𝔮 * 𝔣)) =
      relativeResidueRayClass hc u := by
  simp [relativeResidueEquivKerClassMap]

/-- Inverting the relative isomorphism on a residue class recovers its coset. -/
@[simp]
theorem relativeResidueEquivKerClassMap_symm_relativeResidueRayClass (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    (relativeResidueEquivKerClassMap hc hm).symm
      ⟨relativeResidueRayClass hc u, (range_relativeResidueRayClass hc hm).le ⟨u, rfl⟩⟩ = ↑u := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (coe_relativeResidueEquivKerClassMap_mk hc hm u).symm

/-- A nonzero simultaneous lift positive at the base real places gives the ideal class. -/
theorem coe_relativeResidueEquivKerClassMap_mk_eq_idealClass
    {u : (𝓞 K ⧸ 𝔮.finitePart)ˣ}
    {a : 𝓞 K} (ha : a ≠ 0) (hu : Ideal.Quotient.mk 𝔮.finitePart a = u)
    (h1 : Ideal.Quotient.mk 𝔣.finitePart a = 1)
    (hpos : ∀ w ∈ 𝔣.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (a : K)) :
    (relativeResidueEquivKerClassMap hc hm u : RayClassGroup (𝔮 * 𝔣)) =
      idealClass _ ⟨_, (span_singleton_mem_integralIdealsPrimeTo_mul_iff ha).mpr
        ⟨hu.symm ▸ u.isUnit, h1.symm ▸ isUnit_one⟩⟩ := by
  rw [coe_relativeResidueEquivKerClassMap_mk, relativeResidueRayClass_apply]
  exact (idealClass_eq_residueRayClass_of_pos rfl
    ((mk_eq_extendResidueUnit_iff hc u a).mpr ⟨hu, h1⟩) (by rwa [hm])).symm

/-- Relative classes commute with projection whenever the products divide, even
if a real place of the smaller varying factor occurs only in the common base. -/
@[simp] theorem classMap_relativeResidueRayClass (hr : IsCoprime 𝔯.finitePart 𝔣.finitePart)
    (h : 𝔮 * 𝔣 ∣ 𝔯 * 𝔣) (u : (𝓞 K ⧸ 𝔯.finitePart)ˣ) :
    classMap h (relativeResidueRayClass hr u) =
      relativeResidueRayClass
        (hr.of_isCoprime_of_dvd_left (Modulus.finitePart_dvd_of_mul_dvd_mul_right h))
        (finiteUnitsMap (Modulus.finitePart_dvd_of_mul_dvd_mul_right h) u) := by
  rw [relativeResidueRayClass_apply, classMap_residueRayClass,
    finiteUnitsMap_extendResidueUnit hr (Modulus.dvd_iff.mp h).1,
    relativeResidueRayClass_apply]

end IsCoprime
