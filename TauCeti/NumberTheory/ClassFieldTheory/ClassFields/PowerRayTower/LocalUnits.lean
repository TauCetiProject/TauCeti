/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.UnitKernel
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Ray
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Local units in the ray class tower

For a nonzero natural number `p` and a modulus `𝔣` of a number field `K`, the product of the
local unit groups above `p` maps continuously to `Gal(K(p^∞ 𝔣)/K)`. At each level its action
is the inverse Artin symbol of the idele supported above `p`. The map factors through the
quotient by the closure of the diagonal units congruent to one modulo `𝔣`.

When `(p)` is prime to the finite part of `𝔣`, the induced map `localUnitsQuotientToRayTower`
is injective and its image is the kernel of restriction to `K(𝔣)`. In this case the action at level
`n` is the Artin symbol of the class of the local residue modulo `pⁿ` under `rayTowerUnitsRayClass`.
This is the class of `(a)` for any nonzero integral lift `a` of the residue that is one modulo `𝔣`
and positive at the real places of `𝔣`. For every `𝔣`, the image of the local units contains this
kernel. So when the ray class group of `𝔣` is trivial the local units give every automorphism of the
tower, and for `𝔣` prime to `(p)` the quotient is then isomorphic to `Gal(K(p^∞ 𝔣)/K)`
(`IsCoprime.localUnitsQuotientRayTowerEquiv`).

## References

* J. S. Milne, *Class Field Theory*, V, Theorem 1.7, p. 150; I, Appendix A, Proposition A.8, p. 55.
-/

public noncomputable section

open IntermediateField NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.LocalUnitsAt TauCeti.ClassFieldTheory

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] (𝔣 : Modulus K)

/-- The map from the units above `p` to the tower, with the inverse Artin normalization. -/
def localUnitsToRayTower : LocalUnitsAt (𝓞 K) K p →* Gal(rayTowerField p 𝔣/K) :=
  (rayTowerArtinEquiv p 𝔣).toMonoidHom.comp <|
    ((rayTowerClassGroupTower p 𝔣).lift
      (fun n ↦ rayClassQuotient (rayTowerModulus p 𝔣 n)) (fun n x ↦ by simp)).comp
        ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
          ((toIdele (𝓞 K) K p).comp invMonoidHom))

/-- The restriction to level `n` corresponds to the inverse ray class of the unit idele. -/
theorem restrictNormalHom_localUnitsToRayTower_eq_rayClassArtinEquiv (n : ℕ)
    (u : LocalUnitsAt (𝓞 K) K p) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (localUnitsToRayTower p 𝔣 u) =
      rayClassArtinEquiv (rayTowerModulus p 𝔣 n)
        (rayClassQuotient (rayTowerModulus p 𝔣 n) (toIdele (𝓞 K) K p u))⁻¹ := by
  simp only [localUnitsToRayTower, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    restrictNormalHom_rayTowerArtinEquiv, GroupTower.coe_lift_apply, invMonoidHom_apply,
    map_inv, QuotientGroup.mk'_apply]

/-- On each ray class field the local units act by the inverse global Artin symbol. -/
@[simp] theorem restrictNormalHom_localUnitsToRayTower (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (localUnitsToRayTower p 𝔣 u) =
      (ideleClassArtinMap K (rayClassField (rayTowerModulus p 𝔣 n)) (toIdele (𝓞 K) K p u))⁻¹ := by
  rw [restrictNormalHom_localUnitsToRayTower_eq_rayClassArtinEquiv, map_inv,
    rayClassArtinEquiv_apply, rayClassArtinMap_rayClassQuotient]

private theorem restrictNormalHom_localUnitsToRayTower_eq_one_iff (n : ℕ)
    (u : LocalUnitsAt (𝓞 K) K p) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (localUnitsToRayTower p 𝔣 u) = 1 ↔
      rayClassQuotient (rayTowerModulus p 𝔣 n) (toIdele (𝓞 K) K p u) = 1 := by
  rw [restrictNormalHom_localUnitsToRayTower_eq_rayClassArtinEquiv,
    MulEquiv.map_eq_one_iff, inv_eq_one]

private theorem restrictNormalHom_localUnitsToRayTower_eq_one_of_mem (n : ℕ)
    (u : LocalUnitsAt (𝓞 K) K p)
    (hu : toIdele (𝓞 K) K p u ∈ ideleCongruenceSubgroup (rayTowerModulus p 𝔣 n)) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
      (localUnitsToRayTower p 𝔣 u) = 1 := by
  rw [restrictNormalHom_localUnitsToRayTower_eq_one_iff, ← MonoidHom.mem_ker, ker_rayClassQuotient]
  exact mk_mem_raySubgroup_iff.mpr (Subgroup.mem_sup_left hu)

/-- The local-unit map is continuous for the Krull topology of the tower. -/
@[fun_prop] theorem continuous_localUnitsToRayTower : Continuous (localUnitsToRayTower p 𝔣) := by
  apply continuous_of_tendsto_nhds_one
  refine (hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣).tendsto_right_iff.mpr
    fun n _ ↦ ?_
  have h := (isOpen_ideleCongruenceSubgroup (rayTowerModulus p 𝔣 n)).preimage
    (continuous_toIdele (R := 𝓞 K) (K := K) (p := p))
  filter_upwards [h.mem_nhds (by simp)] with u hu
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  exact restrictNormalHom_localUnitsToRayTower_eq_one_of_mem p 𝔣 n u hu

/-- For every base modulus, each automorphism of the tower fixing the ray class field of `𝔣` is
the image of a local unit. -/
theorem ker_restrictNormalHom_le_range_localUnitsToRayTower :
    (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom.ker ≤
      (localUnitsToRayTower p 𝔣).range := by
  intro σ hσ
  -- The image is closed, so it suffices to match σ on one finite level at a time.
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have hclosed := MonoidHom.isClosed_range_of_continuous (continuous_localUnitsToRayTower p 𝔣)
  rw [← hclosed.subgroup_topologicalClosure_eq,
    Subgroup.mem_topologicalClosure_iff_forall_mem_map_of_hasBasis_ker _
      (hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣)]
  intro n _
  obtain ⟨c, hc⟩ := (rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).surjective
    ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ)
  have hd := dvd_rayTowerModulus p 𝔣 n
  have hc₀ : classMap hd c = 1 := by
    rw [← (rayClassArtinEquiv 𝔣).map_eq_one_iff, ← restrictNormalHom_inclusion_rayClassArtinEquiv,
      hc, restrictNormalHom_inclusion_restrictNormalHom_inclusion, MonoidHom.mem_ker.mp hσ]
  obtain ⟨u, hu⟩ : ∃ u : LocalUnitsAt (𝓞 K) K p,
      rayClassQuotient (rayTowerModulus p 𝔣 n) (toIdele (𝓞 K) K p u) = c := by
    -- Both the class and the divisibility proof in classMap depend on the modulus.
    clear hc
    revert c hd
    rw [rayTowerModulus_def]
    exact fun c _ ↦ exists_rayClassQuotient_toIdele_eq n c
  refine Subgroup.mem_map.mpr ⟨_, MonoidHom.mem_range.mpr ⟨u⁻¹, rfl⟩, ?_⟩
  simp only [map_inv, restrictNormalHom_localUnitsToRayTower_eq_rayClassArtinEquiv, hu, inv_inv, hc]

/-- When the ray class group of the base modulus is trivial, every automorphism of the tower is the
image of a local unit. -/
theorem localUnitsToRayTower_surjective [Subsingleton (RayClassGroup 𝔣)] :
    Function.Surjective (localUnitsToRayTower p 𝔣) := by
  have : Subsingleton Gal(rayClassField 𝔣/K) := (rayClassArtinEquiv 𝔣).symm.toEquiv.subsingleton
  exact fun σ ↦ ker_restrictNormalHom_le_range_localUnitsToRayTower p 𝔣 (Subsingleton.elim _ _)

/-- The closure of the diagonal congruence units acts trivially for every base modulus. -/
theorem topologicalClosure_map_diagonal_le_ker_localUnitsToRayTower :
    ((unitsCongruenceSubgroup 𝔣).map (diagonal (𝓞 K) K p)).topologicalClosure ≤
      (localUnitsToRayTower p 𝔣).ker := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have : T1Space Gal(rayTowerField p 𝔣/K) := T2Space.t1Space
  refine Subgroup.topologicalClosure_minimal _ ?_ ?_
  · rintro _ ⟨ε, hε, rfl⟩
    rw [MonoidHom.mem_ker]
    apply algEquiv_ext_rayTowerField p 𝔣
    intro n
    rw [map_one, restrictNormalHom_localUnitsToRayTower_eq_one_iff, rayTowerModulus_def]
    exact rayClassQuotient_toIdele_eq_one_of_mem _ n hε (by simp)
  · exact ContinuousMonoidHom.isClosed_ker
      ⟨localUnitsToRayTower p 𝔣, continuous_localUnitsToRayTower p 𝔣⟩

/-- The continuous action of local units modulo the closure of the diagonal congruence
units on the ray class tower. -/
def localUnitsQuotientToRayTower :
    (LocalUnitsAt (𝓞 K) K p ⧸
      ((unitsCongruenceSubgroup 𝔣).map (diagonal (𝓞 K) K p)).topologicalClosure) →ₜ*
        Gal(rayTowerField p 𝔣/K) :=
  ContinuousMonoidHom.quotientLift
    ⟨localUnitsToRayTower p 𝔣, continuous_localUnitsToRayTower p 𝔣⟩ _
    (topologicalClosure_map_diagonal_le_ker_localUnitsToRayTower p 𝔣)

/-- The coset of a local unit acts through the original inverse Artin map. -/
@[simp] theorem localUnitsQuotientToRayTower_mk (u : LocalUnitsAt (𝓞 K) K p) :
    localUnitsQuotientToRayTower p 𝔣 u = localUnitsToRayTower p 𝔣 u := by
  rw [localUnitsQuotientToRayTower, ContinuousMonoidHom.quotientLift_mk,
    ContinuousMonoidHom.coe_mk]

end TauCeti.ClassFieldTheory

namespace IsCoprime

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [NeZero p] {𝔣 : Modulus K}
  (h : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)

include h

/-- For a base modulus prime to `(p)`, the image of the local units is precisely the subgroup
fixing the ray class field of `𝔣`. -/
theorem range_localUnitsToRayTower :
    (localUnitsToRayTower p 𝔣).range =
      (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom.ker := by
  refine le_antisymm ?_ (ker_restrictNormalHom_le_range_localUnitsToRayTower p 𝔣)
  rintro _ ⟨u, rfl⟩
  rw [MonoidHom.mem_ker, ← restrictNormalHom_inclusion_restrictNormalHom_inclusion
    (by rw [rayTowerModulus_zero]) (rayClassField_le_rayTowerField p 𝔣 0),
    restrictNormalHom_localUnitsToRayTower_eq_one_of_mem p 𝔣 0 u
      (by rw [rayTowerModulus_zero]; exact h.toIdele_mem_ideleCongruenceSubgroup u), map_one]

/-- For a base modulus prime to `(p)`, the local units acting trivially on the tower
are precisely the limits of diagonal units congruent to one modulo `𝔣`. -/
theorem ker_localUnitsToRayTower :
    (localUnitsToRayTower p 𝔣).ker =
      ((unitsCongruenceSubgroup 𝔣).map (diagonal (𝓞 K) K p)).topologicalClosure := by
  refine le_antisymm ?_ (topologicalClosure_map_diagonal_le_ker_localUnitsToRayTower p 𝔣)
  intro u hu
  rw [MonoidHom.mem_ker] at hu
  rw [mem_topologicalClosure_map_diagonal_iff]
  intro n
  have he := congrArg (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom hu
  rw [map_one, restrictNormalHom_localUnitsToRayTower_eq_one_iff, rayTowerModulus_def] at he
  exact (h.rayClassQuotient_toIdele_eq_one_iff n u).mp he

/-- For a base modulus prime to `(p)`, the action of the local units modulo the closure of the
diagonal congruence units on the tower is faithful. -/
theorem localUnitsQuotientToRayTower_injective :
    Function.Injective (localUnitsQuotientToRayTower p 𝔣) := by
  rw [← MonoidHom.coe_ofClass (localUnitsQuotientToRayTower p 𝔣), localUnitsQuotientToRayTower,
    ContinuousMonoidHom.coe_quotientLift, QuotientGroup.injective_lift_iff]
  exact h.ker_localUnitsToRayTower.symm

/-- For a base modulus prime to `(p)` with trivial ray class group, the action of the local units
modulo the closure of the diagonal congruence units on the tower is faithful and gives every
automorphism. -/
theorem localUnitsQuotientToRayTower_bijective [Subsingleton (RayClassGroup 𝔣)] :
    Function.Bijective (localUnitsQuotientToRayTower p 𝔣) :=
  ⟨h.localUnitsQuotientToRayTower_injective, fun σ ↦
    have ⟨u, hu⟩ := localUnitsToRayTower_surjective p 𝔣 σ
    ⟨u, (localUnitsQuotientToRayTower_mk p 𝔣 u).trans hu⟩⟩

/-- For a base modulus prime to `(p)` with trivial ray class group, the action of the local units
modulo the closure of the diagonal congruence units is an isomorphism onto the Galois group of the
tower. -/
def localUnitsQuotientRayTowerEquiv [Subsingleton (RayClassGroup 𝔣)] :
    (LocalUnitsAt (𝓞 K) K p ⧸
      ((unitsCongruenceSubgroup 𝔣).map (diagonal (𝓞 K) K p)).topologicalClosure) ≃ₜ*
        Gal(rayTowerField p 𝔣/K) :=
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  .ofBijectiveOfCompact (localUnitsQuotientToRayTower p 𝔣) (map_continuous _)
    h.localUnitsQuotientToRayTower_bijective

/-- The isomorphism `localUnitsQuotientRayTowerEquiv` sends the coset of a local unit to its
action on the tower. -/
@[simp] theorem localUnitsQuotientRayTowerEquiv_mk [Subsingleton (RayClassGroup 𝔣)]
    (u : LocalUnitsAt (𝓞 K) K p) :
    h.localUnitsQuotientRayTowerEquiv u = localUnitsToRayTower p 𝔣 u := by
  -- `simp` also removes the local Hausdorff instance in the body of the definition.
  simp only [localUnitsQuotientRayTowerEquiv, ContinuousMulEquiv.coe_ofBijectiveOfCompact,
    localUnitsQuotientToRayTower_mk]

/-- For a base modulus prime to `(p)`, the local-unit quotient maps exactly onto the subgroup
fixing the base ray class field `K(𝔣)`. Restriction to this field is surjective by
`AlgHom.restrictNormalHom_surjective`. -/
theorem mulExact_localUnitsQuotientToRayTower :
    Function.MulExact (localUnitsQuotientToRayTower p 𝔣)
      (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom := by
  have he := MonoidHom.mulExact_iff.mpr h.range_localUnitsToRayTower.symm
  intro σ
  rw [he σ, ← QuotientGroup.mk_surjective.range_comp (localUnitsQuotientToRayTower p 𝔣)]
  simp only [Function.comp_def, localUnitsQuotientToRayTower_mk]

/-- For a base modulus prime to `(p)`, the class of the residue of a local unit modulo `pⁿ` under
the level `n` map `rayTowerUnitsRayClass` is the inverse ray class of its idele. -/
theorem rayTowerUnitsRayClass_reduction (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) :
    rayTowerUnitsRayClass p 𝔣 h n (reduction (𝓞 K) K p n u) =
      (rayClassQuotient (rayTowerModulus p 𝔣 n) (toIdele (𝓞 K) K p u))⁻¹ := by
  rw [rayTowerUnitsRayClass_eq_coprimeResidueRayClass]
  -- The modulus rayTowerModulus p 𝔣 n is definitionally spanNat K (p ^ n) * 𝔣.
  exact h.coprimeResidueRayClass_reduction n u

/-- For a base modulus prime to `(p)`, a local unit acts at level `n` as the image under the Artin
isomorphism of the class of its residue modulo `pⁿ` under `rayTowerUnitsRayClass`. -/
theorem restrictNormalHom_localUnitsToRayTower_eq_rayTowerUnitsRayClass (n : ℕ)
    (u : LocalUnitsAt (𝓞 K) K p) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (localUnitsToRayTower p 𝔣 u) =
      rayClassArtinEquiv (rayTowerModulus p 𝔣 n)
        (rayTowerUnitsRayClass p 𝔣 h n (reduction (𝓞 K) K p n u)) := by
  rw [h.rayTowerUnitsRayClass_reduction,
    restrictNormalHom_localUnitsToRayTower_eq_rayClassArtinEquiv]

/-- For a base prime to `(p)`, any nonzero integer congruent to one at the finite part of the base,
positive at its real places and representing the local unit modulo `pⁿ` gives the same action at
level `n` through the Artin symbol of its principal ideal. -/
theorem rayClassArtinEquiv_idealClass_eq_restrictNormalHom_localUnitsToRayTower
    (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) {a : 𝓞 K} (ha : a ≠ 0)
    (hf : Ideal.Quotient.mk 𝔣.finitePart a = 1)
    (hpos : ∀ w ∈ 𝔣.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (a : K))
    (hu : Ideal.Quotient.mk _ a = (reduction (𝓞 K) K p n u).val) :
    rayClassArtinEquiv (rayTowerModulus p 𝔣 n)
        (idealClass _ ⟨Ideal.span {a}, by
          rw [rayTowerModulus_def, span_singleton_mem_integralIdealsPrimeTo_mul_iff ha,
            Modulus.spanNat_finitePart, hu, hf]
          exact ⟨Units.isUnit _, isUnit_one⟩⟩) =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (localUnitsToRayTower p 𝔣 u) := by
  rw [h.restrictNormalHom_localUnitsToRayTower_eq_rayTowerUnitsRayClass,
    idealClass_eq_rayTowerUnitsRayClass p 𝔣 h rfl hpos
      ((Ideal.Quotient.mk_eq_one_iff_sub_mem a).mp hf) hu]

end IsCoprime
