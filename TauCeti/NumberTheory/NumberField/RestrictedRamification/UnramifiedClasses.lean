/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Finiteness of the classes unramified outside a finite set

Let `F` be a number field, `G_F = Gal(F^alg / F)` its absolute Galois group, `V` a finite discrete
`G_F`-module and `S` a finite set of finite places of `F`. A class of `H¹(G_F, V)` is unramified at
a prime `Q` of the integral closure of `𝓞 F` in `F^alg` when its restriction to the inertia group
`I_Q` vanishes (the unramified condition of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Unramified.lean`). This file proves that
only finitely many classes are unramified at every prime above every place outside `S`
(`TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`).

## Main results

* `TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`: the classes of
  `H¹(G_F, V)` unramified at every prime above a place outside a finite set form a finite set.

## Implementation notes

The proof does not use class field theory. The action on `V` factors through a finite Galois
extension `E / F`; let `T` be `S` together with the places ramified in `E`. The inertia groups above
the places outside `T` act trivially on `V`, so on them a class unramified there is represented by
any of its cocycles `z`, which vanishes there. The elements acting trivially on `V` at which `z`
vanishes form a closed normal subgroup, so it contains the closed normal subgroup that these inertia
groups generate, the kernel of `G_F → G_{F,T}`
(`TauCeti.RestrictedRamification.fixingSubgroup_maxUnramifiedOutside_le`). Hence `z` is pulled back
from a cocycle of `G_{F,T}`, and `H¹(G_{F,T}, V)` is finite
(`TauCeti.RestrictedRamification.finite_H1_galoisGroupS`).

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4.
* Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
  `src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` (Apache-2.0; descends from
  lsernau/grh-lean), adapted: the proof here goes through `G_{F,T}` rather than through class
  field theory.
-/

public section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.RestrictedRamification

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- **Finiteness of the classes unramified outside `S`.** Let `F` be a number field, `S` a finite
set of finite places of `F` and `V` a finite discrete `G_F`-module. Only finitely many classes of
`H¹(G_F, V)` restrict to zero on the inertia group `I_Q` of every maximal ideal `Q` of the integral
closure of `𝓞 F` in `F^alg` lying over a place outside `S`. -/
theorem finite_setOf_explicitRes1_inertiaGroup_eq_zero (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (V : Type u) [AddCommGroup V] [Finite V] [TopologicalSpace V]
    [DiscreteTopology V] [DistribMulAction (Field.absoluteGaloisGroup F) V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) V] :
    {x : H1 (Field.absoluteGaloisGroup F) V | ∀ v ∉ S,
      ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
        Q.under (𝓞 F) = v.asIdeal →
          explicitRes1 _ V (GaloisRep.inertiaGroup F Q) x = 0}.Finite := by
  let G := Field.absoluteGaloisGroup F
  -- the action factors through `Gal(E / F)` for a finite normal subextension `E`
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F)
    ((MulAction.toPermHom G V).ker : Set G)).1 ((isOpen_ker_toPermHom G V).mem_nhds (one_mem _))
  have : NumberField E := NumberField.of_module_finite F E
  have hNV {g : G} (hg : g ∈ (MulAction.toPermHom G V).ker) (m : V) : g • m = m :=
    congrArg (· m) (MonoidHom.mem_ker.1 hg)
  have hEV {g : G} (hg : g ∈ E.fixingSubgroup) (m : V) : g • m = m := hNV (hE hg) m
  -- `T`: the places in `S` and those ramified in `E`; inertia outside `T` fixes `E`
  let T := S ∪ (Chebotarev.ramifiedPrimes F E : Set (HeightOneSpectrum (𝓞 F)))
  have hI (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ T)
      (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (hQ : Q.IsMaximal)
      (hQv : Q.under (𝓞 F) = v.asIdeal) : GaloisRep.inertiaGroup F Q ≤ E.fixingSubgroup :=
    have := hQ.isPrime
    GaloisRep.inertiaGroup_le_fixingSubgroup E hQv fun h ↦ hv (Or.inr h)
  -- `G_F` is by definition `Gal(F^alg / F)`, the domain of `restrictionS`
  let r : G →ₜ* galoisGroupS F (AlgebraicClosure F) T := restrictionS F (AlgebraicClosure F) T
  have hr : Function.Surjective r := restrictionS_surjective F _ T
  -- `Gal(F^alg / K_T)` acts trivially, so `G_{F,T}` acts on `V` through `G_F`
  have hK : (maxUnramifiedOutside F (AlgebraicClosure F) T).fixingSubgroup ≤
      (MulAction.toPermHom G V).ker :=
    fixingSubgroup_maxUnramifiedOutside_le
      (Subgroup.isClosed_of_isOpen _ (isOpen_ker_toPermHom G V))
      fun v hv Q hQ hQv ↦ (hI v hv Q hQ hQv).trans hE
  have hfib {g g' : G} (h : r g = r g') (m : V) : g • m = g' • m := by
    have h0 : r (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have h1 : g⁻¹ * g' ∈ (MulAction.toPermHom G V).ker := hK ((restrictionS_eq_one_iff F _ T).1 h0)
    rw [← mul_inv_cancel_left g g', mul_smul, hNV h1]
  let _ : DistribMulAction (galoisGroupS F (AlgebraicClosure F) T) V :=
    { smul σ m := Function.surjInv hr σ • m
      one_smul m := (hfib (by rw [Function.surjInv_eq hr, map_one]) m).trans (one_smul G m)
      mul_smul σ τ m := (hfib (by simp only [map_mul, Function.surjInv_eq hr]) m).trans
        (mul_smul _ _ m)
      smul_zero σ := smul_zero (Function.surjInv hr σ)
      smul_add σ := smul_add (Function.surjInv hr σ) }
  have hsmul (g : G) (m : V) : r g • m = g • m := hfib (Function.surjInv_eq hr (r g)) m
  have : ContinuousSMul (galoisGroupS F (AlgebraicClosure F) T) V :=
    continuousSMul_iff_stabilizer_isOpen.2 fun m ↦ by
      have hpre : r ⁻¹' (MulAction.stabilizer (galoisGroupS F (AlgebraicClosure F) T) m :
          Set (galoisGroupS F (AlgebraicClosure F) T)) = MulAction.stabilizer G m := by
        ext g
        simp [MulAction.mem_stabilizer_iff, hsmul]
      rw [← Set.image_preimage_eq (MulAction.stabilizer (galoisGroupS F (AlgebraicClosure F) T) m :
        Set (galoisGroupS F (AlgebraicClosure F) T)) hr, hpre]
      exact isOpenMap_restrictionS F _ T _ (stabilizer_isOpen G m)
  have : Finite (H1 (galoisGroupS F (AlgebraicClosure F) T) V) :=
    have := finite_H1_galoisGroupS (Ω := AlgebraicClosure F) T (hS.union (Finset.finite_toSet _)) V
    Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology _ V).symm.toEquiv
  -- every class unramified outside `S` is pulled back from `G_{F,T}`
  refine (Set.finite_range (explicitMap1 _ V G V r (AddMonoidHom.id V) continuous_id
    hsmul)).subset fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H z => ?_
  obtain ⟨hzc, hz⟩ := mem_Z1_iff.1 z.property
  -- the elements acting trivially on `V` at which `z` vanishes form a closed normal subgroup
  let L : Subgroup G :=
    { carrier := {g | (∀ m : V, g • m = m) ∧ (z : G → V) g = 0}
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun m ↦ by rw [mul_smul, hb.1, ha.1], by rw [hz, hb.2, ha.2, smul_zero, add_zero]⟩
      one_mem' := ⟨one_smul G, groupCohomology.map_one_of_isCocycle₁ hz⟩
      inv_mem' := fun {a} ha ↦ ⟨fun m ↦ by rw [inv_smul_eq_iff, ha.1],
        by rw [hz.apply_inv_eq_neg_of_smul_eq_self (by rw [ha.2, smul_zero]), ha.2, neg_zero]⟩ }
  have : L.Normal := ⟨fun a ha g ↦ ⟨fun m ↦ by simp [mul_smul, ha.1], by
    rw [hz, hz, ha.2, smul_zero, zero_add, mul_smul, ha.1, ← hz, mul_inv_cancel,
      groupCohomology.map_one_of_isCocycle₁ hz]⟩⟩
  have hL : IsClosed (L : Set G) := by
    have hLset : (L : Set G) =
        (⋂ m : V, (MulAction.stabilizer G m : Set G)) ∩ (z : G → V) ⁻¹' {0} := by
      ext g
      simp [L, MulAction.mem_stabilizer_iff]
    rw [hLset]
    exact (isClosed_iInter fun m ↦ Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen G m)).inter
      ((isClosed_discrete {0}).preimage hzc)
  -- it contains the inertia groups outside `T`, hence `Gal(F^alg / K_T)`
  have hKL := fixingSubgroup_maxUnramifiedOutside_le hL fun v hv Q hQ hQv σ hσ ↦ by
    have hIV (g : GaloisRep.inertiaGroup F Q) (m : V) : (g : G) • m = m :=
      hEV (hI v hv Q hQ hQv g.property) m
    exact ⟨hIV ⟨σ, hσ⟩, ((GaloisRep.inertiaGroup F Q).explicitRes1_mk_eq_zero_iff_of_smul_eq_self
      hIV z).1 (hx v (fun h ↦ hv (Or.inl h)) Q hQ hQv) ⟨σ, hσ⟩⟩
  -- so `z` is constant on the fibres of `r` and descends to `G_{F,T}`
  have hzr (g : G) : (z : G → V) (Function.surjInv hr (r g)) = (z : G → V) g := by
    set g' := Function.surjInv hr (r g)
    have hg : r (g'⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, Function.surjInv_eq hr, inv_mul_cancel]
    conv_rhs => rw [← mul_inv_cancel_left g' g]
    rw [hz, (hKL ((restrictionS_eq_one_iff F _ T).1 hg)).2, smul_zero, zero_add]
  have hz' : (fun σ ↦ (z : G → V) (Function.surjInv hr σ)) ∈
      Z1 (galoisGroupS F (AlgebraicClosure F) T) V := by
    refine mem_Z1_iff.2 ⟨(isQuotientMap_restrictionS F _ T).continuous_iff.2 ?_, fun σ τ ↦ ?_⟩
    · exact hzc.congr fun g ↦ (hzr g).symm
    · obtain ⟨g, rfl⟩ := hr σ
      obtain ⟨h, rfl⟩ := hr τ
      simp only [← map_mul, hzr, hsmul, hz g h]
  refine ⟨(⟨_, hz'⟩ : Z1 _ V), ?_⟩
  rw [explicitMap1_mk]
  refine congrArg _ (Subtype.ext (funext fun g ↦ ?_))
  rw [cocyclesMap1_apply, AddMonoidHom.id_apply]
  exact hzr g

end TauCeti.RestrictedRamification
