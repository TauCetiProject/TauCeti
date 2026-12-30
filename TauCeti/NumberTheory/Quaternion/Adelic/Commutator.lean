/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.NumberTheory.NumberField.Global.Adeles.Place.Idempotent
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.Algebra.Idempotent.Cut
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Adelic quaternions of reduced norm one

Let `F` be a number field and `a, b ∈ Fˣ`. In the unit group of `ℍ[𝔸_F,a,b]`, with its unit-group
topology, the units of reduced norm `1` form the closure of the commutator subgroup
(`TauCeti.QuaternionAlgebra.coe_ker_units_map_normFormMonoidHom_adeleRing`). Hence a continuous
homomorphism from `ℍ[𝔸_F,a,b]ˣ` to a commutative `T₁` monoid is trivial on them
(`TauCeti.QuaternionAlgebra.map_eq_one_of_normForm_eq_one_adeleRing`).

Over each completion of `F` the units of reduced norm `1` are products of commutators. The number
of commutators needed is not controlled here uniformly in the place, so the adelic statement is
obtained by approximation: an adelic unit is the limit of the units that agree with it at finitely
many places and are `1` elsewhere.
-/

public section

open IsDedekindDomain NumberField Topology
open scoped Quaternion NumberField.AdeleRing
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F]

/-- If an idempotent `e` of the adele ring kills every adele that vanishes in a field `L`, then the
cut along `e` of an adelic quaternion of reduced norm `1` is a product of commutators. -/
private theorem unitsMap_cut_mem_commutator {L : Type*} [Field L] [Algebra F L] [Invertible (2 : L)]
    (a b : Fˣ) (g : 𝔸[F] →ₐ[F] L) (hg : Function.Surjective g) {e : 𝔸[F]}
    (he : IsIdempotentElem e) (hker : ∀ t, g t = 0 → e * t = 0)
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : normForm _ 0 _ (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) = 1) :
    Units.map he.cut x ∈ commutator ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ := by
  let a' : Lˣ := Units.map (algebraMap F L : F →* L) a
  let b' : Lˣ := Units.map (algebraMap F L : F →* L) b
  let f := map (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b) (g : 𝔸[F] →+* L)
    (a' := (a' : L)) (b' := 0) (c' := (b' : L)) ((g.commutes a).trans (Units.coe_map ..).symm)
    (map_zero g) ((g.commutes b).trans (Units.coe_map ..).symm)
  refine he.unitsMap_cut_mem_commutator f ((map_surjective_iff ..).mpr hg) (fun y hy ↦ ?_) ?_
  · simp only [QuaternionAlgebra.ext_iff, re_zero, imI_zero, imJ_zero, imK_zero, re_smul, imI_smul,
      imJ_smul, imK_smul, smul_eq_mul] at hy ⊢
    exact ⟨hker _ ((re_map ..).symm.trans hy.1), hker _ ((imI_map ..).symm.trans hy.2.1),
      hker _ ((imJ_map ..).symm.trans hy.2.2.1), hker _ ((imK_map ..).symm.trans hy.2.2.2)⟩
  · rw [← ker_units_map_normFormMonoidHom a' b', mem_ker_units_map_normFormMonoidHom_iff]
    exact (congrArg _ (Units.coe_map (f : _ →* ℍ[L,(a' : L),(b' : L)]) x)).trans <|
      (normForm_map ..).trans ((congrArg g hx).trans (map_one g))

variable (a b : Fˣ)
  [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- **Adelic quaternions of reduced norm one.** The units of `ℍ[𝔸_F,a,b]` of reduced norm `1` form
the closure of the commutator subgroup, for the unit-group topology. -/
theorem coe_ker_units_map_normFormMonoidHom_adeleRing :
    ((Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker :
        Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) =
      closure (commutator ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) := by
  have := IsModuleTopology.isTopologicalRing 𝔸[F]
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]
  refine subset_antisymm (fun x hx ↦ ?_) (closure_minimal ?_ ?_)
  · have hx1 := (mem_ker_units_map_normFormMonoidHom_iff _ _ _).mp hx
    rw [← Subgroup.topologicalClosure_coe, SetLike.mem_coe]
    refine (AdeleRing.orthogonalIdempotents_placeIdempotent F).mem_of_forall_unitsMap_cut_mem
      (AdeleRing.hasSum_placeIdempotent F) (Subgroup.isClosed_topologicalClosure _)
      fun i ↦ Subgroup.le_topologicalClosure _ ?_
    rcases i with w | v
    · let : Invertible (2 : w.Completion) := invertibleOfNonzero two_ne_zero
      exact unitsMap_cut_mem_commutator a b (AdeleRing.infiniteProj F w).toAlgHom
        (AdeleRing.infiniteProj_surjective w) _
        (fun t ↦ AdeleRing.placeIdempotent_inl_mul_eq_zero_iff.mpr) hx1
    · let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
      exact unitsMap_cut_mem_commutator a b (AdeleRing.proj F v).toAlgHom
        (AdeleRing.proj_surjective v) _
        (fun t ↦ AdeleRing.placeIdempotent_inr_mul_eq_zero_iff.mpr) hx1
  · exact Group.Abelianization.commutator_le_ker _
  · exact isClosed_singleton.preimage (continuous_units_map_normFormMonoidHom ..)

variable {a b}

/-- **Continuous characters factor through the reduced norm.** A continuous homomorphism from
`ℍ[𝔸_F,a,b]ˣ` to a commutative `T₁` monoid is trivial on the units of reduced norm `1`. -/
theorem map_eq_one_of_normForm_eq_one_adeleRing {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [T1Space M] (π : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* M)
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : normForm _ 0 _ (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) = 1) :
    π x = 1 := by
  have hle : commutator ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ≤ π.toMonoidHom.ker := by
    rw [← MonoidHom.ker_toHomUnits]
    exact Group.Abelianization.commutator_le_ker _
  have hx' : x ∈
      (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker :=
    (mem_ker_units_map_normFormMonoidHom_iff _ _ _).mpr hx
  rw [← SetLike.mem_coe, coe_ker_units_map_normFormMonoidHom_adeleRing] at hx'
  exact closure_minimal hle π.isClosed_ker hx'

end TauCeti.QuaternionAlgebra
