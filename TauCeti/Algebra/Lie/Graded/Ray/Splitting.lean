/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Completion
public import TauCeti.Algebra.PositiveDegrees.Completion
public import Mathlib.Data.Finset.NoncommProd

/-!
# Homogeneous splitting of abelian ray labels

A label on a supported ray has a logarithmic coefficient in each homogeneous piece on the
ray. Its homogeneous factor is the exponential of that coefficient. When the ray is abelian,
at every cutoff the label is the product of the factors in the finitely many actual ray degrees
retained by the cutoff. This allows a wall with a label on an abelian ray to be presented by
homogeneous labels on the same support.

The construction adapts `Mei/Algebra/Lie/BCH/HomogeneousFactor.lean` and
`Mei/Algebra/Lie/BCH/Ray/Basic.lean` from
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti.PositiveDegrees

open _root_.DirectSum

variable {N L : Type*} [AddCommGroup N] [DecidableEq N] [LieRing L] [LieAlgebra ℚ L]
  (d : PositiveDegrees N) (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {w : SupportedRay d}

local notation "J" => (fun k : ℕ => LieSubmodule.toSubmodule (d.degreeIdeal ℒ k))
local notation "hJ" => (fun _ _ h =>
  Iff.mpr (LieSubmodule.toSubmodule_le_toSubmodule _ _) (d.degreeIdeal_antitone ℒ h))

/-- The homogeneous logarithmic coefficient of a ray label, read at the degree of the
coefficient. -/
noncomputable def rayLogComponent (g : d.completedRaySubgroup ℒ w) (n : w.rayDegrees) : ℒ n :=
  let k := (d.degree n).toNat
  d.quotientComponent ℒ J hJ (d.degreeIdeal_toSubmodule ℒ) k n (Int.self_le_toNat _)
    ((ModuleTower.quotientsObjEquiv J hJ k).symm
      (BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g.val)))

/-- Any cutoff retaining the degree computes the same coefficient from a representative
of the logarithm. -/
theorem rayLogComponent_eq_decompose (g : d.completedRaySubgroup ℒ w) (n : w.rayDegrees)
    {k : ℕ} (hn : d.degree n ≤ k) {x : L}
    (hx : (d.degreeIdeal ℒ k).mkQ x =
      BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g.val)) :
    d.rayLogComponent ℒ g n = decompose ℒ x n := by
  have h : (d.degree n).toNat ≤ k := by omega
  let a : BCHGroup (d.truncatedLie ℒ k) := CompletedGroup.projection k g.val
  have he : (Submodule.Quotient.mk x : d.truncatedLie ℒ (d.degree n).toNat) =
      BCHGroup.log (L := d.truncatedLie ℒ (d.degree n).toNat)
        (CompletedGroup.projection (d.degree n).toNat g.val) := calc
    _ = d.truncationMap ℒ h ((d.degreeIdeal ℒ k).mkQ x) :=
      (d.truncationMap_mk ℒ h x).symm
    _ = d.truncationMap ℒ h (BCHGroup.log a) := congrArg _ hx
    _ = BCHGroup.log (BCHGroup.truncationMap d ℒ h a) := (BCHGroup.log_truncationMap d ℒ h a).symm
    _ = _ := congrArg (BCHGroup.log (L := d.truncatedLie ℒ (d.degree n).toNat))
      (BCHGroup.truncationMap_projection d ℒ h g.val)
  simp only [rayLogComponent, ← he]
  let l := (d.degree n).toNat
  have eq := ModuleTower.quotientsObjEquiv_symm_mk J hJ l x
  exact (congrArg (d.quotientComponent ℒ J hJ _ l n _) eq).trans
    (d.quotientComponent_mk ℒ J hJ _ l n _ x)

/-- The factor of a ray label in an actual homogeneous degree of the ray. -/
noncomputable def completedRayFactor (g : d.completedRaySubgroup ℒ w) (n : w.rayDegrees) :
    d.completedRaySubgroup ℒ w :=
  d.expToCompletedRaySubgroup ℒ ⟨d.rayLogComponent ℒ g n,
    le_rayLieSubalgebra ℒ n.property (d.rayLogComponent ℒ g n).property⟩

/-- A homogeneous factor projects to the exponential of the corresponding logarithmic
coefficient modulo the cutoff. -/
@[simp]
theorem projection_completedRayFactor (g : d.completedRaySubgroup ℒ w) (n : w.rayDegrees)
    (k : ℕ) :
    CompletedGroup.projection k (d.completedRayFactor ℒ g n : d.completedBCHGroup ℒ) =
      BCHGroup.exp ((d.degreeIdeal ℒ k).mkQ (d.rayLogComponent ℒ g n)) := by
  rw [completedRayFactor, projection_expToCompletedRaySubgroup]

/-- Degrees above a cutoff give identity factors at that cutoff. -/
theorem projection_completedRayFactor_eq_one (g : d.completedRaySubgroup ℒ w) (n : w.rayDegrees)
    {k : ℕ} (hk : (k : ℤ) < d.degree n) :
    CompletedGroup.projection k (d.completedRayFactor ℒ g n : d.completedBCHGroup ℒ) = 1 := by
  have hq := (d.degreeIdeal ℒ k).mkQ_eq_zero.mpr
    (d.le_degreeIdeal ℒ hk (d.rayLogComponent ℒ g n).property)
  rw [d.projection_completedRayFactor ℒ, hq]
  exact BCHGroup.exp_zero

/-- The homogeneous factors of a ray label have finite support at each cutoff. -/
theorem hasFiniteSupport_completedRayFactor (g : d.completedRaySubgroup ℒ w) :
    CompletedGroup.HasFiniteSupport
      (fun n => (d.completedRayFactor ℒ g n : d.completedBCHGroup ℒ)) := by
  intro k
  refine (w.cutoff k).finite_toSet.subset fun n hn => SupportedRay.mem_cutoff.mpr ?_
  exact le_of_not_gt fun h => hn (d.projection_completedRayFactor_eq_one ℒ g n h)

private theorem mkQ_sum_rayLogComponent (g : d.completedRaySubgroup ℒ w) (k : ℕ) :
    (d.degreeIdeal ℒ k).mkQ (∑ n ∈ w.cutoff k, (d.rayLogComponent ℒ g n : L)) =
      BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g.val) := by
  obtain ⟨x, hx, hq⟩ := d.exists_mkQ_eq_log_projection_of_mem_completedRaySubgroup ℒ g.property k
  rw [← hq, ← sub_eq_zero, ← map_sub, LieIdeal.mkQ_eq_zero, d.mem_degreeIdeal_iff]
  intro n hn
  rw [decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, sub_eq_zero,
    DirectSum.coe_decompose_sum]
  by_cases hw : n ∈ w.rayDegrees
  · let i : w.rayDegrees := ⟨n, hw⟩
    have hi : i ∈ w.cutoff k := SupportedRay.mem_cutoff.mpr hn
    rw [Finset.sum_eq_single_of_mem i hi, decompose_of_mem_same ℒ
      (d.rayLogComponent ℒ g i).property, d.rayLogComponent_eq_decompose ℒ g i hn hq]
    exact fun j _ hji => decompose_of_mem_ne ℒ (d.rayLogComponent ℒ g j).property
      (fun he => hji (Subtype.ext he))
  · rw [(mem_rayLieSubalgebra_iff ℒ w x).mp hx n hw]
    exact Finset.sum_eq_zero fun i _ =>
      decompose_of_mem_ne ℒ (d.rayLogComponent ℒ g i).property (fun he => hw (he ▸ i.property))

section Abelian

variable [IsLieAbelian (rayLieSubalgebra ℒ w)]

/-- At every cutoff an abelian ray label projects to the unordered product of its
homogeneous factors through that cutoff. The product takes place in the ambient BCH group. -/
theorem projection_eq_noncommProd_completedRayFactor (g : d.completedRaySubgroup ℒ w) (k : ℕ) :
    CompletedGroup.projection k g.val =
      (w.cutoff k).noncommProd
        (fun n => CompletedGroup.projection k (d.completedRayFactor ℒ g n).val)
        (fun i _ j _ _ => ((d.commute_of_mem_completedRaySubgroup ℒ
          (d.completedRayFactor ℒ g i).property (d.completedRayFactor ℒ g j).property).map
            (CompletedGroup.projection k))) := by
  let p := (CompletedGroup.projection (F := d.bchTower ℒ) k).comp
    (d.completedRaySubgroup ℒ w).subtype
  let a (n : w.rayDegrees) : rayLieSubalgebra ℒ w := ⟨d.rayLogComponent ℒ g n,
    le_rayLieSubalgebra ℒ n.property (d.rayLogComponent ℒ g n).property⟩
  let e := d.expToCompletedRaySubgroupHom ℒ w
  have hprod := (w.cutoff k).map_noncommProd (fun n => Multiplicative.ofAdd (a n))
    (fun _ _ _ _ _ => Commute.all _ _) (p.comp e)
  rw [Finset.noncommProd_eq_prod, ← ofAdd_sum] at hprod
  have hsum : (↑(∑ n ∈ w.cutoff k, a n) : L) =
      ∑ n ∈ w.cutoff k, (d.rayLogComponent ℒ g n : L) :=
    map_sum (rayLieSubalgebra ℒ w).incl.toLinearMap _ _
  calc
    _ = (p.comp e) (Multiplicative.ofAdd (∑ n ∈ w.cutoff k, a n)) := by
      rw [MonoidHom.comp_apply]
      -- Evaluation of the restricted projection uses the same finite BCH group.
      have he := d.projection_expToCompletedRaySubgroup ℒ (∑ n ∈ w.cutoff k, a n) k
      simp only [p, e, MonoidHom.comp_apply, Subgroup.subtype_apply,
        expToCompletedRaySubgroupHom_apply]
      rw [he, hsum, d.mkQ_sum_rayLogComponent ℒ]
      exact (BCHGroup.exp_log (L := d.truncatedLie ℒ k) _).symm
    _ = _ := hprod.trans (Finset.noncommProd_congr rfl (fun n _ => by
      simp only [p, e, MonoidHom.comp_apply, Subgroup.subtype_apply,
        expToCompletedRaySubgroupHom_apply, a, completedRayFactor]) _)

end Abelian

end TauCeti.PositiveDegrees
