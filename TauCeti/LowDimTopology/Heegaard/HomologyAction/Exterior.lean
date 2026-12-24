/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
public import TauCeti.LowDimTopology.Heegaard.HomologyAction
public import TauCeti.LowDimTopology.Heegaard.Twisted.CoefficientChange
import TauCeti.Data.Int.MulPred
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# The hat homology as a module over an exterior algebra

A closed curve on a Heegaard surface acts on the hat chain group by counting the domains of the hat
differential with their intersection numbers with the curve
(`TauCeti.HeegaardRegionSystem.hatCurveAction`). Ozsváth and Szabó show that this makes `HF̂(Y)` a
module over the exterior algebra of `H₁(Y; ℤ) / Tors`. This file proves the combinatorial form of
that statement modulo two, for every weakly admissible diagram whose *twisted* hat differential
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential`) squares to zero.

**Why the twisted differential.** Write `∂` for the hat differential, `c(D)` for a weight on domains
and `H_c` for the count of domains with weight `c`. The coefficient of `∂ ∘ H_c + H_c ∘ ∂` from `x`
to `z` is the sum of `c(D) + c(E)` over the *broken pairs*: a domain `D` counted from `x` to some
`y` and a domain `E` counted from `y` to `z`. That `∂ ∘ ∂ = 0` says only that there is an even
number of broken pairs, which says nothing about sums of weights. The twisted differential remembers
the class of `D + E` in the group of periodic domains, and its square vanishes exactly because
broken pairs cancel within each total domain `D + E`. So for every function `F` on domains the sum
of `F(D + E)` over the broken pairs vanishes
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.sum_hatDomains_add_eq_zero`). For holomorphic
curves this is the cancellation of the ends of each moduli space of index two, taken one homotopy
class at a time. Three choices of `F` give the module structure. Let `a(D)` be the intersection
number modulo two of the curve with `∂_α D`, let `m(D)` be an integral lift of it that is additive
in `D`, and let `A` be the action of the curve.

* `F = a` is additive, so the sum of `a(D) + a(E)` over the broken pairs vanishes: `A` is a chain
  map (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_comp_hatDifferential`).
* `F = m (m - 1) / 2` satisfies `F(D + E) = F(D) + F(E) + m(D) m(E)`, so `A ∘ A = ∂ ∘ H_F + H_F ∘ ∂`
  is null-homotopic
  (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.exists_hatCurveAction_comp_self_eq`).
* If the curve pairs to zero with the periodic domains, then `a(D)` is the difference of the values
  of `a` at reference domains of the ends of `D`, so `A` is null-homotopic, without any hypothesis
  on the differentials
  (`WeaklyAdmissible.exists_hatCurveAction_eq_of_forall_mem_periodicDomains`).

On homology the action therefore depends only on the class of the curve in
`TauCeti.HeegaardRegionSystem.CurveClass`, the weights modulo those pairing to zero with the
periodic domains, and it squares to zero. So it extends to the exterior algebra of the curve classes
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyExteriorAction`), whose `k`-th exterior
power lowers every Maslov grading by `k`.

As elsewhere in `TauCeti.LowDimTopology.Heegaard`, these are counts of domains rather than of
holomorphic disks. The vanishing of the square of the twisted differential is a hypothesis, and the
identification of the curve classes with `H₁(Y; ℤ) / Tors` modulo two is not formalized.

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyCurveAction`: the action of curves on
  the hat homology, linear in the weight of the curve.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyCurveClassAction`: the action of curve
  classes on the hat homology.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyExteriorAction`: the action of the
  exterior algebra of the curve classes on the hat homology.

## Main results

In the namespace `TauCeti.HeegaardRegionSystem`:

* `WeaklyAdmissible.sum_hatDomains_add_eq_zero`: broken pairs with a given total domain cancel.
* `WeaklyAdmissible.hatCurveAction_comp_hatDifferential`: the action of a curve is a chain map.
* `WeaklyAdmissible.exists_hatCurveAction_comp_self_eq`: it squares to zero up to homotopy.
* `WeaklyAdmissible.exists_hatCurveAction_eq_of_forall_mem_periodicDomains`: it is null-homotopic
  for a curve pairing to zero with the periodic domains.
* `IsMaslovGrading.isHomogeneous_hatHomologyExteriorAction`: the `k`-th exterior power of the curve
  classes lowers every Maslov grading by `k`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of
  `H₁(Y; ℤ) / Tors`: it is a chain map, depends only on the homology class up to homotopy and
  squares to zero on homology).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (twisted coefficients).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {r : H.ReferenceDomains}

/-! ### Broken pairs of counted domains -/

section BrokenPairs

/-- **Broken pairs with a given total domain cancel.** If the twisted hat differential of a weakly
admissible diagram squares to zero, then for all generators `x` and `z` and every function `F` of
domains, the sum of `F (D + E)` over the pairs of a domain `D` counted from `x` to some generator
`y` and a domain `E` counted from `y` to `z` vanishes modulo two. In other words, each domain is the
total domain `D + E` of an even number of such pairs. For `F = 1` this is the vanishing of the
square of the hat differential. -/
theorem WeaklyAdmissible.sum_hatDomains_add_eq_zero (hW : H.WeaklyAdmissible)
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)
    (F : (Region → ℤ) → ZMod 2) (x z : H.Generator) :
    ∑ y, ∑ D ∈ (hW.finite_hatDomains χ x y).toFinset,
      ∑ E ∈ (hW.finite_hatDomains χ y z).toFinset, F (D + E) = 0 := by
  classical
  have := fun x y => (hW.finite_hatDomains χ x y).fintype
  -- The label of `D + E` is `D_x + (D + E) - D_z`, so `F (D + E)` is a function of the label.
  let L : MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.linearCombination (ZMod 2) fun P : Multiplicative H.periodicDomains =>
      F (P.toAdd - r.domain x + r.domain z)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap
  have hL (P : Multiplicative H.periodicDomains) :
      L (MonoidAlgebra.single P 1) = F (P.toAdd - r.domain x + r.domain z) :=
    (Finsupp.linearCombination_single ..).trans (one_smul ..)
  have h := congrArg L (sum_twistedHatCoefficient_mul_twistedHatCoefficient_eq_zero hd x z)
  simp only [twistedHatCoefficient_eq_sum, Finset.sum_mul_sum, map_sum, map_zero,
    MonoidAlgebra.single_mul_single, one_mul, hL] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_subtype _ fun D => (hW.finite_hatDomains χ x y).mem_toFinset]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_subtype _ fun E => (hW.finite_hatDomains χ y z).mem_toFinset]
  refine Finset.sum_congr rfl fun E _ => congrArg F ?_
  simp only [← ofAdd_add, toAdd_ofAdd, AddSubgroup.coe_add, ReferenceDomains.label_add]
  rw [ReferenceDomains.label_def]
  abel

end BrokenPairs

/-! ### Weighted counts -/

section Weighted

variable (hW : H.WeaklyAdmissible)

variable (χ) in
/-- The endomorphism of the hat chain group counting the domains of the hat differential with the
weight `w`. The hat differential has weight one and the curve actions have additive weights; the
homotopies below have weights that are not additive. -/
private noncomputable def weightedHatMap (w : (Region → ℤ) → ZMod 2) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x => Finsupp.equivFunOnFinite.symm fun y =>
    ∑ D ∈ (hW.finite_hatDomains χ x y).toFinset, w D

private theorem weightedHatMap_apply_eq_sum (w : (Region → ℤ) → ZMod 2)
    (c : H.Generator →₀ ZMod 2) (y : H.Generator) :
    weightedHatMap χ hW w c y =
      ∑ x, c x * ∑ D ∈ (hW.finite_hatDomains χ x y).toFinset, w D := by
  rw [weightedHatMap, Finsupp.linearCombination_equivFunOnFinite_symm_apply,
    Finsupp.sum_fintype _ _ (by simp)]

private theorem hatDifferential_eq_weightedHatMap :
    H.hatDifferential χ = weightedHatMap χ hW 1 := by
  ext x y
  simp [weightedHatMap, hatCoefficient_def,
    Set.ncard_eq_toFinset_card _ (hW.finite_hatDomains χ x y)]

private theorem hatCurveAction_eq_weightedHatMap (ζ : Point → ZMod 2) :
    H.hatCurveAction χ ζ = weightedHatMap χ hW (H.alphaPairing ζ) := by
  ext x y
  simp [weightedHatMap, hatCurveCoefficient_eq_sum (hW.finite_hatDomains χ x y)]

/-- The composite of two weighted counts is the count of broken pairs with the product weight. -/
private theorem weightedHatMap_comp_single_apply (w w' : (Region → ℤ) → ZMod 2)
    (x z : H.Generator) :
    (weightedHatMap χ hW w' ∘ₗ weightedHatMap χ hW w) (Finsupp.single x 1) z =
      ∑ y, ∑ D ∈ (hW.finite_hatDomains χ x y).toFinset,
        ∑ E ∈ (hW.finite_hatDomains χ y z).toFinset, w D * w' E := by
  classical
  rw [LinearMap.comp_apply, weightedHatMap_apply_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [weightedHatMap_apply_eq_sum, ← Finset.sum_mul_sum]
  simp [Finsupp.single_apply]

/-- If the twisted hat differential squares to zero, a weight `c` on domains gives the homotopy
`∂ ∘ H_c + H_c ∘ ∂` between zero and the count of broken pairs `(D, E)` with weight
`c (D + E) - c D - c E`. -/
private theorem hatDifferential_comp_add_comp_hatDifferential_single_apply
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)
    (c : (Region → ℤ) → ZMod 2) (x z : H.Generator) :
    (H.hatDifferential χ ∘ₗ weightedHatMap χ hW c + weightedHatMap χ hW c ∘ₗ H.hatDifferential χ)
        (Finsupp.single x 1) z =
      ∑ y, ∑ D ∈ (hW.finite_hatDomains χ x y).toFinset,
        ∑ E ∈ (hW.finite_hatDomains χ y z).toFinset, (c (D + E) - c D - c E) := by
  rw [hatDifferential_eq_weightedHatMap hW, LinearMap.add_apply, add_apply,
    weightedHatMap_comp_single_apply, weightedHatMap_comp_single_apply]
  simp only [ZModModule.sub_eq_add, Finset.sum_add_distrib, hW.sum_hatDomains_add_eq_zero hd c x z,
    Pi.one_apply, mul_one, one_mul, zero_add]

end Weighted

/-! ### The curve actions up to homotopy -/

section Homotopy

namespace WeaklyAdmissible

variable (hW : H.WeaklyAdmissible)
  (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)

include hW hd

/-- **The action of a curve is a chain map.** If the twisted hat differential of a weakly
admissible diagram squares to zero, then the action of every curve commutes with the hat
differential. -/
theorem hatCurveAction_comp_hatDifferential (ζ : Point → ZMod 2) :
    H.hatCurveAction χ ζ ∘ₗ H.hatDifferential χ = H.hatDifferential χ ∘ₗ H.hatCurveAction χ ζ := by
  ext x z
  have h := hatDifferential_comp_add_comp_hatDifferential_single_apply hW hd (H.alphaPairing ζ) x z
  simp only [map_add, add_sub_cancel_left, sub_self, Finset.sum_const_zero] at h
  rw [LinearMap.add_apply, add_apply, ← hatCurveAction_eq_weightedHatMap hW] at h
  exact (CharTwo.add_eq_zero.mp h).symm

/-- **The action of a curve squares to zero up to homotopy.** If the twisted hat differential of a
weakly admissible diagram squares to zero, then the square of the action of a curve is
null-homotopic. The homotopy counts each domain `D` with the weight `m (m - 1) / 2`, where `m` is
an integral intersection number of the curve with `∂_α D`. -/
theorem exists_hatCurveAction_comp_self_eq (ζ : Point → ZMod 2) :
    ∃ h : (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2,
      H.hatCurveAction χ ζ ∘ₗ H.hatCurveAction χ ζ =
        H.hatDifferential χ ∘ₗ h + h ∘ₗ H.hatDifferential χ := by
  -- An integral lift of the intersection number with the curve.
  let m (D : Region → ℤ) : ℤ := ∑ p, (ζ p).val * H.alphaBoundary D p
  have hm (D : Region → ℤ) : (m D : ZMod 2) = H.alphaPairing ζ D := by simp [m]
  have hmadd (D E : Region → ℤ) : m (D + E) = m D + m E := by
    simp only [m, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  refine ⟨weightedHatMap χ hW fun D => (m D * (m D - 1) / 2 : ℤ), ?_⟩
  ext x z
  rw [LinearMap.comp_apply _ (Finsupp.lsingle x), LinearMap.comp_apply _ (Finsupp.lsingle x),
    Finsupp.lsingle_apply, hatDifferential_comp_add_comp_hatDifferential_single_apply hW hd,
    hatCurveAction_eq_weightedHatMap hW, weightedHatMap_comp_single_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun D _ =>
    Finset.sum_congr rfl fun E _ => ?_
  rw [← hm, ← hm, hmadd, Int.add_mul_add_sub_one_ediv_two]
  push_cast
  ring

omit hd in
/-- **A curve pairing to zero with the periodic domains acts by zero up to homotopy.** On a
geometric diagram the periodic domains are the second homology of the three-manifold, so such a
curve is zero in the first homology modulo torsion, with coefficients modulo two. The homotopy
multiplies each generator by the intersection number of the curve with its reference domain. -/
theorem exists_hatCurveAction_eq_of_forall_mem_periodicDomains {ζ : Point → ZMod 2}
    (hζ : ∀ P ∈ H.periodicDomains, H.alphaPairing ζ P = 0) :
    ∃ h : (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2,
      H.hatCurveAction χ ζ = H.hatDifferential χ ∘ₗ h + h ∘ₗ H.hatDifferential χ := by
  classical
  obtain ⟨r⟩ := ReferenceDomains.instNonempty (H := H)
  let h : (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun x => Finsupp.single x (H.alphaPairing ζ (r.domain x))
  have hh (c : H.Generator →₀ ZMod 2) (y : H.Generator) :
      h c y = c y * H.alphaPairing ζ (r.domain y) := by
    simp [h, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finsupp.single_apply]
  have hh' (x : H.Generator) :
      h (Finsupp.single x 1) = Finsupp.single x (H.alphaPairing ζ (r.domain x)) := by
    simp [h]
  refine ⟨h, ?_⟩
  ext x y
  have hD : ∀ D ∈ (hW.finite_hatDomains χ x y).toFinset,
      H.alphaPairing ζ D = H.alphaPairing ζ (r.domain x) + H.alphaPairing ζ (r.domain y) := by
    intro D hD
    have h := hζ _ (r.label_mem_periodicDomains_of_mem_hatDomains
      ((hW.finite_hatDomains χ x y).mem_toFinset.mp hD))
    rw [ReferenceDomains.label_def, map_sub, map_add, ZModModule.sub_eq_add] at h
    linear_combination h - (H.alphaPairing ζ (r.domain x) + H.alphaPairing ζ (r.domain y)) *
      (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, hatCurveAction_single_apply,
    hatCurveCoefficient_eq_sum (hW.finite_hatDomains χ x y), Finset.sum_congr rfl hD,
    LinearMap.comp_apply _ (Finsupp.lsingle x), Finsupp.lsingle_apply, LinearMap.add_apply,
    add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hh, hh', hatDifferential_single_apply,
    hatDifferential_single_apply, hatCoefficient_def,
    Set.ncard_eq_toFinset_card _ (hW.finite_hatDomains χ x y), Finset.sum_const, nsmul_eq_mul]
  ring

end WeaklyAdmissible

end Homotopy

/-! ### The action on homology -/

section Homology

namespace WeaklyAdmissible

variable (hW : H.WeaklyAdmissible)
  (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)

/-- **The action of curves on the hat homology**, as a linear map in the weight of the curve, for a
weakly admissible diagram whose twisted hat differential squares to zero. -/
noncomputable def hatHomologyCurveAction : (Point → ZMod 2) →ₗ[ZMod 2]
    Module.End (ZMod 2) (H.hatHomology χ (hatDifferential_comp_self_eq_zero_of_twisted hd)) :=
  AddMonoidHom.toZModLinearMap 2 <| AddMonoidHom.mk'
    (fun ζ => LinearMap.homologyMap (H.hatCurveAction χ ζ) _ _
      (hW.hatCurveAction_comp_hatDifferential hd ζ)) fun ζ ζ' => by
    simp only [hW.hatCurveAction_add]
    exact LinearMap.homologyMap_add ..

/-- A curve acts on the hat homology by the map induced by its action on the hat chain group. -/
@[simp]
theorem hatHomologyCurveAction_apply (ζ : Point → ZMod 2) :
    hW.hatHomologyCurveAction hd ζ = LinearMap.homologyMap (H.hatCurveAction χ ζ) _ _
      (hW.hatCurveAction_comp_hatDifferential hd ζ) :=
  (rfl)

/-- **The action of a curve on the hat homology squares to zero.** -/
theorem hatHomologyCurveAction_mul_self (ζ : Point → ZMod 2) :
    hW.hatHomologyCurveAction hd ζ * hW.hatHomologyCurveAction hd ζ = 0 := by
  obtain ⟨h, hh⟩ := hW.exists_hatCurveAction_comp_self_eq hd ζ
  rw [Module.End.mul_eq_comp, hatHomologyCurveAction_apply, LinearMap.homologyMap_comp_homologyMap,
    LinearMap.homologyMap_eq_of_sub_eq _ 0 h _ _ _ (by simp) ((sub_zero _).trans hh),
    LinearMap.homologyMap_zero]

/-- **A curve pairing to zero with the periodic domains acts by zero on the hat homology.** -/
theorem hatHomologyCurveAction_eq_zero_of_mem_ker_periodicPairing {ζ : Point → ZMod 2}
    (hζ : ζ ∈ LinearMap.ker H.periodicPairing) : hW.hatHomologyCurveAction hd ζ = 0 := by
  obtain ⟨h, hh⟩ := hW.exists_hatCurveAction_eq_of_forall_mem_periodicDomains (χ := χ)
    (mem_ker_periodicPairing_iff.mp hζ)
  rw [hatHomologyCurveAction_apply,
    LinearMap.homologyMap_eq_of_sub_eq _ 0 h _ _ _ (by simp) ((sub_zero _).trans hh),
    LinearMap.homologyMap_zero]

/-- **The action of curve classes on the hat homology**: the action of curves depends only on their
classes. -/
noncomputable def hatHomologyCurveClassAction : H.CurveClass →ₗ[ZMod 2]
    Module.End (ZMod 2) (H.hatHomology χ (hatDifferential_comp_self_eq_zero_of_twisted hd)) :=
  (LinearMap.ker H.periodicPairing).liftQ (hW.hatHomologyCurveAction hd) fun _ hζ =>
    hW.hatHomologyCurveAction_eq_zero_of_mem_ker_periodicPairing hd hζ

/-- The class of a curve acts as the curve does. -/
@[simp]
theorem hatHomologyCurveClassAction_mk (ζ : Point → ZMod 2) :
    hW.hatHomologyCurveClassAction hd (Submodule.Quotient.mk ζ) = hW.hatHomologyCurveAction hd ζ :=
  (rfl)

/-- **The hat homology is a module over the exterior algebra of the curve classes.** For a weakly
admissible diagram whose twisted hat differential squares to zero, the action of curve classes
squares to zero, so it extends to an action of their exterior algebra. -/
noncomputable def hatHomologyExteriorAction : ExteriorAlgebra (ZMod 2) H.CurveClass →ₐ[ZMod 2]
    Module.End (ZMod 2) (H.hatHomology χ (hatDifferential_comp_self_eq_zero_of_twisted hd)) :=
  ExteriorAlgebra.lift (ZMod 2) ⟨hW.hatHomologyCurveClassAction hd, fun c => by
    obtain ⟨ζ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact hW.hatHomologyCurveAction_mul_self hd ζ⟩

/-- A curve class, as an element of degree one of the exterior algebra, acts by
`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyCurveClassAction`. -/
@[simp]
theorem hatHomologyExteriorAction_ι (c : H.CurveClass) :
    hW.hatHomologyExteriorAction hd (ExteriorAlgebra.ι (ZMod 2) c) =
      hW.hatHomologyCurveClassAction hd c :=
  ExteriorAlgebra.lift_ι_apply ..

end WeaklyAdmissible

end Homology

/-! ### The action lowers the Maslov grading -/

section Grading

variable [Fintype Basepoint] {gr : H.Generator → ℚ}

/-- **The action of a curve on the hat chain group has degree `-1` modulo `Λ`** for every Maslov
grading modulo `Λ`, since it counts domains counted by the hat differential. -/
theorem IsMaslovGradingMod.isHomogeneous_hatCurveAction {Λ : AddSubgroup ℚ}
    (h : H.IsMaslovGradingMod Λ χ gr) (ζ : Point → ZMod 2) :
    LinearMap.IsHomogeneous (H.hatCurveAction χ ζ)
      (coarsenGrading (H.hatGrading (ZMod 2) gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.hatGrading (ZMod 2) gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) := by
  refine isHomogeneous_hat_of_apply_single_ne_zero fun x y hxy => ?_
  rw [hatCurveAction_single_apply, one_mul] at hxy
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCurveCoefficient_ne_zero hxy
  obtain ⟨hD, hz, -, hμ⟩ := mem_hatDomains_iff.mp hD
  simp [h.coe_sub_eq hD, hμ, hz]

namespace IsMaslovGrading

/-- **The action of a curve on the hat chain group has degree `-1`** for every Maslov grading. -/
theorem isHomogeneous_hatCurveAction (h : H.IsMaslovGrading χ gr) (ζ : Point → ZMod 2) :
    LinearMap.IsHomogeneous (H.hatCurveAction χ ζ) (H.hatGrading (ZMod 2) gr).piece
      (H.hatGrading (ZMod 2) gr).piece (-1) :=
  ((h.isMaslovGradingMod ⊥).isHomogeneous_hatCurveAction ζ).of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

variable (h : H.IsMaslovGrading χ gr) (hW : H.WeaklyAdmissible)
  (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)

/-- **Curve classes lower the degree of the hat homology by one**, for every Maslov grading. -/
theorem isHomogeneous_hatHomologyCurveClassAction (c : H.CurveClass) :
    LinearMap.IsHomogeneous (hW.hatHomologyCurveClassAction hd c)
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero_of_twisted hd)).piece
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero_of_twisted hd)).piece (-1) := by
  obtain ⟨ζ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [hatHomologyGrading_def]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    (h.isHomogeneous_hatCurveAction ζ)

/-- **The `k`-th exterior power of the curve classes lowers the degree of the hat homology by
`k`**, for every Maslov grading. -/
theorem isHomogeneous_hatHomologyExteriorAction {k : ℕ}
    {a : ExteriorAlgebra (ZMod 2) H.CurveClass} (ha : a ∈ ⋀[ZMod 2]^k H.CurveClass) :
    LinearMap.IsHomogeneous (hW.hatHomologyExteriorAction hd a)
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero_of_twisted hd)).piece
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero_of_twisted hd)).piece (-k) := by
  induction k generalizing a with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at ha
    obtain ⟨t, rfl⟩ := ha
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Nat.cast_zero, neg_zero]
    exact (LinearMap.isHomogeneous_id _).smul t
  | succ k ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem b hb a ha =>
      obtain ⟨c, rfl⟩ := hb
      rw [map_mul, hW.hatHomologyExteriorAction_ι, Module.End.mul_eq_comp, Nat.cast_add_one,
        neg_add]
      exact (h.isHomogeneous_hatHomologyCurveClassAction hW hd c).comp (ih ha)
    | add a _ b _ ha hb => rw [map_add]; exact ha.add hb

end IsMaslovGrading

end Grading

end HeegaardRegionSystem

end TauCeti
