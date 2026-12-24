/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LowDimTopology.Heegaard.FingerMove.Tip
public import TauCeti.LowDimTopology.Heegaard.InlPrecedes
public import TauCeti.LowDimTopology.Heegaard.StableInvariant

/-!
# Cancelling the new generators of a finger move

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) creates two new intersection points
`Sum.inr 0` and `Sum.inr 1` on the `α`-curve `A` of the finger, and the generators of the new
diagram that use them come in pairs, joined by the tip of the finger
(`TauCeti.LowDimTopology.Heegaard.FingerMove.Tip`). This file cancels all these pairs at once in
the hat complex of the new diagram, by block Gaussian elimination
(`LinearMap.blockEliminationContraction`). What is left is a complex on the old generators, with
the same homology.

**The two families.** Write `K` for the generators of the new diagram using `Sum.inr 1` on `A`
and `L` for those using `Sum.inr 0` (`TauCeti.HeegaardRegionSystem.fingerMoveTipGenerators`, in
`TauCeti.LowDimTopology.Heegaard.FingerMove.Tip`).
Exchanging the new point is a bijection `K ≃ L`
(`TauCeti.HeegaardRegionSystem.fingerMoveTipEquiv`), and the generators outside `K ∪ L` are
exactly the old ones (`TauCeti.HeegaardRegionSystem.compl_union_fingerMoveTipGenerators`,
`TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`).

**The pivot block is unitriangular.** When the original diagram is weakly admissible, the hat
differential has coefficient one from each generator of `K` to its partner in `L`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_one_zero`).
Order `K` by declaring `g < g'` when some domain from `g` to `g'` avoiding the basepoints is
nonnegative and nonzero on the old regions (`TauCeti.HeegaardRegionSystem.InlPrecedes`, in
`TauCeti.LowDimTopology.Heegaard.InlPrecedes`). This is transitive, since such domains add, and
irreflexive, since a domain from `g` to itself avoiding the basepoints is periodic and restricts
to a periodic domain of the original diagram, which weak admissibility forces to vanish when it is
nonnegative. A domain counted by the hat differential from `g` to the partner of `g' ≠ g`, minus
the tip, is a domain from `g` to `g'` with the same coefficients on the old regions. Those
coefficients are nonnegative, and they are not all zero: otherwise the domain from `g` to `g'`
would be the transport of zero, which only joins a generator to itself. So the coefficient vanishes
unless `g < g'`, and the pivot block of the hat differential from the chains on `K` to the
coefficients on `L` is bijective
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_fingerMove`).

**The cancellation.** Block Gaussian elimination then contracts the hat complex of the new diagram
onto a reduced differential on the free module on the old generators, whose coefficients are the
Schur complements of the pivot block (`LinearMap.blockElimination_single_apply`)
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipContraction`), and its inclusion
identifies the homology of the reduced complex with the hat homology of the new diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipHomologyEquiv`). The reduced
differential is compared with the hat differential of the original diagram in the module
`TauCeti.LowDimTopology.Heegaard.FingerMove.Invariance`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipContraction`: the contraction of the
  hat complex of the new diagram cancelling the pairs of new generators.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipHomologyEquiv`: the induced
  isomorphism of homologies.

## Main results

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.exists_isStrictOrder_fingerMoveTipGenerators`:
  the counted domains from generators of `K` to generators of `L` are triangular.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_fingerMove`: the
  pivot block of the hat differential at the pairs of new generators is bijective.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7.1 (Lemmas 7.3–7.5 and Proposition 7.6: cancelling a unitriangular block) and §7.2
  (invariance under nice isotopies).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (isotopy invariance).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

section Cancellation

variable [DecidableEq Region] [Fintype Point] [Fintype Region] {H hP}

/-- The tip of the finger is the only domain counted from a generator using the second new point to
its partner, when the original diagram is weakly admissible. -/
theorem WeaklyAdmissible.hatDomains_fingerMoveTipEquiv (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) (g : H.fingerMoveTipGenerators hP 1) :
    (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e) g
      (H.fingerMoveTipEquiv hP 1 0 g) = {Pi.single (Sum.inr 1) 1} := by
  have h := hW.hatDomains_fingerMoveTipGenerator_one_zero (hP := hP) (y := g)
    (hy := fst_alpha_of_mem_fingerMoveTipGenerators g.property) χ e
  rw [coe_fingerMoveTipEquiv_apply]
  rwa [fingerMoveTipGenerator_eq_self g.property] at h

/-- The hat differential has coefficient one from a generator using the second new point to its
partner, when the original diagram is weakly admissible. -/
theorem WeaklyAdmissible.hatCoefficient_fingerMoveTipEquiv (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) (g : H.fingerMoveTipGenerators hP 1) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) g
      (H.fingerMoveTipEquiv hP 1 0 g) = 1 := by
  rw [hatCoefficient_def, hW.hatDomains_fingerMoveTipEquiv, Set.ncard_singleton, Nat.cast_one]

/-- A domain counted by the hat differential from a generator `g` using the second new point to
the partner of another one `g'`, minus the tip of the finger, makes `g` precede `g'`. -/
private theorem inlPrecedes_of_nonempty_hatDomains (χ' : Region ⊕ Fin 2 → ℤ)
    {g g' : H.fingerMoveTipGenerators hP 1} (hgg' : g ≠ g')
    (h : ((H.fingerMove hP).hatDomains χ' g (H.fingerMoveTipEquiv hP 1 0 g')).Nonempty) :
    (H.fingerMove hP).InlPrecedes g g' := by
  obtain ⟨D, hD⟩ := h
  set T : Region ⊕ Fin 2 → ℤ := Pi.single (Sum.inr 1) 1
  -- The tip joins `g'` to its partner, so removing it from `D` gives a domain from `g` to `g'`.
  have hT : (H.fingerMove hP).IsDomainBetween g' (H.fingerMoveTipEquiv hP 1 0 g') T := by
    have := isDomainBetween_fingerMove_single_inr_one (hP := hP) (y := g')
      (hy := fst_alpha_of_mem_fingerMoveTipGenerators g'.property)
    rw [coe_fingerMoveTipEquiv_apply]
    rwa [fingerMoveTipGenerator_eq_self g'.property] at this
  refine inlPrecedes_of_mem_hatDomains hD hT (by ext r; simp [T]) (fun z => by simp [T])
    (fun E hE h0 => ?_) (Subtype.coe_injective.ne hgg')
  -- A domain between two generators using the same new point is the transport of its
  -- restriction to the old regions, here zero.
  have hE' : (H.fingerMove hP).IsDomainBetween
      (H.fingerMoveTipGenerator hP g (fst_alpha_of_mem_fingerMoveTipGenerators g.property) 1)
      (H.fingerMoveTipGenerator hP g' (fst_alpha_of_mem_fingerMoveTipGenerators g'.property) 1)
      E := by
    rwa [fingerMoveTipGenerator_eq_self g.property, fingerMoveTipGenerator_eq_self g'.property]
  have hzero := eq_fingerMoveDomain_add_of_isDomainBetween_fingerMoveTipGenerator hE'
  rw [h0, map_zero, sub_self, zero_smul, add_zero] at hzero
  exact isDomainBetween_zero_iff.mp (hzero ▸ hE)

variable (hP) in
/-- **The counted domains between new generators are triangular.** When the original diagram is
weakly admissible, there is a strict order on the generators using the second new point such that
domains are counted from one of them to the partner of another only if the first precedes the
second. -/
theorem WeaklyAdmissible.exists_isStrictOrder_fingerMoveTipGenerators (hW : H.WeaklyAdmissible) :
    ∃ s : H.fingerMoveTipGenerators hP 1 → H.fingerMoveTipGenerators hP 1 → Prop,
      IsStrictOrder _ s ∧ ∀ (χ' : Region ⊕ Fin 2 → ℤ) (g g' : H.fingerMoveTipGenerators hP 1),
        g ≠ g' →
          ((H.fingerMove hP).hatDomains χ' g (H.fingerMoveTipEquiv hP 1 0 g')).Nonempty → s g g' :=
  ⟨fun g g' => (H.fingerMove hP).InlPrecedes g g',
    { irrefl := fun g => hW.not_inlPrecedes_self
        (fun _ hQ => (H.mem_periodicDomains_fingerMove_iff.mp hQ).2)
        (g : (H.fingerMove hP).Generator)
      trans := fun _ _ _ => InlPrecedes.trans },
    fun χ' _ _ => inlPrecedes_of_nonempty_hatDomains χ'⟩

variable (hP) in
/-- **The pairs of new generators can be cancelled.** When the original diagram is weakly
admissible, the block of the hat differential of the diagram after a finger move, from the chains
on the generators using the second new point to the coefficients on those using the first, is
bijective. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_fingerMove (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) :
    Function.Bijective (((H.fingerMove hP).hatDifferential
      (H.fingerMoveEuler P χ e)).blockEliminationPivot (H.fingerMoveTipGenerators hP 1)
        (H.fingerMoveTipGenerators hP 0)) :=
  hW.bijective_blockEliminationPivot_of_inlPrecedes
    (fun _ hQ => (H.mem_periodicDomains_fingerMove_iff.mp hQ).2) (H.fingerMoveTipEquiv hP 1 0)
    (hW.hatCoefficient_fingerMoveTipEquiv χ e) fun _ _ hgg' h =>
      inlPrecedes_of_nonempty_hatDomains _ hgg' (nonempty_hatDomains_of_hatCoefficient_ne_zero h)

variable (hW : H.WeaklyAdmissible) (hP) (χ : Region → ℤ) (e : ℤ)
  (hd : (H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) ∘ₗ
    (H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) = 0)

/-- **Cancelling the new generators of a finger move.** When the original diagram is weakly
admissible and the hat differential of the new diagram squares to zero, block Gaussian
elimination of the pairs of new generators contracts the hat complex of the new diagram onto the
reduced differential on the free module on the generators using neither new point, that is, on the
old generators (`TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`). Its coefficients
are the Schur complements of the pivot block (`LinearMap.blockElimination_single_apply`). This is
`LinearMap.blockEliminationContraction`. -/
noncomputable def WeaklyAdmissible.fingerMoveTipContraction :
    LinearSpecialContraction ((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e))
      (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e)) :=
  LinearMap.blockEliminationContraction _ _ _ _ hd (disjoint_fingerMoveTipGenerators (by decide))

/-- The homotopy of the cancellation is `z ↦ Z⁻¹ (z|_L)`, for the pivot block `Z`. -/
@[simp]
theorem WeaklyAdmissible.fingerMoveTipContraction_homotopy :
    (hW.fingerMoveTipContraction hP χ e hd).homotopy =
      LinearMap.blockEliminationHomotopy
        (hW.bijective_blockEliminationPivot_fingerMove hP χ e) := by
  rw [fingerMoveTipContraction, LinearMap.blockEliminationContraction_homotopy]

/-- The inclusion of the cancellation corrects a chain `w` on the old generators by a chain on the
generators using the second new point, so that the coefficients of its boundary on those using
the first new point vanish. -/
@[simp]
theorem WeaklyAdmissible.fingerMoveTipContraction_incl_apply
    (w : ((H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ :
      Set (H.fingerMove hP).Generator) →₀ ZMod 2) :
    (hW.fingerMoveTipContraction hP χ e hd).incl w =
      w.mapDomain (↑) - ((LinearEquiv.ofBijective _
        (hW.bijective_blockEliminationPivot_fingerMove hP χ e)).symm
          (((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e)
            (w.mapDomain (↑))).subtypeDomain (· ∈ H.fingerMoveTipGenerators hP 0))).mapDomain
              (↑) := by
  rw [fingerMoveTipContraction, LinearMap.blockEliminationContraction_incl_apply]

/-- The projection of the cancellation removes from a chain `z` the boundary of the chain on the
generators using the second new point that cancels its coefficients on those using the first, and
restricts to the old generators. -/
@[simp]
theorem WeaklyAdmissible.fingerMoveTipContraction_proj_apply
    (z : (H.fingerMove hP).Generator →₀ ZMod 2) :
    (hW.fingerMoveTipContraction hP χ e hd).proj z =
      z.subtypeDomain (· ∈ ((H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ :
        Set (H.fingerMove hP).Generator)) -
        ((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e)
          (((LinearEquiv.ofBijective _ (hW.bijective_blockEliminationPivot_fingerMove hP χ e)).symm
            (z.subtypeDomain (· ∈ H.fingerMoveTipGenerators hP 0))).mapDomain (↑))).subtypeDomain
              (· ∈ ((H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ :
                Set (H.fingerMove hP).Generator)) := by
  rw [fingerMoveTipContraction, LinearMap.blockEliminationContraction_proj_apply]

/-- **The hat homology after cancelling the new generators.** When the original diagram is weakly
admissible and the hat differential of the diagram after a finger move squares to zero, the
inclusion of the cancellation of the pairs of new generators identifies the homology of the reduced
differential on the old generators with the hat homology of the new diagram. This is
`TauCeti.LinearContraction.homologyEquiv`. -/
noncomputable def WeaklyAdmissible.fingerMoveTipHomologyEquiv :
    (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e)).homology
        ((hW.fingerMoveTipContraction hP χ e hd).dN_comp_dN_eq_zero hd) ≃ₗ[ZMod 2]
      (H.fingerMove hP).hatHomology (H.fingerMoveEuler P χ e) hd :=
  (hW.fingerMoveTipContraction hP χ e hd).toLinearContraction.homologyEquiv hd

/-- The isomorphism of homologies sends the class of a cycle `z` of the reduced differential to
the class of its inclusion. -/
@[simp]
theorem WeaklyAdmissible.fingerMoveTipHomologyEquiv_mk
    (z : LinearMap.ker
      (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e))) :
    hW.fingerMoveTipHomologyEquiv hP χ e hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(hW.fingerMoveTipContraction hP χ e hd).incl z,
        LinearMap.map_mem_ker_of_comp_eq _
          (hW.fingerMoveTipContraction hP χ e hd).dM_comp_incl.symm z.property⟩ := by
  rw [fingerMoveTipHomologyEquiv, LinearContraction.homologyEquiv_mk]

/-- The inverse isomorphism of homologies sends the class of a cycle `z` of the hat differential of
the new diagram to the class of its projection. -/
@[simp]
theorem WeaklyAdmissible.fingerMoveTipHomologyEquiv_symm_mk
    (z : LinearMap.ker ((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e))) :
    (hW.fingerMoveTipHomologyEquiv hP χ e hd).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(hW.fingerMoveTipContraction hP χ e hd).proj z,
        LinearMap.map_mem_ker_of_comp_eq _
          (hW.fingerMoveTipContraction hP χ e hd).proj_comp_dM z.property⟩ := by
  rw [fingerMoveTipHomologyEquiv, LinearContraction.homologyEquiv_symm_mk]

end Cancellation

end HeegaardRegionSystem

end TauCeti
