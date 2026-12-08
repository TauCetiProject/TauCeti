/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Periodic.Transport
public import TauCeti.LowDimTopology.Heegaard.Stabilization

/-!
# Transporting periodic domains along stabilizations and destabilizations

A periodic transport (`TauCeti.HeegaardRegionSystem.PeriodicTransport`) records what a sequence of
moves does to the periodic domains of a pointed Heegaard diagram: an identification of the periodic
domains, a map of generators, and the law that transported periodic domains keep their Maslov
indices at transported generators. This file extends periodic transports along stabilizations of
their target diagram, and back along destabilizations.

Stabilizing `H'` in a region `r₀` adds one `α`-curve and one `β`-curve meeting in a single new point
and keeps the regions, the domains and the periodic domains
(`TauCeti.HeegaardRegionSystem.periodicDomains_stabilize`); the generators gain the new point
(`TauCeti.HeegaardRegionSystem.stabilizeGeneratorEquiv`), and with the Euler characteristic of `r₀`
lowered by one the Maslov indices are unchanged
(`TauCeti.HeegaardRegionSystem.maslovIndex_stabilize`). So the periodic transports into `H'` are
the periodic transports into the stabilized diagram
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.stabilizeEquiv`): a periodic transport extends
along the stabilization (`TauCeti.HeegaardRegionSystem.PeriodicTransport.stabilize`) and along the
destabilization (`TauCeti.HeegaardRegionSystem.PeriodicTransport.destabilize`), the two operations
being inverse to each other. Both keep the regions
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.extends_stabilize`,
`TauCeti.HeegaardRegionSystem.PeriodicTransport.extends_destabilize`), so a winding region of the
admissibility criteria of `TauCeti.LowDimTopology.Heegaard.Periodic.Transport` stays one. The
transported periodic domains change only through the number of curves of the target, which a
periodic transport is allowed to change.

## Main definitions

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.stabilize`: the extension of a periodic transport
  along a stabilization of its target.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.destabilize`: the extension of a periodic
  transport into a stabilized diagram along its destabilization.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.stabilizeEquiv`: the periodic transports into a
  diagram are those into its stabilization.

## Main results

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.extends_stabilize` and
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.extends_destabilize`: both keep the regions.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (admissible diagrams by winding,
  Lemmas 5.2 and 5.4) and §10 (stabilization invariance).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

namespace PeriodicTransport

universe u v w u' v' w'

variable {n n' : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
  [Fintype Point] [Fintype Region] [DecidableEq Region]
  [Fintype Point'] [Fintype Region'] [DecidableEq Region']
  {H : HeegaardRegionSystem n Point Region Basepoint} {χ : Region → ℤ}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ} (r₀ : Region')

/-- The extension of a periodic transport into `H'` along the stabilization of `H'` in the region
`r₀`, for the Euler characteristic of `r₀` lowered by one. -/
noncomputable def stabilize (T : PeriodicTransport H χ H' χ') :
    PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀) where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr (H'.periodicDomains_stabilize r₀).symm)
  generator := H'.stabilizeGenerator r₀ ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]
    exact (H'.maslovIndex_stabilize r₀ χ' _ _ _).trans (T.maslovIndex_equiv x P)

@[simp]
theorem coe_stabilize_equiv_apply (T : PeriodicTransport H χ H' χ') (P : H.periodicDomains) :
    ((T.stabilize r₀).equiv P : Region' → ℤ) = T.equiv P := by
  rw [stabilize, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

@[simp]
theorem stabilize_generator (T : PeriodicTransport H χ H' χ') :
    (T.stabilize r₀).generator = H'.stabilizeGenerator r₀ ∘ T.generator :=
  (rfl)

/-- The extension of a periodic transport into the stabilization of `H'` in the region `r₀`, for
the Euler characteristic of `r₀` lowered by one, along the destabilization back to `H'`. -/
noncomputable def destabilize (T : PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀)) :
    PeriodicTransport H χ H' χ' where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr (H'.periodicDomains_stabilize r₀))
  generator := (H'.stabilizeGeneratorEquiv r₀).symm ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply, ← T.maslovIndex_equiv x P,
      ← H'.maslovIndex_stabilize r₀ χ']
    simp only [Function.comp_apply, ← stabilizeGeneratorEquiv_apply, Equiv.apply_symm_apply]

@[simp]
theorem coe_destabilize_equiv_apply
    (T : PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀)) (P : H.periodicDomains) :
    ((T.destabilize r₀).equiv P : Region' → ℤ) = T.equiv P := by
  rw [destabilize, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

@[simp]
theorem destabilize_generator
    (T : PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀)) :
    (T.destabilize r₀).generator = (H'.stabilizeGeneratorEquiv r₀).symm ∘ T.generator :=
  (rfl)

@[simp]
theorem destabilize_stabilize (T : PeriodicTransport H χ H' χ') :
    (T.stabilize r₀).destabilize r₀ = T :=
  PeriodicTransport.ext (AddEquiv.ext fun P => Subtype.ext (by simp)) (funext fun x => by simp)

@[simp]
theorem stabilize_destabilize
    (T : PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀)) :
    (T.destabilize r₀).stabilize r₀ = T :=
  PeriodicTransport.ext (AddEquiv.ext fun P => Subtype.ext (by simp)) (funext fun x => by
    rw [stabilize_generator, destabilize_generator, Function.comp_apply, Function.comp_apply,
      ← stabilizeGeneratorEquiv_apply, Equiv.apply_symm_apply])

/-- **The periodic transports into a diagram are those into its stabilization**, by extending along
the stabilization in the region `r₀` and back along the destabilization. -/
noncomputable def stabilizeEquiv :
    PeriodicTransport H χ H' χ' ≃
      PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀) where
  toFun T := T.stabilize r₀
  invFun T := T.destabilize r₀
  left_inv := destabilize_stabilize r₀
  right_inv := stabilize_destabilize r₀

@[simp]
theorem stabilizeEquiv_apply (T : PeriodicTransport H χ H' χ') :
    stabilizeEquiv r₀ T = T.stabilize r₀ :=
  (rfl)

@[simp]
theorem stabilizeEquiv_symm_apply
    (T : PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀)) :
    (stabilizeEquiv r₀).symm T = T.destabilize r₀ :=
  (rfl)

/-- A stabilization keeps the regions. -/
theorem extends_stabilize (T : PeriodicTransport H χ H' χ') : T.Extends (T.stabilize r₀) :=
  extends_iff.2 ⟨id, fun P r => by simp⟩

/-- A destabilization keeps the regions. -/
theorem extends_destabilize (T : PeriodicTransport H χ (H'.stabilize r₀) (stabilizeEuler χ' r₀)) :
    T.Extends (T.destabilize r₀) :=
  extends_iff.2 ⟨id, fun P r => by simp⟩

end PeriodicTransport

end HeegaardRegionSystem

end TauCeti
