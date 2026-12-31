/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Schur
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# The centre of the finite adelic points on irreducible admissible modules

Let `G = Spec H` be an affine group of finite type over a number field `K`, and let `M` be a
`(𝔤, L)`-module over an algebraically closed field with a commuting action of the finite adelic
points of `G`, such as an automorphic representation. The group of finite adelic points has a
compact open subgroup, so Schur's lemma for the joint action applies: if `M` is irreducible and
admissible, then the central finite adelic points act by scalars.

## Main statements

* `exists_forall_ρ_apply_eq_smul_of_mem_center_finiteAdelicPoints`, in the namespace
  `TauCeti.GKModule.CommutingAction.IsIrreducible`: the central finite adelic points act by scalars.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183, for
  irreducible admissible modules of the adelic group.
-/

public section

open NumberField TauCeti.AdelicPoints TauCeti.PointTopology

namespace TauCeti.GKModule.CommutingAction

variable {k 𝔤 L : Type*} [Field k] [IsAlgClosed k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid L]
  {Ad : Representation k L 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {M : GKModule Ad V}
  {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K H)}

/-- **The central finite adelic points act by scalars** on an irreducible admissible module. -/
theorem IsIrreducible.exists_forall_ρ_apply_eq_smul_of_mem_center_finiteAdelicPoints
    (hA : A.IsIrreducible) (hadm : A.IsAdmissible) {z : FiniteAdelicPoints (𝓞 K) K H}
    (hz : z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K H)) : ∃ c : k, ∀ v, A.ρ z v = c • v := by
  obtain ⟨J⟩ := (inferInstance : Nonempty (CompactOpenSubgroup (FiniteAdelicPoints (𝓞 K) K H)))
  exact hA.exists_forall_ρ_apply_eq_smul_of_mem_center hadm ⟨J.toOpenSubgroup, J.isCompact'⟩ hz

end TauCeti.GKModule.CommutingAction
