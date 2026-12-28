/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.QuotientMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Finiteness of the classes unramified outside a finite set

Let `F` be a number field, `G_F = Gal(F^alg / F)` its absolute Galois group, `V` a finite discrete
`G_F`-module and `S` a finite set of finite places of `F`. A class of `H¹(G_F, V)` is unramified at
a prime `Q` of the integral closure of `𝓞 F` in `F^alg` when its restriction to the inertia group
`I_Q` vanishes (the unramified condition of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Unramified.lean`). This file proves that
only finitely many classes are unramified at every prime above every place outside `S`
(`TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`); so the submodule
`TauCeti.GaloisRep.unramifiedOutsideH1` of these classes is finite
(`TauCeti.GaloisRep.finite_unramifiedOutsideH1`).

## Main results

* `TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`: the classes of
  `H¹(G_F, V)` unramified at every prime above a place outside a finite set form a finite set.
* `TauCeti.GaloisRep.finite_unramifiedOutsideH1`: the same statement for the submodule
  `TauCeti.GaloisRep.unramifiedOutsideH1`.

## Implementation notes

The proof does not use class field theory. The action on `V` factors through a finite Galois
extension `E / F`; let `T` be `S` together with the places ramified in `E`. The inertia groups above
the places outside `T` act trivially on `V`, so on them a class unramified there is represented by
any of its cocycles `z`, which vanishes there. Hence `z` vanishes on the closed normal subgroup
that these inertia groups generate
(`groupCohomology.IsCocycle₁.topologicalClosure_normalClosure_le_zeroLocus`), which contains the
kernel of `G_F → G_{F,T}` (`TauCeti.RestrictedRamification.fixingSubgroup_maxUnramifiedOutside_le`;
together `TauCeti.RestrictedRamification.apply_eq_zero_of_restrictionS_eq_one`). Applied to the
closed normal subgroup of elements acting trivially on `V`, the same lemma shows that the kernel of
`G_F → G_{F,T}` acts trivially on `V`
(`TauCeti.RestrictedRamification.smul_eq_self_of_restrictionS_eq_one`), so `G_{F,T}` acts
continuously on `V` (`MonoidHom.distribMulActionOfSurjective`,
`TauCeti.continuousSMul_of_isOpenMap`), and `z` descends to a cocycle of `G_{F,T}`
(`TauCeti.ContCohomology.descendZ1Along`). Finally `H¹(G_{F,T}, V)` is finite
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
  have hEV {g : G} (hg : g ∈ E.fixingSubgroup) (m : V) : g • m = m :=
    (MulAction.mem_ker_toPermHom_iff (G := G)).1 (hE hg) m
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
  have hIV (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ T)
      (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (hQ : Q.IsMaximal)
      (hQv : Q.under (𝓞 F) = v.asIdeal) (σ : G) (hσ : σ ∈ GaloisRep.inertiaGroup F Q) (m : V) :
      σ • m = m :=
    hEV (hI v hv Q hQ hQv hσ) m
  let _ : DistribMulAction (galoisGroupS F (AlgebraicClosure F) T) V :=
    (r : G →* _).distribMulActionOfSurjective hr fun _ hg ↦
      smul_eq_self_of_restrictionS_eq_one
        (Subgroup.isClosed_of_isOpen _ (isOpen_ker_toPermHom G V)) hIV hg
  have hsmul (g : G) (m : V) : r g • m = g • m :=
    MonoidHom.smul_distribMulActionOfSurjective _ hr _ g m
  have : ContinuousSMul (galoisGroupS F (AlgebraicClosure F) T) V :=
    continuousSMul_of_isOpenMap (r := (r : G →* _)) (isOpenMap_restrictionS F _ T) hsmul
  have : Finite (H1 (galoisGroupS F (AlgebraicClosure F) T) V) :=
    have := finite_H1_galoisGroupS (Ω := AlgebraicClosure F) T (hS.union (Finset.finite_toSet _)) V
    Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology _ V).symm.toEquiv
  -- every class unramified outside `S` is pulled back from `G_{F,T}`
  refine (Set.finite_range (explicitMap1 _ V G V r (AddMonoidHom.id V) continuous_id
    hsmul)).subset fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H z => ?_
  -- `z` vanishes on the inertia groups outside `T`, hence on the kernel of `r`, so it descends to
  -- `G_{F,T}`
  have hz (g : G) (hg : r g = 1) : (z : G → V) g = 0 :=
    apply_eq_zero_of_restrictionS_eq_one (mem_Z1_iff.1 z.property).2 (mem_Z1_iff.1 z.property).1
      hIV (fun v hv Q hQ hQv σ hσ ↦
        ((GaloisRep.inertiaGroup F Q).explicitRes1_mk_eq_zero_iff_of_smul_eq_self
          (fun g ↦ hEV (hI v hv Q hQ hQv g.property)) z).1
          (hx v (fun h ↦ hv (Or.inl h)) Q hQ hQv) ⟨σ, hσ⟩) hg
  have hq : Topology.IsQuotientMap r := isQuotientMap_restrictionS F _ T
  exact ⟨descendZ1Along (r := r) hq hsmul z hz, explicitMap1_descendZ1Along (r := r) hq hsmul z hz⟩

end TauCeti.RestrictedRamification

namespace TauCeti.GaloisRep

variable {F : Type u} [Field F] [NumberField F]

/-- **The submodule of classes unramified outside a finite set is finite.** For a number field `F`,
a finite set `T` of finite places and a finite discrete `G_F`-module `V` with a compatible action of
a semiring `k`, the submodule `unramifiedOutsideH1 F k V T` of `H¹(G_F, V)` is finite. -/
theorem finite_unramifiedOutsideH1 {T : Set (HeightOneSpectrum (𝓞 F))} (hT : T.Finite)
    (k : Type*) [Semiring k] (V : Type u) [AddCommGroup V] [Finite V] [TopologicalSpace V]
    [DiscreteTopology V] [DistribMulAction (Field.absoluteGaloisGroup F) V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) V] [Module k V]
    [SMulCommClass (Field.absoluteGaloisGroup F) k V] [ContinuousConstSMul k V] :
    Finite (unramifiedOutsideH1 F k V T) :=
  ((RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero T hT V).subset
    fun _ hx ↦ mem_unramifiedOutsideH1_iff.1 hx).to_subtype

end TauCeti.GaloisRep
