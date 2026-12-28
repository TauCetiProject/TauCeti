/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Inflation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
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
(`TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`).

It proves the same for the separable closure and the inertia groups given by embeddings
`Fˢ → F_vˢ`, which are the ones used in local conditions of Selmer groups: the group
`TauCeti.RestrictedRamification.unramifiedOutsideH1 F S V` is finite. In both forms inertia may act
nontrivially on `V` at places outside `S`.

## Main results

* `TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`: the classes of
  `H¹(G_F, V)` unramified at every prime above a place outside a finite set form a finite set.
* `TauCeti.RestrictedRamification.finite_unramifiedOutsideH1`: the group of classes unramified
  outside a finite set, for the inertia groups given by embeddings of separable closures, is finite.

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

For the separable closure the proof has the same outline, but the descent to `G_{F,T}` is the
isomorphism `TauCeti.RestrictedRamification.galoisGroupSH1AddEquivUnramifiedOutsideH1`.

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

/-- **Finiteness of the classes unramified outside `S`.** Let `K` be a number field, `S` a finite
set of finite places of `K` and `M` a finite discrete `G_K`-module. Only finitely many classes of
`H¹(G_K, M)` are unramified at every finite place outside `S`. -/
theorem finite_unramifiedOutsideH1 (K : Type u) [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (M : Type u) [AddCommGroup M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] : Finite (unramifiedOutsideH1 K S M) := by
  let G := AbsoluteGaloisGroup K
  -- the action factors through `Gal(E / K)` for a finite normal subextension `E`
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (SeparableClosure K)
    ((MulAction.toPermHom G M).ker : Set G)).1 ((isOpen_ker_toPermHom G M).mem_nhds (one_mem _))
  have : NumberField E := NumberField.of_module_finite K E
  have hEM {g : G} (hg : g ∈ E.fixingSubgroup) (m : M) : g • m = m :=
    (MulAction.mem_ker_toPermHom_iff (G := G)).1 (hE hg) m
  -- `T`: the places in `S` and those ramified in `E`; inertia outside `T` fixes `E`
  let T : Set (HeightOneSpectrum (𝓞 K)) := S ∪ (TauCeti.NumberField.ramifiedSupport K E : Set _)
  have hTE : inertiaOutsideSubgroup K T ≤ E.fixingSubgroup :=
    (inertiaOutsideSubgroup_le_iff_of_isClosed K
      (Subgroup.isClosed_of_isOpen _ E.fixingSubgroup_isOpen)).2 fun v hv τ _ hg ↦
        E.absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport v
          (fun h ↦ hv (Or.inr h)) τ hg
  let r : G →ₜ* galoisGroupS K (SeparableClosure K) T := restrictionS K (SeparableClosure K) T
  have hr : Function.Surjective r := restrictionS_surjective K _ T
  -- the kernel of `r` acts trivially, so `G_{K,T}` acts on `M`
  let _ : DistribMulAction (galoisGroupS K (SeparableClosure K) T) M :=
    (r : G →* _).distribMulActionOfSurjective hr fun _ hg ↦
      hEM (hTE ((ker_restrictionS_eq_inertiaOutsideSubgroup K T).le (MonoidHom.mem_ker.2 hg)))
  have hsmul (g : G) (m : M) : r g • m = g • m :=
    MonoidHom.smul_distribMulActionOfSurjective _ hr _ g m
  have : ContinuousSMul (galoisGroupS K (SeparableClosure K) T) M :=
    continuousSMul_of_isOpenMap (r := (r : G →* _)) (isOpenMap_restrictionS K _ T) hsmul
  have : Finite (H1 (galoisGroupS K (SeparableClosure K) T) M) :=
    have := finite_H1_galoisGroupS (Ω := SeparableClosure K) T
      (hS.union (Finset.finite_toSet _)) M
    Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology _ M).symm.toEquiv
  -- the classes unramified outside `T` are those inflated from `G_{K,T}`
  have : Finite (unramifiedOutsideH1 K T M) :=
    Finite.of_equiv _ (galoisGroupSH1AddEquivUnramifiedOutsideH1 K T M hsmul).toEquiv
  exact Finite.of_injective _
    (AddSubgroup.inclusion_injective (unramifiedOutsideH1_mono K M (T := T) Set.subset_union_left))

end TauCeti.RestrictedRamification
