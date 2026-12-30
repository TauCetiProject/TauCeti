/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Inflation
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

It proves the same for the separable closure and the inertia groups given by embeddings
`Fˢ → F_vˢ`, which are the ones used in local conditions of Selmer groups: the group
`TauCeti.RestrictedRamification.unramifiedOutsideH1 F S V` is finite. In both forms inertia may act
nontrivially on `V` at places outside `S`.

## Main results

* `TauCeti.RestrictedRamification.exists_distribMulAction_galoisGroupS`: the action on a finite
  discrete `Gal(Ω / F)`-module factors through `G_{F,T}` for a finite set `T`, which may be chosen
  to contain a given finite set, and `H¹(G_{F,T}, V)` is finite.
* `TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`: the classes of
  `H¹(G_F, V)` unramified at every prime above a place outside a finite set form a finite set.
* `TauCeti.GaloisRep.finite_unramifiedOutsideH1`: the same statement for the submodule
  `TauCeti.GaloisRep.unramifiedOutsideH1`.
* `TauCeti.RestrictedRamification.finite_unramifiedOutsideH1`: the group of classes unramified
  outside a finite set, for the inertia groups given by embeddings of separable closures, is finite.

## Implementation notes

The proofs do not use class field theory. The action on `V` factors through a finite Galois
extension `E / F`; let `T` be `S` together with the places ramified in `E`. Then `E` lies in the
maximal extension of `F` unramified outside `T`, so `G_{F,T}` acts continuously on `V`
(`MonoidHom.distribMulActionOfSurjective`, `TauCeti.continuousSMul_of_isOpenMap`), and
`H¹(G_{F,T}, V)` is finite (`TauCeti.RestrictedRamification.finite_H1_galoisGroupS`).

The inertia groups above the places outside `T` act trivially on `V`, so on them a class unramified
there is represented by any of its cocycles `z`, which vanishes there. Hence `z` vanishes on the
closed normal subgroup that these inertia groups generate
(`groupCohomology.IsCocycle₁.topologicalClosure_normalClosure_le_zeroLocus`), which contains the
kernel of `G_F → G_{F,T}` (`TauCeti.RestrictedRamification.fixingSubgroup_maxUnramifiedOutside_le`;
together `TauCeti.RestrictedRamification.apply_eq_zero_of_restrictionS_eq_one`), and `z` descends to
a cocycle of `G_{F,T}` (`TauCeti.ContCohomology.descendZ1Along`).

For the separable closure the descent of classes to `G_{F,T}` is the isomorphism
`TauCeti.RestrictedRamification.galoisGroupSH1AddEquivUnramifiedOutsideH1`.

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

/-- **A finite module over `Gal(Ω / F)` is a module over some `G_{F,T}`.** Let `F` be a number
field, `Ω` a normal extension of `F`, `S` a finite set of finite places of `F` and `V` a finite
discrete `Gal(Ω / F)`-module. There is a finite set `T ⊇ S` such that the action on `V` factors
through a continuous action of `G_{F,T}`, and `H¹(G_{F,T}, V)` is finite. -/
theorem exists_distribMulAction_galoisGroupS {Ω : Type u} [Field Ω] [Algebra F Ω] [Normal F Ω]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) (V : Type u) [AddCommGroup V] [Finite V]
    [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction Gal(Ω/F) V]
    [ContinuousSMul Gal(Ω/F) V] :
    ∃ T : Set (HeightOneSpectrum (𝓞 F)), S ⊆ T ∧ T.Finite ∧
      ∃ _ : DistribMulAction (galoisGroupS F Ω T) V,
        (∀ (g : Gal(Ω/F)) (m : V), restrictionS F Ω T g • m = g • m) ∧
          ∃ _ : ContinuousSMul (galoisGroupS F Ω T) V, Finite (H1 (galoisGroupS F Ω T) V) := by
  -- the action factors through `Gal(E / F)` for a finite normal subextension `E`
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω
    ((MulAction.toPermHom Gal(Ω/F) V).ker : Set Gal(Ω/F))).1
      ((isOpen_ker_toPermHom Gal(Ω/F) V).mem_nhds (one_mem _))
  have : NumberField E := NumberField.of_module_finite F E
  -- `T`: the places in `S` and those ramified in `E`, so that `E` lies in `F_T`
  let T := S ∪ (Chebotarev.ramifiedPrimes F E : Set (HeightOneSpectrum (𝓞 F)))
  have hET : E ≤ maxUnramifiedOutside F Ω T := le_maxUnramifiedOutside fun v hv ↦
    (Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn v).1 fun h ↦ hv (Or.inr h)
  -- the kernel of `Gal(Ω / F) → G_{F,T}` fixes `E`, so it acts trivially on `V`
  have hr : Function.Surjective (restrictionS F Ω T : Gal(Ω/F) →* galoisGroupS F Ω T) :=
    restrictionS_surjective F Ω T
  let _ : DistribMulAction (galoisGroupS F Ω T) V :=
    (restrictionS F Ω T : Gal(Ω/F) →* _).distribMulActionOfSurjective hr fun _ hg ↦
      (MulAction.mem_ker_toPermHom_iff (G := Gal(Ω/F))).1 <| hE <|
        IntermediateField.fixingSubgroup_antitone hET ((restrictionS_eq_one_iff F Ω T).1 hg)
  have hsmul (g : Gal(Ω/F)) (m : V) : restrictionS F Ω T g • m = g • m :=
    MonoidHom.smul_distribMulActionOfSurjective _ hr _ g m
  have hc : ContinuousSMul (galoisGroupS F Ω T) V :=
    continuousSMul_of_isOpenMap (r := (restrictionS F Ω T : Gal(Ω/F) →* _))
      (isOpenMap_restrictionS F Ω T) hsmul
  have hT : T.Finite := hS.union (Finset.finite_toSet _)
  have := finite_H1_galoisGroupS (Ω := Ω) T hT V
  exact ⟨T, Set.subset_union_left, hT, _, hsmul, hc,
    Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology _ V).symm.toEquiv⟩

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
  -- the action factors through `G_{F,T}` for a finite set `T ⊇ S`; `G_F` is by definition
  -- `Gal(F^alg / F)`, the domain of `restrictionS`
  obtain ⟨T, hST, -, _, hrT, _, _⟩ :=
    letI : DistribMulAction Gal(AlgebraicClosure F/F) V := inferInstanceAs (DistribMulAction G V)
    haveI : ContinuousSMul Gal(AlgebraicClosure F/F) V := inferInstanceAs (ContinuousSMul G V)
    exists_distribMulAction_galoisGroupS (Ω := AlgebraicClosure F) hS V
  let r : G →ₜ* galoisGroupS F (AlgebraicClosure F) T := restrictionS F (AlgebraicClosure F) T
  have hsmul (g : G) (m : V) : r g • m = g • m := hrT g m
  -- the inertia groups outside `T` lie in the kernel of `r`, so they act trivially on `V`
  have hIV (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ T)
      (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (hQ : Q.IsMaximal)
      (hQv : Q.under (𝓞 F) = v.asIdeal) (σ : G) (hσ : σ ∈ GaloisRep.inertiaGroup F Q) (m : V) :
      σ • m = m :=
    have := hQ.isPrime
    smul_eq_self_of_map_eq_one hsmul ((restrictionS_eq_one_iff F _ T).2
      (inertiaGroup_le_fixingSubgroup_maxUnramifiedOutside hv Q hQv hσ)) m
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
          (fun g ↦ hIV v hv Q hQ hQv g g.property) z).1
          (hx v (fun h ↦ hv (hST h)) Q hQ hQv) ⟨σ, hσ⟩) hg
  have hq : Topology.IsQuotientMap r := isQuotientMap_restrictionS F _ T
  exact ⟨descendZ1Along (r := r) hq hsmul z hz, explicitMap1_descendZ1Along (r := r) hq hsmul z hz⟩

/-- **Finiteness of the classes unramified outside `S`.** Let `K` be a number field, `S` a finite
set of finite places of `K` and `M` a finite discrete `G_K`-module. Only finitely many classes of
`H¹(G_K, M)` are unramified at every finite place outside `S`. -/
theorem finite_unramifiedOutsideH1 (K : Type u) [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (M : Type u) [AddCommGroup M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] : Finite (unramifiedOutsideH1 K S M) := by
  -- the action factors through `G_{K,T}` for a finite set `T ⊇ S`
  obtain ⟨T, hST, -, _, hsmul, _, _⟩ :=
    exists_distribMulAction_galoisGroupS (Ω := SeparableClosure K) hS M
  -- the classes unramified outside `T` are those inflated from `G_{K,T}`
  have : Finite (unramifiedOutsideH1 K T M) :=
    Finite.of_equiv _ (galoisGroupSH1AddEquivUnramifiedOutsideH1 K T M hsmul).toEquiv
  exact Finite.of_injective _
    (AddSubgroup.inclusion_injective (unramifiedOutsideH1_mono K M hST))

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
