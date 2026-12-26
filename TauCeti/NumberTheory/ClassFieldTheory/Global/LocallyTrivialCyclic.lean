/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.CyclicallyTrivial
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction

/-!
# Locally trivial classes in first cohomology are cyclically trivial

Let `K` be a number field and `A` a discrete `G_K`-module on which an open subgroup of `G_K` acts
trivially, for example a finite module. A class in `H¹(G_K, A)` that vanishes at almost all finite
places vanishes on every procyclic subgroup, in the sense that a cocycle `b` of the class satisfies
`b σ ∈ (σ - 1) A` for every `σ ∈ G_K`. This follows from the Chebotarev density theorem. A Frobenius
element at a place `v` lies in a conjugate of the image of `G_{K_v}`, so the condition holds for it,
and the Frobenius elements are dense.

If `A` becomes a trivial module over a finite cyclic extension `L/K`, there are no such classes
except zero, so `Sha¹(K, A) = 0`. An example is `A = ℤ/n` with `G_K` acting through the sign
character of a quadratic extension. The condition on `L` cannot be omitted: for the biquadratic
extension `L = ℚ(√13, √17)` of `ℚ`, all decomposition groups are cyclic, and there are modules for
`Gal(L/ℚ)` with a class that is not zero and vanishes on all cyclic subgroups.

## Main results

* `TopRep.explicitH1_symm_mem_H1Cyc_of_mem_tateShafarevich`: a class that vanishes at almost all
  finite places is cyclically trivial.
* `TopRep.tateShafarevich_one_eq_bot_of_isCyclic`: such a class is zero if `A` becomes trivial over
  a finite cyclic extension of `K`.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), §7.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. IX, §1.
-/

public section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology TauCeti.GaloisRep
open CategoryTheory
open ContinuousCohomology (tateShafarevich mem_tateShafarevich resMap)

namespace TopRep

universe u

variable {K : Type u} [Field K] [NumberField K]
  (A : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)) [DiscreteTopology A.V]

attribute [local instance] TopRep.distribMulAction

/-- **Locally trivial classes are cyclically trivial.** Let `A` be a discrete `G_K`-module on which
an open subgroup `U` acts trivially. If a class in `H¹(G_K, A)` vanishes at all finite places
outside a finite set `S`, a cocycle `b` of the class satisfies `b σ ∈ (σ - 1) A` for every
`σ ∈ G_K`. -/
theorem explicitH1_symm_mem_H1Cyc_of_mem_tateShafarevich
    [ContinuousSMul (Field.absoluteGaloisGroup K) A.V]
    {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    (htriv : ∀ g ∈ U, ∀ a : A.V, A.ρ g a = a)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {x : continuousCohomology 1 A}
    (hx : x ∈ tateShafarevich
      (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦ v.val.adicCompletion K) A 1) :
    A.explicitH1AddEquivContinuousCohomologyOfDiscrete.symm x ∈
      H1Cyc (Field.absoluteGaloisGroup K) A.V := by
  obtain ⟨c, rfl⟩ := A.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective x
  rw [AddEquiv.symm_apply_apply]
  refine mem_H1Cyc_of_dense hU (fun g hg a ↦ (TopRep.distribMulAction_smul A g a).trans
    (htriv g hg a)) ((dense_frobeniusSet (Pl := {v | v ∉ S})
      (NumberField.Set.hasDirichletDensity_one_of_finite_compl
        (S.finite_toSet.subset fun _ hv ↦ not_not.1 hv))).mono fun g hg ↦ ?_)
  obtain ⟨v, hv, Q, hQ, hQv, hg⟩ := mem_frobeniusSet.1 hg
  have := hQ.isPrime
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  -- A conjugate of `g` is the image of some `h ∈ G_{K_v}`.
  obtain ⟨a, ha⟩ := v.exists_absoluteGaloisGroup_map_eq_conj_of_mem_decompositionGroup Q
  obtain ⟨h, hh⟩ := ha g hg.mem_stabilizer
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K))
  refine (explicitRes1_eq_zero_iff_of_eq_map_conj (U := Subgroup.zpowers (φ h)) (g := a) ?_ c).1 ?_
  · rw [MonoidHom.map_zpowers, hh]
    simp [mul_assoc]
  -- The class of `c` vanishes on the image of `G_{K_v}`.
  let Y : TopRep ℤ (Field.absoluteGaloisGroup (v.adicCompletion K)) :=
    TopRep.res (φ : Field.absoluteGaloisGroup (v.adicCompletion K) →* _) A
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology A.V)
  have : ContinuousSMul (Field.absoluteGaloisGroup (v.adicCompletion K)) Y.V :=
    ⟨(continuous_smul (M := Field.absoluteGaloisGroup K) (X := A.V)).comp
      (φ.continuous.prodMap continuous_id)⟩
  let i : A.V →+ Y.V := AddMonoidHom.id A.V
  have hc := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.injective <|
    (A.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y φ (𝟙 _) i
      (fun _ ↦ rfl) c).symm.trans <|
        ((mem_tateShafarevich _ A 1 _).1 hx ⟨v, hv⟩).trans (map_zero _).symm
  induction c using QuotientAddGroup.induction_on with
  | H b =>
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hc
    obtain ⟨m, hm⟩ := hc
    exact (explicitRes1_zpowers_H1pi_eq_zero_iff b (φ h)).2 ⟨m, (hm h).trans <|
      cocyclesMap1_apply _ _ _ _ φ i _ _ b h⟩

/-- **`Sha¹(K, A) = 0` for a module that becomes trivial over a cyclic extension.** Let `L/K` be a
finite cyclic extension of a number field and `A` a discrete `G_K`-module on which `G_L` acts
trivially. A class in `H¹(G_K, A)` that vanishes at all finite places outside a finite set `S` is
zero. -/
theorem tateShafarevich_one_eq_bot_of_isCyclic (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (htriv : ∀ g : Field.absoluteGaloisGroup K, g ∈ L.fixingSubgroup → ∀ a : A.V, A.ρ g a = a)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    tateShafarevich (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦ v.val.adicCompletion K)
      A 1 = ⊥ := by
  -- `U` is the open subgroup `G_L`, and `G_K ⧸ U` embeds in the cyclic group `Gal(L/K)`.
  let r : Field.absoluteGaloisGroup K →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  let U : Subgroup (Field.absoluteGaloisGroup K) := r.ker
  have hUL : U = L.fixingSubgroup := L.restrictNormalHom_ker
  have hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)) := hUL ▸ L.fixingSubgroup_isOpen
  have : IsCyclic (Field.absoluteGaloisGroup K ⧸ U) :=
    isCyclic_of_injective (QuotientGroup.kerLift r) (QuotientGroup.kerLift_injective r)
  have hsmul : ∀ g ∈ U, ∀ a : A.V, g • a = a := fun g hg a ↦
    (TopRep.distribMulAction_smul A g a).trans (htriv g (hUL ▸ hg) a)
  have : ContinuousSMul (Field.absoluteGaloisGroup K) A.V :=
    continuousSMul_iff_stabilizer_isOpen.2 fun a ↦
      Subgroup.isOpen_mono (fun g hg ↦ MulAction.mem_stabilizer_iff.2 (hsmul g hg a)) hU
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  have h := A.explicitH1_symm_mem_H1Cyc_of_mem_tateShafarevich hU
    (fun g hg ↦ htriv g (hUL ▸ hg)) S hx
  rw [H1Cyc_eq_bot_of_isCyclic_quotient _ _ U hsmul, AddSubgroup.mem_bot] at h
  exact (AddEquiv.map_eq_zero_iff _).1 h

end TopRep
