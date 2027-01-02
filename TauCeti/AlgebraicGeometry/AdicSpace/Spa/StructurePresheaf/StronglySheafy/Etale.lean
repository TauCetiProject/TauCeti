/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglySheafy
public import TauCeti.RingTheory.Huber.StandardEtale.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglySheafy.RationalLocalization
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import TauCeti.RingTheory.Huber.StandardEtale.FiniteEtale
import TauCeti.RingTheory.Huber.StandardEtale.Retract

/-!
# Strong sheafiness of étale algebras

Let `A` be a complete Hausdorff Tate ring which is strongly sheafy. This file shows that every
`A`-algebra with a standard étale presentation is strongly sheafy. Finite étale `A`-algebras, with
their module topology, have such presentations, so they are strongly sheafy too.

A standard étale algebra `C` is a closed locus `F₁ = ⋯ = F_N = 0` in a polydisc over `A`. For `e`
large it is a retract of the rational localisation of `A⟨T₁, …, T_N⟩` at the inequalities
`|Fᵢ| ≤ |ϖ ^ e|`
(`TauCeti.Huber.StandardEtalePresentation.exists_forall_exists_comp_eq_id`). The ring
`A⟨T₁, …, T_N⟩`, its rational localisations and their retracts are all strongly sheafy.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.isStronglySheafy`: standard étale algebras over a
  strongly sheafy complete Hausdorff Tate ring are strongly sheafy.
* `TauCeti.Huber.IsStronglySheafy.finiteEtale`: finite étale algebras over a strongly sheafy
  complete Hausdorff Tate ring are strongly sheafy.

## References

* [D. Hansen and K. S. Kedlaya, *Sheafiness criteria for Huber rings*], §4, Corollary 4.7, for
  locally monogenic finite flat algebras, with a proof by Čech cohomology and glueing.
-/

public section

open UniformSpace

universe u

namespace TauCeti.Huber

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A]

/-- **Standard étale algebras over a strongly sheafy Tate ring are strongly sheafy.** -/
theorem StandardEtalePresentation.isStronglySheafy {Aplus : Pair A} {ϖ : A} {C : Type u}
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C] [Algebra A C]
    {Cplus : Pair C} (P : StandardEtalePresentation Aplus ϖ Cplus) (hA : IsStronglySheafy A) :
    IsStronglySheafy C := by
  classical
  have hϖ := tateSeries.isPseudoUniformizer_algebraMap (N := P.N) P.isPseudoUniformizer
  have _ : IsTateRing C := ⟨⟨_, hϖ.map (φ := (P.π : tateSeries P.N A →+* C)) P.continuous_π⟩⟩
  have hD : IsStronglySheafy (tateSeries P.N A) :=
    isStronglySheafy_completion_iff.mp (hA.restrictedMvPowerSeriesCompletion P.N)
  obtain ⟨e, he⟩ := P.exists_forall_exists_comp_eq_id
  -- the rational localisation of `A⟨T⟩` at the inequalities `|Fᵢ| ≤ |ϖ ^ e|`
  let d : tateSeries P.N A := algebraMap A _ ϖ ^ e
  have hd : IsUnit d := hϖ.isUnit.pow e
  let T : Finset (tateSeries P.N A) := insert d (Finset.univ.image P.F)
  have hT : Ideal.span (T : Set (tateSeries P.N A)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _)) hd
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := tateSeries P.N A)
  let S := Localization.Away d
  have hden : Q.HasDenominatorPower T d S :=
    Q.hasDenominatorPower_of_isOpen_span T d S (hT ▸ isOpen_univ)
  have hE := Q.isStronglySheafy_completion_locTopology T d S hden
    (by rw [Finset.coe_insert, Set.insert_idem, ← Finset.coe_insert, hT]; exact isOpen_univ) hD
  let _ := Q.locUniformSpace T d S hden
  have _ := Q.isUniformAddGroup_locUniformSpace T d S hden
  have _ := Q.isTopologicalRing_locUniformSpace T d S hden
  have _ := Q.isHuberRing_completion_locTopology T d S hden
  let h := Q.toCompletionLoc T d S hden
  have hh : Continuous h := Q.continuous_toCompletionLoc T d S hden
  have hhd : IsUnit (h d) := hd.map h
  -- `π` extends to the localisation, since it sends every `Fᵢ` to `0`
  let _ : UniformSpace C := IsTopologicalAddGroup.rightUniformSpace C
  have _ : IsUniformAddGroup C := isUniformAddGroup_of_addCommGroup
  have _ := P.completeSpace
  have _ := P.t2Space
  obtain ⟨r, ⟨hr, hrh⟩, -⟩ := Q.existsUnique_continuous_ringHom_completion_locTopology T d S hden
    (φ := (P.π : tateSeries P.N A →+* C)) P.continuous_π.continuousAt (hd.map _) fun t ht ↦ by
      obtain rfl | ht := Finset.mem_insert.mp ht
      · rw [IsUnit.mul_val_inv]
        exact isPowerBounded_one
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
        have hFi : (P.π : tateSeries P.N A →+* C) (P.F i) = 0 := P.π_F i
        rw [hFi, zero_mul]
        exact .of_isTopologicallyNilpotent .zero
  obtain ⟨i, hi, hri⟩ := he hh hr hrh (s := fun i ↦ h (P.F i) * ↑hhd.unit⁻¹)
    (fun i ↦ Q.isPowerBounded_toCompletionLoc_mul_unit_inv T d S hden (mul_one _).symm hhd
      (by simp [T])) fun i ↦ by
      rw [← map_pow, mul_left_comm, IsUnit.mul_val_inv, mul_one]
  exact hE.of_leftInverse hi hr fun x ↦ RingHom.congr_fun hri x

/-- **Finite étale algebras over a strongly sheafy Tate ring are strongly sheafy**: if `A` is a
strongly sheafy complete Hausdorff Tate ring and `B` is a finite étale `A`-algebra with its module
topology, then `B` is strongly sheafy. -/
theorem IsStronglySheafy.finiteEtale (hA : IsStronglySheafy A) (B : Type u) [CommRing B]
    [Algebra A B] [Module.Finite A B] [Algebra.Etale A B] [TopologicalSpace B]
    [IsModuleTopology A B] [IsTopologicalRing B] [IsHuberRing B] : IsStronglySheafy B := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨P⟩ := StandardEtalePresentation.nonempty_of_finite_etale (.powerBounded A) hϖ B
  exact P.isStronglySheafy hA

end TauCeti.Huber

end
