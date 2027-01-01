/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
import Mathlib.Algebra.Field.ZMod

/-!
# Reduction modulo two of arbitrary local indices

The local coordinate of a reduced singular homology class is the parity
of its integral local coordinate. The proof uses the coefficient compatibility
of a chart isomorphism, exactness for pairs and invariance of parity under
changing the isomorphism with the integers.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology Module Set

namespace TauCeti

universe u v w

/-- In a comparison square for the inclusion of a subspace, a surjective
map on subspace homology and an injective map on ambient homology suffice
to detect vanishing after passage to relative homology. The rings may differ. -/
theorem _root_.TopPair.singularHomologyπ_eq_zero_iff_of_square
    {R : Type u} [Ring R] {S : Type v} [Ring S] (P : TopPair.{w})
    (N : ModuleCat.{w} R) (N' : ModuleCat.{w} S) (n : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).obj P.snd →
      ((singularHomologyFunctor (ModuleCat.{w} S) n).obj N').obj P.snd)
    (b : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).obj P.fst →
      ((singularHomologyFunctor (ModuleCat.{w} S) n).obj N').obj P.fst)
    (ha : Function.Surjective a) (hb : Function.Injective b)
    (h : ∀ y, b (((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map P.map y) =
      ((singularHomologyFunctor (ModuleCat.{w} S) n).obj N').map P.map (a y))
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).obj P.fst) :
    P.singularHomologyπ N' n (b x) = 0 ↔ P.singularHomologyπ N n x = 0 := by
  simp only [singularHomologyFunctor_obj_map] at h
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularHomology_exact_space N' n) _ hx
    obtain ⟨z, rfl⟩ := ha y
    have hz := hb ((h z).trans hy)
    erw [← hz, ← ConcreteCategory.comp_apply, P.homologyMap_comp_singularHomologyπ]
    rfl
  · intro hx
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularHomology_exact_space N n) _ hx
    erw [← hz, h, ← ConcreteCategory.comp_apply, P.homologyMap_comp_singularHomologyπ]
    rfl

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

local notation "A" => ModuleCat.of ℤ ℤ
local notation "K" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "L" => ModuleCat.of ℤ (ULift (ZMod 2))

/-- The two models of reduction modulo two agree on vanishing of the image
of an integral class in the homology of any pair. -/
theorem _root_.TopPair.singularHomologyπ_reductionModTwo_eq_zero_iff (P : TopPair.{0})
    (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A).obj P.fst) :
    P.singularHomologyπ K n (P.fst.singularHomologyReductionModTwo n μ) = 0 ↔
      P.singularHomologyπ L n (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
        (uliftIntIso.inv ≫ (zmodCoefficientSequence 2).g)).app P.fst μ) = 0 := by
  let e := (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso
  let F := singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n
  let G := singularHomologyFunctor (ModuleCat.{0} ℤ) n
  let b (X : TopCat.{0}) (z : (G.obj L).obj X) : (F.obj K).obj X :=
    ((F.map e.hom).app X) ((X.singularHomologyModTwoIso n).hom z)
  have he (X : TopCat.{0}) : Function.Bijective (b X) :=
    (ConcreteCategory.bijective_of_isIso ((F.map e.hom).app X)).comp
      (ConcreteCategory.bijective_of_isIso (X.singularHomologyModTwoIso n).hom)
  have hs (y : (G.obj L).obj P.snd) :
      b _ ((G.obj L).map P.map y) = (F.obj K).map P.map (b _ y) := by
    exact (congrArg ((F.map e.hom).app P.fst)
      (TopCat.singularHomologyModTwoIso_hom_naturality_apply P.map n y)).trans
        (NatTrans.naturality_apply (F.map e.hom) P.map _)
  rw [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [TopCat.singularHomologyReductionModTwo_apply, ModuleCat.restrictScalars.map_apply]
  exact P.singularHomologyπ_eq_zero_iff_of_square L K n _ _
    (he P.snd).2 (he P.fst).1 hs _

/-- Under the chart identifications with the coefficient rings the local
index at a point of the mod-two reduction of any integral class is exactly
the reduction of its integral local index. -/
theorem localHomologySingletonLinearEquiv_reductionModTwo
    (hn : finrank ℝ E = n) (x : M)
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology A n : ModuleCat.{0} ℤ)) :
    letI := ChartedSpace.t1Space E M
    localHomologySingletonLinearEquiv K hn (LinearEquiv.refl (ZMod 2) (ZMod 2)) x
        (singularHomologyToLocalHomology K x n
          ((TopCat.of M).singularHomologyReductionModTwo n μ)) =
      ((localHomologySingletonLinearEquiv A hn (LinearEquiv.refl ℤ ℤ) x
        (singularHomologyToLocalHomology A x n μ) : ℤ) : ZMod 2) := by
  have := ChartedSpace.t1Space E M
  let e := localHomologySingletonLinearEquiv A hn (LinearEquiv.refl ℤ ℤ) x
  apply (show ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b by decide)
  erw [LinearEquiv.map_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,
    ← even_iff_two_dvd]
  let ψ := uliftIntIso.inv ≫ (zmodCoefficientSequence 2).g
  let e' := (localHomologyIsoOfChart A hn x).toLinearEquiv
  let z := singularHomologyToLocalHomology A x n μ
  have he := ConcreteCategory.congr_hom (localHomologyIsoOfChart_hom_coefficient_naturality
    ψ hn x) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
  erw [singularHomologyToLocalHomology_eq_singularHomologyπ,
    TopPair.singularHomologyπ_reductionModTwo_eq_zero_iff,
    ← singularHomologyToLocalHomology_eq_singularHomologyπ,
    singularHomologyToLocalHomology_singularHomologyFunctor_map]
  rw [← (localHomologyIsoOfChart L hn x).toLinearEquiv.map_eq_zero_iff,
    Iso.toLinearEquiv_apply, he]
  have hψ (m : ℤ) : ψ m = 0 ↔ Even m := by
    change (uliftIntIso.inv ≫ (zmodCoefficientSequence 2).g) m = 0 ↔ Even m
    rw [ConcreteCategory.comp_apply, uliftIntIso_inv_apply, zmodCoefficientSequence_g_apply]
    change ULift.up (m : ZMod 2) = ULift.up (0 : ZMod 2) ↔ _
    rw [ULift.up.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    rfl
  change ψ (e' z) = 0 ↔ Even (e z)
  rw [hψ]
  exact ⟨fun h ↦ by simpa using (h.map e'.symm).map e,
    fun h ↦ by simpa using (h.map e.symm).map e'⟩

/-- The reduction of an integral class is fundamental precisely when all
its local indices are odd. No global orientation or compactness is assumed. -/
theorem isFundamentalClass_reductionModTwo_iff_odd
    (hn : finrank ℝ E = n)
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology A n : ModuleCat.{0} ℤ)) :
    letI := ChartedSpace.t1Space E M
    IsFundamentalClass (M := M) (N := K) ((TopCat.of M).singularHomologyReductionModTwo n μ) ↔
      ∀ x : M, Odd (localHomologySingletonLinearEquiv A hn (LinearEquiv.refl ℤ ℤ) x
        (singularHomologyToLocalHomology A x n μ)) := by
  have := ChartedSpace.t1Space E M
  refine (isFundamentalClass_iff_isUnit_of_linearEquiv
    (localHomologySingletonLinearEquiv (M := M) K hn (LinearEquiv.refl _ _)) _).trans ?_
  apply forall_congr'
  intro x
  erw [localHomologySingletonLinearEquiv_reductionModTwo, ← ZMod.intCast_eq_one_iff_odd]
  exact (show ∀ z : ZMod 2, IsUnit z ↔ z = 1 by decide) _

end TauCeti
end
