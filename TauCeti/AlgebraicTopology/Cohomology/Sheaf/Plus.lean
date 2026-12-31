/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Sheaf
public import TauCeti.CategoryTheory.Sites.ConcretePlus
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.Kernels
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The first-plus comparison for singular cochains

On each open set, the map from raw singular cochains to their first-plus
construction is a quasi-isomorphism. The kernel is acyclic because a cocycle
that vanishes on a covering sieve has a primitive vanishing on the same sieve.

## References

The locally zero primitive and comparison are adapted from
[SubdivisionCochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/SubdivisionCochain.lean#L1113-L1260).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u v w r

namespace TopCat

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

attribute [local instance] ModuleCat.hasLimitsOfSize

section PlusComparison

variable [UnivLE.{u, w}]

/-- Evaluation of the singular-cochain presheaf complex on an open set. -/
abbrev singularCochainRawComplex (V : Opens X) : CochainComplex (ModuleCat.{w} k) ℕ :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (X.singularCochainPresheafComplex R k M)

/-- Evaluation of the first-plus singular-cochain presheaf complex on an open set. -/
abbrev singularCochainPlusComplex (V : Opens X) : CochainComplex (ModuleCat.{w} k) ℕ :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
      (((Opens.grothendieckTopology X).plusFunctor (ModuleCat.{w} k)).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.obj (X.singularCochainPresheafComplex R k M))

/-- The comparison from raw cochains to the first-plus construction on an open set. -/
def singularCochainRawToPlusComplex (V : Opens X) :
    X.singularCochainRawComplex R k M V ⟶ X.singularCochainPlusComplex R k M V :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map
      ((NatTrans.mapHomologicalComplex
        ((Opens.grothendieckTopology X).toPlusNatTrans (ModuleCat.{w} k))
        (ComplexShape.up ℕ)).app (X.singularCochainPresheafComplex R k M))

@[simp]
theorem singularCochainRawToPlusComplex_f (V : Opens X) (n : ℕ) :
    (X.singularCochainRawToPlusComplex R k M V).f n =
      ((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op V) := by
  rw [singularCochainRawToPlusComplex]
  rfl

instance epi_singularCochainRawToPlusComplex_f (V : Opens X) (n : ℕ) :
    Epi ((X.singularCochainRawToPlusComplex R k M V).f n) :=
  (ModuleCat.epi_iff_surjective _).2
    (X.singularCochainPresheafComplex_X_toPlus_surjective R k M V n)

end PlusComparison

private def coveringSieveFamily {V : Opens X}
    (S : (Opens.grothendieckTopology X).Cover V) :
    S.Arrow → Set ((Opens.toTopCat X).obj V) :=
  fun I ↦ Subtype.val ⁻¹' (I.Y : Set X)

private theorem isOpen_coveringSieveFamily {V : Opens X}
    (S : (Opens.grothendieckTopology X).Cover V) (I : S.Arrow) :
    IsOpen (coveringSieveFamily X S I) :=
  I.Y.isOpen.preimage continuous_subtypeVal

private theorem iUnion_coveringSieveFamily {V : Opens X}
    (S : (Opens.grothendieckTopology X).Cover V) :
    ⋃ I, coveringSieveFamily X S I = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨W, f, hf, hx⟩ := ((Opens.mem_grothendieckTopology X).mp S.property)
    x.val x.property
  exact Set.mem_iUnion.mpr ⟨GrothendieckTopology.Cover.Arrow.mk W f hf, hx⟩

/-- Restriction to a covering sieve can be tested on the corresponding open subsets
of its ambient open set. -/
private theorem coveringSieveFamily_restrict_eq_zero_iff {V : Opens X}
    (S : (Opens.grothendieckTopology X).Cover V) (n : ℕ)
    (g : ((toSSet.obj ((Opens.toTopCat X).obj V)).chainComplex R).X n ⟶ M) :
    (∀ I : S.Arrow,
      (SSet.chainComplexMap (toSSet.map ((Opens.toTopCat X).map I.f)) R).f n ≫ g = 0) ↔
      ∀ I : S.Arrow, (SSet.chainComplexMap
        (toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (coveringSieveFamily X S I))))
          R).f n ≫ g = 0 := by
  let e (I : S.Arrow) : TopCat.of (coveringSieveFamily X S I) ≅ (Opens.toTopCat X).obj I.Y :=
    TopCat.isoOfHomeo
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, I.f.le x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have ha (I : S.Arrow) :
      TopCat.ofHom (ContinuousMap.subtypeVal (coveringSieveFamily X S I)) =
        (e I).hom ≫ (Opens.toTopCat X).map I.f := by
    ext x
    rfl
  have hb (I : S.Arrow) :
      (Opens.toTopCat X).map I.f =
        (e I).inv ≫ TopCat.ofHom (ContinuousMap.subtypeVal (coveringSieveFamily X S I)) := by
    ext x
    rfl
  constructor
  · intro h I
    rw [ha I, toSSet.map_comp, ← SSet.chainComplexMap_f_comp, Category.assoc, h I, comp_zero]
  · intro h I
    rw [hb I, toSSet.map_comp, ← SSet.chainComplexMap_f_comp, Category.assoc, h I, comp_zero]

/-- A closed cochain on an open set which vanishes along a covering sieve has a
primitive vanishing along that same sieve. -/
theorem exists_singularCochain_primitive_of_cover_eq_zero {V : Opens X}
    (S : (Opens.grothendieckTopology X).Cover V) (n : ℕ)
    (φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op V))
    (hφlocal : ∀ I : S.Arrow,
      ((X.singularCochainPresheafComplex R k M).X n).map I.f.op φ = 0)
    (hφclosed : ((X.singularCochainPresheafComplex R k M).d n (n + 1)).app
      (op V) φ = 0) :
    ∃ ψ : ((X.singularCochainPresheafComplex R k M).X ((ComplexShape.up ℕ).prev n)).obj
        (op V),
      ((X.singularCochainPresheafComplex R k M).d ((ComplexShape.up ℕ).prev n) n).app
        (op V) ψ = φ ∧
      ∀ I : S.Arrow,
        ((X.singularCochainPresheafComplex R k M).X ((ComplexShape.up ℕ).prev n)).map
          I.f.op ψ = 0 := by
  have hp : (ComplexShape.up ℕ).prev n = n - 1 := by cases n <;> simp
  rw [hp]
  let e := X.singularCochainPresheafSectionEquiv R k M V
  have hclosed : ((toSSet.obj ((Opens.toTopCat X).obj V)).chainComplex R).d
      (n + 1) n ≫ e n φ = 0 := by
    have h := congrArg (e (n + 1)) hφclosed
    simpa only [e, singularCochainPresheafComplex_d_app_apply, map_zero] using h
  have hlocal : ∀ I : S.Arrow,
      (SSet.chainComplexMap (toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (coveringSieveFamily X S I)))) R).f n ≫
          e n φ = 0 := by
    apply (coveringSieveFamily_restrict_eq_zero_iff X R M S n (e n φ)).1
    intro I
    have h := congrArg (X.singularCochainPresheafSectionEquiv R k M I.Y n) (hφlocal I)
    simpa only [e, singularCochainPresheafComplex_X_map_apply, map_zero] using h
  obtain ⟨ψ, hψ, hψlocal⟩ :=
    TauCeti.exists_singularCochain_primitive_of_restrict_eq_zero
      (R := R) (U := coveringSieveFamily X S)
      (isOpen_coveringSieveFamily X S) (iUnion_coveringSieveFamily X S)
      (e n φ) hclosed hlocal
  refine ⟨(e (n - 1)).symm ψ, ?_, ?_⟩
  · apply (e n).injective
    simpa only [e, singularCochainPresheafComplex_d_app_apply,
      LinearEquiv.apply_symm_apply] using hψ
  · intro I
    apply (X.singularCochainPresheafSectionEquiv R k M I.Y (n - 1)).injective
    have h := (coveringSieveFamily_restrict_eq_zero_iff X R M S (n - 1) ψ).2 hψlocal I
    simpa only [e, singularCochainPresheafComplex_X_map_apply, map_zero,
      LinearEquiv.apply_symm_apply] using h

/-- The kernel of the first-plus comparison on an open set is acyclic. -/
theorem acyclic_kernel_singularCochainRawToPlusComplex [UnivLE.{u, w}] (V : Opens X) :
    (kernel (X.singularCochainRawToPlusComplex R k M V)).Acyclic := by
  have : Limits.PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{w} k)) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{w, w} _
  have (W : Opens X) : Limits.PreservesColimitsOfShape
      ((Opens.grothendieckTopology X).Cover W)ᵒᵖ (forget (ModuleCat.{w} k)) :=
    Limits.PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  let f := X.singularCochainRawToPlusComplex R k M V
  let K := kernel f
  intro n
  rw [K.exactAt_iff' ((ComplexShape.up ℕ).prev n) n (n + 1) rfl (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g]
  intro z hzclosed
  -- The raw complex evaluates the presheaf term at V.
  let φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op V) :=
    (kernel.ι f).f n z
  have hφplus : f.f n φ = 0 := by
    have h := HomologicalComplex.congr_hom (kernel.condition f) n
    exact ConcreteCategory.congr_hom h z
  have hφplus' :
      ((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op V) φ = 0 := by
    rw [← singularCochainRawToPlusComplex_f]
    exact hφplus
  obtain ⟨S, hφlocal⟩ :=
    ((GrothendieckTopology.Plus.toPlus_apply_eq_zero_iff
      (Opens.grothendieckTopology X) _ φ).1 hφplus')
  have hφclosed : ((X.singularCochainPresheafComplex R k M).d n (n + 1)).app
      (op V) φ = 0 := by
    -- The differential of the evaluated complex is the evaluated differential.
    change (X.singularCochainRawComplex R k M V).d n (n + 1)
      ((kernel.ι f).f n z) = 0
    rw [(kernel.ι f).comm_apply n (n + 1) z, hzclosed, map_zero]
  obtain ⟨ψ, hψ, hψlocal⟩ :=
    X.exists_singularCochain_primitive_of_cover_eq_zero R k M S n φ hφlocal hφclosed
  let j := (ComplexShape.up ℕ).prev n
  have hψplus : f.f j ψ = 0 := by
    dsimp only [f]
    rw [singularCochainRawToPlusComplex_f]
    exact (GrothendieckTopology.Plus.toPlus_apply_eq_zero_iff
      (Opens.grothendieckTopology X) _ ψ).2 ⟨S, hψlocal⟩
  obtain ⟨p, hp⟩ :=
    (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.up ℕ) j).exists_map_kernel_ι_eq
      f ψ hψplus
  refine ⟨p, ?_⟩
  apply (ModuleCat.mono_iff_injective ((kernel.ι f).f n)).mp inferInstance
  have hc := (kernel.ι f).comm_apply j n p
  exact hc.symm.trans
    ((congrArg ((X.singularCochainRawComplex R k M V).d j n) hp).trans hψ)

/-- The raw-to-first-plus comparison on every open set is a quasi-isomorphism. -/
instance quasiIso_singularCochainRawToPlusComplex [UnivLE.{u, w}] (V : Opens X) :
    QuasiIso (X.singularCochainRawToPlusComplex R k M V) := by
  let f := X.singularCochainRawToPlusComplex R k M V
  have : Epi f := HomologicalComplex.epi_of_epi_f _ fun n ↦ inferInstance
  exact (TauCeti.kernelSequence_shortExact f).quasiIso_g_iff.2
    (X.acyclic_kernel_singularCochainRawToPlusComplex R k M V)

section Abelian

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Abelian C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

/-- The raw complex on an open set is its canonical singular cochain complex. -/
theorem singularCochainRawComplex_eq (V : Opens X) :
    X.singularCochainRawComplex R k M V =
      ((Opens.toTopCat X).obj V).singularCochainComplex R k M :=
  X.singularCochainPresheafComplex_evaluation_obj R k M V

end Abelian

end TopCat
