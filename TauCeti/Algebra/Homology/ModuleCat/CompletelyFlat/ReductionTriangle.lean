/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Linear
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Resolution

/-!
# Derived reduction modulo a nonzerodivisor

Let `f` be a nonzerodivisor of a commutative ring `A`. For every object `M` of `D(A)` the derived
reduction `M ⊗^L_A A/f` is the cone of multiplication by `f` on `M`: there is a distinguished
triangle

`M --f--> M ⟶ M ⊗^L_A A/f ⟶ M⟦1⟧`

in `D(A)` whose second map is the unit of the adjunction between derived extension and restriction
of scalars. On a complex of flat modules this is the short exact sequence
`0 → P --f--> P → P/fP → 0`.

The same short exact sequence exists for every complex `K` on whose terms `f` acts injectively, and
the five lemma shows that such a `K` computes its derived reduction: `K ⊗^L_A A/f` is `K/fK`. In
particular the derived reduction of a module `N` on which `f` acts injectively is `N/fN` in degree
zero. Conversely injectivity of `f` on `N` is detected by `H⁻¹(N ⊗^L_A A/f) = 0`.

## Main definitions

* `TauCeti.DerivedDeRham.homologyReduction`: the reduction map
  `Hⁱ(M) ⟶ Hⁱ(M ⊗^L_A A/I)` on cohomology.

## Main results

* `TauCeti.DerivedDeRham.exists_distTriang_smul_unit`: the triangle above.
* `TauCeti.DerivedDeRham.isIso_derivedExtendScalarsCounit_app`: a complex with `f`-regular terms
  computes its derived reduction. With `TauCeti.derivedExtendScalarsSingleIso` this identifies the
  derived reduction of an `f`-regular module in degree zero.
* `TauCeti.DerivedDeRham.homologyReduction_eq_zero_iff`,
  `TauCeti.DerivedDeRham.homologyReduction_surjective` and
  `TauCeti.DerivedDeRham.isSMulRegular_homology_add_one_of_isZero_homology_derivedReduction`:
  the long exact cohomology sequence of the triangle.
* `TauCeti.DerivedDeRham.isZero_homology_neg_one_derivedReduction_single_iff`: `f` acts injectively
  on a module `N` exactly when `H⁻¹(N ⊗^L_A A/f) = 0`.

## References

* [Stacks Project, Section 15.93, Tag 091N](https://stacks.math.columbia.edu/tag/091N), for the
  derived reductions of an object of `D(A)` modulo powers of an element.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated
open scoped nonZeroDivisors Pointwise

universe w w' u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {f : A}

/-! ### The short exact sequence of a complex with regular terms -/

/-- The reduction map `N ⟶ N/fN`, as the unit of extension and restriction of scalars. -/
private abbrev reductionUnit (f : A) (N : ModuleCat.{u} A) :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (Ideal.Quotient.mk (Ideal.span {f}))).unit.app N

private theorem reductionUnit_apply (N : ModuleCat.{u} A) (x : N) :
    (reductionUnit f N).hom x =
      ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk (Ideal.span {f})) N x :=
  (ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ N x).trans
    (ModuleCat.ExtendScalars.oneTmul_apply _ N x).symm

private theorem reductionUnit_eq_zero_iff (N : ModuleCat.{u} A) (x : N) :
    (reductionUnit f N).hom x = 0 ↔ ∃ y, f • y = x := by
  rw [reductionUnit_apply]
  refine (Ideal.oneTmul_mk_eq_zero_iff _ x).trans ?_
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- The sequence `N --f--> N ⟶ N/fN`. -/
private abbrev reductionShortComplex (f : A) (N : ModuleCat.{u} A) :
    ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (f • 𝟙 N) (reductionUnit f N) <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (reductionUnit_eq_zero_iff N _).2 ⟨x, rfl⟩

private theorem reductionShortComplex_shortExact {N : ModuleCat.{u} A} (hN : IsSMulRegular N f) :
    (reductionShortComplex f N).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ (reductionUnit_eq_zero_iff N x).1 hx
  mono_f := (ModuleCat.mono_iff_injective _).2 hN
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun z ↦ by
    obtain ⟨x, hx⟩ := Ideal.oneTmul_mk_surjective _ z
    exact ⟨x, (reductionUnit_apply N x).trans hx⟩

/-- The reduction map `K ⟶ K/fK` of complexes, as the unit of the degreewise adjunction. -/
private abbrev complexReductionUnit (f : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (Ideal.Quotient.mk (Ideal.span {f}))).mapHomologicalComplex (.up ℤ)).unit.app K

/-- The sequence of complexes `K --f--> K ⟶ K/fK`. -/
private abbrev complexReduction (f : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  ShortComplex.mk (f • 𝟙 K) (complexReductionUnit f K) <| by
    ext n : 1
    simpa using (reductionShortComplex f (K.X n)).zero

private theorem complexReduction_shortExact {K : CochainComplex (ModuleCat.{u} A) ℤ}
    (hK : ∀ n, IsSMulRegular (K.X n) f) : (complexReduction f K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (ShortComplex.shortExact_iff_of_iso
      (ShortComplex.isoMk (S₁ := (complexReduction f K).map (HomologicalComplex.eval _ _ n))
        (S₂ := reductionShortComplex f (K.X n)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp))).2 (reductionShortComplex_shortExact (hK n))

/-! ### Complexes with regular terms compute the derived reduction -/

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ Ideal.span {f}))]

/-- **Complexes with `f`-regular terms compute the derived reduction.** Let `f` be a nonzerodivisor
of `A` and `K` a complex of `A`-modules on whose terms `f` acts injectively. Then the comparison
`K ⊗^L_A A/f ⟶ K/fK` is an isomorphism. No boundedness or flatness of `K` is assumed. -/
theorem isIso_derivedExtendScalarsCounit_app (hf : f ∈ A⁰)
    {K : CochainComplex (ModuleCat.{u} A) ℤ} (hK : ∀ n, IsSMulRegular (K.X n) f) :
    IsIso ((derivedExtendScalarsCounit.{u, w, w'} (Ideal.Quotient.mk (Ideal.span {f}))).app K) := by
  set φ := Ideal.Quotient.mk (Ideal.span {f})
  obtain ⟨P, π, _, _, _⟩ := CochainComplex.exists_quasiIso_isKFlat_moduleCat K
  -- the reduction of `π` is a quasi-isomorphism, by the five lemma
  have hres : QuasiIso (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).map
      ((complexBaseChange φ).map π)) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃
      (ShortComplex.homMk (S₁ := complexReduction f P) (S₂ := complexReduction f K) π π
        (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).map
          ((complexBaseChange φ).map π)) (by simp)
        (((ModuleCat.extendRestrictScalarsAdj φ).mapHomologicalComplex
          (.up ℤ)).unit.naturality π))
      (complexReduction_shortExact fun _ ↦ Module.Flat.isSMulRegular_of_nonZeroDivisors hf)
      (complexReduction_shortExact hK) ‹_› ‹_›
  have : QuasiIso ((complexBaseChange φ).map π) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (ModuleCat.restrictScalars.{u} φ)).1 hres
  have : IsIso ((Q ⋙ derivedExtendScalars.{u, w, w'} φ).map π) :=
    inferInstanceAs (IsIso ((derivedExtendScalars.{u, w, w'} φ).map (Q.map π)))
  have : IsIso ((complexBaseChange φ ⋙ Q).map π) :=
    inferInstanceAs (IsIso (Q.map ((complexBaseChange φ).map π)))
  exact IsIso.of_isIso_fac_left ((derivedExtendScalarsCounit.{u, w, w'} φ).naturality π)

/-- For a nonzerodivisor `f` and a module `N` on which `f` acts injectively, the comparison
`N ⊗^L_A A/f ⟶ N/fN` in degree zero is an isomorphism. This is the hypothesis of
`TauCeti.derivedExtendScalarsSingleIso`. -/
theorem isIso_derivedExtendScalarsCounit_app_single (hf : f ∈ A⁰) {N : ModuleCat.{u} A}
    (hN : IsSMulRegular N f) :
    IsIso ((derivedExtendScalarsCounit.{u, w, w'} (Ideal.Quotient.mk (Ideal.span {f}))).app
      ((HomologicalComplex.single _ (.up ℤ) 0).obj N)) := by
  refine isIso_derivedExtendScalarsCounit_app hf fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    exact ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).toLinearEquiv.isSMulRegular_congr f).2 hN
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N n hn)
    exact Function.injective_of_subsingleton _

/-! ### The reduction triangle -/

/-- **The reduction triangle.** For a nonzerodivisor `f` of `A` and an object `M` of `D(A)`, the
derived reduction `M ⊗^L_A A/f`, restricted to `D(A)`, is the cone of multiplication by `f` on `M`:
the unit `M ⟶ M ⊗^L_A A/f` completes `f : M ⟶ M` to a distinguished triangle. -/
theorem exists_distTriang_smul_unit (hf : f ∈ A⁰) (M : DerivedCategory (ModuleCat.{u} A)) :
    ∃ δ, Triangle.mk (f • 𝟙 M)
      ((derivedExtendScalarsAdj.{u, w, w'} (Ideal.Quotient.mk (Ideal.span {f}))).unit.app M) δ ∈
        distTriang _ := by
  set φ := Ideal.Quotient.mk (Ideal.span {f})
  obtain ⟨P, π, _, _, _⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_moduleCat (Q.objPreimage M)
  let e : Q.obj P ≅ M := asIso (Q.map π) ≪≫ Q.objObjPreimageIso M
  have hS : (complexReduction f P).ShortExact :=
    complexReduction_shortExact fun _ ↦ Module.Flat.isSMulRegular_of_nonZeroDivisors hf
  -- `P/fP` is the derived reduction of `P`, compatibly with the units
  let ψ := ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.symm.app
      ((complexBaseChange φ).obj P)) ≪≫
    ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.mapIso
      (derivedExtendScalarsKFlatIso.{u, w, w'} φ P)).symm
  have hψ : Q.map (complexReductionUnit f P) ≫ ψ.hom =
      (derivedExtendScalarsAdj.{u, w, w'} φ).unit.app (Q.obj P) := by
    rw [← cancel_mono ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map
      ((derivedExtendScalarsCounit.{u, w, w'} φ).app P))]
    simp [ψ, φ]
  let e' := (derivedExtendScalars.{u, w, w'} φ ⋙
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory).mapIso e
  have hnat : (derivedExtendScalarsAdj.{u, w, w'} φ).unit.app M ≫ e'.inv =
      e.inv ≫ (derivedExtendScalarsAdj.{u, w, w'} φ).unit.app (Q.obj P) :=
    ((derivedExtendScalarsAdj.{u, w, w'} φ).unit.naturality e.inv).symm
  refine ⟨e'.inv ≫ ψ.inv ≫ triangleOfSESδ hS ≫ e.hom⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ (triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ _ e.symm e.symm (e'.symm ≪≫ ψ.symm) ?_ ?_ ?_)
  · simp [Functor.map_smul]
  · simp [reassoc_of% hnat, ← hψ]
  · simp

end Derived

/-! ### Reduction on cohomology -/

section Homology

variable (I : Ideal A) [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]

/-- **The reduction map on cohomology** `Hⁱ(M) ⟶ Hⁱ(M ⊗^L_A A/I)`, an `A`-linear map induced by the
unit `M ⟶ M ⊗^L_A A/I` of derived extension and restriction of scalars. -/
def homologyReduction (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    (homologyFunctor (ModuleCat.{u} A) i).obj M ⟶
      (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)).obj
        ((homologyFunctor (ModuleCat.{u} (A ⧸ I)) i).obj ((derivedReduction I).obj M)) :=
  (homologyFunctor (ModuleCat.{u} A) i).map
      ((derivedExtendScalarsAdj.{u, w, w'} (Ideal.Quotient.mk I)).unit.app M) ≫
    ((ModuleCat.restrictScalars.{u}
      (Ideal.Quotient.mk I)).mapDerivedCategoryCompHomologyFunctorIso i).hom.app _

/-- The reduction map on cohomology is the map induced by the unit `M ⟶ M ⊗^L_A A/I`, followed by
the identification of the cohomology of a restriction of scalars. -/
theorem homologyReduction_def (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    homologyReduction.{w, w'} I M i =
      (homologyFunctor (ModuleCat.{u} A) i).map
          ((derivedExtendScalarsAdj.{u, w, w'} (Ideal.Quotient.mk I)).unit.app M) ≫
        ((ModuleCat.restrictScalars.{u}
          (Ideal.Quotient.mk I)).mapDerivedCategoryCompHomologyFunctorIso i).hom.app _ :=
  (rfl)

/-- The reduction map on cohomology is natural. -/
@[reassoc]
theorem homologyReduction_naturality {M N : DerivedCategory (ModuleCat.{u} A)} (g : M ⟶ N) (i : ℤ) :
    (homologyFunctor (ModuleCat.{u} A) i).map g ≫ homologyReduction I N i =
      homologyReduction I M i ≫ (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)).map
        ((homologyFunctor (ModuleCat.{u} (A ⧸ I)) i).map ((derivedReduction I).map g)) := by
  have h₁ := congrArg (homologyFunctor (ModuleCat.{u} A) i).map
    ((derivedExtendScalarsAdj.{u, w, w'} (Ideal.Quotient.mk I)).unit.naturality g)
  have h₂ := ((ModuleCat.restrictScalars.{u}
    (Ideal.Quotient.mk I)).mapDerivedCategoryCompHomologyFunctorIso i).hom.naturality
      ((derivedReduction I).map g)
  simp only [Functor.map_comp, Functor.id_map, Functor.comp_map] at h₁ h₂
  rw [homologyReduction, homologyReduction, reassoc_of% h₁, h₂, Category.assoc]

end Homology

section LongExactSequence

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ Ideal.span {f}))]
  (hf : f ∈ A⁰) {M : DerivedCategory (ModuleCat.{u} A)} {i : ℤ}
include hf

/-- **Kernel of the reduction map.** A class of `Hⁱ(M)` dies in `Hⁱ(M ⊗^L_A A/f)` exactly when it is
divisible by `f`. -/
theorem homologyReduction_eq_zero_iff (x : (homologyFunctor (ModuleCat.{u} A) i).obj M) :
    (homologyReduction.{w, w'} (Ideal.span {f}) M i).hom x = 0 ↔ ∃ y, f • y = x := by
  obtain ⟨δ, hT⟩ := exists_distTriang_smul_unit.{w, w'} hf M
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (HomologySequence.exact₂ _ hT i) x
  rw [homologyReduction, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  refine hex.trans ?_
  simp [Functor.map_smul]

/-- **Surjectivity of the reduction map.** If `f` acts injectively on `Hⁱ⁺¹(M)`, every class of
`Hⁱ(M ⊗^L_A A/f)` lifts to `Hⁱ(M)`. -/
theorem homologyReduction_surjective
    (h : IsSMulRegular ((homologyFunctor (ModuleCat.{u} A) (i + 1)).obj M) f) :
    Function.Surjective (homologyReduction.{w, w'} (Ideal.span {f}) M i).hom := by
  obtain ⟨δ, hT⟩ := exists_distTriang_smul_unit.{w, w'} hf M
  have := mono_homologyFunctor_map_smul_id_iff.2 h
  have := (HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)).2
    ((HomologySequence.mono_homologyMap_mor₁_iff _ hT i (i + 1)).1 this)
  dsimp only [Triangle.mk_mor₂] at this
  exact (ModuleCat.epi_iff_surjective _).1 (epi_comp _ _)

/-- If `Hⁱ(M ⊗^L_A A/f) = 0` then `f` acts injectively on `Hⁱ⁺¹(M)`. -/
theorem isSMulRegular_homology_add_one_of_isZero_homology_derivedReduction
    (h : IsZero ((homologyFunctor (ModuleCat.{u} (A ⧸ Ideal.span {f})) i).obj
      ((derivedReduction.{w, w'} (Ideal.span {f})).obj M))) :
    IsSMulRegular ((homologyFunctor (ModuleCat.{u} A) (i + 1)).obj M) f := by
  obtain ⟨δ, hT⟩ := exists_distTriang_smul_unit.{w, w'} hf M
  exact mono_homologyFunctor_map_smul_id_iff.1
    ((HomologySequence.mono_homologyMap_mor₁_iff _ hT i (i + 1)).2
      (((ModuleCat.restrictScalars.{u} _).isZero_homologyFunctor_obj_mapDerivedCategory_obj
        h).eq_of_src _ _))

/-- **Regularity is detected by the derived reduction.** For a nonzerodivisor `f` of `A`, the
element `f` acts injectively on an `A`-module `N` exactly when the derived reduction of `N`, placed
in degree zero, has no cohomology in degree `-1`. In that case the derived reduction is `N/fN` in
degree zero, by `isIso_derivedExtendScalarsCounit_app_single`. -/
theorem isZero_homology_neg_one_derivedReduction_single_iff {N : ModuleCat.{u} A} :
    IsZero ((homologyFunctor (ModuleCat.{u} (A ⧸ Ideal.span {f})) (-1)).obj
      ((derivedReduction.{w, w'} (Ideal.span {f})).obj ((singleFunctor _ 0).obj N))) ↔
      IsSMulRegular N f := by
  refine ⟨fun h ↦ ?_, fun hN ↦ ?_⟩
  · exact (((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A)
      0).app N).toLinearEquiv.isSMulRegular_congr f).1
        (isSMulRegular_homology_add_one_of_isZero_homology_derivedReduction hf h)
  · have := isIso_derivedExtendScalarsCounit_app_single.{w, w'} hf hN
    exact (isZero_of_isGE ((singleFunctor (ModuleCat.{u} (A ⧸ Ideal.span {f})) 0).obj _) 0 (-1)
      (by lia)).of_iso ((homologyFunctor _ (-1)).mapIso (derivedExtendScalarsSingleIso _ N))

end LongExactSequence

end TauCeti.DerivedDeRham
