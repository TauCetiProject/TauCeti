/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single

/-!
# Perfect complexes of Tor amplitude `[0, 0]`

A perfect object of the derived category of modules over a commutative ring has Tor amplitude in
`[0, 0]` exactly when it is a finitely generated projective module placed in degree `0`.

The model is a bounded complex `P` of finitely generated projective modules. It is exact away from
degree `0`, so its cycles `Z` in degree `0` are finitely generated projective, and `H⁰(P)` is the
quotient of `Z` by the image `B` of `P⁻¹`. The vanishing of the cohomology of `P ⊗ N` in degree
`-1` for every module `N` says that `B ⊗ N → Z ⊗ N` is injective, hence that `H⁰(P)` is flat.

## Main results

* `TauCeti.DerivedDeRham.IsPerfect.torAmplitude_zero_zero_iff`: the characterisation.

## References

* The Stacks Project, More on Algebra, Tag 0658.
-/

public section

open CategoryTheory Limits DerivedCategory
open scoped MonoidalCategory TensorProduct

universe w u

namespace Module.Flat

variable {R : Type u} [CommRing R] {B Z M : Type u} [AddCommGroup B] [Module R B]
  [AddCommGroup Z] [Module R Z] [AddCommGroup M] [Module R M]

/-- In a short exact sequence `0 → B → Z → M → 0` with `Z` flat, the module `M` is flat if the
map `B ⊗ N → Z ⊗ N` is injective for every module `N`. -/
private lemma of_forall_rTensor_injective [Module.Flat R Z] (i : B →ₗ[R] Z) (p : Z →ₗ[R] M)
    (hip : Function.Exact i p) (hp : Function.Surjective p)
    (hi : ∀ (N : Type u) [AddCommGroup N] [Module R N], Function.Injective (i.rTensor N)) :
    Module.Flat R M := by
  refine Module.Flat.iff_lTensor_preserves_injective_linearMap.2 fun N N' _ _ _ _ f hf ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N hp x
  have hy : p.rTensor N' (f.lTensor Z y) = 0 := by
    rw [← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  obtain ⟨v, hv⟩ := (_root_.rTensor_exact N' hip hp _).1 hy
  let q := (LinearMap.range f).mkQ
  have hfq : Function.Exact f q := LinearMap.exact_map_mkQ_range f
  have hv' : q.lTensor B v = 0 := by
    apply hi (N' ⧸ LinearMap.range f)
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hv, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hfq.linearMap_comp_eq_zero, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  obtain ⟨v', rfl⟩ := (_root_.lTensor_exact B hfq (Submodule.mkQ_surjective _) _).1 hv'
  have : y = i.rTensor N v' := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := Z) f hf
    rw [← hv, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  rw [this, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hip.linearMap_comp_eq_zero,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

end Module.Flat

namespace CochainComplex

variable {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ)

/-- In a bounded-above complex of finitely generated projective modules which is exact in positive
degrees, the cycles in nonnegative degrees are finitely generated projective. -/
private lemma finite_projective_cycles (b : ℤ) [P.IsStrictlyLE b]
    [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)]
    (hP : ∀ j, 0 < j → P.ExactAt j) (i : ℤ) (hi : 0 ≤ i) :
    Module.Finite R (P.cycles i) ∧ Module.Projective R (P.cycles i) := by
  -- Descend from the zero cycle module above the bound.
  have down (n : ℕ) : ∀ j : ℤ, 0 ≤ j → b < j + n →
      Module.Finite R (P.cycles j) ∧ Module.Projective R (P.cycles j) := by
    induction n with
    | zero =>
      intro j _ hj
      have : Subsingleton (P.X j) := ModuleCat.subsingleton_of_isZero
        (P.isZero_of_isStrictlyLE b j (by lia))
      have : Subsingleton (P.cycles j) :=
        ((ModuleCat.mono_iff_injective (P.iCycles j)).1 inferInstance).subsingleton
      exact ⟨inferInstance, inferInstance⟩
    | succ n ih =>
      intro j hj hjn
      obtain ⟨_, _⟩ := ih (j + 1) (by lia) (by lia)
      have hS := P.cyclesShortComplex_shortExact j (j + 1) (by simp) (hP _ (by lia))
      rw [P.cyclesShortComplex_def] at hS
      obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id
        hS.moduleCat_surjective_g
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact
      have h12 := hex.split_tfae'.out 1 2
      obtain ⟨-, r, hr⟩ := h12.1 ⟨hS.moduleCat_injective_f, s, hs⟩
      exact ⟨Module.Finite.of_surjective r fun x ↦ ⟨_, LinearMap.congr_fun hr x⟩,
        Module.Projective.of_split _ r hr⟩
  exact down (b + 1 - i).toNat i hi (by lia)

/-- Let `P` be a bounded-above complex of finitely generated projective modules which is exact away
from degree `0`, and such that `P ⊗ N` is exact in degree `-1` for every module `N`. Then `H⁰(P)`
is finitely generated projective. -/
private lemma finite_projective_homology_zero (b : ℤ) [P.IsStrictlyLE b]
    [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)]
    (hP : ∀ j, 0 < j → P.ExactAt j)
    (hN : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Exact ((P.d (-2) (-1)).hom.rTensor N) ((P.d (-1) 0).hom.rTensor N)) :
    Module.Finite R (P.homology 0) ∧ Module.Projective R (P.homology 0) := by
  obtain ⟨_, _⟩ := P.finite_projective_cycles b hP 0 le_rfl
  let g := (P.toCycles (-1) 0).hom
  let p := (P.homologyπ 0).hom
  have hgp : Function.Exact g p :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk (P.toCycles (-1) 0) (P.homologyπ 0) (P.toCycles_comp_homologyπ _ _))
        (P.homologyIsCokernel (-1) 0 (by simp)))
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have : Module.FinitePresentation R (P.cycles 0) :=
    Module.finitePresentation_of_projective R _
  have : Module.FinitePresentation R (P.homology 0) :=
    Module.finitePresentation_of_surjective p hp (by
      rw [hgp.linearMap_ker_eq, LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map g)
  have : Module.Flat R (P.homology 0) := by
    refine Module.Flat.of_forall_rTensor_injective (LinearMap.range g).subtype p
      (fun x ↦ by simpa using hgp x) hp fun N _ _ ↦ ?_
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N g.surjective_rangeRestrict x
    have hd : (P.iCycles 0).hom ∘ₗ (LinearMap.range g).subtype ∘ₗ g.rangeRestrict =
        (P.d (-1) 0).hom := by
      rw [g.subtype_comp_codRestrict, ← ModuleCat.hom_comp, P.toCycles_i]
    have hy : (P.d (-1) 0).hom.rTensor N y = 0 := by
      rw [← hd, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, hx, map_zero]
    obtain ⟨z, rfl⟩ := (hN N y).1 hy
    have h0 : g.rangeRestrict ∘ₗ (P.d (-2) (-1)).hom = 0 := by
      refine LinearMap.ext fun a ↦ Subtype.ext ?_
      have h : P.d (-2) (-1) ≫ P.toCycles (-1) 0 = 0 := by
        rw [← cancel_mono (P.iCycles 0), Category.assoc, P.toCycles_i, P.d_comp_d, zero_comp]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) a
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h0, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

end CochainComplex

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {K : DerivedCategory (ModuleCat.{u} A)}

/-- A perfect object of the derived category of modules over a commutative ring has Tor amplitude
in `[0, 0]` exactly when it is a finitely generated projective module placed in degree `0`. -/
theorem IsPerfect.torAmplitude_zero_zero_iff (hK : IsPerfect A K) :
    torAmplitude (ModuleCat.{u} A) 0 0 K ↔
      ∃ M : ModuleCat.{u} A, Module.Finite A M ∧ Module.Projective A M ∧
        Nonempty ((singleFunctor (ModuleCat.{u} A) 0).obj M ≅ K) := by
  refine ⟨fun h ↦ ?_, fun ⟨M, _, _, ⟨e⟩⟩ ↦ ?_⟩
  swap
  · have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).1 inferInstance
    exact (torAmplitude _ 0 0).prop_of_iso e (torAmplitude_singleFunctor_obj_of_flat M 0)
  obtain ⟨P, a, b, _, _, _, _, ⟨e⟩⟩ := (isPerfect_iff K).1 hK
  have hQ := (torAmplitude _ 0 0).prop_of_iso e.symm h
  obtain ⟨_, _⟩ := isGE_and_isLE_of_torAmplitude hQ
  have : P.IsGE 0 := (isGE_Q_obj_iff P 0).1 inferInstance
  have : P.IsLE 0 := (isLE_Q_obj_iff P 0).1 inferInstance
  have : P.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P b fun _ ↦ inferInstance
  have hN (N : Type u) [AddCommGroup N] [Module A N] :
      Function.Exact ((P.d (-2) (-1)).hom.rTensor N) ((P.d (-1) 0).hom.rTensor N) := by
    let T := ((MonoidalCategory.tensorRight (ModuleCat.of A N)).mapHomologicalComplex
      (.up ℤ)).obj P
    have hT : IsZero (T.homology (-1)) :=
      (torAmplitude_iff.1 hQ (ModuleCat.of A N) (-1) (.inl (by lia))).of_iso
        (((homologyFunctorFactors (ModuleCat.{u} A) (-1)).app T).symm ≪≫
          (homologyFunctor _ (-1)).mapIso
            (Q.mapIso (HomologicalComplex.tensorSingleIso P (ModuleCat.of A N)) ≪≫
              (P.derivedTensorKFlatLeftIso _).symm ≪≫
              ((derivedTensor _).obj (Q.obj P)).mapIso
                ((singleFunctorIsoCompQ _ 0).app (ModuleCat.of A N)).symm))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      T.exactAt_iff' (-2) (-1) 0 (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT
    exact hT
  obtain ⟨_, _⟩ := P.finite_projective_homology_zero b
    (fun j hj ↦ P.exactAt_of_isLE 0 j hj) hN
  obtain ⟨M, ⟨eM⟩⟩ := (Q.obj P).exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  let f : M ≅ P.homology 0 :=
    ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app M).symm ≪≫
      (homologyFunctor _ 0).mapIso eM.symm ≪≫ (homologyFunctorFactors _ 0).app P
  exact ⟨M, Module.Finite.equiv f.toLinearEquiv.symm,
    Module.Projective.of_equiv f.toLinearEquiv.symm, ⟨eM.symm ≪≫ e⟩⟩

end TauCeti.DerivedDeRham
