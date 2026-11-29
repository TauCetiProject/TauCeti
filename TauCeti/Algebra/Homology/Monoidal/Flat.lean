/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.Homology.Monoidal.Homology.Tensor
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Flatness of opcycles and truncations

In a braided abelian monoidal category where tensoring with every object preserves finite
colimits, exactness after termwise tensoring makes the opcycles at the boundary of a complex
of flat objects flat. This gives a criterion for the lower cohomological truncation to remain
termwise flat.

## References

* [The Stacks Project, Lemma 20.48.2](https://stacks.math.columbia.edu/tag/08CH)
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex ZeroObject

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]
  [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- In a braided abelian monoidal category where tensoring preserves finite colimits,
universal tensor exactness at the middle term and flatness of the final term make the
homology map of the two-term complex formed from `S.g` followed by zero monic. -/
private lemma mono_homologyMap_tensorLeft_mk_g_zero (S : ShortComplex C)
    [PreservesFiniteLimits (tensorLeft S.X₃)]
    (h : ∀ M : C, (S.map (tensorLeft M)).Exact)
    {M N : C} (f : M ⟶ N) [Mono f] :
    Mono (homologyMap ((ShortComplex.mk S.g (0 : S.X₃ ⟶ (0 : C)) (by simp)).mapNatTrans
      ((curriedTensor C).map f))) := by
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight S.X₃)
  have : Mono (f ▷ S.X₃) := Functor.map_mono (tensorRight S.X₃) f
  let E := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hE : E.Exact := E.exact_of_g_is_cokernel (cokernelIsCokernel f)
  have hright (X : C) : (E.map (tensorRight X)).Exact := by
    have := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
    exact hE.map_of_epi_of_preservesCokernel (tensorRight X) inferInstance inferInstance
  rw [mono_homologyMap_iff_up_to_refinements]
  intro A x _ y hy
  -- Expand the two-term tail to its tensor components for the diagram chase.
  dsimp at x y hy
  have hz : (y ≫ (cokernel.π f ▷ S.X₂)) ≫ (cokernel f ◁ S.g) = 0 := by
    calc
      (y ≫ (cokernel.π f ▷ S.X₂)) ≫ (cokernel f ◁ S.g) =
          (y ≫ (N ◁ S.g)) ≫ (cokernel.π f ▷ S.X₃) := by
        simp only [Category.assoc, whisker_exchange]
      _ = 0 := by simp [← hy, Category.assoc, ← comp_whiskerRight]
  obtain ⟨A₁, π₁, _, z, hz⟩ := (h (cokernel f)).exact_up_to_refinements _ hz
  dsimp at z hz
  have : Epi (cokernel.π f ▷ S.X₁) := by
    have := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight S.X₁)
    exact Functor.map_epi (tensorRight S.X₁) _
  obtain ⟨A₂, π₂, _, w, hw⟩ := surjective_up_to_refinements_of_epi
    (cokernel.π f ▷ S.X₁) z
  have ht : (π₂ ≫ π₁ ≫ y - w ≫ (N ◁ S.f)) ≫ (cokernel.π f ▷ S.X₂) = 0 := by
    have hexchange : (N ◁ S.f) ≫ (cokernel.π f ▷ S.X₂) =
        (cokernel.π f ▷ S.X₁) ≫ (cokernel f ◁ S.f) :=
      whisker_exchange (cokernel.π f) S.f
    have hw' := congrArg (fun k ↦ k ≫ (cokernel f ◁ S.f)) hw
    simp only [Category.assoc] at hw'
    simp [Preadditive.sub_comp, Category.assoc, hexchange, ← hw', hz]
  obtain ⟨A₃, π₃, _, t, ht⟩ := (hright S.X₂).exact_up_to_refinements _ ht
  dsimp [E] at t ht
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, t, ?_⟩
  dsimp
  rw [← cancel_mono (f ▷ S.X₃), Category.assoc]
  calc
    (π₃ ≫ π₂ ≫ π₁) ≫ x ≫ (f ▷ S.X₃) =
        π₃ ≫ π₂ ≫ π₁ ≫ y ≫ (N ◁ S.g) := by
      simp [Category.assoc, hy]
    _ = t ≫ (f ▷ S.X₂) ≫ (N ◁ S.g) := by
      rw [← Category.assoc t, ← ht]
      simp [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, S.zero]
    _ = (t ≫ (M ◁ S.g)) ≫ (f ▷ S.X₃) := by rw [Category.assoc, whisker_exchange]

/-- In a braided abelian monoidal category with right-exact tensoring, the cokernel of the
final map is flat if the final term is flat and every tensor of the short complex is exact. -/
lemma preservesFiniteLimits_tensorLeft_cokernel_g_of_tensorLeft_exact (S : ShortComplex C)
    [PreservesFiniteLimits (tensorLeft S.X₃)]
    (h : ∀ M : C, (S.map (tensorLeft M)).Exact) :
    PreservesFiniteLimits (tensorLeft (cokernel S.g)) := by
  let T := ShortComplex.mk S.g (0 : S.X₃ ⟶ (0 : C)) (by simp)
  have : (T.tensorLeftFunctor ⋙ opcyclesFunctor C).PreservesMonomorphisms := by
    constructor
    intro M N f _
    dsimp only [Functor.comp_map, tensorLeftFunctor, opcyclesFunctor]
    have := mono_homologyMap_tensorLeft_mk_g_zero S h f
    have := (T.map (tensorLeft M)).isIso_homologyι (by simp [T])
    have : Mono ((T.map (tensorLeft M)).homologyι ≫
        opcyclesMap (T.mapNatTrans ((curriedTensor C).map f))) := by
      rw [← homologyι_naturality]
      infer_instance
    simpa using mono_comp (inv ((T.map (tensorLeft M)).homologyι))
      ((T.map (tensorLeft M)).homologyι ≫ opcyclesMap (T.mapNatTrans ((curriedTensor C).map f)))
  have := Functor.PreservesMonomorphisms.of_iso T.tensorLeftOpcyclesIso
  have := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight T.opcycles)
  have := (tensorRight T.opcycles).preservesFiniteLimits_of_preservesMonomorphisms
  have := preservesFiniteLimits_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight T.opcycles).symm
  exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso T.opcyclesIsoCokernel)
end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- If every termwise tensor is exact at `j` and the term at its successor `i` is flat,
then the opcycles at `i` are flat. Tensoring with every object is assumed to preserve
finite colimits in the ambient braided abelian monoidal category. -/
lemma preservesFiniteLimits_tensorLeft_opcycles_of_tensorLeft_exactAt
    {ι : Type*} {c : ComplexShape ι} (P : HomologicalComplex C c) {j i : ι} (hji : c.Rel j i)
    [PreservesFiniteLimits (tensorLeft (P.X i))]
    (h : ∀ M : C, (((tensorLeft M).mapHomologicalComplex c).obj P).ExactAt j) :
    PreservesFiniteLimits (tensorLeft (P.opcycles i)) := by
  have hS (M : C) : ((P.sc' (c.prev j) j i).map (tensorLeft M)).Exact := by
    let e : ((((tensorLeft M).mapHomologicalComplex c).obj P).sc' (c.prev j) j i) ≅
        (P.sc' (c.prev j) j i).map (tensorLeft M) :=
      CategoryTheory.ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp)
    exact CategoryTheory.ShortComplex.exact_of_iso e
      ((exactAt_iff' _ (c.prev j) j i rfl (c.next_eq' hji)).mp (h M))
  have : PreservesFiniteLimits (tensorLeft (P.sc' (c.prev j) j i).X₃) :=
    inferInstanceAs (PreservesFiniteLimits (tensorLeft (P.X i)))
  have : PreservesFiniteLimits (tensorLeft (cokernel (P.d j i))) :=
    (P.sc' (c.prev j) j i).preservesFiniteLimits_tensorLeft_cokernel_g_of_tensorLeft_exact hS
  let e : P.opcycles i ≅ cokernel (P.d j i) :=
    P.opcyclesIsoSc' j i (c.next i) (c.prev_eq' hji) rfl ≪≫
      (P.sc' j i (c.next i)).opcyclesIsoCokernel
  exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso e.symm)

end HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- The lower cohomological truncation is termwise flat if the retained terms are flat and
all termwise tensors are exact immediately below the truncation degree. Tensoring with every
object is assumed to preserve finite colimits in the ambient braided abelian monoidal category. -/
lemma preservesFiniteLimits_tensorLeft_truncGE_X (P : CochainComplex C ℤ) (a i : ℤ)
    (hflat : ∀ j, a ≤ j → PreservesFiniteLimits (tensorLeft (P.X j)))
    (h : ∀ M : C, (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj P).ExactAt (a - 1)) :
    PreservesFiniteLimits (tensorLeft ((P.truncGE a).X i)) := by
  obtain hi | rfl | hi := lt_trichotomy i a
  · let F := tensorLeft ((P.truncGE a).X i)
    have hF : IsZero F := (Functor.isZero_iff _).2 fun M ↦
      (tensorRight M).map_isZero ((P.truncGE a).isZero_of_isStrictlyGE a i hi)
    let := F.preservesLimitsOfSize_of_isZero hF
    exact inferInstanceAs (PreservesFiniteLimits F)
  · have := hflat i le_rfl
    have := P.preservesFiniteLimits_tensorLeft_opcycles_of_tensorLeft_exactAt
      (j := i - 1) (i := i) (by simp) h
    exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso (P.truncGEXIsoOpcycles i).symm)
  · have := hflat i hi.le
    exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso (P.truncGEXIso a i hi).symm)

end CochainComplex
