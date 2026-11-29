/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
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

variable {C : Type*} [Category* C] [MonoidalCategory C]

section

variable [Preadditive C] [MonoidalPreadditive C]

/-- Tensor a short complex on the left, as a functor of the tensor factor. Its components
are exposed to allow componentwise formulas with the tensor-product source and target types. -/
@[expose, simps! obj map_τ₁ map_τ₂ map_τ₃]
def tensorLeftFunctor (S : ShortComplex C) : C ⥤ ShortComplex C where
  obj M := S.map (tensorLeft M)
  map f := S.mapNatTrans ((curriedTensor C).map f)
  map_id M := by ext <;> simp
  map_comp f g := by ext <;> simp

end

variable [Abelian C] [MonoidalPreadditive C] [BraidedCategory C]
  [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- Right-exact tensoring commutes naturally with opcycles. -/
noncomputable def tensorLeftOpcyclesIso (S : ShortComplex C) :
    S.tensorLeftFunctor ⋙ opcyclesFunctor C ≅ tensorRight S.opcycles := by
  let e (M : C) : (S.map (tensorLeft M)).opcycles ≅ (tensorLeft M).obj S.opcycles :=
    ((S.map (tensorLeft M)).isoOpcyclesOfIsColimit
      (CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel (tensorLeft M))).symm
  have hp (M : C) : (S.map (tensorLeft M)).pOpcycles ≫ (e M).hom =
      (tensorLeft M).map S.pOpcycles :=
    (S.map (tensorLeft M)).pOpcycles_π_isoOpcyclesOfIsColimit_inv
      (CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel (tensorLeft M))
  refine NatIso.ofComponents e fun {M N} f ↦ ?_
  dsimp only [Functor.comp_map, tensorLeftFunctor, opcyclesFunctor]
  rw [← cancel_epi (S.map (tensorLeft M)).pOpcycles, p_opcyclesMap_assoc,
    hp, ← Category.assoc, hp]
  exact ((curriedTensor C).map f).naturality S.pOpcycles |>.symm

omit [BraidedCategory C] in
/-- The tensor–opcycles comparison sends the opcycles projection to its tensor. -/
@[simp]
lemma pOpcycles_tensorLeftOpcyclesIso_hom_app (S : ShortComplex C) (M : C) :
    (S.map (tensorLeft M)).pOpcycles ≫ S.tensorLeftOpcyclesIso.hom.app M =
      M ◁ S.pOpcycles := by
  exact (S.map (tensorLeft M)).pOpcycles_π_isoOpcyclesOfIsColimit_inv
    (CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel (tensorLeft M))

omit [BraidedCategory C] in
/-- The tensor–opcycles projection equation after postcomposition. -/
@[simp]
lemma pOpcycles_tensorLeftOpcyclesIso_hom_app_assoc (S : ShortComplex C) (M : C)
    {Y : C} (f : M ⊗ S.opcycles ⟶ Y) :
    (S.map (tensorLeft M)).pOpcycles ≫ S.tensorLeftOpcyclesIso.hom.app M ≫ f =
      (M ◁ S.pOpcycles) ≫ f := by
  -- The functor object types require more unfolding than the reassoc generator permits.
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ f) (S.pOpcycles_tensorLeftOpcyclesIso_hom_app M))

/-- Universal tensor exactness at the middle term and flatness of the final term make
the induced map on the homology of the two-term tail monic after tensoring a monomorphism. -/
lemma mono_homologyMap_tensorLeft_tail (S : ShortComplex C)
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
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ← hy]
    rw [Category.assoc, ← comp_whiskerRight, cokernel.condition]
    simp
  obtain ⟨A₁, π₁, _, z, hz⟩ := (h (cokernel f)).exact_up_to_refinements _ hz
  dsimp at z hz
  have : Epi (cokernel.π f ▷ S.X₁) := by
    have := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight S.X₁)
    exact Functor.map_epi (tensorRight S.X₁) _
  obtain ⟨A₂, π₂, _, w, hw⟩ := surjective_up_to_refinements_of_epi
    (cokernel.π f ▷ S.X₁) z
  have ht : (π₂ ≫ π₁ ≫ y - w ≫ (N ◁ S.f)) ≫ (cokernel.π f ▷ S.X₂) = 0 := by
    simp only [Preadditive.sub_comp, Category.assoc]
    rw [whisker_exchange, ← Category.assoc w, ← hw, Category.assoc, ← hz]
    simp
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
    have := mono_homologyMap_tensorLeft_tail S h f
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

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- If every termwise tensor is exact at degree one and the degree-zero term is flat, then
its degree-zero opcycles are flat. Tensoring with every object is assumed to preserve finite
colimits in the ambient braided abelian monoidal category. -/
lemma preservesFiniteLimits_tensorLeft_opcycles_zero_of_tensorLeft_exactAt
    (P : ChainComplex C ℕ) [PreservesFiniteLimits (tensorLeft (P.X 0))]
    (h : ∀ M : C, (((tensorLeft M).mapHomologicalComplex (.down ℕ)).obj P).ExactAt 1) :
    PreservesFiniteLimits (tensorLeft (P.opcycles 0)) := by
  have hS (M : C) : ((P.sc' 2 1 0).map (tensorLeft M)).Exact :=
    (HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)).1 (h M)
  have : PreservesFiniteLimits (tensorLeft (P.sc' 2 1 0).X₃) := inferInstanceAs
    (PreservesFiniteLimits (tensorLeft (P.X 0)))
  have : PreservesFiniteLimits (tensorLeft (cokernel (P.d 1 0))) :=
    (P.sc' 2 1 0).preservesFiniteLimits_tensorLeft_cokernel_g_of_tensorLeft_exact hS
  let e : P.opcycles 0 ≅ cokernel (P.d 1 0) :=
    P.opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫ (P.sc' 1 0 0).opcyclesIsoCokernel
  exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso e.symm)

end ChainComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- If every termwise tensor is exact at `a - 1` and the degree-`a` term is flat, then the
quotient of that term by the incoming differential is flat. Tensoring with every object is
assumed to preserve finite colimits in the ambient braided abelian monoidal category. -/
lemma preservesFiniteLimits_tensorLeft_opcycles_of_tensorLeft_exactAt
    (P : CochainComplex C ℤ) (a : ℤ) [PreservesFiniteLimits (tensorLeft (P.X a))]
    (h : ∀ M : C, (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj P).ExactAt (a - 1)) :
    PreservesFiniteLimits (tensorLeft (P.opcycles a)) := by
  have hS (M : C) : ((P.sc' (a - 2) (a - 1) a).map (tensorLeft M)).Exact :=
    (HomologicalComplex.exactAt_iff' _ (a - 2) (a - 1) a (by simp; omega) (by simp)).1 (h M)
  have : PreservesFiniteLimits (tensorLeft (P.sc' (a - 2) (a - 1) a).X₃) :=
    inferInstanceAs (PreservesFiniteLimits (tensorLeft (P.X a)))
  have : PreservesFiniteLimits (tensorLeft (cokernel (P.d (a - 1) a))) :=
    (P.sc' (a - 2) (a - 1) a).preservesFiniteLimits_tensorLeft_cokernel_g_of_tensorLeft_exact hS
  let e : P.opcycles a ≅ cokernel (P.d (a - 1) a) :=
    P.opcyclesIsoSc' (a - 1) a (a + 1) (by simp) (by simp) ≪≫
      (P.sc' (a - 1) a (a + 1)).opcyclesIsoCokernel
  exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso e.symm)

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
    have := P.preservesFiniteLimits_tensorLeft_opcycles_of_tensorLeft_exactAt i h
    exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso (P.truncGEXIsoOpcycles i).symm)
  · have := hflat i hi.le
    exact preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso (P.truncGEXIso a i hi).symm)

end CochainComplex
