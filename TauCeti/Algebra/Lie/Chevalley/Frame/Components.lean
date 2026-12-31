/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Frame.Basic
public import TauCeti.Algebra.Lie.Chevalley.Existence
public import TauCeti.Algebra.Lie.Pi.Basic
public import Mathlib.Algebra.Lie.Semisimple.Defs

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.BaseChange.Cancel
import TauCeti.Algebra.Lie.BaseChange.Ideal
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Pi.Radical
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Killing

/-!
# The normalized rational components of a full Chevalley frame

The numbered Geck frames of the irreducible components give the semisimple factors of the
rational Chevalley Lie algebra. Their inclusions send coroots into the original cocharacter
lattice. The integral frame is recovered by placing the whole cocharacter lattice in the
resulting toral space, together with the normalized root lines.

The component tables are those of `RootPairing.Base.chevalleyConstants`, and the individual
rational comparisons use `IsChevalleySystem.fullFrameEquiv`. The numbered root vectors are the
family `TauCeti.DynkinType.chevalleySystem`, which is built from Geck's generators by Tau Ceti's
choice of signs at the nonsimple roots.

It follows that the derived ideal of the Chevalley Lie algebra of a finite root datum with finitely
generated cocharacter lattice is Killing over every integral domain that contains `ℚ`, for example
over every field of characteristic zero, and for every table of Chevalley constants
(`RootPairing.ChevalleyLieAlgebra.isKilling_derivedSeries_one`). Over `ℚ` this holds since the Lie
algebras of two tables are isomorphic (`RootPairing.ChevalleyLieAlgebra.exists_lieEquiv`), and it
passes to `A` by extension of scalars. Hence the Chevalley Lie algebra is reductive over every
principal ideal domain that contains `ℚ` (`RootPairing.ChevalleyLieAlgebra.hasCentralRadical`).

## References

* M. Geck, *On the construction of semisimple Lie algebras and Chevalley groups*,
  Proc. Amer. Math. Soc. **145** (2017), 3233--3247.
-/

public section

open TauCeti LieAlgebra LieAlgebra.IsKilling LieModule Set Module
open RootPairing.ChevalleyLieAlgebra
open scoped TensorProduct

namespace RootPairing.Base

noncomputable section

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced] (b : P.Base)

local notation "T" => b.componentDynkinType
local notation "v" => b.valid_componentDynkinType
local notation "Q" => P.ambientComponentPairing
local notation "G" => DynkinType.lieAlgebra
local notation "C₀" => b.chevalleyConstants
local notation "A₀" => ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra C₀

/-- The roots of a component are numbered by its Geck frame. -/
def componentFrameIndex (C : P.Component) :
    C.supp ≃ ((T C).cartanSubalgebra (v C)).root :=
  (b.componentIndexEquiv C).trans ((T C).rootEquiv (v C))

/-- The frame index of a root is obtained from its number in the Dynkin model. -/
theorem componentFrameIndex_apply (C : P.Component) (i : C.supp) :
    b.componentFrameIndex C i = (T C).rootEquiv (v C) (b.componentIndexEquiv C i) := (rfl)

private theorem componentFramePairing (C : P.Component) (i j : C.supp) :
    (rootSystem ((T C).cartanSubalgebra (v C))).pairingIn ℤ
      (b.componentFrameIndex C i) (b.componentFrameIndex C j) = (Q C).pairing i j := by
  simp [b.componentFrameIndex_apply]

private def componentFrameBase (C : P.Component) :
    (rootSystem ((T C).cartanSubalgebra (v C))).Base :=
  open Classical in
  ((T C).rationalBase (v C)).map ((T C).rationalRootSystemEquiv (v C))

local notation "system" => DynkinType.isChevalleySystem_chevalleySystem

private abbrev componentFrameConstants (C : P.Component) : (Q C).ChevalleyConstants :=
  IsChevalleySystem.chevalleyConstants (system (T C) (v C)) (Q C) (b.componentFrameIndex C)
    (b.componentFramePairing C)

local notation "D" => b.componentFrameConstants

private theorem componentFrameTable (C : P.Component) (i j : C.supp) :
    (D C).structConst i j = (C₀).structConst i j := by
  by_cases h : (Q C).root i + (Q C).root j ∈ range (Q C).root
  · obtain ⟨k, hk⟩ := h
    have hp (i j : C.supp) : ((T C).simplyConnectedRootDatum (v C)).pairing
        (b.componentIndexEquiv C i) (b.componentIndexEquiv C j) = (Q C).pairing i j := by
      simp
    have hk' := (RootPairing.root_eq_add_iff_of_pairingIn (b.componentIndexEquiv C)
      (RootPairing.pairingIn_eq_of_pairing_eq hp) k i j).mpr hk
    rw [b.chevalleyConstants_structConst_of_mem C i j, componentFrameConstants,
      (system (T C) (v C)).chevalleyConstants_structConst_of_root_eq_add _ _ _ hk,
      (T C).simplyConnectedChevalleyConstants_structConst_of_root_eq_add (v C) hk']
    simp only [b.componentFrameIndex_apply]
  · rw [(D C).structConst_eq_zero_of_notMem_range i j h,
      (C₀).structConst_eq_zero_of_notMem_range i j
        (mt (P.ambientComponentPairing_root_add_mem_range_iff C i j).mpr h)]

private def componentFrameInclusion (C : P.Component) :
    RootPairing.ChevalleyLieAlgebra (D C) →ₗ⁅ℤ⁆ RootPairing.ChevalleyLieAlgebra C₀ :=
  liftLieHom (D C) (cartan C₀) (fun i ↦ ChevalleyLieAlgebra.root C₀ i)
    (cartan_lie_cartan C₀)
    (fun y i ↦ by simpa only [ambientComponentPairing_toLinearMap, ambientComponentPairing_root]
      using cartan_lie_root C₀ y i)
    (fun {i j} h ↦ by
      rw [ambientComponentPairing_coroot]
      exact root_lie_root_of_add_eq_zero C₀ (i := i) (j := j)
        (by simpa only [ambientComponentPairing_root] using h))
    (fun {i j k} h ↦ by
      rw [b.componentFrameTable C i j]
      exact root_lie_root_of_root_eq_add C₀ (i := i) (j := j) (k := k)
        (by simpa only [ambientComponentPairing_root] using h))
    (fun {i j} h h0 ↦ root_lie_root_of_notMem_of_add_ne_zero C₀
      (mt (P.ambientComponentPairing_root_add_mem_range_iff C i j).mpr h)
      (by simpa only [ambientComponentPairing_root] using h0))

private theorem componentFrameInclusion_injective (C : P.Component) :
    Function.Injective (b.componentFrameInclusion C) := by
  let e := equivProd (D C)
  let f := equivProd C₀
  let g := b.componentFrameInclusion C
  let m : (C.supp →₀ ℤ) →ₗ[ℤ] ι →₀ ℤ := Finsupp.lmapDomain ℤ ℤ Subtype.val
  have hm : Function.Injective m := Finsupp.mapDomain_injective Subtype.val_injective
  have h : f.toLinearMap.comp g.toLinearMap =
      ((LinearMap.id : Y →ₗ[ℤ] Y).prodMap m).comp e.toLinearMap :=
    linearMap_ext (fun y ↦ by simp [f, g, e, m, componentFrameInclusion])
      (fun i ↦ by simp [f, g, e, m, componentFrameInclusion])
  have hm' : Function.Injective ((LinearMap.id : Y →ₗ[ℤ] Y).prodMap m) :=
    Function.injective_id.prodMap hm
  have he : Function.Injective (((LinearMap.id : Y →ₗ[ℤ] Y).prodMap m).comp e.toLinearMap) :=
    hm'.comp e.injective
  rw [← h] at he
  exact fun x y hxy ↦ he (congrArg f hxy)

/-- The inclusion of the numbered rational Lie algebra of one irreducible component into the
full rational Chevalley Lie algebra. -/
def geckComponentLieHom (C : P.Component) : G (T C) (v C) →ₗ⁅ℚ⁆ A₀ :=
  ((b.componentFrameInclusion C).baseChange ℚ).comp <|
    ((system (T C) (v C)).fullFrameEquiv (Q C) (b.componentFrameIndex C)
      (b.componentFramePairing C) (b.componentFrameBase C)).symm.toLieHom.comp
      (LieHom.inr ℚ _ _)

private theorem geckComponentLieHom_apply (C : P.Component) (z : G (T C) (v C)) :
    b.geckComponentLieHom C z = (b.componentFrameInclusion C).baseChange ℚ
      (((system (T C) (v C)).fullFrameEquiv (Q C) (b.componentFrameIndex C)
        (b.componentFramePairing C) (b.componentFrameBase C)).symm (0, z)) := rfl

/-- The inclusion carries a numbered root vector to its original root vector. -/
@[simp] theorem geckComponentLieHom_root (C : P.Component) (i : C.supp) :
    b.geckComponentLieHom C ((T C).chevalleySystem (v C) (b.componentIndexEquiv C i)) =
      1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root C₀ i := by
  have hi := (system (T C) (v C)).fullFrameEquiv_tmul_root (Q C) (b.componentFrameIndex C)
    (b.componentFramePairing C) (b.componentFrameBase C) 1 i
  have hr : (DynkinType.extendRootFamily ((T C).chevalleySystem (v C)))
      (b.componentFrameIndex C i) = (T C).chevalleySystem (v C) (b.componentIndexEquiv C i) := by
    simp [b.componentFrameIndex_apply]
  rw [one_smul, hr] at hi
  rw [geckComponentLieHom_apply, ← hi, LieEquiv.symm_apply_apply, LieHom.baseChange_tmul]
  simp [componentFrameInclusion]

/-- The inclusion of a coroot uses the original full cocharacter lattice. -/
@[simp] theorem geckComponentLieHom_coroot (C : P.Component) (i : C.supp) :
    b.geckComponentLieHom C
      (IsKilling.coroot (H := (T C).cartanSubalgebra (v C)) (b.componentFrameIndex C i) :
        G (T C) (v C)) =
        1 ⊗ₜ[ℤ] cartan C₀ (P.coroot i) := by
  have hi := (system (T C) (v C)).fullFrameEquiv_tmul_cartan_coroot (Q C) (b.componentFrameIndex C)
    (b.componentFramePairing C) (b.componentFrameBase C) i
  rw [geckComponentLieHom_apply, ← hi, LieEquiv.symm_apply_apply, LieHom.baseChange_tmul]
  simp [componentFrameInclusion]

/-- Each numbered rational component embeds in the full rational Lie algebra. -/
theorem geckComponentLieHom_injective (C : P.Component) :
    Function.Injective (b.geckComponentLieHom C) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ)
    (b.componentFrameInclusion C).toLinearMap (b.componentFrameInclusion_injective C)
  have h' : Function.Injective ((b.componentFrameInclusion C).baseChange ℚ) := by
    simpa only [← LieHom.coe_toLinearMap, LieHom.coe_baseChange,
      LinearMap.baseChange_eq_lTensor] using h
  let F := (system (T C) (v C)).fullFrameEquiv (Q C) (b.componentFrameIndex C)
    (b.componentFramePairing C) (b.componentFrameBase C)
  intro z w hzw
  have himage : (b.componentFrameInclusion C).baseChange ℚ (F.symm (0, z)) =
      (b.componentFrameInclusion C).baseChange ℚ (F.symm (0, w)) := by
    simpa only [geckComponentLieHom_apply] using hzw
  exact congrArg Prod.snd (F.symm.injective (h' himage))

private def componentFrameGenerators (C : P.Component) : Set A₀ :=
  range (fun i : C.supp ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan C₀ (P.coroot i)) ∪
    range (fun i : C.supp ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root C₀ i)

private theorem geckComponentLieHom_mem_span (C : P.Component) (z : G (T C) (v C)) :
    b.geckComponentLieHom C z ∈ Submodule.span ℚ (b.componentFrameGenerators C) := by
  let B := (system (T C) (v C)).toIsSl2System.rootSimpleCorootFieldBasis (b.componentFrameBase C)
  suffices h : ⊤ ≤ (Submodule.span ℚ (b.componentFrameGenerators C)).comap
      (b.geckComponentLieHom C).toLinearMap from h (Submodule.mem_top (x := z))
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i | j, rfl⟩
  · obtain ⟨r, rfl⟩ := (b.componentFrameIndex C).surjective i
    apply Submodule.mem_comap.mpr
    rw [LieHom.coe_toLinearMap, IsSl2System.rootSimpleCorootFieldBasis_inl]
    simpa [b.componentFrameIndex_apply] using
      Submodule.subset_span (Or.inr (mem_range_self (f := fun i : C.supp ↦
        (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root C₀ i) r) : _ ∈ b.componentFrameGenerators C)
  · obtain ⟨r, hr⟩ := (b.componentFrameIndex C).surjective (j : ((T C).cartanSubalgebra (v C)).root)
    apply Submodule.mem_comap.mpr
    rw [LieHom.coe_toLinearMap, IsSl2System.rootSimpleCorootFieldBasis_inr, ← hr,
      geckComponentLieHom_coroot]
    exact Submodule.subset_span (Or.inl (mem_range_self r))

private theorem componentFrameGenerators_commute {C E : P.Component} (h : C ≠ E)
    {u w : A₀} (hu : u ∈ b.componentFrameGenerators C) (hw : w ∈ b.componentFrameGenerators E) :
    ⁅u, w⁆ = 0 := by
  have hoff (i : C.supp) (j : E.supp) : P.componentOf i ≠ P.componentOf j :=
    fun h' ↦ h (i.property.symm.trans (h'.trans j.property))
  have hp (i : C.supp) (j : E.supp) : P.pairing i j = 0 :=
    (P.isOrthogonal_of_componentOf_ne (hoff i j)).1
  have hp' (i : C.supp) (j : E.supp) : P.pairing j i = 0 :=
    (P.isOrthogonal_of_componentOf_ne (hoff i j).symm).1
  unfold componentFrameGenerators at hu hw
  rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [LieAlgebra.ExtendScalars.bracket_tmul, hp, hp', RootPairing.root_coroot_eq_pairing,
      root_lie_root_of_componentOf_ne C₀ (hoff i j)]

/-- The inclusions of distinct components commute. -/
theorem geckComponentLieHom_commute {C E : P.Component} (h : C ≠ E)
    (u : G (T C) (v C)) (w : G (T E) (v E)) :
    ⁅b.geckComponentLieHom C u, b.geckComponentLieHom E w⁆ = 0 := by
  exact Submodule.span_induction₂
    (p := fun a z _ _ ↦ ⁅a, z⁆ = 0)
    (fun _ _ ha hz ↦ b.componentFrameGenerators_commute h ha hz)
    (by simp) (fun x _ ↦ (LieAlgebra.ad ℚ A₀ x).map_zero)
    (by intros; simp_all [add_lie]) (by intros; simp_all [LieRing.lie_add])
    (by intros; simp_all [smul_lie]) (by intros; simp_all [LieAlgebra.lie_smul])
    (b.geckComponentLieHom_mem_span C u) (b.geckComponentLieHom_mem_span E w)

/-- Bracketing one component inclusion with a sum over all components keeps only the term of
that component. -/
private theorem lie_geckComponentLieHom_sum [Fintype P.Component] (C : P.Component)
    (w : G (T C) (v C)) (z : ∀ E : P.Component, G (T E) (v E)) :
    ⁅b.geckComponentLieHom C w, ∑ E, b.geckComponentLieHom E (z E)⁆ =
      b.geckComponentLieHom C ⁅w, z C⁆ := by
  rw [LieHom.map_lie]
  exact (map_sum (LieAlgebra.ad ℚ A₀ (b.geckComponentLieHom C w)) _ _).trans <|
    Finset.sum_eq_single C (fun E _ h ↦ b.geckComponentLieHom_commute h.symm w (z E)) (by simp)

private def geckComponentSum : (∀ C : P.Component, G (T C) (v C)) →ₗ⁅ℚ⁆ A₀ :=
  letI : Fintype P.Component := Fintype.ofFinite _
  letI : DecidableEq P.Component := Classical.decEq _
  { toLinearMap := LinearMap.lsum ℚ _ ℚ fun C ↦ (b.geckComponentLieHom C).toLinearMap
    map_lie' {u w} := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.lsum_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LieHom.coe_toLinearMap, LieAlgebra.Pi.bracket_apply, sum_lie,
        b.lie_geckComponentLieHom_sum] }

private theorem geckComponentSum_apply [Fintype P.Component]
    (u : ∀ C : P.Component, G (T C) (v C)) :
    b.geckComponentSum u = ∑ C, b.geckComponentLieHom C (u C) := by
  obtain rfl : ‹Fintype P.Component› = Fintype.ofFinite _ := Subsingleton.elim _ _
  simp [geckComponentSum, ← LieHom.coe_toLinearMap]

private theorem geckComponentSum_single [DecidableEq P.Component] (C : P.Component)
    (z : G (T C) (v C)) :
    b.geckComponentSum (Pi.single C z) = b.geckComponentLieHom C z := by
  let : Fintype P.Component := Fintype.ofFinite _
  obtain rfl : ‹DecidableEq P.Component› = Classical.decEq _ := Subsingleton.elim _ _
  let : DecidableEq P.Component := Classical.decEq _
  exact LinearMap.lsum_piSingle ℚ _ ℚ (fun C ↦ (b.geckComponentLieHom C).toLinearMap) C z

private theorem geckComponentSum_injective : Function.Injective b.geckComponentSum := by
  let : Fintype P.Component := Fintype.ofFinite _
  refine (injective_iff_map_eq_zero b.geckComponentSum.toLinearMap).mpr fun z hz ↦ ?_
  funext C
  have hz' (w : G (T C) (v C)) : ⁅w, z C⁆ = 0 := by
    apply b.geckComponentLieHom_injective C
    rw [LieHom.map_lie, map_zero]
    calc
      _ = ⁅b.geckComponentLieHom C w, b.geckComponentSum z⁆ := by
        rw [geckComponentSum_apply, lie_geckComponentLieHom_sum, LieHom.map_lie]
      _ = 0 := by
        rw [LieHom.coe_toLinearMap] at hz
        rw [hz]
        exact (LieAlgebra.ad ℚ A₀ (b.geckComponentLieHom C w)).map_zero
  have hc : z C ∈ center ℚ (G (T C) (v C)) :=
    (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr hz'
  simpa only [center_eq_bot, LieSubmodule.mem_bot, Pi.zero_apply] using hc

private theorem geckComponentSum_range :
    b.geckComponentSum.range = (derivedSeries ℚ A₀ 1).toLieSubalgebra := by
  classical
  let : Fintype P.Component := Fintype.ofFinite _
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    simp only [LieHom.coe_toLinearMap, geckComponentSum_apply]
    apply (derivedSeries ℚ A₀ 1).toSubmodule.sum_mem
    intro C _
    have h := b.geckComponentLieHom_mem_span C (z C)
    refine (Submodule.span_le.mpr ?_) h
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact tmul_cartan_coroot_mem_derivedSeries_one C₀ ℚ i
    · exact tmul_root_mem_derivedSeries_one C₀ ℚ i
  · -- Pass to submodules to use the span description of the derived ideal.
    change (derivedSeries ℚ A₀ 1).toSubmodule ≤ b.geckComponentSum.range.toSubmodule
    rw [derivedSeries_one_eq_span]
    apply Submodule.span_le.mpr
    -- Each generator is the image of the single coordinate of its own component; `simp` reduces
    -- the coercion of `⟨i, rfl⟩ : (P.componentOf i).supp` back to `i`.
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨Pi.single (P.componentOf i)
        (IsKilling.coroot (H := (T (P.componentOf i)).cartanSubalgebra (v (P.componentOf i)))
          (b.componentFrameIndex (P.componentOf i) ⟨i, rfl⟩) : G (T _) (v _)), ?_⟩
      simp only [LieHom.coe_toLinearMap, geckComponentSum_single, geckComponentLieHom_coroot]
    · refine ⟨Pi.single (P.componentOf i) ((T (P.componentOf i)).chevalleySystem
        (v (P.componentOf i)) (b.componentIndexEquiv (P.componentOf i) ⟨i, rfl⟩)), ?_⟩
      simp only [LieHom.coe_toLinearMap, geckComponentSum_single, geckComponentLieHom_root]

/-- The derived ideal is the product of the numbered rational Lie algebras of all components. -/
def geckDerivedEquiv :
    (∀ C : P.Component, G (T C) (v C)) ≃ₗ⁅ℚ⁆ derivedSeries ℚ A₀ 1 :=
  (LieEquiv.ofInjective _ b.geckComponentSum_injective).trans
    (LieEquiv.ofEq _ _ (congrArg SetLike.coe b.geckComponentSum_range))

/-- The numbered factors are inserted by their component maps and then added. -/
theorem coe_geckDerivedEquiv_apply [Fintype P.Component] (z : ∀ C : P.Component, G (T C) (v C)) :
    (b.geckDerivedEquiv z : A₀) = ∑ C, b.geckComponentLieHom C (z C) := by
  rw [← geckComponentSum_apply]
  -- The derived ideal and its underlying subalgebra have the same carrier.
  exact (LieEquiv.ofEq_apply _ _ (congrArg SetLike.coe b.geckComponentSum_range) _).trans
    (LieEquiv.ofInjective_apply _ b.geckComponentSum_injective z)

/-- The rational full frame keeps the center and uses the numbered Geck frame in each
semisimple component. -/
def geckFrameEquiv : A₀ ≃ₗ⁅ℚ⁆ center ℚ A₀ × (∀ C : P.Component, G (T C) (v C)) :=
  (centerDerivedEquiv C₀ ℚ).trans (LieEquiv.prodCongr (LieEquiv.refl) b.geckDerivedEquiv.symm)

/-- The central coordinate is the projection along the full derived ideal. -/
@[simp] theorem geckFrameEquiv_fst (z : A₀) :
    (b.geckFrameEquiv z).1 = (centerDerivedEquiv C₀ ℚ z).1 := by
  simp [geckFrameEquiv]

/-- The semisimple coordinates are those of the derived-ideal component under the inverse of
`RootPairing.Base.geckDerivedEquiv`. -/
@[simp] theorem geckFrameEquiv_snd (z : A₀) :
    (b.geckFrameEquiv z).2 = b.geckDerivedEquiv.symm (centerDerivedEquiv C₀ ℚ z).2 := by
  simp [geckFrameEquiv]

/-- The inverse comparison adds the central vector and the images of the numbered factors. -/
theorem geckFrameEquiv_symm_apply [Fintype P.Component] (z : center ℚ A₀)
    (w : ∀ C : P.Component, G (T C) (v C)) :
    b.geckFrameEquiv.symm (z, w) = (z : A₀) + ∑ C, b.geckComponentLieHom C (w C) := by
  simp [geckFrameEquiv, coe_geckDerivedEquiv_apply]

/-- The inverse comparison sends the central coordinate to the same element of the full algebra. -/
@[simp] theorem geckFrameEquiv_symm_center (z : center ℚ A₀) :
    b.geckFrameEquiv.symm (z, 0) = z := by
  let : Fintype P.Component := Fintype.ofFinite _
  simp [geckFrameEquiv_symm_apply]

/-- The inverse comparison inserts each component by its numbered frame. -/
@[simp] theorem geckFrameEquiv_symm_single [DecidableEq P.Component] (C : P.Component)
    (z : G (T C) (v C)) :
    b.geckFrameEquiv.symm (0, Pi.single C z) = b.geckComponentLieHom C z := by
  let : Fintype P.Component := Fintype.ofFinite _
  rw [geckFrameEquiv_symm_apply, LieSubmodule.coe_zero, zero_add, ← geckComponentSum_apply,
    geckComponentSum_single]

/-- An original root vector maps to the normalized vector in its unique component. -/
@[simp] theorem geckFrameEquiv_tmul_root [DecidableEq P.Component] (C : P.Component) (i : C.supp) :
    b.geckFrameEquiv (1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root C₀ i) =
      (0, Pi.single C ((T C).chevalleySystem (v C) (b.componentIndexEquiv C i))) := by
  apply b.geckFrameEquiv.symm.injective
  rw [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply, geckFrameEquiv_symm_single,
    geckComponentLieHom_root]

/-- An original coroot maps to the normalized Cartan vector of its component. -/
@[simp] theorem geckFrameEquiv_tmul_cartan_coroot [DecidableEq P.Component] (C : P.Component)
    (i : C.supp) :
    b.geckFrameEquiv (1 ⊗ₜ[ℤ] cartan C₀ (P.coroot i)) =
      (0, Pi.single C
        (IsKilling.coroot (H := (T C).cartanSubalgebra (v C)) (b.componentFrameIndex C i) :
          G (T C) (v C))) := by
  apply b.geckFrameEquiv.symm.injective
  rw [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply, geckFrameEquiv_symm_single,
    geckComponentLieHom_coroot]

end

end RootPairing.Base

/-! ### The derived ideal is Killing -/

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (c : P.ChevalleyConstants)

/-- The case of the rational numbers of `isKilling_derivedSeries_one`. -/
private theorem isKilling_derivedSeries_one_rat [Module.Finite ℤ Y] :
    IsKilling ℚ (derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) := by
  have := c.isReduced
  obtain ⟨b⟩ := P.nonempty_base_int
  -- Instance search finds each hypothesis of this instance, but not the instance itself.
  have : IsKilling ℚ (∀ C : P.Component,
      (b.componentDynkinType C).lieAlgebra (b.valid_componentDynkinType C)) :=
    HasTrivialRadical.instIsKilling ℚ _
  have := b.geckDerivedEquiv.isKilling
  -- The Lie algebras of two tables of constants are isomorphic.
  obtain ⟨-, e, -⟩ := exists_lieEquiv b.chevalleyConstants c
  exact ((e.baseChange ℚ).derivedSeriesCongr 1).isKilling

/-- **The derived ideal of the Chevalley Lie algebra has nondegenerate Killing form** over every
integral domain `A` that is a `ℚ`-algebra, for example over every field of characteristic zero, for
every table of Chevalley constants of a finite root datum with finitely generated cocharacter
lattice `Y`. -/
instance isKilling_derivedSeries_one (A : Type*) [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Module.Finite ℤ Y] :
    IsKilling A (derivedSeries A (A ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) := by
  have : IsKilling A (derivedSeries A
      (A ⊗[ℚ] (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c)) 1) := by
    rw [derivedSeries_baseChange, LieIdeal.isKilling_baseChange_iff]
    exact isKilling_derivedSeries_one_rat c
  exact ((TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ A
    (RootPairing.ChevalleyLieAlgebra c)).derivedSeriesCongr 1).isKilling

/-- **The Chevalley Lie algebra is reductive** over every principal ideal domain `A` that is a
`ℚ`-algebra, for example over every field of characteristic zero: its radical is its center. -/
instance hasCentralRadical (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Algebra ℚ A] [Module.Finite ℤ Y] :
    HasCentralRadical A (A ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) := by
  have := free_of_isKilling (R := A)
    (L := derivedSeries A (A ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1)
  have := finite_derivedSeries_one c A
  exact hasCentralRadical_of_hasTrivialRadical_derivedSeries A _

end RootPairing.ChevalleyLieAlgebra
