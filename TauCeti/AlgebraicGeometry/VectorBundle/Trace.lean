/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace.MonObj
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# The dimension of a vector bundle and the trace splitting of a finite locally free morphism

Finite locally free sheaves on a scheme `X` form a symmetric rigid monoidal category, which carries
its canonical pivotal structure, so every vector bundle `E` has a categorical dimension
`TauCeti.leftDim E : 𝒪_X ⟶ 𝒪_X`. We compute it: it is multiplication by the rank. Precisely, the
free sheaf `𝒪_X^I` has dimension `#I` (`FiniteLocallyFreeSheaf.leftDim_free`), and a vector bundle
of constant rank `d` has dimension `d` (`FiniteLocallyFreeSheaf.leftDim_eq_nsmul`): pullback along
an open immersion is braided, hence pivotal, so it preserves dimensions, and pullbacks along the
inclusions of a trivializing open cover are jointly faithful.

For a finite, flat, finitely presented morphism `f : X ⟶ Y` the direct image `f_* 𝒪_X` is a monoid
object of vector bundles on `Y` (`FiniteLocallyFreeSheaf.monObjPushforwardUnit`), whose trace
`f_* 𝒪_X ⟶ 𝒪_Y` (`TauCeti.MonObj.trace`) is the categorical counterpart of the trace of the finite
locally free algebra `f_* 𝒪_X`. If `f` has constant degree `d` and `d` is invertible on `Y`, then
the trace divided by `d` splits the unit `𝒪_Y ⟶ f_* 𝒪_X`, so `𝒪_Y` is a direct summand of `f_* 𝒪_X`
(`AlgebraicGeometry.Scheme.Hom.traceRetract`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.leftDim_eq_nsmul`: a vector bundle of constant
  rank `d` has dimension `d`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.leftDim_pushforward_unit`: for a finite
  locally free morphism of constant degree `d`, the algebra `f_* 𝒪_X` has dimension `d`.
* `AlgebraicGeometry.Scheme.Hom.traceRetract`: the trace splitting `𝒪_Y ⟶ f_* 𝒪_X ⟶ 𝒪_Y` of a
  finite locally free morphism whose degree is constant and invertible on the target. Its maps are
  computed by `AlgebraicGeometry.Scheme.Hom.traceRetract_i` and
  `AlgebraicGeometry.Scheme.Hom.nsmul_traceRetract_r`.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- **The dimension of a free sheaf is its rank.** The free sheaf `𝒪_X^I` on a finite type `I`
has categorical dimension `#I`: it is the biproduct of `#I` copies of the unit. -/
@[simp]
theorem leftDim_free (I : Type u) [Finite I] :
    leftDim (free X I) = Nat.card I • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
  have := Fintype.ofFinite I
  let P := Scheme.Modules.isFiniteLocallyFree X
  let b : Bicone fun _ : I ↦ 𝟙_ (FiniteLocallyFreeSheaf X) :=
    { pt := free X I
      ι := fun i ↦ P.homMk ((freeBicone X I).ι i)
      π := fun i ↦ P.homMk ((freeBicone X I).π i)
      ι_π := fun i j ↦ P.ι.map_injective <| by
        rw [Functor.map_comp, P.ι_map, P.ι_map, ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
          (freeBicone X I).ι_π]
        split_ifs with h
        · subst h; simp
        · simp }
  have hb : b.IsBilimit := isBilimitOfTotal _ <| P.ι.map_injective <| by
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    simp only [b, P.ι_map, ObjectProperty.FullSubcategory.comp_hom]
    -- The morphisms underlying `P.homMk` are by definition those of `freeBicone X I`.
    exact IsBilimit.total (isBilimitFreeBicone X I)
  rw [leftDim_congr (biproduct.uniqueUpToIso _ hb), leftDim_biproduct]
  simp only [leftDim_unit, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- **The dimension of a vector bundle of constant rank `d` is `d`.** If the vector bundle `E` has
rank `d` at every point, its categorical dimension `leftDim E : 𝒪_X ⟶ 𝒪_X` is multiplication by
`d`. -/
theorem leftDim_eq_nsmul (E : FiniteLocallyFreeSheaf X) {d : ℕ} (hE : ∀ x, E.rank x = d) :
    leftDim E = d • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
  -- Pullback along the inclusion of an open subscheme is braided, hence pivotal, so it preserves
  -- dimensions; over a trivializing open the bundle is free of rank `d`, and these pullbacks are
  -- jointly faithful.
  choose U hxU I hI e using fun x ↦
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_exists_iso_free E.obj).mp E.property x
  have hU (x : X) : x ∈ Set.range (U x).ι := by rw [Scheme.Opens.range_ι]; exact hxU x
  refine (jointlyFaithful_pullback_of_flat (fun x ↦ (U x).ι) fun x ↦ ⟨x, hU x⟩).map_injective
    fun x ↦ ?_
  obtain ⟨y, hy⟩ := hU x
  let e' : (pullback (U x).ι).obj E ≅ free (U x) (I x) :=
    ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj _ E) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app E.obj).symm ≪≫ (e x).some ≪≫
        eqToIso (free_obj _ _).symm)
  have hd : Nat.card (I x) = d := by
    rw [← rank_free_apply (I x) y, ← rank_eq_of_iso ((ObjectProperty.ι _).mapIso e'),
      rank_pullback_apply, hy, hE]
  have h := (pullback (U x).ι).leftDim_map E
  rw [leftDim_congr e', leftDim_free, hd] at h
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id,
    ← cancel_epi (Functor.LaxMonoidal.ε (pullback (U x).ι)),
    ← cancel_mono (Functor.OplaxMonoidal.η (pullback (U x).ι)), Category.assoc, ← h,
    Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, Functor.Monoidal.ε_η]

variable {Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- For a finite locally free morphism `f` of constant degree `d`, the algebra `f_* 𝒪_X` has
dimension `d`. -/
theorem leftDim_pushforward_unit {d : ℕ} (hf : ∀ y, f.finrank y = d) :
    leftDim ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))) =
      d • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf Y)) :=
  leftDim_eq_nsmul _ fun y ↦ (rank_pushforward_unit_apply f y).trans (hf y)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- If the degree `d` of `f` is invertible on `Y`, the dimension of `f_* 𝒪_X` is invertible. -/
private theorem isIso_leftDim_pushforward_unit {d : ℕ} (hf : ∀ y, f.finrank y = d)
    (hd : IsUnit (d : Γ(Y, ⊤))) :
    IsIso (leftDim ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))) := by
  rw [FiniteLocallyFreeSheaf.leftDim_pushforward_unit f hf,
    ← isIso_iff_of_reflects_iso _ (Scheme.Modules.isFiniteLocallyFree Y).ι,
    Functor.map_nsmul, CategoryTheory.Functor.map_id,
    ← Scheme.Modules.globalSectionsSmul_natCast]
  exact Scheme.Modules.isIso_globalSectionsSmul_of_isUnit _ hd

/-- **The trace splitting of a finite locally free morphism.** Let `f : X ⟶ Y` be finite, flat
and locally of finite presentation, of constant degree `d` invertible on `Y`. Then `𝒪_Y` is a
direct summand of `f_* 𝒪_X`: the unit `𝒪_Y ⟶ f_* 𝒪_X` is split by the trace `f_* 𝒪_X ⟶ 𝒪_Y`
divided by `d` (`TauCeti.MonObj.unitRetract`), since the trace of `1` is the rank `d`. -/
noncomputable def traceRetract {d : ℕ} (hf : ∀ y, f.finrank y = d) (hd : IsUnit (d : Γ(Y, ⊤))) :
    Retract (𝟙_ Y.Modules) ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)) :=
  let P := Scheme.Modules.isFiniteLocallyFree Y
  have := isIso_leftDim_pushforward_unit f hf hd
  ((MonObj.unitRetract ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))).map P.ι).trans
    (Retract.ofIso (eqToIso (FiniteLocallyFreeSheaf.pushforward_obj_obj f _)))

/-- The inclusion of the trace splitting is the canonical unit `𝒪_Y ⟶ f_* 𝒪_X`, the map on regular
functions induced by `f`. -/
@[simp]
theorem traceRetract_i {d : ℕ} (hf : ∀ y, f.finrank y = d) (hd : IsUnit (d : Γ(Y, ⊤))) :
    (f.traceRetract hf hd).i = SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  -- By definition the inclusion is the unit of the vector bundle `f_* 𝒪_X`, followed by the
  -- identification of its underlying module.
  ((comp_eqToHom_iff (FiniteLocallyFreeSheaf.pushforward_obj_obj f _) _ _).2
    (FiniteLocallyFreeSheaf.one_pushforward_unit_hom f)).trans f.pushforwardStructureAlgebra_one

/-- The retraction of the trace splitting is the trace of the algebra `f_* 𝒪_X` divided by `d`:
multiplied by `d`, it is the trace `TauCeti.MonObj.trace` of `f_* 𝒪_X`. -/
theorem nsmul_traceRetract_r {d : ℕ} (hf : ∀ y, f.finrank y = d) (hd : IsUnit (d : Γ(Y, ⊤))) :
    d • (f.traceRetract hf hd).r =
      eqToHom (FiniteLocallyFreeSheaf.pushforward_obj_obj f _).symm ≫
        (MonObj.trace ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))).hom := by
  let M := (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  have hM := FiniteLocallyFreeSheaf.leftDim_pushforward_unit f hf
  have := isIso_leftDim_pushforward_unit f hf hd
  have h : d • (MonObj.unitRetract M).r = MonObj.trace M := by
    rw [MonObj.unitRetract_r, ← Preadditive.nsmul_comp, IsIso.comp_inv_eq, hM,
      Preadditive.comp_nsmul, Category.comp_id]
  rw [← h]
  -- By definition the retraction is that of `MonObj.unitRetract`, preceded by the identification
  -- of the underlying module of `f_* 𝒪_X`.
  exact (Preadditive.comp_nsmul _ _ _).symm

end AlgebraicGeometry.Scheme.Hom
