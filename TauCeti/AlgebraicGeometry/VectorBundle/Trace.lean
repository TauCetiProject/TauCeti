/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.TraceForm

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
object of vector bundles on `Y`, whose trace form `f_* 𝒪_X ⟶ 𝒪_Y`
(`TauCeti.MonObj.traceForm`) is the categorical counterpart of the trace of the finite locally free
algebra `f_* 𝒪_X`. If `f` has constant degree `d` and `d` is invertible on `Y`, then the trace form divided
by `d` splits the unit `𝒪_Y ⟶ f_* 𝒪_X`, so `𝒪_Y` is a direct summand of `f_* 𝒪_X`
(`AlgebraicGeometry.Scheme.Hom.traceRetract`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.jointlyFaithful_pullback_of_flat`: morphisms
  of vector bundles are detected after pullback along a jointly surjective family of flat
  morphisms.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.leftDim_eq_nsmul`: a vector bundle of constant
  rank `d` has dimension `d`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.leftDim_pushforward_unit`: for a finite
  locally free morphism of constant degree `d`, the algebra `f_* 𝒪_X` has dimension `d`.
* `AlgebraicGeometry.Scheme.Hom.traceRetract`: the trace splitting `𝒪_Y ⟶ f_* 𝒪_X ⟶ 𝒪_Y` of a
  finite locally free morphism whose degree is constant and invertible on the target.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- **The dimension of a free sheaf is its rank.** The free sheaf `𝒪_X^I` on a finite type `I`
has categorical dimension `#I`: it is the biproduct of `#I` copies of the unit. -/
theorem leftDim_free (I : Type u) [Finite I] :
    leftDim (free X I) = Nat.card I • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
  have := Fintype.ofFinite I
  let P := Scheme.Modules.isFiniteLocallyFree X
  let ι' (i : I) : 𝟙_ (FiniteLocallyFreeSheaf X) ⟶ free X I := P.homMk ((freeBicone X I).ι i)
  let π' (i : I) : free X I ⟶ 𝟙_ (FiniteLocallyFreeSheaf X) := P.homMk ((freeBicone X I).π i)
  have htot : ∑ i, π' i ≫ ι' i = 𝟙 (free X I) := by
    apply P.ι.map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    exact IsBilimit.total (isBilimitFreeBicone X I)
  have hself (i : I) : ι' i ≫ π' i = 𝟙 _ := by
    apply P.ι.map_injective
    exact ((freeBicone X I).ι_π i i).trans (by simp)
  calc leftDim (free X I) = ∑ i, leftTrace (π' i ≫ ι' i) := by
        rw [← leftTrace_id, ← htot, leftTrace_sum]
    _ = ∑ _i : I, 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [leftTrace_comm, hself, leftTrace_id, leftDim_unit]
    _ = Nat.card I • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Morphisms of vector bundles are determined by their pullbacks along a jointly surjective
family of flat morphisms, for instance along the inclusions of an open cover. -/
theorem jointlyFaithful_pullback_of_flat {J : Type*} {Z : J → Scheme.{u}} (g : ∀ i, Z i ⟶ X)
    [∀ i, Flat (g i)] (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) :
    JointlyFaithful fun i ↦ pullback (g i) where
  map_injective {E F φ ψ} h := ObjectProperty.hom_ext _ <|
    (Scheme.Modules.jointlyFaithful_pullback_of_flat g hg).map_injective fun i ↦ by
      rw [← toModuleHom_map, ← toModuleHom_map, h i]

/-- **The dimension of a vector bundle of constant rank `d` is `d`.** Pullback along the inclusion
of an open subscheme is braided, hence pivotal, so it preserves dimensions; over a trivializing
open the bundle is free of rank `d`, and these pullbacks are jointly faithful. -/
theorem leftDim_eq_nsmul (E : FiniteLocallyFreeSheaf X) {d : ℕ} (hE : ∀ x, E.rank x = d) :
    leftDim E = d • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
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

/-- For a finite locally free morphism `f : X ⟶ Y`, the direct image `f_* 𝒪_X` is a monoid
object of vector bundles on `Y`: its multiplication and unit are those of the algebra of regular
functions `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra f`. -/
noncomputable instance monObjPushforwardUnit :
    MonObj ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))) :=
  letI : MonObj ((Scheme.Modules.isFiniteLocallyFree Y).ι.obj
      ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)))) :=
    MonObj.ofIso (M := f.pushforwardStructureAlgebra.X)
      (eqToIso (pushforward_obj_obj f (𝟙_ (FiniteLocallyFreeSheaf X))).symm)
  (Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι.monObj _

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

/-- **The trace splitting of a finite locally free morphism.** Let `f : X ⟶ Y` be finite, flat
and locally of finite presentation, of constant degree `d` invertible on `Y`. Then `𝒪_Y` is a
direct summand of `f_* 𝒪_X`: the unit `𝒪_Y ⟶ f_* 𝒪_X` is split by the trace `f_* 𝒪_X ⟶ 𝒪_Y`
divided by `d` (`TauCeti.MonObj.unitRetract`), since the trace of `1` is the rank `d`. -/
noncomputable def traceRetract {d : ℕ} (hf : ∀ y, f.finrank y = d) (hd : IsUnit (d : Γ(Y, ⊤))) :
    Retract (𝟙_ Y.Modules) ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)) :=
  let P := Scheme.Modules.isFiniteLocallyFree Y
  have : IsIso (leftDim ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))) := by
    rw [FiniteLocallyFreeSheaf.leftDim_pushforward_unit f hf, ← isIso_iff_of_reflects_iso _ P.ι,
      Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have heq (n : ℕ) :
        n • 𝟙 (𝟙_ Y.Modules) = Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) n := by
      induction n with
      | zero => rw [zero_smul, Nat.cast_zero, Scheme.Modules.globalSectionsSmul_zero]
      | succ n ih => rw [succ_nsmul, ih, Nat.cast_succ, Scheme.Modules.globalSectionsSmul_add,
          Scheme.Modules.globalSectionsSmul_one]
    change IsIso (d • 𝟙 (𝟙_ Y.Modules))
    rw [heq]
    exact Scheme.Modules.isIso_globalSectionsSmul_of_isUnit _ hd
  ((MonObj.unitRetract ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))).map P.ι).trans
    (Retract.ofIso (eqToIso (FiniteLocallyFreeSheaf.pushforward_obj_obj f _)))

end AlgebraicGeometry.Scheme.Hom
