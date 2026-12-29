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
import TauCeti.AlgebraicGeometry.Modules.Linear
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.Linear.Endomorphism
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
object of vector bundles on `Y` (`AlgebraicGeometry.Scheme.Hom.monObjPushforwardUnit`), whose trace
`f_* 𝒪_X ⟶ 𝒪_Y` (`TauCeti.MonObj.trace`) is the categorical counterpart of the trace of the finite
locally free algebra `f_* 𝒪_X`. If `f` has constant degree `d` and `d` is invertible on `Y`, then
the trace divided by `d` splits the unit `𝒪_Y ⟶ f_* 𝒪_X`, so `𝒪_Y` is a direct summand of `f_* 𝒪_X`
(`AlgebraicGeometry.Scheme.Hom.traceRetract`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.leftDim_eq_nsmul`: a vector bundle of constant
  rank `d` has dimension `d`.
* `AlgebraicGeometry.Scheme.Hom.leftDim_pushforward_unit`: for a finite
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
  -- The underlying modules agree, since the inclusion of vector bundles preserves biproducts.
  let e : free X I ≅ ⨁ fun _ : I ↦ 𝟙_ (FiniteLocallyFreeSheaf X) :=
    ObjectProperty.isoMk _ (biproduct.uniqueUpToIso _ (isBilimitFreeBicone X I) ≪≫
      (P.ι.mapBiproduct fun _ : I ↦ 𝟙_ (FiniteLocallyFreeSheaf X)).symm)
  rw [leftDim_congr e, leftDim_biproduct]
  simp only [leftDim_unit, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- **The dimension of a vector bundle of constant rank `d` is `d`.** If the vector bundle `E` has
rank `d` at every point, its categorical dimension `leftDim E : 𝒪_X ⟶ 𝒪_X` is multiplication by
`d`. -/
theorem leftDim_eq_nsmul (E : FiniteLocallyFreeSheaf X) {d : ℕ} (hE : ∀ x, E.rank x = d) :
    leftDim E = d • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf X)) := by
  -- Pullback along the inclusion of an open subscheme is braided, hence pivotal, so it preserves
  -- dimensions; over a trivializing open the bundle is free of rank `d`, and these pullbacks are
  -- jointly faithful.
  have hE' (x : X) : ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((pullback U.ι).obj E ≅ free U (ULift.{u} (Fin d))) :=
    have ⟨U, hU⟩ := exists_mem_nonempty_pullback_iso_free (𝟙 X) E x fun y _ ↦ hE y
    ⟨𝟙 X ⁻¹ᵁ U, hU⟩
  choose U hxU e using hE'
  refine (jointlyFaithful_pullback_of_flat (fun x ↦ (U x).ι) fun x ↦
    ⟨x, by rw [Scheme.Opens.range_ι]; exact hxU x⟩).map_injective fun x ↦ ?_
  have h := (pullback (U x).ι).leftDim_map E
  rw [leftDim_congr (e x).some, leftDim_free, Nat.card_ulift, Nat.card_fin] at h
  -- The unit comparisons `ε` and `η` of the monoidal functor are inverse isomorphisms.
  rw [← cancel_epi (Functor.LaxMonoidal.ε (pullback (U x).ι)),
    ← cancel_mono (Functor.OplaxMonoidal.η (pullback (U x).ι)), Category.assoc, ← h]
  simp

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- For a finite locally free morphism `f` of constant degree `d`, the algebra `f_* 𝒪_X` has
dimension `d`. -/
theorem leftDim_pushforward_unit {d : ℕ} (hf : ∀ y, f.finrank y = d) :
    leftDim ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))) =
      d • 𝟙 (𝟙_ (FiniteLocallyFreeSheaf Y)) :=
  FiniteLocallyFreeSheaf.leftDim_eq_nsmul _ fun y ↦
    (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y).trans (hf y)

/-- If the degree `d` of `f` is invertible on `Y`, the dimension of `f_* 𝒪_X` is invertible. -/
private theorem isIso_leftDim_pushforward_unit {d : ℕ} (hf : ∀ y, f.finrank y = d)
    (hd : IsUnit (d : Γ(Y, ⊤))) :
    IsIso (leftDim ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))) := by
  -- Vector bundles on `Y` form a linear category over the global functions on `Y`.
  let _ : Y.Over (Spec (.of Γ(Y, ⊤))) := ⟨Y.toSpecΓ⟩
  rw [f.leftDim_pushforward_unit hf]
  exact Linear.isIso_nsmul_id hd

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
    (f.traceRetract hf hd).i = SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  let M := (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  have := isIso_leftDim_pushforward_unit f hf hd
  -- By definition the inclusion is that of `MonObj.unitRetract`, followed by the identification of
  -- the underlying module of `f_* 𝒪_X`.
  have h : (f.traceRetract hf hd).i = (MonObj.unitRetract M).i.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pushforward_obj_obj f _) := rfl
  rw [h, MonObj.unitRetract_i, f.one_pushforward_unit_hom, Category.assoc, eqToHom_trans]
  -- The remaining `eqToHom` is the identity, by `pushforwardStructureAlgebra_X`.
  exact (Category.comp_id _).trans f.pushforwardStructureAlgebra_one

/-- The canonical unit `𝒪_Y ⟶ f_* 𝒪_X` followed by the retraction of the trace splitting is the
identity. -/
@[simp]
theorem unitToPushforwardObjUnit_comp_traceRetract_r {d : ℕ} (hf : ∀ y, f.finrank y = d)
    (hd : IsUnit (d : Γ(Y, ⊤))) :
    CategoryStruct.comp (X := 𝟙_ Y.Modules)
      (Y := (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) (f.traceRetract hf hd).r =
        𝟙 (𝟙_ Y.Modules) := by
  rw [← f.traceRetract_i hf hd]
  exact (f.traceRetract hf hd).retract

-- Stated by hand: `reassoc` cannot reassociate the composite, as the source and target of
-- `unitToPushforwardObjUnit` are only definitionally those of the inclusion.
/-- The canonical unit `𝒪_Y ⟶ f_* 𝒪_X` followed by the retraction of the trace splitting cancels
in a longer composite. -/
@[simp]
theorem unitToPushforwardObjUnit_comp_traceRetract_r_assoc {d : ℕ} (hf : ∀ y, f.finrank y = d)
    (hd : IsUnit (d : Γ(Y, ⊤))) {M : Y.Modules} (g : 𝟙_ Y.Modules ⟶ M) :
    CategoryStruct.comp (X := 𝟙_ Y.Modules)
      (Y := (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
        ((f.traceRetract hf hd).r ≫ g) = g := by
  rw [← f.traceRetract_i hf hd]
  exact (f.traceRetract hf hd).retract_assoc g

/-- The retraction of the trace splitting is the trace of the algebra `f_* 𝒪_X` divided by `d`:
multiplied by `d`, it is the trace `TauCeti.MonObj.trace` of `f_* 𝒪_X`. -/
theorem nsmul_traceRetract_r {d : ℕ} (hf : ∀ y, f.finrank y = d) (hd : IsUnit (d : Γ(Y, ⊤))) :
    d • (f.traceRetract hf hd).r =
      eqToHom (FiniteLocallyFreeSheaf.pushforward_obj_obj f _).symm ≫
        (MonObj.trace ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _))).hom := by
  let M := (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  have hM := f.leftDim_pushforward_unit hf
  have := isIso_leftDim_pushforward_unit f hf hd
  have h : d • (MonObj.unitRetract M).r = MonObj.trace M := by
    rw [MonObj.unitRetract_r, ← Preadditive.nsmul_comp, IsIso.comp_inv_eq, hM,
      Preadditive.comp_nsmul, Category.comp_id]
  -- By definition the retraction is that of `MonObj.unitRetract`, preceded by the identification
  -- of the underlying module of `f_* 𝒪_X`.
  have hr : (f.traceRetract hf hd).r =
      eqToHom (FiniteLocallyFreeSheaf.pushforward_obj_obj f _).symm ≫
        (Scheme.Modules.isFiniteLocallyFree Y).ι.map (MonObj.unitRetract M).r := rfl
  rw [hr, ← Preadditive.comp_nsmul, ← Functor.map_nsmul, h, ObjectProperty.ι_map]

end AlgebraicGeometry.Scheme.Hom
