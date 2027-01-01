/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.ProjectionMorphism

/-!
# Tensoring the exact sequence of a closed subscheme

For an ideal sheaf `I` and a finite locally free module sheaf `E`, tensoring the ideal sequence
with `E` gives the short exact sequence

`0 → E ⊗ I → E ⊗ 𝒪_X → E ⊗ i_*𝒪_{V(I)} → 0`.

In particular the inclusion `E ⊗ I ⟶ E` (`Scheme.IdealSheafData.tensorSheafι`) is a monomorphism
(`Scheme.IdealSheafData.mono_tensorSheafι`).

The target retains the scheme structure of the closed subscheme, including nilpotents. This
sequence is used to prescribe restrictions of global sections, and in particular jets along
nonreduced effective divisors. No finiteness or regularity of the closed subscheme is needed.

The exactness follows from dualizability: tensoring with a finite locally free sheaf is both
a left and a right adjoint, so it preserves every short exact sequence of sheaves of modules
(`AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft`).

The canonical projection morphism identifies `E ⊗ i_* 𝒪_{V(I)}` with `i_* i^* E` and sends
the quotient map to the pullback unit. Thus every section of `i^* E` lifts if
`H¹(X, E ⊗ I) = 0`. Conversely, if every global function on `V(I)` extends to `X`, then
`H¹(X, I) → H¹(X, 𝒪)` is injective
(`Scheme.IdealSheafData.eq_zero_of_cohomologyMap_sheafι_eq_zero`).
If `E ⊗ I ⟶ E` is a monomorphism and every global section of `i^* E` lifts to `E`, then
`H¹(X, E ⊗ I) → H¹(X, E)` is injective
(`Scheme.IdealSheafData.cohomologyMap_tensorSheafι_one_injective`).

## References

* R. Hartshorne, *Algebraic Geometry*, II, Section 5, and IV, Section 3.
* The unit compatibility is adapted from
  [QPainleve's restriction comparison](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Tensor/Restriction.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules
open Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

variable {X : Scheme.{u}} (I : X.IdealSheafData)

noncomputable section

/-- Tensoring the ideal sequence of a closed subscheme with a finite locally free sheaf
preserves short exactness. -/
theorem shortExact_tensor_toPushforwardSubscheme (E : X.Modules)
    [E.IsLocallyFree] [E.IsFiniteType] :
    ((ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E)).ShortExact :=
  Scheme.Modules.shortExact_map_tensorLeft E I.shortExact_toPushforwardSubscheme

/-- For a finite locally free sheaf `E`, the inclusion `E ⊗ I ⟶ E` is a monomorphism. -/
instance mono_tensorSheafι (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType] :
    Mono (I.tensorSheafι E) := by
  have : Mono (E ◁ I.sheafι) := (I.shortExact_tensor_toPushforwardSubscheme E).mono_f
  rw [tensorSheafι_def]
  infer_instance

/-- Sections of a finite locally free sheaf restrict surjectively to a closed subscheme
if first cohomology of its tensor product with the ideal sheaf vanishes. -/
theorem surjective_tensorRestriction_of_subsingleton_cohomology_one (E : X.Modules)
    [E.IsLocallyFree] [E.IsFiniteType]
    (hvan : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (E ⊗ I.sheaf) 1)) :
    Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ E).inv ≫ E ◁ I.toPushforwardSubscheme) ⊤) := by
  have hsurj := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective
    (I.shortExact_tensor_toPushforwardSubscheme E) hvan
  have hunitor : Function.Surjective (Scheme.Modules.Hom.app (ρ_ E).inv ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((ρ_ E).inv.app ⊤)).2
  exact hsurj.comp hunitor

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- If every global function on `V(I)` is the restriction of a function on `X`, then
`H¹(X, I) → H¹(X, 𝒪)` is injective. This is the untwisted counterpart of
`surjective_tensorRestriction_of_subsingleton_cohomology_one`, read the other way round. -/
theorem eq_zero_of_cohomologyMap_sheafι_eq_zero (hI : Function.Surjective I.subschemeι.appTop)
    {c : Cohomology I.sheaf 1} (hc : cohomologyMap I.sheafι 1 c = 0) : c = 0 := by
  have hS := I.shortExact_toPushforwardSubscheme
  have hsurj : Function.Surjective (Scheme.Modules.Hom.app I.toPushforwardSubscheme ⊤) := fun z ↦ by
    obtain ⟨a, ha⟩ := hI z
    exact ⟨a, (I.toPushforwardSubscheme_app a).trans ha⟩
  exact (injective_iff_map_eq_zero _).mp (hS.exact.cohomologyMap_f_one_injective hsurj) c hc

/-- The canonical map from `M ⊗ ι_* 𝒪_{V(I)}` to `ι_* (ι^* M)`, given by the projection
morphism and the right unitor. -/
def tensorPushforwardSubschemeHom (M : X.Modules) :
    M ⊗ I.pushforwardSubscheme ⟶ (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj M) :=
  -- `I.pushforwardSubscheme` is the direct image of `SheafOfModules.unit`, which is the monoidal
  -- unit `𝟙_` by definition (`TauCeti.SheafOfModules.tensorUnit_eq` is `rfl`).
  I.subschemeι.tensorPushforwardHom M (𝟙_ I.subscheme.Modules) ≫
    (pushforward I.subschemeι).map (ρ_ ((pullback I.subschemeι).obj M)).hom

/-- The restriction comparison is the projection morphism followed by the right unitor. -/
theorem tensorPushforwardSubschemeHom_def (M : X.Modules) :
    I.tensorPushforwardSubschemeHom M =
      I.subschemeι.tensorPushforwardHom M (𝟙_ I.subscheme.Modules) ≫
        (pushforward I.subschemeι).map (ρ_ ((pullback I.subschemeι).obj M)).hom :=
  (rfl)

/-- The canonical restriction comparison is natural in the coefficient sheaf. -/
@[reassoc]
theorem tensorPushforwardSubschemeHom_naturality {M N : X.Modules} (a : M ⟶ N) :
    a ▷ I.pushforwardSubscheme ≫ I.tensorPushforwardSubschemeHom N =
      I.tensorPushforwardSubschemeHom M ≫
        (pushforward I.subschemeι).map ((pullback I.subschemeι).map a) := by
  rw [tensorPushforwardSubschemeHom_def, tensorPushforwardSubschemeHom_def, Category.assoc]
  refine (I.subschemeι.tensorPushforwardHom_naturality_left_assoc
    a (𝟙_ I.subscheme.Modules) _).trans ?_
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    rightUnitor_naturality]

/-- Under the comparison of `M ⊗ ι_* 𝒪_Z` with `ι_* (ι^* M)`, the quotient map
`M ⟶ M ⊗ ι_* 𝒪_Z` is the adjunction unit `M ⟶ ι_* ι^* M`: restricting to `Z` is pulling back. -/
@[reassoc (attr := simp)]
theorem tensorPushforwardSubschemeHom_unit (M : X.Modules) :
    (ρ_ M).inv ≫ M ◁ I.toPushforwardSubscheme ≫ I.tensorPushforwardSubschemeHom M =
      (pullbackPushforwardAdjunction I.subschemeι).unit.app M := by
  rw [toPushforwardSubscheme_def, tensorPushforwardSubschemeHom_def,
    Scheme.Hom.rightUnitor_inv_whiskerLeft_unitToPushforwardObjUnit_tensorPushforwardHom_assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- The projection formula for the closed immersion `ι : V(I) ⟶ X`:
`E ⊗ ι_* 𝒪_{V(I)} ≅ ι_* (ι^* E)` for a vector bundle `E` on `X`. -/
def tensorPushforwardSubschemeIso (E : FiniteLocallyFreeSheaf X) :
    E.obj ⊗ I.pushforwardSubscheme ≅ (pushforward I.subschemeι).obj
      ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj :=
  -- The projection formula is stated for the monoidal unit `𝟙_` of `V(I).Modules`, which is
  -- `SheafOfModules.unit` by definition (`TauCeti.SheafOfModules.tensorUnit_eq` is `rfl`).
  FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι E

/-- The projection isomorphism for a closed subscheme has the canonical restriction map as its
forward map, after identifying the underlying pullback. -/
@[simp]
theorem tensorPushforwardSubschemeIso_hom (E : FiniteLocallyFreeSheaf X) :
    (I.tensorPushforwardSubschemeIso E).hom = I.tensorPushforwardSubschemeHom E.obj ≫
      eqToHom (congrArg (pushforward I.subschemeι).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E).symm) := by
  rw [tensorPushforwardSubschemeIso, FiniteLocallyFreeSheaf.tensorPushforwardUnitIso_hom,
    tensorPushforwardSubschemeHom_def, Category.assoc]

/-- The canonical restriction comparison is invertible for a finite locally free sheaf. -/
instance isIso_tensorPushforwardSubschemeHom (E : FiniteLocallyFreeSheaf X) :
    IsIso (I.tensorPushforwardSubschemeHom E.obj) := by
  have h : IsIso (I.tensorPushforwardSubschemeIso E).hom := inferInstance
  rw [I.tensorPushforwardSubschemeIso_hom] at h
  exact IsIso.of_isIso_comp_right _ (eqToHom (congrArg (pushforward I.subschemeι).obj
    (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E).symm))

/-- If the tensor-quotient map is surjective on global sections of a vector bundle `E`, then
every global section of the pullback to the closed subscheme lifts to a section of `E`. -/
theorem surjective_pullbackSectionsLE_of_surjective_tensorRestriction
    (E : FiniteLocallyFreeSheaf X)
    (hquot : Function.Surjective
      (((ρ_ E.obj).inv ≫ E.obj ◁ I.toPushforwardSubscheme).app ⊤)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) := by
  let N := (pullback I.subschemeι).obj E.obj
  let e : Γ((pushforward I.subschemeι).obj N, ⊤) ≃ Γ(N, I.subschemeι ⁻¹ᵁ (⊤ : X.Opens)) :=
    Equiv.cast (congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
      (pushforward_obj_obj I.subschemeι N ⊤))
  have hcompare :=
    (ConcreteCategory.bijective_of_isIso ((I.tensorPushforwardSubschemeHom E.obj).app ⊤)).surjective
  intro t
  obtain ⟨s, hs⟩ := e.surjective.comp (hcompare.comp hquot) t
  have hunit := congrArg (fun φ ↦ φ.app ⊤ s) (I.tensorPushforwardSubschemeHom_unit E.obj)
  have he : I.subschemeι.pullbackSections E.obj ⊤ s =
      e ((I.tensorPushforwardSubschemeHom E.obj).app ⊤ (((ρ_ E.obj).inv ≫
        E.obj ◁ I.toPushforwardSubscheme).app ⊤ s)) := by
    rw [Scheme.Hom.pullbackSections_apply, ← hunit, Scheme.Modules.Hom.comp_app]
    -- Pushforward evaluates on the inverse-image open by definition, so the cast in `e`
    -- reduces to the identity on those sections.
    rfl
  exact ⟨s, (I.subschemeι.pullbackSectionsLE_top E.obj s).trans (he.trans hs)⟩

/-- If `H¹(X, E ⊗ I) = 0` for a vector bundle `E`, every global section of its pullback to
the closed subscheme cut out by `I` lifts to a global section of `E`. -/
theorem surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    (E : FiniteLocallyFreeSheaf X)
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (E.obj ⊗ I.sheaf) 1)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) :=
  I.surjective_pullbackSectionsLE_of_surjective_tensorRestriction E
    (I.surjective_tensorRestriction_of_subsingleton_cohomology_one E.obj h)

end

open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Let `f : Y ⟶ X` be a closed immersion with ideal `J` such that `E ⊗ J ⟶ E` is a monomorphism. If
every global section of `f^* E` lifts to `E`, then `H¹(X, E ⊗ J) → H¹(X, E)` is injective. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.cohomologyMap_tensorSheafι_one_injective
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f] (E : X.Modules)
    [Mono (f.ker.tensorSheafι E)] (h : Function.Surjective (f.pullbackSections E ⊤)) :
    Function.Injective (cohomologyMap (f.ker.tensorSheafι E) 1) :=
  -- Sections over `⊤` of a pushforward are sections over the preimage of `⊤` by definition.
  (f.exact_tensorSheafι_unit_app E).cohomologyMap_f_one_injective
    fun z ↦ (h z).imp fun s hs ↦ (f.pullbackSections_apply E ⊤ s).symm.trans hs

/-- If `E ⊗ I ⟶ E` is a monomorphism and every global section of the restriction of `E` to `V(I)`
lifts to a global section of `E`, then `H¹(X, E ⊗ I) → H¹(X, E)` is injective. -/
theorem cohomologyMap_tensorSheafι_one_injective (E : X.Modules) [Mono (I.tensorSheafι E)]
    (h : Function.Surjective (I.subschemeι.pullbackSections E ⊤)) :
    Function.Injective (cohomologyMap (I.tensorSheafι E) 1) := by
  have hinj := @Scheme.Hom.cohomologyMap_tensorSheafι_one_injective X _ I.subschemeι _ E
  rw [I.ker_subschemeι] at hinj
  exact hinj h

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (I : X.IdealSheafData)

/-- When all sections restrict to zero, tensoring with the ideal preserves the dimension
of global sections, even without finite-dimensionality. -/
theorem finrank_cohomology_zero_tensor_eq_of_pullbackSectionsLE_eq_zero
    (E : FiniteLocallyFreeSheaf X)
    (hz : ∀ s : Γ(E.obj, ⊤), I.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤
      I.subschemeι.preimage_top.ge s = 0) :
    Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) =
      Module.finrank k (Cohomology E.obj 0) := by
  let j := I.tensorSheafι E.obj
  have hi : Function.Injective (cohomologyMapBaseLinear k X j 0) := by
    simpa only [coe_cohomologyMapBaseLinear] using cohomologyMap_injective j
  refine (LinearEquiv.ofBijective (cohomologyMapBaseLinear k X j 0) ⟨hi, ?_⟩).finrank_eq
  intro x
  let s := cohomologyZeroBaseLinearEquiv k X E.obj x
  have he := hz s
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply,
    ← I.tensorPushforwardSubschemeHom_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app] at he
  have hi := (ConcreteCategory.bijective_of_isIso
    ((I.tensorPushforwardSubschemeHom E.obj).app ⊤)).injective
  -- Pushforward sections over ⊤ are definitionally sections over its inverse image.
  -- Thus hi accepts the equality he directly, without rewriting the dependent section type.
  have hS := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have := hS.mono_f
  obtain ⟨a, ha⟩ := (Scheme.Modules.exact_app_of_mono hS.exact ⊤
    ((ρ_ E.obj).inv.app ⊤ s)).mp (hi (he.trans (map_zero _).symm))
  refine ⟨(cohomologyZeroBaseLinearEquiv k X _).symm a, ?_⟩
  apply (cohomologyZeroBaseLinearEquiv k X E.obj).injective
  rw [cohomologyZeroBaseLinearEquiv_naturality, LinearEquiv.apply_symm_apply]
  dsimp only [j]
  rw [I.tensorSheafι_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  -- The target of the first arrow is E ⊗ 𝟙. Rewriting the functor map alone
  -- would also transport the section a in its dependent source.
  change (E.obj ◁ I.sheafι).app ⊤ a = _ at ha
  rw [ha]
  exact (ρ_ E.obj).modules_inv_hom_id_app_apply ⊤ s

/-- If imposing vanishing along a closed subscheme strictly lowers the dimension
of global sections, some section of the vector bundle restricts nontrivially. -/
theorem exists_pullbackSectionsLE_ne_zero_of_finrank_lt (E : FiniteLocallyFreeSheaf X)
    (h : Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) <
      Module.finrank k (Cohomology E.obj 0)) :
    ∃ s : Γ(E.obj, ⊤), I.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ I.subschemeι.preimage_top.ge s ≠
      0 := by
  by_contra! hz
  exact h.ne (I.finrank_cohomology_zero_tensor_eq_of_pullbackSectionsLE_eq_zero k E hz)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

open MonoidalClosed TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

/-- Tensoring a finite locally free sheaf with an ideal strictly lowers the dimension of
global sections if the ideal support meets the nonvanishing locus of a dual functional. -/
theorem finrank_cohomology_zero_tensorIdeal_lt (k : Type u) [Field k]
    [X.Over (Spec (.of k))] (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]
    [FiniteDimensional k (Cohomology M 0)]
    (I : X.IdealSheafData) (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules)
    (x : X) (hxI : x ∈ I.support) (hxφ : x ∉ φ.imageIdealSheaf.support) :
    Module.finrank k (Cohomology (M ⊗ I.sheaf) 0) < Module.finrank k (Cohomology M 0) := by
  let j := I.tensorSheafι M
  let j₀ := cohomologyMapBaseLinear k X j 0
  have hjinj : Function.Injective j₀ := by
    dsimp only [j₀]
    simpa only [coe_cohomologyMapBaseLinear] using cohomologyMap_injective j
  have hjnot : ¬Function.Surjective j₀ := by
    intro hj
    apply not_surjective_app_tensorIdeal M I φ x hxI hxφ
    intro s
    obtain ⟨a, ha⟩ := hj ((cohomologyZeroBaseLinearEquiv k X M).symm s)
    refine ⟨cohomologyZeroBaseLinearEquiv k X (M ⊗ I.sheaf) a, ?_⟩
    rw [← cohomologyZeroBaseLinearEquiv_naturality, ha]
    exact (cohomologyZeroBaseLinearEquiv k X M).apply_symm_apply s
  have hrange : j₀.range < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    hjnot (LinearMap.range_eq_top.mp h)
  have h := Submodule.finrank_lt_finrank_of_lt hrange
  rwa [finrank_top, LinearMap.finrank_range_of_inj hjinj] at h

end

end AlgebraicGeometry.Scheme.Modules
