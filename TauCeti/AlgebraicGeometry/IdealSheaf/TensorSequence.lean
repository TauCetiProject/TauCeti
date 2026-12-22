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
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct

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
`H¹(X, E ⊗ I) = 0`.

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

/-- The inclusion `E ⊗ I ⟶ E ⊗ 𝒪_X ≅ E` of the tensor product of a sheaf of modules `E` with the
ideal sheaf `I`. -/
def tensorSheafι (E : X.Modules) : E ⊗ I.sheaf ⟶ E :=
  E ◁ I.sheafι ≫ (ρ_ E).hom

/-- For a finite locally free sheaf `E`, the inclusion `E ⊗ I ⟶ E` is a monomorphism. -/
instance mono_tensorSheafι (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType] :
    Mono (I.tensorSheafι E) := by
  have : Mono (E ◁ I.sheafι) := (I.shortExact_tensor_toPushforwardSubscheme E).mono_f
  exact inferInstanceAs (Mono (E ◁ I.sheafι ≫ (ρ_ E).hom))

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
  have hε : I.toPushforwardSubscheme = ε (pushforward I.subschemeι) :=
    I.toPushforwardSubscheme_def.trans (pushforward_ε I.subschemeι).symm
  simp only [hε, tensorPushforwardSubschemeHom, Scheme.Hom.tensorPushforwardHom_def, Category.assoc]
  let u : M ⟶ (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj M) :=
    (pullbackPushforwardAdjunction I.subschemeι).unit.app M
  have h := whisker_exchange_assoc u (ε (pushforward I.subschemeι))
    (μ (pushforward I.subschemeι) ((pullback I.subschemeι).obj M)
        (𝟙_ I.subscheme.Modules) ≫
      (pushforward I.subschemeι).map (ρ_ ((pullback I.subschemeι).obj M)).hom)
  refine (congrArg ((ρ_ M).inv ≫ ·) h).trans ?_
  rw [← Functor.LaxMonoidal.right_unitality (pushforward I.subschemeι)
      ((pullback I.subschemeι).obj M),
    rightUnitor_naturality u, Iso.inv_hom_id_assoc]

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
  let j : M ⊗ I.sheaf ⟶ M := M ◁ I.sheafι ≫ (ρ_ M).hom
  have : Mono j := inferInstanceAs (Mono (I.tensorSheafι M))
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
