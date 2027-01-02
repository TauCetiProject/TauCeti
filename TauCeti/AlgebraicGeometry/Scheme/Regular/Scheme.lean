/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.RegularLocalRing.Normal
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.Topology.KrullDimension.Basic

/-!
# Regular schemes

A scheme is regular if it is locally Noetherian and every local ring is regular. We use the
stalkwise characterization in Stacks, Lemma 28.9.2 (02IT). Regularity is preserved under open
immersions and smooth morphisms and can be checked on affine neighbourhoods of each point.
It is also equivalent to regularity of every affine-open section ring. The spectrum of a
ring is regular exactly when the ring is regular, and regular schemes are normal. Normality
only needs the local rings to be regular: regular local rings are integrally closed domains.
Conversely, in dimension at most one a locally Noetherian normal scheme is regular, since its
local rings are fields or discrete valuation rings.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsRegular`: regularity of a scheme.
* `TauCeti.AlgebraicGeometry.isRegular_iff_forall_stalk`: the stalkwise characterization.
* `TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion`: open subschemes are regular.
* `TauCeti.AlgebraicGeometry.IsRegular.of_smooth`: schemes smooth over a regular scheme are regular.
* `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isIso_morphismRestrict`: over an
  open where a morphism is an isomorphism, it identifies the regularity of local rings.
* `TauCeti.AlgebraicGeometry.IsRegular.of_isIso_morphismRestrict`: a scheme covered by a regular
  open subscheme and by an open isomorphic to an open with regular local rings is regular.
* `TauCeti.AlgebraicGeometry.isRegular_iff_openCover`: regularity is local on an open cover.
* `TauCeti.AlgebraicGeometry.IsRegular.openCover`: cover components are regular.
* `TauCeti.AlgebraicGeometry.isRegular_iff_forall_exists_affineOpens`:
  the affine-neighbourhood criterion.
* `TauCeti.AlgebraicGeometry.isRegular_iff_forall_affineOpens`: the affine-open criterion.
* `TauCeti.AlgebraicGeometry.IsRegular.component_regular`: regular affine-open section rings.
* `TauCeti.AlgebraicGeometry.isRegular_Spec_iff`: regularity of an affine scheme.
* `TauCeti.AlgebraicGeometry.IsNormalScheme.of_isRegularLocalRing_stalk`: a scheme whose local rings
  are regular is normal, without a Noetherian hypothesis.
* `TauCeti.AlgebraicGeometry.IsRegular.isNormal`: regular schemes are normal.
* `TauCeti.AlgebraicGeometry.isPrincipalIdealRing_stalk_of_topologicalKrullDim_le_one`: the local
  rings of a locally Noetherian normal scheme of dimension at most one are principal ideal rings.
* `TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one`: a locally
  Noetherian normal scheme of dimension at most one is regular.
* `TauCeti.AlgebraicGeometry.Scheme.valuationRing_stalk_of_isRegular`: the local rings of a regular
  scheme of dimension at most one are valuation rings.
* `TauCeti.AlgebraicGeometry.IsRegular.of_isLocallyArtinian`: a reduced locally Artinian scheme is
  regular.


## References

* [Stacks Project, Lemma 28.9.2](https://stacks.math.columbia.edu/tag/02IT).
* [Stacks Project, Lemma 28.9.3](https://stacks.math.columbia.edu/tag/02IU).
* [Stacks Project, Lemma 28.9.4](https://stacks.math.columbia.edu/tag/0569).
* [Stacks Project, Definition 28.9.1](https://stacks.math.columbia.edu/tag/02IS).
* [Stacks Project, Lemma 35.18.4](https://stacks.math.columbia.edu/tag/036D).
* [Stacks Project, Lemma 10.119.7](https://stacks.math.columbia.edu/tag/00PD).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A regular scheme is locally Noetherian and has regular local rings.
This is condition (2) in Stacks, Lemma 28.9.2 (02IT). -/
@[stacks 02IT "condition (2)"]
class IsRegular (X : Scheme.{u}) : Prop extends IsLocallyNoetherian X where
  isRegularLocalRing_stalk : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

attribute [instance] IsRegular.isRegularLocalRing_stalk

variable {X : Scheme.{u}}

/-- A scheme is regular iff it is locally Noetherian and every stalk is a regular local ring. -/
@[simp] theorem isRegular_iff_forall_stalk :
    IsRegular X ↔ IsLocallyNoetherian X ∧
      ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
  ⟨fun _ ↦ ⟨inferInstance, fun _ ↦ inferInstance⟩, fun ⟨_, hStalk⟩ ↦ ⟨hStalk⟩⟩

/-- The source of an open immersion into a regular scheme is regular. -/
theorem IsRegular.of_isOpenImmersion {Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [IsRegular Y] : IsRegular X := by
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion f
  exact ⟨fun x ↦ (isRegularLocalRing_stalk_iff_of_isOpenImmersion f x).mp inferInstance⟩

/-- The source of a smooth morphism into a regular scheme is regular.
This is the preservation direction of Stacks, Lemma 35.18.4 (036D). -/
@[stacks 036D "preservation under smooth morphisms"]
theorem IsRegular.of_smooth {target : Scheme.{u}} (morphism : X ⟶ target) [Smooth morphism]
    [IsRegular target] : IsRegular X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian morphism
  exact ⟨isRegularLocalRing_stalk_of_smooth morphism⟩

/-- If `f' : Y' ⟶ B` restricts to an isomorphism over an open `V` containing `f' p`, the local
ring of `Y'` at `p` is regular exactly when the local ring of `B` at `f' p` is. -/
theorem isRegularLocalRing_stalk_iff_of_isIso_morphismRestrict {Y' B : Scheme.{u}} (f' : Y' ⟶ B)
    (V : B.Opens) [IsIso (f' ∣_ V)] {p : Y'} (hp : f' p ∈ V) :
    IsRegularLocalRing (Y'.presheaf.stalk p) ↔ IsRegularLocalRing (B.presheaf.stalk (f' p)) := by
  -- Over `V`, the local ring of `Y'` at `p` is that of `f' ⁻¹ᵁ V ≅ V`, hence that of `B` at `f' p`.
  let p' : (f' ⁻¹ᵁ V).toScheme := ⟨p, hp⟩
  have e : V.ι ((f' ∣_ V) p') = f' p := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  rw [← e, isRegularLocalRing_stalk_iff_of_isOpenImmersion V.ι,
    isRegularLocalRing_stalk_iff_of_isOpenImmersion (f' ∣_ V)]
  -- `(f' ⁻¹ᵁ V).ι p'` is `p` by `Scheme.Opens.ι_apply`, which holds by `rfl`.
  exact isRegularLocalRing_stalk_iff_of_isOpenImmersion (f' ⁻¹ᵁ V).ι p'

/-- A scheme `Y'` covered by an open immersion `ι` from a regular scheme and by the inverse image of
an open `V` over which `f' : Y' ⟶ B` is an isomorphism is regular as soon as `B` has regular local
rings at the points of `V` and `Y'` is locally Noetherian. -/
theorem IsRegular.of_isIso_morphismRestrict {Y Y' B : Scheme.{u}} [IsRegular Y]
    [IsLocallyNoetherian Y'] (ι : Y ⟶ Y') [IsOpenImmersion ι] (f' : Y' ⟶ B) (V : B.Opens)
    [IsIso (f' ∣_ V)] (hcov : ι.opensRange ⊔ f' ⁻¹ᵁ V = ⊤)
    (hV : ∀ b ∈ V, IsRegularLocalRing (B.presheaf.stalk b)) : IsRegular Y' := by
  refine ⟨fun p ↦ ?_⟩
  rcases TopologicalSpace.Opens.mem_sup.mp (hcov.ge (by trivial : p ∈ (⊤ : Y'.Opens))) with
    ⟨y, rfl⟩ | hp
  · exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion ι y).mpr inferInstance
  · exact (isRegularLocalRing_stalk_iff_of_isIso_morphismRestrict f' V hp).mpr (hV _ hp)

/-- Every open subscheme of a regular scheme is regular. -/
instance IsRegular.opens [IsRegular X] (U : X.Opens) : IsRegular U :=
  .of_isOpenImmersion U.ι

/-- A scheme is regular if and only if all members of an open cover are regular. -/
theorem isRegular_iff_openCover (𝒰 : X.OpenCover) :
    IsRegular X ↔ ∀ i, IsRegular (𝒰.X i) := by
  refine ⟨fun _ i ↦ .of_isOpenImmersion (𝒰.f i), fun h ↦ ?_⟩
  have : IsLocallyNoetherian X :=
    (isLocallyNoetherian_iff_openCover 𝒰).mpr fun i ↦ (h i).toIsLocallyNoetherian
  refine ⟨fun point ↦ ?_⟩
  obtain ⟨source, hSource⟩ := 𝒰.covers point
  have hSourceRegular :=
    (isRegularLocalRing_stalk_iff_of_isOpenImmersion (𝒰.f (𝒰.idx point)) source).mpr
      ((h (𝒰.idx point)).isRegularLocalRing_stalk source)
  exact hSource ▸ hSourceRegular

/-- The components of an open cover of a regular scheme are regular. -/
instance IsRegular.openCover [IsRegular X] (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    IsRegular (𝒰.X i) :=
  .of_isOpenImmersion (𝒰.f i)

/-- The spectrum of a regular ring is regular. -/
instance isRegular_Spec (R : CommRingCat.{u}) [IsRegularRing R] : IsRegular (Spec R) where
  isRegularLocalRing_stalk _ := inferInstance

/-- A scheme is regular exactly when each point has an affine open neighbourhood with a
regular ring of sections. This is Stacks, Definition 28.9.1 (02IS). -/
@[stacks 02IS]
theorem isRegular_iff_forall_exists_affineOpens :
    IsRegular X ↔ ∀ point : X, ∃ openSet : X.affineOpens,
      point ∈ (openSet : X.Opens) ∧ IsRegularRing Γ(X, openSet) := by
  refine ⟨fun _ point ↦ ?_, fun hRegular ↦ ?_⟩
  · obtain ⟨openSet, hAffine, hMem, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top point)
    have := IsLocallyNoetherian.component_noetherian ⟨openSet, hAffine⟩
    exact ⟨⟨openSet, hAffine⟩, hMem,
      (isRegularRing_iff_isRegularLocalRing_stalk hAffine).mpr fun _ _ ↦ inferInstance⟩
  · choose openSet hMem hRing using hRegular
    have hCover : (⨆ point, (openSet point : X.Opens)) = ⊤ := by
      ext point
      exact ⟨fun _ ↦ trivial, fun _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨point, hMem point⟩⟩
    have hNoeth : ∀ point, IsNoetherianRing Γ(X, openSet point) := fun point ↦ by
      have : IsRegularRing Γ(X, openSet point) := hRing point
      infer_instance
    have : IsLocallyNoetherian X := isLocallyNoetherian_of_affine_cover hCover hNoeth
    refine ⟨fun point ↦ ?_⟩
    have : IsRegularRing Γ(X, openSet point) := hRing point
    exact isRegularLocalRing_stalk_of_isRegularRing (openSet point).property (hMem point)

/-- A scheme is regular exactly when its affine-open section rings are regular. -/
@[stacks 02IU]
theorem isRegular_iff_forall_affineOpens :
    IsRegular X ↔ ∀ U : X.affineOpens, IsRegularRing Γ(X, U) := by
  refine ⟨fun _ U ↦ ?_, fun hRegular ↦ ?_⟩
  · have := IsLocallyNoetherian.component_noetherian U
    exact (isRegularRing_iff_isRegularLocalRing_stalk U.property).mpr fun _ _ ↦ inferInstance
  · apply isRegular_iff_forall_exists_affineOpens.mpr
    intro point
    obtain ⟨openSet, hAffine, hMem, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top point)
    exact ⟨⟨openSet, hAffine⟩, hMem, hRegular ⟨openSet, hAffine⟩⟩

/-- The section ring of an affine open in a regular scheme is regular. -/
instance IsRegular.component_regular [IsRegular X] (U : X.affineOpens) :
    IsRegularRing Γ(X, U) :=
  (isRegular_iff_forall_affineOpens.mp inferInstance) U

/-- The spectrum of a ring is regular exactly when the ring is regular.
This is the affine case of Stacks, Lemma 28.9.3 (02IU). -/
@[simp 1100, stacks 02IU "affine case"]
theorem isRegular_Spec_iff (R : CommRingCat.{u}) :
    IsRegular (Spec R) ↔ IsRegularRing R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hNoeth : IsNoetherianRing R := isLocallyNoetherian_Spec.mp h.toIsLocallyNoetherian
  exact (@isRegularRing_iff_isRegularLocalRing_stalk_Spec R hNoeth).mpr
    h.isRegularLocalRing_stalk

/-- **A scheme with regular local rings is normal**: regular local rings are integrally closed
domains. No Noetherian hypothesis on the scheme is needed. -/
theorem IsNormalScheme.of_isRegularLocalRing_stalk
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] : IsNormalScheme X :=
  isNormalScheme_iff_forall_stalk.mpr fun _ ↦ ⟨inferInstance, inferInstance⟩

/-- A regular scheme is normal. Stacks, Lemma 28.9.4 (0569). -/
@[stacks 0569]
instance IsRegular.isNormal [IsRegular X] : IsNormalScheme X :=
  .of_isRegularLocalRing_stalk

/-- The local rings of a locally Noetherian normal scheme of dimension at most one are principal
ideal rings: each is a Noetherian integrally closed local domain of dimension at most one, hence a
field or a discrete valuation ring. Stacks, Lemma 10.119.7 (00PD). -/
@[stacks 00PD "dimension at most one"]
theorem isPrincipalIdealRing_stalk_of_topologicalKrullDim_le_one [IsLocallyNoetherian X]
    [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1) (x : X) :
    IsPrincipalIdealRing (X.presheaf.stalk x) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact (coheight_le_topologicalKrullDim x).trans hX
  by_cases hx : IsField (X.presheaf.stalk x)
  · exact hx.isPrincipalIdealRing
  · exact (IsDiscreteValuationRing.of_krullDimLE_one hx).toIsPrincipalIdealRing

/-- A locally Noetherian normal scheme of dimension at most one is regular, since its local rings
are principal ideal domains. -/
@[stacks 00PD "dimension at most one"]
theorem IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one [IsLocallyNoetherian X]
    [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1) : IsRegular X := by
  refine ⟨fun x ↦ ?_⟩
  have := isPrincipalIdealRing_stalk_of_topologicalKrullDim_le_one hX x
  infer_instance

/-- The local rings of a regular scheme of dimension at most one, irreducible or not, are valuation
rings. -/
theorem Scheme.valuationRing_stalk_of_isRegular [IsRegular X] (hX : topologicalKrullDim X ≤ 1)
    (x : X) : ValuationRing (X.presheaf.stalk x) :=
  have := isPrincipalIdealRing_stalk_of_topologicalKrullDim_le_one hX x
  inferInstance

/-- A reduced locally Artinian scheme is regular: its local rings are reduced of dimension zero,
hence fields. For instance, the reduction of a scheme finite over a field is regular. -/
instance IsRegular.of_isLocallyArtinian [IsLocallyArtinian X] [IsReduced X] : IsRegular X := by
  refine ⟨fun x ↦ ?_⟩
  -- Points of the discrete space `X` have no proper generizations, so their local rings have
  -- dimension zero.
  have hx : Order.coheight x = 0 := Order.coheight_eq_zero.mpr fun _ hy ↦
    (Scheme.le_iff_specializes.mp hy).eq.le
  have : Ring.KrullDimLE 0 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hx]
    simp
  let := (Ring.KrullDimLE.isField_of_isReduced (R := X.presheaf.stalk x)).toField
  infer_instance

end TauCeti.AlgebraicGeometry
