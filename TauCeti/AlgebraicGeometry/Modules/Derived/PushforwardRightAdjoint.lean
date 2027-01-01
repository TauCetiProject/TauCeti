/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Bounded
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Coproduct
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Amplitude
import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
import TauCeti.AlgebraicGeometry.Modules.Perfect.Compact
import TauCeti.AlgebraicGeometry.Modules.Perfect.Generator
import TauCeti.CategoryTheory.Triangulated.Compact.BrownRepresentability

/-!
# The right adjoint of total direct image on quasi-coherent complexes

For a quasi-compact quasi-separated morphism `f : X ⟶ Y` with quasi-compact
quasi-separated source, the unbounded total direct image on `D_QCoh` has a right adjoint
`Scheme.Hom.pushforwardRightAdjoint`. Its adjunction is
`Scheme.Hom.pushforwardRightAdjointAdjunction`, and `Scheme.Hom.pushforwardTrace` is its counit.
In particular, these constructions apply to a quasi-compact quasi-separated morphism over a
quasi-compact quasi-separated target, since then the source is also quasi-compact and
quasi-separated.

Existence follows from Brown representability: `D_QCoh(𝒪_X)` has a perfect generator,
perfect objects are compact, and total direct image preserves coproducts. The derived
categories used here have morphisms in the universe of the schemes, so the coproducts needed
by Brown representability exist. No boundedness, finite Tor dimension or Noetherian
hypothesis is imposed.

The trace is characterized by the adjunction: every map `Rf_* L ⟶ K` factors uniquely as
`Rf_* L ⟶ Rf_* a_f K ⟶ K`. Along the identity `a_f` is the identity
(`Scheme.Hom.pushforwardRightAdjointIdIso`), and along a composite `f ≫ g` there is an
identification `a_{f ≫ g} ≅ a_g ⋙ a_f` (`Scheme.Hom.pushforwardRightAdjointCompIso`) under which
the trace of `f ≫ g` is the trace of `f` followed by the trace of `g`
(`Scheme.Hom.pushforwardTrace_comp`); both come from the corresponding identifications of total
direct images by uniqueness of adjoints. The construction concerns the right adjoint `a_f` on
unbounded complexes; for a nonproper morphism it need not agree with the upper shriek functor.

When the target is also quasi-compact, `a_f` lowers the lower bound of cohomology by at most an
integer `N` depending only on `f` (`Scheme.Hom.exists_pushforwardRightAdjoint_isGE`): if the
cohomology sheaves of `K` vanish in degrees `< c`, those of `a_f K` vanish in degrees `< c - N`.
Hence `a_f` sends `D⁺_QCoh(𝒪_Y)` into `D⁺_QCoh(𝒪_X)`
(`Scheme.Hom.pushforwardRightAdjoint_mem_DQCohPlus`). This is adjoint to the uniform bound
`Scheme.Hom.exists_totalDirectImage_isLE` for the cohomological amplitude of `Rf_*`, through the
orthogonality of the two halves of the standard t-structure on `D_QCoh`.

Along the spectrum `f = Spec φ` of a ring map `φ : R ⟶ S`, `a_f` is `RHom_R(S, -)`, the right
derived functor of coextension of scalars: `a_f(K~) ≅ RHom_R(S, K)~`
(`TauCeti.AlgebraicGeometry.Coherent.pushforwardRightAdjointSpecMapIso`, in
`TauCeti.AlgebraicGeometry.Modules.Derived.PushforwardRightAdjoint.Affine`).

Global duality upgrades the adjunction to an isomorphism of derived Hom complexes
`RHom_X(L, a_f K) ≅ RHom_Y(Rf_* L, K)` in `D(R)`, for any ring `R` over which `f_*` is linear
(`AlgebraicGeometry.Scheme.Hom.globalDuality`, in
`TauCeti.AlgebraicGeometry.Modules.Derived.PushforwardRightAdjoint.GlobalDuality`).

## References

* [Stacks Project, Lemma 48.3.1](https://stacks.math.columbia.edu/tag/0A9E).
* [Stacks Project, Lemma 48.3.5](https://stacks.math.columbia.edu/tag/0A9I), the uniform
  lower bound.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti TauCeti.AlgebraicGeometry.Coherent

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{u} X.Modules]
  [HasDerivedCategory.{u} Y.Modules] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- Total direct image on quasi-coherent complexes has a right adjoint when the source
scheme is quasi-compact and quasi-separated. -/
instance isLeftAdjoint_totalDirectImageDQCoh [CompactSpace X] [QuasiSeparatedSpace X] :
    f.totalDirectImageDQCoh.IsLeftAdjoint := by
  obtain ⟨G, hG, hgen⟩ :=
    Scheme.Modules.exists_isPerfect_isZero_of_forall_shift_hom_eq_zero X
  let G' : (DQCoh X).FullSubcategory := ⟨G, DQCoh.of_isPerfect hG⟩
  have : ObjectProperty.EssentiallySmall.{u} (.singleton G') :=
    ⟨_, inferInstance, ObjectProperty.le_isoClosure _⟩
  apply Functor.isLeftAdjoint_of_preservesCoproducts.{u} (P := .singleton G')
    f.totalDirectImageDQCoh
  · simpa only [ObjectProperty.singleton_le_iff] using
      Scheme.Modules.isCompactForCoproducts_of_isPerfect hG
  · exact ObjectProperty.FullSubcategory.rightOrthogonal_shiftClosure_singleton_eq_isZero G' hgen

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- The right adjoint `a_f : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` of unbounded total direct image.
It exists for every quasi-compact quasi-separated morphism with quasi-compact
quasi-separated source. -/
def pushforwardRightAdjoint : (DQCoh Y).FullSubcategory ⥤ (DQCoh X).FullSubcategory :=
  f.totalDirectImageDQCoh.rightAdjoint

/-- The adjunction `Rf_* ⊣ a_f` on unbounded derived categories of quasi-coherent complexes. -/
def pushforwardRightAdjointAdjunction :
    f.totalDirectImageDQCoh ⊣ f.pushforwardRightAdjoint :=
  Adjunction.ofIsLeftAdjoint f.totalDirectImageDQCoh

instance : f.pushforwardRightAdjoint.IsRightAdjoint :=
  f.pushforwardRightAdjointAdjunction.isRightAdjoint

instance : f.pushforwardRightAdjoint.CommShift ℤ :=
  f.pushforwardRightAdjointAdjunction.rightAdjointCommShift ℤ

instance : f.pushforwardRightAdjointAdjunction.CommShift ℤ :=
  f.pushforwardRightAdjointAdjunction.commShift_of_leftAdjoint ℤ

instance : f.pushforwardRightAdjoint.IsTriangulated :=
  f.pushforwardRightAdjointAdjunction.isTriangulated_rightAdjoint

/-- The trace `Rf_* a_f ⟶ id`, namely the counit of `Rf_* ⊣ a_f`. -/
def pushforwardTrace : f.pushforwardRightAdjoint ⋙ f.totalDirectImageDQCoh ⟶
    𝟭 (DQCoh Y).FullSubcategory :=
  f.pushforwardRightAdjointAdjunction.counit

/-- The counit of `Rf_* ⊣ a_f` is the trace. -/
@[simp]
theorem pushforwardRightAdjointAdjunction_counit :
    f.pushforwardRightAdjointAdjunction.counit = f.pushforwardTrace := by
  rfl

/-- Under `Rf_* ⊣ a_f`, the inverse Hom equivalence sends a morphism to its total direct
image followed by the trace. -/
@[simp]
theorem pushforwardRightAdjointAdjunction_homEquiv_symm_apply
    (L : (DQCoh X).FullSubcategory) (K : (DQCoh Y).FullSubcategory)
    (a : L ⟶ f.pushforwardRightAdjoint.obj K) :
    (f.pushforwardRightAdjointAdjunction.homEquiv L K).symm a =
      f.totalDirectImageDQCoh.map a ≫ f.pushforwardTrace.app K :=
  f.pushforwardRightAdjointAdjunction.homEquiv_counit L K a

/-- The universal property of the trace: every map `Rf_* L ⟶ K` has a unique factorization
through `Rf_* a_f K` obtained by applying `Rf_*` to a map `L ⟶ a_f K`. -/
theorem existsUnique_pushforwardTrace_factorization
    (L : (DQCoh X).FullSubcategory) (K : (DQCoh Y).FullSubcategory)
    (a : f.totalDirectImageDQCoh.obj L ⟶ K) :
    ∃! b : L ⟶ f.pushforwardRightAdjoint.obj K,
      f.totalDirectImageDQCoh.map b ≫ f.pushforwardTrace.app K = a := by
  simpa only [pushforwardRightAdjointAdjunction_homEquiv_symm_apply] using
    (f.pushforwardRightAdjointAdjunction.homEquiv L K).symm.bijective.existsUnique a

variable (X) in
/-- The right adjoint of total direct image along the identity is canonically the identity. -/
def pushforwardRightAdjointIdIso :
    pushforwardRightAdjoint (𝟙 X) ≅ 𝟭 (DQCoh X).FullSubcategory :=
  (pushforwardRightAdjointAdjunction (𝟙 X)).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (totalDirectImageDQCohIdIso X).symm)

variable (X) in
/-- Under the identity comparisons for total direct image and its right adjoint, the trace
is the identity. -/
@[reassoc]
theorem pushforwardTrace_id (K : (DQCoh X).FullSubcategory) :
    (totalDirectImageDQCoh (𝟙 X)).map ((pushforwardRightAdjointIdIso X).hom.app K) ≫
      (totalDirectImageDQCohIdIso X).hom.app K = (pushforwardTrace (𝟙 X)).app K := by
  simpa only [pushforwardRightAdjointIdIso, pushforwardRightAdjointAdjunction_counit,
    Adjunction.ofNatIsoLeft_counit, Functor.whiskerLeft_app, NatTrans.comp_app,
    Iso.symm_inv, Adjunction.id_counit, NatTrans.id_app, Category.comp_id, Functor.id_obj] using
    Adjunction.rightAdjointUniq_hom_app_counit (pushforwardRightAdjointAdjunction (𝟙 X))
      (Adjunction.id.ofNatIsoLeft (totalDirectImageDQCohIdIso X).symm) K

section Comp

variable {Z : Scheme.{u}} [HasDerivedCategory.{u} Z.Modules] (g : Y ⟶ Z) [QuasiCompact g]
  [QuasiSeparated g] [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- **The right adjoint of total direct image along a composite.** For quasi-compact
quasi-separated morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` between quasi-compact quasi-separated schemes
`X` and `Y`, `a_{f ≫ g} ≅ a_g ⋙ a_f`. It is the identification of right adjoints induced by
`R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` (`Scheme.Hom.totalDirectImageDQCohCompIso`). -/
def pushforwardRightAdjointCompIso :
    (f ≫ g).pushforwardRightAdjoint ≅ g.pushforwardRightAdjoint ⋙ f.pushforwardRightAdjoint :=
  (f ≫ g).pushforwardRightAdjointAdjunction.rightAdjointUniq
    ((f.pushforwardRightAdjointAdjunction.comp g.pushforwardRightAdjointAdjunction).ofNatIsoLeft
      (totalDirectImageDQCohCompIso f g).symm)

/-- **The trace along a composite.** Under `a_{f ≫ g} ≅ a_g ⋙ a_f` and
`R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`, the trace `R(f ≫ g)_* a_{f ≫ g} K ⟶ K` is `Rg_*` of the trace of `f` at
`a_g K`, followed by the trace of `g` at `K`. -/
@[reassoc]
theorem pushforwardTrace_comp (K : (DQCoh Z).FullSubcategory) :
    (f ≫ g).totalDirectImageDQCoh.map ((pushforwardRightAdjointCompIso f g).hom.app K) ≫
        (totalDirectImageDQCohCompIso f g).hom.app _ ≫
        g.totalDirectImageDQCoh.map (f.pushforwardTrace.app (g.pushforwardRightAdjoint.obj K)) ≫
        g.pushforwardTrace.app K =
      (f ≫ g).pushforwardTrace.app K := by
  simpa [pushforwardRightAdjointCompIso] using Adjunction.rightAdjointUniq_hom_app_counit
    (f ≫ g).pushforwardRightAdjointAdjunction
    ((f.pushforwardRightAdjointAdjunction.comp g.pushforwardRightAdjointAdjunction).ofNatIsoLeft
      (totalDirectImageDQCohCompIso f g).symm) K

end Comp

/-- **A uniform lower bound for the right adjoint of total direct image.** If the target is also
quasi-compact, there is `N : ℕ`, depending only on `f`, such that for every `K` in `D_QCoh(𝒪_Y)`
whose cohomology sheaves vanish in degrees `< c`, the cohomology sheaves of `a_f K` vanish in
degrees `< c - N`. No boundedness or finite Tor dimension is assumed
([Stacks, Lemma 48.3.5](https://stacks.math.columbia.edu/tag/0A9I)). -/
theorem exists_pushforwardRightAdjoint_isGE [CompactSpace Y] :
    ∃ N : ℕ, ∀ (K : (DQCoh Y).FullSubcategory) (c : ℤ), K.obj.IsGE c →
      (f.pushforwardRightAdjoint.obj K).obj.IsGE (c - N) := by
  obtain ⟨N, hN⟩ := f.exists_totalDirectImage_isLE
  refine ⟨N, fun K c hK ↦ ?_⟩
  have hK' : (DQCoh.tStructure Y).IsGE K c :=
    (ObjectProperty.tStructure_isGE_iff _ _ _ _).2 hK
  refine (ObjectProperty.tStructure_isGE_iff _ _ _ _).1
    ((f.pushforwardRightAdjointAdjunction.forall_isLE_obj_iff_forall_isGE_obj
      (DQCoh.tStructure X) (DQCoh.tStructure Y)
      (a := c - N - 1) (b := c - 1) (by lia) (by lia)).1 ?_ K hK')
  intro L hL
  rw [ObjectProperty.tStructure_isLE_iff] at hL ⊢
  have := hN L.property (c - N - 1) hL
  exact TStructure.t.isLE_of_le (f.totalDirectImage.obj L.obj) (c - N - 1 + N) _ (by lia)

/-- If the target is also quasi-compact, the right adjoint of total direct image sends complexes
with quasi-coherent cohomology bounded below to complexes with quasi-coherent cohomology bounded
below: `a_f` maps `D⁺_QCoh(𝒪_Y)` into `D⁺_QCoh(𝒪_X)`
([Stacks, Lemma 48.3.5](https://stacks.math.columbia.edu/tag/0A9I)). -/
theorem pushforwardRightAdjoint_mem_DQCohPlus [CompactSpace Y] {K : (DQCoh Y).FullSubcategory}
    (hK : DQCohPlus Y K.obj) : DQCohPlus X (f.pushforwardRightAdjoint.obj K).obj := by
  obtain ⟨-, c, hc⟩ := DQCohPlus.mem_iff.1 hK
  obtain ⟨N, hN⟩ := f.exists_pushforwardRightAdjoint_isGE
  exact DQCohPlus.mem_iff.2 ⟨(f.pushforwardRightAdjoint.obj K).property, c - N, hN K c hc⟩

end AlgebraicGeometry.Scheme.Hom
