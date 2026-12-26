/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.RingTheory.Regular.Pair

/-!
# Vector bundles on the union of two basic opens

Let `R` be a commutative ring, `f, g ∈ R` and `U = D(f) ∪ D(g) ⊆ Spec R`, with inclusion `j`. This
file collects what is needed to decide whether vector bundles on `U` extend to `Spec R`. No
finiteness of `R` is assumed.

* If `f, g` is weakly regular on the global sections of a quasi-coherent sheaf `F` on `Spec R`, then
  `F ⟶ j_* (F|_U)` is an isomorphism
  (`AlgebraicGeometry.Scheme.Modules.isIso_restrictAdjunction_unit_app_of_isWeaklyRegular`).
* For a vector bundle `E` on `U`, the module `M = Γ(U, E)` becomes finite projective after inverting
  `f` or `g`
  (`AlgebraicGeometry.Scheme.Modules.finite_projective_tmul_moduleSpecΓ_pushforward`). If `f` is a
  non-zero-divisor, the sequence `f, g` is weakly regular on `M`
  (`AlgebraicGeometry.Scheme.Modules.isWeaklyRegular_moduleSpecΓ_pushforward`).
* The sheaf `j_* E` is a vector bundle if and only if `M` is finite projective
  (`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pushforward_ι_iff`).

The regularity of `f, g` on `M` is a case of a statement for an open cover of a scheme by two opens
(`AlgebraicGeometry.Scheme.Modules.isWeaklyRegular_sections_of_sup_eq_top`).

## References

* [Stacks Project, Lemma 31.5.11](https://stacks.math.columbia.edu/tag/0E9I)
-/

public section

open CategoryTheory Opposite RingTheory.Sequence TensorProduct TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `F` be a quasi-coherent sheaf on `Spec R` and `f, g` a weakly regular sequence on `Γ(F)`. If
an open `W` contains `D(f)` and `D(g)`, then restriction of sections of `F` from `Spec R` to `W` is
an isomorphism. -/
theorem isIso_presheaf_map_leTop_of_isWeaklyRegular {R : CommRingCat.{u}} (F : (Spec R).Modules)
    [F.IsQuasicoherent] {f g : R} (hF : IsWeaklyRegular (moduleSpecΓFunctor.obj F) [f, g])
    {W : (Spec R).Opens} (hf : PrimeSpectrum.basicOpen f ≤ W) (hg : PrimeSpectrum.basicOpen g ≤ W) :
    IsIso ((modulesSpecToSheaf.obj F).presheaf.map W.leTop.op) := by
  let M := moduleSpecΓFunctor.obj F
  have := isIso_fromTildeΓ_of_isQuasicoherent F
  let e := (modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _).mapIso (asIso F.fromTildeΓ)
  have : IsIso (tilde.toOpen M W) := (ConcreteCategory.isIso_iff_bijective _).2
    (tilde_toOpen_bijective_of_isWeaklyRegular M hF hf hg)
  have hr : IsIso ((modulesSpecToSheaf.obj (tilde M)).presheaf.map W.leTop.op) :=
    IsIso.of_isIso_fac_left (f := tilde.toOpen M ⊤) (h := tilde.toOpen M W)
      (tilde.toOpen_res M ⊤ W W.leTop)
  exact (NatIso.isIso_map_iff e _).1 hr

/-- Let `F` be a quasi-coherent sheaf on `Spec R`, let `f, g` be a weakly regular sequence on
`Γ(F)`, and let `j : Y ⟶ Spec R` be a quasi-compact open immersion whose image contains `D(f)` and
`D(g)`. Then `F ⟶ j_* (F|_Y)` is an isomorphism. -/
theorem isIso_restrictAdjunction_unit_app_of_isWeaklyRegular {R : CommRingCat.{u}}
    (F : (Spec R).Modules) [F.IsQuasicoherent] {Y : Scheme.{u}} (j : Y ⟶ Spec R)
    [IsOpenImmersion j] [QuasiCompact j] {f g : R}
    (hF : IsWeaklyRegular (moduleSpecΓFunctor.obj F) [f, g])
    (hf : PrimeSpectrum.basicOpen f ≤ j.opensRange)
    (hg : PrimeSpectrum.basicOpen g ≤ j.opensRange) :
    IsIso ((restrictAdjunction j).unit.app F) := by
  have : (F.restrict j).IsQuasicoherent := isQuasicoherent_restrictFunctor _ _
  have : ((pushforward j).obj (F.restrict j)).IsQuasicoherent :=
    isQuasicoherent_pushforward _ _
  have : ((restrictFunctor j ⋙ pushforward j).obj F).IsQuasicoherent := this
  have hW : j.opensRange ≤ j ''ᵁ j ⁻¹ᵁ (⊤ : (Spec R).Opens) :=
    (Scheme.Hom.image_top_eq_opensRange j).ge
  have h := (ConcreteCategory.isIso_iff_bijective _).1 <|
    F.isIso_presheaf_map_leTop_of_isWeaklyRegular hF (hf.trans hW) (hg.trans hW)
  let φ : F ⟶ (pushforward j).obj (F.restrict j) := (restrictAdjunction j).unit.app F
  -- On global sections, the unit is the restriction from `Spec R` to `Y`.
  have hφ : Function.Bijective (moduleSpecΓFunctor.map φ) := h
  have : IsIso (moduleSpecΓFunctor.map φ) := (ConcreteCategory.isIso_iff_bijective _).2 hφ
  exact isIso_of_isIso_moduleSpecΓFunctor_map φ

/-- If the pullback of `M~` along `Spec S ⟶ Spec R` is a vector bundle, then `S ⊗ M` is a finite
projective `S`-module. -/
theorem finite_projective_tmul_of_isFiniteLocallyFree_pullback {R S : CommRingCat.{u}}
    [inst : Algebra R S] (φ : R ⟶ S) (hφ : φ.hom.toAlgebra = inst) (M : ModuleCat.{u} R)
    (h : isFiniteLocallyFree (Spec S) ((pullback (Spec.map φ)).obj (tilde M))) :
    Module.Finite S (S ⊗[R] M) ∧ Module.Projective S (S ⊗[R] M) := by
  subst hφ
  exact (isFiniteLocallyFree_tilde_iff ((ModuleCat.extendScalars φ.hom).obj M)).mp
    ((isFiniteLocallyFree (Spec S)).prop_of_iso ((tildeFunctorCompPullbackIso φ).app M) h)

/-- The inclusion of `D(f) ∪ D(g)` in `Spec R` is quasi-compact. -/
theorem quasiCompact_ι_of_basicOpen_sup_eq {R : CommRingCat.{u}} {U : (Spec R).Opens} {f g : R}
    (hU : PrimeSpectrum.basicOpen f ⊔ PrimeSpectrum.basicOpen g = U) : QuasiCompact U.ι := by
  have hc : IsCompact (U : Set (Spec R)) := by
    rw [← hU]
    exact (PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _)
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc
  infer_instance

/-- Let `U, V` be an open cover of a scheme `X`, and let `f` and `g` be functions on `X` that are
units on `U` and on `V` respectively. If `f` is regular on the sections over `V` of an `𝒪_X`-module
`M`, then `f, g` is weakly regular on the global sections of `M`. -/
theorem isWeaklyRegular_sections_of_sup_eq_top {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) {f g : Γ(X, ⊤)} (hfU : IsUnit (X.presheaf.map U.leTop.op f))
    (hgV : IsUnit (X.presheaf.map V.leTop.op g))
    (hf : IsSMulRegular Γ(M, V) (X.presheaf.map V.leTop.op f)) :
    IsWeaklyRegular Γ(M, ⊤) [f, g] := by
  -- The function `f` is a unit on `U ∩ V`.
  have hfUV : IsUnit (X.presheaf.map (U ⊓ V).leTop.op f) := by
    have := hfU.map (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom
    rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp] at this
  have hinj := mayerVietorisSectionsRestrictionLinear_injective M U V hUV
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff]
  refine ⟨fun s t hst ↦ hinj (Prod.ext (hfU.smul_left_cancel.mp ?_) (hf ?_)), fun m c hc ↦ ?_⟩
  · simpa using congrArg (M.presheaf.map U.leTop.op) hst
  · simpa using congrArg (M.presheaf.map V.leTop.op) hst
  -- If `f c = g m`, then `m = f n` for the section `n` given by `f⁻¹ m` on `U` and `g⁻¹ c` on `V`.
  obtain ⟨a, ha⟩ := hfU.smul_bijective.2 (M.presheaf.map U.leTop.op m)
  obtain ⟨b, hb⟩ := hgV.smul_bijective.2 (M.presheaf.map V.leTop.op c)
  dsimp only at ha hb
  have hb' : X.presheaf.map V.leTop.op f • b = M.presheaf.map V.leTop.op m :=
    hgV.smul_left_cancel.mp <| by
      rw [smul_comm, hb, ← M.map_smul, ← M.map_smul, hc]
  have hab : M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b := hfUV.smul_left_cancel.mp <| by
    have h₁ := congrArg (M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) ha
    have h₂ := congrArg (M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) hb'
    rw [M.map_smul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨n, hn⟩ := ((exact_mayerVietorisSectionsRestrictionLinear M U V hUV) (a, b)).mp <| by
    rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply]
    exact sub_eq_zero.mpr hab
  rw [mayerVietorisSectionsRestrictionLinear_apply, Prod.mk.injEq] at hn
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨n, trivial, hinj ?_⟩
  rw [mayerVietorisSectionsRestrictionLinear_apply, mayerVietorisSectionsRestrictionLinear_apply,
    M.map_smul, M.map_smul, hn.1, hn.2, ha, hb']

/-- Let `U = D(f) ∪ D(g) ⊆ Spec R` with `f` a non-zero-divisor in `R`. Then `f, g` is weakly regular
on the global sections of every vector bundle on `U`. -/
theorem isWeaklyRegular_moduleSpecΓ_pushforward {R : CommRingCat.{u}} {U : (Spec R).Opens}
    (E : FiniteLocallyFreeSheaf U) {f g : R}
    (hU : PrimeSpectrum.basicOpen f ⊔ PrimeSpectrum.basicOpen g = U) (hf : IsRegular f) :
    IsWeaklyRegular (moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj)) [f, g] := by
  let σ : R ⟶ Γ(U, ⊤) := (Scheme.ΓSpecIso R).inv ≫ U.ι.appTop
  -- `R` acts on the global sections of the pushforward through `σ`.
  let e : moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj) ≃+ Γ(E.obj, ⊤) := .refl _
  have hσ (r : R) (s : moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj)) :
      e (r • s) = σ r • e s := rfl
  let D (r : R) : (Spec R).Opens := (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r)
  have hDσ (r : R) : U.toScheme.basicOpen (σ r) = U.ι ⁻¹ᵁ D r :=
    (Scheme.preimage_basicOpen_top U.ι _).symm
  have hUD : D f ⊔ D g = U := by
    simp only [D, basicOpen_eq_of_affine]
    exact hU
  let V := U.toScheme.basicOpen (σ g)
  have hV : IsAffineOpen V := by
    have := ((isAffineOpen_top (Spec R)).basicOpen ((Scheme.ΓSpecIso R).inv g))
      |>.preimage_of_isOpenImmersion U.ι (by
        rw [Scheme.Opens.opensRange_ι]; exact le_sup_right.trans hUD.le)
    rwa [← hDσ] at this
  let τ : R ⟶ Γ(U, V) := σ ≫ U.toScheme.presheaf.map V.leTop.op
  have hτ : τ.hom.Flat := by
    have h := (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)).comp
      (U.ι.flat_appLE (isAffineOpen_top _) hV le_top)
    exact h
  have key : IsWeaklyRegular Γ(E.obj, ⊤) [σ f, σ g] := by
    refine E.obj.isWeaklyRegular_sections_of_sup_eq_top (U := U.toScheme.basicOpen (σ f)) (V := V)
      ?_ (U.toScheme.toRingedSpace.isUnit_res_basicOpen _)
      (U.toScheme.toRingedSpace.isUnit_res_basicOpen _) ?_
    · rw [hDσ, show V = _ from hDσ g, ← Scheme.Hom.preimage_sup, hUD,
        Scheme.Opens.ι_preimage_self]
    have := (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property V hV).2
    have hreg : _root_.IsRegular (τ f) := by
      algebraize [τ.hom]
      have h := Module.Flat.isSMulRegular_of_isRegular (M := Γ(U, V)) hf
      have hl : IsLeftRegular (τ f) := fun x y hxy ↦ h <| by
        simp only [Algebra.smul_def]
        exact hxy
      exact ⟨hl, hl.right_of_commute (Commute.all _)⟩
    exact Module.Flat.isSMulRegular_of_isRegular hreg
  exact (AddEquiv.isWeaklyRegular_congr (S := Γ(U, ⊤)) (e := e)
    (.cons (hσ f) (.cons (hσ g) .nil))).mpr key

/-- Let `E` be a vector bundle on a quasi-compact open `U` of `Spec R` that contains `D(f)`. The
global sections of `E` become a finite projective module after inverting `f`. -/
theorem finite_projective_tmul_moduleSpecΓ_pushforward {R : CommRingCat.{u}} {U : (Spec R).Opens}
    [QuasiCompact U.ι] (E : FiniteLocallyFreeSheaf U) {f : R} (hf : PrimeSpectrum.basicOpen f ≤ U)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away f S] :
    Module.Finite S (S ⊗[R] moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj)) ∧
      Module.Projective S (S ⊗[R] moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj)) := by
  let φ : R ⟶ .of S := CommRingCat.ofHom (algebraMap R S)
  have hφ : φ.hom.toAlgebra = (inferInstance : Algebra R S) := Algebra.algebra_ext _ _ fun _ ↦ rfl
  let G := (pushforward U.ι).obj E.obj
  have := isIso_fromTildeΓ_of_isQuasicoherent G
  have hrange : Set.range (Spec.map φ) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (PrimeSpectrum.localization_away_comap_range S f).le.trans hf
  let k := IsOpenImmersion.lift U.ι (Spec.map φ) hrange
  have hk : k ≫ U.ι = Spec.map φ := IsOpenImmersion.lift_fac _ _ _
  refine finite_projective_tmul_of_isFiniteLocallyFree_pullback (S := .of S) φ hφ _ ?_
  rw [← hk, isFiniteLocallyFree_pullback_comp_iff]
  let e : (pullback U.ι).obj (tilde (moduleSpecΓFunctor.obj G)) ≅ E.obj :=
    (pullback U.ι).mapIso (@asIso _ _ _ _ G.fromTildeΓ this) ≪≫
      ((restrictFunctorIsoPullback U.ι).app G).symm ≪≫
        asIso ((restrictAdjunction U.ι).counit.app E.obj)
  exact isFiniteLocallyFree_pullback k ((isFiniteLocallyFree U).prop_of_iso e.symm E.property)

/-- The pushforward to `Spec R` of a quasi-coherent sheaf on a quasi-compact open is a vector bundle
if and only if its module of global sections is finite projective. -/
theorem isFiniteLocallyFree_pushforward_ι_iff {R : CommRingCat.{u}} {U : (Spec R).Opens}
    [QuasiCompact U.ι] (E : U.toScheme.Modules) [E.IsQuasicoherent] :
    isFiniteLocallyFree (Spec R) ((pushforward U.ι).obj E) ↔
      Module.Finite R (moduleSpecΓFunctor.obj ((pushforward U.ι).obj E)) ∧
        Module.Projective R (moduleSpecΓFunctor.obj ((pushforward U.ι).obj E)) := by
  have := isIso_fromTildeΓ_of_isQuasicoherent ((pushforward U.ι).obj E)
  rw [← isFiniteLocallyFree_tilde_iff]
  exact ((isFiniteLocallyFree (Spec R)).prop_iff_of_iso (asIso (fromTildeΓ _))).symm

end AlgebraicGeometry.Scheme.Modules
