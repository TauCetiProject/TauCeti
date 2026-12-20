/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.AlgebraicGeometry.Cover.Directed
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Semicontinuity of fibre cohomology over a locally Noetherian base

Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on
`X` that is flat over `S`: each stalk `M_x` is flat over the local ring `𝒪_{S, f x}`, acting
through the stalk map of `f`. This holds for instance when `f` is flat and `M` is locally free of
finite rank. Then for every `n` the function `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` on `S` is upper
semicontinuous (`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`). If
the cohomology of every fibre vanishes in degrees `≥ n`, the Euler characteristic
`s ↦ χ(X_s, M_s) = ∑_{i < n} (-1)ⁱ dim_{κ(s)} Hⁱ(X_s, M_s)` is locally constant on `S`
(`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_eulerCharBelow_fiber`). Here
`X_s = X ×_S Spec κ(s)` is the scheme-theoretic fibre `f.fiber s`.

Over an affine base these are the semicontinuity theorem
`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber` and its Euler
characteristic companion `TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber`.
Both conclusions are local on `S`. Over an affine open `U ≅ Spec R` of `S`, the restriction of
`f` to `f⁻¹ U` is a base change of `f`
(`AlgebraicGeometry.IsAffineOpen.isPullback_morphismRestrict_isoSpec`), so its fibres are those of
`f` over the points of `U` (`CategoryTheory.IsPullback.fiberCohomologyFinrank_baseChange`); it is
proper over the Noetherian ring `R`. The restriction of `M` is flat over `R`, because `R ⟶ 𝒪_{S,s}`
is a localization and the stalks of the restriction are those of `M`
(`AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv_stalkMap_smul`). It has finitely
generated cohomology (`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`), and its
fibres are the concrete fibres of the affine statements
(`AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback`).
Semicontinuity then descends from the affine charts through
`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank_iff_openCover`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`: the semicontinuity
  theorem over a locally Noetherian base;
* `AlgebraicGeometry.Scheme.Hom.isLocallyConstant_eulerCharBelow_fiber`: local constancy of the
  Euler characteristic of the fibres over a locally Noetherian base.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.8.
* D. Mumford, *Abelian Varieties*, §5, Corollaries (a) and (b).
* [The Stacks Project, Lemma 0BDN](https://stacks.math.columbia.edu/tag/0BDN), semicontinuity,
  and [Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T), the Euler characteristic.
-/

public section

noncomputable section

open CategoryTheory Limits Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- For a scheme `Y` over `Spec R` and a prime `q` of `R`, the projection to `Y` from the base
change of `Y` to the residue field `κ(q)`: the concrete fibre of the affine semicontinuity
theorems. -/
private abbrev primeFiberι {R : Type u} [CommRing R] (Y : Scheme.{u}) [Y.Over (Spec (.of R))]
    (q : PrimeSpectrum R) :
    pullback (Y ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ⟶ Y :=
  pullback.fst _ _

variable {X S : Scheme.{u}} (f : X ⟶ S)

section Chart

variable {U : S.Opens} (hU : IsAffineOpen U)

/-- The restriction of `f` over an affine open `U` of `S`, as a morphism to `Spec Γ(S, U)`. -/
private abbrev chart : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of Γ(S, U)) :=
  f ∣_ U ≫ hU.isoSpec.hom

/-- Through the chart of `f` over an affine open `U`, an element of `Γ(S, U)` maps to the local ring
of `f⁻¹ U` at `y` as its germ at `f y`, pulled back along the stalk maps of `f` and of the
inclusion `f⁻¹ U ⟶ X`. -/
private lemma baseRingToStalk_chart (y : (f ⁻¹ᵁ U).toScheme) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
    Scheme.baseRingToStalk Γ(S, U) (f ⁻¹ᵁ U).toScheme y =
      (S.presheaf.germ U (f ((f ⁻¹ᵁ U).ι y)) y.property ≫ f.stalkMap ((f ⁻¹ᵁ U).ι y) ≫
        (f ⁻¹ᵁ U).ι.stalkMap y).hom := by
  -- Both sides are germs at `y`: compare them through the restriction `f ∣_ U` and `U ⊆ S`.
  have hU' (z : U.toScheme) (hz : U.ι z ∈ U) :
      U.topIso.inv ≫ U.toScheme.presheaf.germ ⊤ z (TopologicalSpace.Opens.mem_top z) =
        S.presheaf.germ U (U.ι z) hz ≫ U.ι.stalkMap z := by
    refine Eq.trans ?_ (U.ι.germ_stalkMap U z hz).symm
    rw [← U.toScheme.presheaf.germ_res (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)) z hz,
      ← Category.assoc]
    congr 1
    exact (S.presheaf.map_comp _ _).symm.trans (congrArg S.presheaf.map (Subsingleton.elim _ _))
  have key : ∀ (g : (f ⁻¹ᵁ U).toScheme ⟶ S) (h : g y ∈ U), g = (f ⁻¹ᵁ U).ι ≫ f →
      S.presheaf.germ U (g y) h ≫ g.stalkMap y =
        S.presheaf.germ U (f ((f ⁻¹ᵁ U).ι y)) y.property ≫ f.stalkMap ((f ⁻¹ᵁ U).ι y) ≫
          (f ⁻¹ᵁ U).ι.stalkMap y := by
    rintro _ _ rfl
    rw [Scheme.Hom.stalkMap_comp]
    -- The points `((f ⁻¹ᵁ U).ι ≫ f) y` and `f ((f ⁻¹ᵁ U).ι y)` agree by definition.
    rfl
  have h : (f ∣_ U).appTop ≫
      (f ⁻¹ᵁ U).toScheme.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top y) =
        U.toScheme.presheaf.germ ⊤ ((f ∣_ U) y) (TopologicalSpace.Opens.mem_top _) ≫
          (f ∣_ U).stalkMap y :=
    ((f ∣_ U).germ_stalkMap ⊤ y (TopologicalSpace.Opens.mem_top _)).symm
  have hmor : (Scheme.ΓSpecIso (.of Γ(S, U))).inv ≫ (chart f hU).appTop ≫
      (f ⁻¹ᵁ U).toScheme.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top y) =
        S.presheaf.germ U (f ((f ⁻¹ᵁ U).ι y)) y.property ≫ f.stalkMap ((f ⁻¹ᵁ U).ι y) ≫
          (f ⁻¹ᵁ U).ι.stalkMap y := by
    rw [Scheme.Hom.comp_appTop, hU.isoSpec_hom_appTop]
    simp only [Category.assoc]
    rw [show (Scheme.ΓSpecIso (.of Γ(S, U))).inv ≫ (Scheme.ΓSpecIso Γ(S, U)).hom ≫ _ = _ from
        Iso.inv_hom_id_assoc _ _, h, reassoc_of% hU' _ ((f ∣_ U) y).property,
      ← Scheme.Hom.stalkMap_comp]
    exact key _ _ (morphismRestrict_ι f U)
  -- The base-ring map is the pullback to global sections followed by the germ at `y`.
  ext a
  rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  exact ConcreteCategory.congr_hom hmor a

include hU in
/-- Over an affine open `U`, if the stalks of `M` are flat over the local rings of `S`, then the
stalks of the restriction of `M` to `f⁻¹ U` are flat over `Γ(S, U)`, for the structure of a scheme
over `Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`. -/
theorem flat_stalk_restrict_of_isAffineOpen (M : X.Modules)
    (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (y : (f ⁻¹ᵁ U).toScheme) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    Module.Flat Γ(S, U) ((M.restrict (f ⁻¹ᵁ U).ι).presheaf.stalk y) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  let x := (f ⁻¹ᵁ U).ι y
  let s : U := ⟨f x, y.property⟩
  let _ : Module (S.presheaf.stalk s) (M.presheaf.stalk x) := Module.compHom _ (f.stalkMap x).hom
  have := hM x
  -- The localization `Γ(S, U) ⟶ 𝒪_{S, s}` is flat, so `M_x` is flat over `Γ(S, U)`.
  let _ := S.presheaf.algebra_section_stalk s
  have := hU.isLocalization_stalk s
  have : Module.Flat Γ(S, U) (S.presheaf.stalk s) :=
    IsLocalization.flat _ (hU.primeIdealOf s).asIdeal.primeCompl
  let _ : Module Γ(S, U) (M.presheaf.stalk x) :=
    Module.compHom _ (algebraMap Γ(S, U) (S.presheaf.stalk s))
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk s) (M.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  have : Module.Flat Γ(S, U) (M.presheaf.stalk x) := Module.Flat.trans _ (S.presheaf.stalk s) _
  refine Module.Flat.of_linearEquiv
    { Scheme.Modules.restrictStalkAddEquiv (f ⁻¹ᵁ U).ι M y with map_smul' := fun a m ↦ ?_ }
  -- `a` acts on both stalks through the image of its germ in the local ring of `X` at `x`.
  change Scheme.Modules.restrictStalkAddEquiv _ M y (Scheme.baseRingToStalk Γ(S, U) _ y a • m) =
    f.stalkMap x (S.presheaf.germ U s s.property a) • Scheme.Modules.restrictStalkAddEquiv _ M y m
  rw [baseRingToStalk_chart]
  exact Scheme.Modules.restrictStalkAddEquiv_stalkMap_smul _ M y _ m

variable [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent]

include hU in
/-- The fibre cohomology finranks of the restriction of `M` over an affine open `U`, along
`f ∣_ U` followed by `U ≅ Spec Γ(S, U)`, are those of `M` at the corresponding points of `U`. -/
theorem fiberCohomologyFinrank_restrict_of_isAffineOpen (n : ℕ) (q : Spec (.of Γ(S, U))) :
    Scheme.Modules.fiberCohomologyFinrank (M.restrict (f ⁻¹ᵁ U).ι) (f ∣_ U ≫ hU.isoSpec.hom) n q =
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  rw [Scheme.Modules.fiberCohomologyFinrank_congr
    ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M)]
  exact (hU.isPullback_morphismRestrict_isoSpec f).fiberCohomologyFinrank_baseChange M n q

include hU in
/-- The cohomology of the restriction of `M` over an affine open `U` on the fibres of
`f ∣_ U` followed by `U ≅ Spec Γ(S, U)` vanishes exactly where that of `M` vanishes on the fibres
at the corresponding points of `U`. -/
theorem subsingleton_cohomology_fiber_restrict_of_isAffineOpen_iff (n : ℕ)
    (q : Spec (.of Γ(S, U))) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((f ∣_ U ≫ hU.isoSpec.hom).fiberι q)).obj
        (M.restrict (f ⁻¹ᵁ U).ι)) n) ↔
      Subsingleton
        (Cohomology ((Scheme.Modules.pullback (f.fiberι (hU.fromSpec q))).obj M) n) := by
  let := (chart f hU).fiberOverSpecResidueField q
  let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso ((Spec (.of Γ(S, U))).residueField q)
    ((Scheme.Modules.pullback ((chart f hU).fiberι q)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M)) n
  rw [e.toEquiv.subsingleton_congr]
  exact (hU.isPullback_morphismRestrict_isoSpec f).subsingleton_cohomology_fiber_baseChange_iff
    M n q

end Chart

/-- The truncated Euler characteristic of `M` on the fibre of `f` at `s` is the alternating sum of
the fibre cohomology finranks. -/
private lemma eulerCharBelow_fiber_eq_sum (M : X.Modules) (n : ℕ) (s : S) :
    letI := f.fiberOverSpecResidueField s
    Scheme.Modules.eulerCharBelow (S.residueField s) (f.fiber s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n =
      ∑ i ∈ Finset.range n, (-1) ^ i * (Scheme.Modules.fiberCohomologyFinrank M f i s : ℤ) := by
  simp only [Scheme.Modules.eulerCharBelow_def, Scheme.Modules.fiberCohomologyFinrank_def]

section Main

variable [IsProper f] [IsLocallyNoetherian S] (M : X.Modules) [M.IsFinitePresentation]
  (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))

include hM in
/-- Over an affine open `U` of `S`, the restriction of `M` to `f⁻¹ U`, a scheme over
`Spec Γ(S, U)` through `f ∣_ U` and `U ≅ Spec Γ(S, U)`, satisfies the hypotheses of the theorems
on cohomology over a Noetherian ring, such as the affine semicontinuity and Grauert theorems:
`Γ(S, U)` is Noetherian, `f⁻¹ U` is proper over it, quasi-compact and with affine diagonal, the
stalks of the restriction of `M` are flat over `Γ(S, U)` and its cohomology is finitely
generated. -/
theorem hypotheses_restrict_of_isAffineOpen {U : S.Opens} (hU : IsAffineOpen U) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    IsNoetherianRing Γ(S, U) ∧ IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) ∧
      CompactSpace (f ⁻¹ᵁ U) ∧
      IsAffineHom (pullback.diagonal (terminal.from (f ⁻¹ᵁ U).toScheme)) ∧
      (∀ y, Module.Flat Γ(S, U) ((M.restrict (f ⁻¹ᵁ U).ι).presheaf.stalk y)) ∧
      ∀ i, Module.Finite Γ(S, U) (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) i) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    MorphismProperty.of_isPullback (hU.isPullback_morphismRestrict_isoSpec f) inferInstance
  have : IsSeparated (terminal.from (f ⁻¹ᵁ U).toScheme) := by
    rw [← terminal.comp_from ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))]
    infer_instance
  have : (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation :=
    inferInstanceAs (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact ⟨inferInstance, inferInstance,
    QuasiCompact.compactSpace_of_compactSpace ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))),
    inferInstance, flat_stalk_restrict_of_isAffineOpen f hU M hM,
    Scheme.Modules.finite_cohomology_of_isProper Γ(S, U) _⟩

include hM in
/-- Over an affine open `U` of `S`, the fibre cohomology finranks of `M` are upper semicontinuous
on `Spec Γ(S, U) ≅ U`. -/
private lemma upperSemicontinuous_fiberCohomologyFinrank_fromSpec {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ) :
    UpperSemicontinuous fun q : Spec (.of Γ(S, U)) ↦
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  obtain ⟨_, _, _, _, hN, hfin⟩ := hypotheses_restrict_of_isAffineOpen f M hM hU
  have heq : (fun q : Spec (.of Γ(S, U)) ↦
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q)) =
      fun q : PrimeSpectrum Γ(S, U) ↦ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (primeFiberι (f ⁻¹ᵁ U).toScheme q)).obj
          (M.restrict (f ⁻¹ᵁ U).ι)) n) := by
    funext q
    rw [← fiberCohomologyFinrank_restrict_of_isAffineOpen f hU M n q]
    exact Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ q n
  rw [heq]
  exact upperSemicontinuous_finrank_cohomology_fiber _ hN hfin n

include hM in
/-- **The semicontinuity theorem over a locally Noetherian base.** Let `f : X ⟶ S` be a proper
morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`, in
that each stalk `M_x` is flat over `𝒪_{S, f x}`; for instance `f` flat and `M` locally free of
finite rank. Then for every `n`, the dimension `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` of the cohomology of
`M` on the fibres of `f` is an upper semicontinuous function on `S`. -/
theorem upperSemicontinuous_fiberCohomologyFinrank (n : ℕ) :
    UpperSemicontinuous (Scheme.Modules.fiberCohomologyFinrank M f n) := by
  refine (upperSemicontinuous_fiberCohomologyFinrank_iff_openCover f M S.directedAffineCover
    n).mpr fun ⟨U, hU⟩ ↦ ?_
  have hU : IsAffineOpen U := hU
  -- Over the affine open `U ≅ Spec Γ(S, U)`, the base change of `f` has the fibres of `f`.
  have h := (upperSemicontinuous_fiberCohomologyFinrank_fromSpec f M hM hU n).comp
    hU.isoSpec.hom.continuous
  have heq : (fun q ↦ Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q)) ∘
      hU.isoSpec.hom = Scheme.Modules.fiberCohomologyFinrank
        ((Scheme.Modules.pullback (pullback.fst f U.ι)).obj M) (pullback.snd f U.ι) n := by
    funext s
    have hs : hU.fromSpec (hU.isoSpec.hom s) = U.ι s := by
      rw [← Scheme.Hom.comp_apply, hU.isoSpec_hom_fromSpec]
    exact (congrArg (Scheme.Modules.fiberCohomologyFinrank M f n) hs).trans
      ((IsPullback.of_hasPullback f U.ι).fiberCohomologyFinrank_baseChange M n s).symm
  exact (congrArg UpperSemicontinuous heq).mp h

include hM in
/-- Over an affine open `U` of `S`, the Euler characteristic of the fibres of `M` is locally
constant on `Spec Γ(S, U) ≅ U`, provided the fibre cohomology vanishes in degrees `≥ n`. -/
private lemma isLocallyConstant_eulerCharBelow_fiber_fromSpec {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (hn : ∀ (s : S) (m : ℕ), n ≤ m →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) m)) :
    IsLocallyConstant fun q : Spec (.of Γ(S, U)) ↦
      ∑ i ∈ Finset.range n, (-1) ^ i *
        (Scheme.Modules.fiberCohomologyFinrank M f i (hU.fromSpec q) : ℤ) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  obtain ⟨_, _, _, _, hN, hfin⟩ := hypotheses_restrict_of_isAffineOpen f M hM hU
  have hn' (q : PrimeSpectrum Γ(S, U)) (m : ℕ) (hm : n ≤ m) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (primeFiberι (f ⁻¹ᵁ U).toScheme q)).obj
        (M.restrict (f ⁻¹ᵁ U).ι)) m) :=
    (Scheme.Modules.subsingleton_cohomology_fiber_iff_cohomology_pullback _ q m).mp
      ((subsingleton_cohomology_fiber_restrict_of_isAffineOpen_iff f hU M m q).mpr (hn _ m hm))
  have heq : (fun q : Spec (.of Γ(S, U)) ↦ ∑ i ∈ Finset.range n, (-1) ^ i *
      (Scheme.Modules.fiberCohomologyFinrank M f i (hU.fromSpec q) : ℤ)) =
      fun q : PrimeSpectrum Γ(S, U) ↦ Scheme.Modules.eulerCharBelow q.asIdeal.ResidueField _
        ((Scheme.Modules.pullback (primeFiberι (f ⁻¹ᵁ U).toScheme q)).obj
          (M.restrict (f ⁻¹ᵁ U).ι)) n := by
    funext q
    rw [Scheme.Modules.eulerCharBelow_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← fiberCohomologyFinrank_restrict_of_isAffineOpen f hU M i q]
    congr 2
    exact Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ q i
  rw [heq]
  exact TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber _ hN hfin n hn'

include hM in
/-- **Local constancy of the Euler characteristic over a locally Noetherian base.** Let
`f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X`
that is flat over `S`, in that each stalk `M_x` is flat over `𝒪_{S, f x}`; for instance `f` flat
and `M` locally free of finite rank. If the cohomology of `M` on every fibre of `f` vanishes in
degrees `≥ n`, then the Euler characteristic
`s ↦ χ(X_s, M_s) = ∑_{i < n} (-1)ⁱ dim_{κ(s)} Hⁱ(X_s, M_s)` of the fibres is a locally constant
function on `S`. -/
theorem isLocallyConstant_eulerCharBelow_fiber (n : ℕ)
    (hn : ∀ (s : S) (m : ℕ), n ≤ m →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) m)) :
    IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      Scheme.Modules.eulerCharBelow (S.residueField s) (f.fiber s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n := by
  simp only [eulerCharBelow_fiber_eq_sum]
  refine (IsLocallyConstant.iff_exists_open _).mpr fun s ↦ ?_
  -- Near `s`, compare with the affine open `U ≅ Spec Γ(S, U)` containing it.
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  obtain ⟨q, rfl⟩ : s ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  obtain ⟨V, hV, hqV, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (isLocallyConstant_eulerCharBelow_fiber_fromSpec f M hM hU n hn) q
  refine ⟨hU.fromSpec '' V, hU.fromSpec.isOpenEmbedding.isOpenMap V hV, ⟨q, hqV, rfl⟩, ?_⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hconst q' hq'

end Main

end AlgebraicGeometry.Scheme.Hom
