/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Coherent
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.GrothendieckGroup
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.HomologyClass

import TauCeti.Algebra.Homology.CochainComplex.Double
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
import TauCeti.Algebra.Homology.EulerCharacteristic.HomologySequence
import TauCeti.CategoryTheory.ObjectProperty.Homology

/-!
# The homology class map of a formal scheme with supports

Let `X` be a formal scheme whose structure sheaf `𝒪_X` is a coherent sheaf of rings, for instance a
locally noetherian formal scheme (`TauCeti.FormalScheme.isCoherentRing_structureSheaf`), and let
`Y = V(𝒥)` be the closed formal subscheme cut out by an ideal sheaf `𝒥`. The coherent `𝒪_X`-modules
formally supported on `Y`, that is, locally killed by a power of `𝒥`, form an abelian full
subcategory `Coh_Y(X)` of the `𝒪_X`-modules
(`TauCeti.FormalScheme.IdealSheafData.cohSupported`), closed under kernels, cokernels and finite
direct sums. The homology of a strict complex with support in `Y` lies in `Coh_Y(X)`: its terms are
finite locally free, hence coherent, and its homology is formally supported on `Y` by definition.

The **homology class map** `K₀^Y(X) →+ K₀(Coh_Y(X))`
(`TauCeti.FormalScheme.IdealSheafData.homologyClass`) sends the class of a strict complex `E` with
support in `Y` to the alternating sum `∑ n, (-1)ⁿ [Hⁿ(E)]` of the classes of its homology modules.
It is well defined: quasi-isomorphisms preserve homology, and a degreewise short exact sequence of
strict complexes has a long exact homology sequence in `Coh_Y(X)`
(`TauCeti.AbelianK0.sum_negOnePow_of_homology_of_shortExact`). The relation is needed in `Coh_Y(X)`
itself and not only in `K₀(Coh(X))`, since `K₀(Coh_Y(X))` need not inject into `K₀(Coh(X))`: on
`Spf ℤ_p` with `Y = V(p)`, the class of `𝔽_p` generates `K₀(Coh_Y(X)) ≅ ℤ`, but is zero in
`K₀(Coh(X))`. For noetherian `X`, dévissage identifies `K₀(Coh_Y(X))` with the Grothendieck group
`K′₀(Y)` of coherent modules on `Y`; this file does not use that identification.

The map is compatible with enlargement of supports: for `Y ⊆ Y'`, enlarging the support of a strict
complex and then taking its homology class is the same as taking the homology class and then
regarding `Coh_Y(X)` as a subcategory of `Coh_{Y'}(X)` (`homologyClass_strictK0Enlarge`).

Complexes are graded cohomologically, so that the homology class of a chain complex `E` is
`∑ i, (-1)ⁱ [Hᵢ(E)]` with `Hᵢ(E) = H⁻ⁱ(E)`, the sign convention of Gillet and Soulé.

## Main definitions

* `homologyClass 𝒥`: the homology class map `K₀^Y(X) →+ K₀(Coh_Y(X))` for `Y = V(𝒥)`.

## Main results

* `cohSupported_homology`: the homology of a strict complex with support in `Y` lies in
  `Coh_Y(X)`.
* `homologyClass_of`: the homology class of a strict complex is the alternating sum of the classes
  of its homology modules, over any finite set of degrees outside which the homology vanishes.
* `homologyClass_strictK0Enlarge`: compatibility with enlargement of supports.
* `homologyClass_of_eq_homologyClass_Q_obj`: the homology class of a strict complex is the homology
  class `DerivedCategory.homologyClass` of the object it defines in the derived category.
* `homologyClass_of_single`, `homologyClass_of_double`: the homology classes of complexes with
  one or two terms; for multiplication by a function `a` on `𝒪_X`, in degrees `-1` and `0`, the
  class is `[𝒪_X ⧸ a] - [ker a]`.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe w w' w'' u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 𝒦 : X.IdealSheafData}

/-! ### The homology of strict complexes -/

/-- If `𝒪_X` is a coherent sheaf of rings, for instance if `X` is locally noetherian, the homology
modules of a strict complex with support in `Y` are coherent and formally supported on `Y`. -/
theorem cohSupported_homology [X.sheaf.IsCoherentRing] {E : CochainComplex X.Modules ℤ}
    (hE : 𝒥.strictComplexes E) (n : ℤ) : 𝒥.cohSupported (E.homology n) := by
  obtain ⟨-, hfree, hsupp⟩ := strictComplexes_iff.mp hE
  -- finite locally free modules are by definition finitely presented
  have hfp : ∀ i, SheafOfModules.isFinitePresentation X.ringCatSheaf (E.X i) := fun i ↦
    (hfree i).2
  exact cohSupported_iff.mpr
    ⟨(SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_homology_of_prop_X_prev_X_next
      E n (hfp _) (hfp _) (hfp _), hsupp n⟩

/-- If `𝒪_X` is a coherent sheaf of rings, for instance if `X` is locally noetherian, the kernel of
the differential of a two-term strict complex `φ : E ⟶ F` with support in `Y` lies in
`Coh_Y(X)`. -/
theorem cohSupported_kernel_of_strictComplexes_double [X.sheaf.IsCoherentRing] {E F : X.Modules}
    (φ : E ⟶ F) {i j : ℤ} {hij : (ComplexShape.up ℤ).Rel i j}
    (hφ : 𝒥.strictComplexes (double φ hij)) : 𝒥.cohSupported (kernel φ) :=
  have h := (strictComplexes_double_iff φ hij).mp hφ
  cohSupported_iff.mpr
    ⟨(SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_kernel φ h.1.1.2 h.1.2.2, h.2.1⟩

/-- The cokernel of the differential of a two-term strict complex `φ : E ⟶ F` with support in `Y`
lies in `Coh_Y(X)`. -/
theorem cohSupported_cokernel_of_strictComplexes_double {E F : X.Modules} (φ : E ⟶ F) {i j : ℤ}
    {hij : (ComplexShape.up ℤ).Rel i j} (hφ : 𝒥.strictComplexes (double φ hij)) :
    𝒥.cohSupported (cokernel φ) :=
  have h := (strictComplexes_double_iff φ hij).mp hφ
  cohSupported_iff.mpr
    ⟨(SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_cokernel φ h.1.1.2 h.1.2.2, h.2.2⟩

variable [X.sheaf.IsCoherentRing]

/-- The alternating sum of the classes of the homology modules of a strict complex does not depend
on the finite set of degrees over which it is taken, as long as the homology vanishes outside it. -/
private lemma sum_negOnePow_of_homology_eq [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]
    {E : CochainComplex X.Modules ℤ} (hE : 𝒥.strictComplexes E) {s t : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (E.homology n)) (ht : ∀ n ∉ t, IsZero (E.homology n)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) •
        (AbelianK0.of ⟨E.homology n, cohSupported_homology hE n⟩ :
          AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) =
      ∑ n ∈ t, (n.negOnePow : ℤ) • AbelianK0.of ⟨E.homology n, cohSupported_homology hE n⟩ := by
  have hzero (n : ℤ) (hn : IsZero (E.homology n)) :
      (AbelianK0.of ⟨E.homology n, cohSupported_homology hE n⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) = 0 :=
    AbelianK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero 𝒥.cohSupported.ι
      ⟨E.homology n, cohSupported_homology hE n⟩ hn)
  simpa only [finiteEulerSum_def] using finiteEulerSum_eq_of_eq_zero
    (fun n ↦ (AbelianK0.of ⟨E.homology n, cohSupported_homology hE n⟩ :
      AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory))
    (fun n _ hn ↦ hzero n (hs n hn)) (fun n _ hn ↦ hzero n (ht n hn))

/-- The alternating sum of the classes of the homology modules of a strict complex, as an invariant
of `K₀^Y(X)`. -/
private noncomputable def homologyClassInvariant (𝒥 : X.IdealSheafData)
    [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory] :
    QuasiIsoK0.AdditiveInvariant 𝒥.strictComplexes
      (AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) where
  obj E := ∑ n ∈ (exists_finset_isZero_homology E.property).choose,
    (n.negOnePow : ℤ) • AbelianK0.of ⟨E.obj.homology n, cohSupported_homology E.property n⟩
  map_shortExact S hS := AbelianK0.sum_negOnePow_of_homology_of_shortExact hS
    (fun n ↦ cohSupported_homology S.X₁.property n) (fun n ↦ cohSupported_homology S.X₂.property n)
    (fun n ↦ cohSupported_homology S.X₃.property n)
    (exists_finset_isZero_homology S.X₁.property).choose_spec
    (exists_finset_isZero_homology S.X₂.property).choose_spec
    (exists_finset_isZero_homology S.X₃.property).choose_spec
  map_quasiIso K L f hf := by
    -- a quasi-isomorphism identifies the homology modules degreewise
    let e (n : ℤ) : K.obj.homology n ≅ L.obj.homology n :=
      have := hf.quasiIsoAt n
      isoOfQuasiIsoAt (𝒥.strictComplexes.ι.map f) n
    have hK := (exists_finset_isZero_homology K.property).choose_spec
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (sum_negOnePow_of_homology_eq L.property
      (fun n hn ↦ (hK n hn).of_iso (e n).symm)
      (exists_finset_isZero_homology L.property).choose_spec)
    rw [AbelianK0.of_congr (𝒥.cohSupported.isoMk (X := ⟨_, cohSupported_homology K.property n⟩)
      (Y := ⟨_, cohSupported_homology L.property n⟩) (e n))]

section HomologyClass

variable [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]

variable (𝒥) in
/-- **The homology class map** `K₀^Y(X) →+ K₀(Coh_Y(X))` of a formal scheme `X` with coherent
structure sheaf, for instance a locally noetherian one, with supports in the closed formal subscheme
`Y = V(𝒥)`: the class of a strict complex `E` with support in `Y` goes to the alternating sum
`∑ n, (-1)ⁿ [Hⁿ(E)]` of the classes of its homology modules, which are coherent and formally
supported on `Y`. -/
noncomputable def homologyClass : StrictK0 𝒥 →+ AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory :=
  QuasiIsoK0.lift (homologyClassInvariant 𝒥)

/-- The homology class of a strict complex `E` is `∑ n ∈ s, (-1)ⁿ [Hⁿ(E)]`, for any finite set `s`
of degrees outside which the homology of `E` vanishes. -/
theorem homologyClass_of (E : 𝒥.strictComplexes.FullSubcategory) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (E.obj.homology n)) :
    homologyClass 𝒥 (.of E) = ∑ n ∈ s, (n.negOnePow : ℤ) •
      (AbelianK0.of ⟨E.obj.homology n, cohSupported_homology E.property n⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) :=
  (QuasiIsoK0.lift_of _ E).trans (sum_negOnePow_of_homology_eq E.property
    (exists_finset_isZero_homology E.property).choose_spec hs)

/-- A finite locally free module `F` formally supported on `Y`, placed in degree `n`, is a strict
complex with support in `Y` whose homology class is `(-1)ⁿ [F]`. -/
theorem homologyClass_of_single {F : X.Modules}
    (hF : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F) (hF' : 𝒥.formallySupported F)
    (n : ℤ) :
    homologyClass 𝒥
        (.of ⟨(single X.Modules (.up ℤ) n).obj F, strictComplexes_single_iff.mpr ⟨hF, hF'⟩⟩) =
      (n.negOnePow : ℤ) • (AbelianK0.of ⟨F, cohSupported_iff.mpr ⟨hF.2, hF'⟩⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) := by
  rw [homologyClass_of _ (s := {n}) fun m hm ↦
    isZero_single_obj_homology (.up ℤ) n F m (Finset.notMem_singleton.mp hm), Finset.sum_singleton,
    AbelianK0.of_congr (𝒥.cohSupported.isoMk (Y := ⟨F, cohSupported_iff.mpr ⟨hF.2, hF'⟩⟩)
      (singleObjHomologySelfIso (.up ℤ) n F))]

/-- A two-term strict complex `φ : E ⟶ F` with support in `Y`, in degrees `i` and `j = i + 1`, has
homology class `(-1)ⁱ [ker φ] + (-1)ʲ [coker φ]`. For multiplication `𝒪_X ⟶ 𝒪_X` by a function `a`,
in degrees `-1` and `0`, this is `[𝒪_X ⧸ a] - [ker a]`, which is `[𝒪_X ⧸ a]` when `a` is not a zero
divisor. -/
theorem homologyClass_of_double {E F : X.Modules} (φ : E ⟶ F) {i j : ℤ}
    (hij : (ComplexShape.up ℤ).Rel i j) (hφ : 𝒥.strictComplexes (double φ hij)) :
    homologyClass 𝒥 (.of ⟨double φ hij, hφ⟩) =
      (i.negOnePow : ℤ) • (AbelianK0.of
          ⟨kernel φ, cohSupported_kernel_of_strictComplexes_double φ hφ⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) +
      (j.negOnePow : ℤ) • AbelianK0.of
          ⟨cokernel φ, cohSupported_cokernel_of_strictComplexes_double φ hφ⟩ := by
  have hne := ComplexShape.ne_of_up_rel hij
  let e₀ : (double φ hij).homology i ≅ kernel φ := doubleHomologyIso₀ hne (limit.isLimit _)
  let e₁ : (double φ hij).homology j ≅ cokernel φ :=
    doubleHomologyIso₁ hne (colimit.isColimit _)
  rw [homologyClass_of _ (s := {i, j}) fun k hk ↦ isZero_double_homology φ hij k
      (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h])), Finset.sum_pair hne,
    AbelianK0.of_congr (𝒥.cohSupported.isoMk (X := ⟨_, cohSupported_homology hφ i⟩)
      (Y := ⟨kernel φ, _⟩) e₀),
    AbelianK0.of_congr (𝒥.cohSupported.isoMk (X := ⟨_, cohSupported_homology hφ j⟩)
      (Y := ⟨cokernel φ, _⟩) e₁)]

/-! ### Enlargement of supports -/

variable [EssentiallySmall.{w} 𝒦.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w'} 𝒦.cohSupported.FullSubcategory]

/-- **The homology class map commutes with enlargement of supports.** For closed formal
subschemes `Y = V(𝒥) ⊆ Y' = V(𝒦)`, enlarging the support of a class in `K₀^Y(X)` and taking its
homology class in `K₀(Coh_{Y'}(X))` is the same as taking its homology class in `K₀(Coh_Y(X))`
and mapping it along the inclusion of `Coh_Y(X)` in `Coh_{Y'}(X)`. -/
theorem homologyClass_strictK0Enlarge (h : 𝒦 ≤ 𝒥) (x : StrictK0 𝒥) :
    homologyClass 𝒦 (strictK0Enlarge h x) =
      AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h)) (homologyClass 𝒥 x) := by
  refine DFunLike.congr_fun (QuasiIsoK0.hom_ext (f := (homologyClass 𝒦).comp (strictK0Enlarge h))
    (g := (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h))).comp (homologyClass 𝒥))
    fun E ↦ ?_) x
  obtain ⟨s, hs⟩ := exists_finset_isZero_homology E.property
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, strictK0Enlarge_of, homologyClass_of _ hs,
    homologyClass_of (𝒥 := 𝒦) _ hs, map_sum]
  simp only [map_zsmul, AbelianK0.map_of]
  -- `ιOfLE` keeps the underlying module of an object
  rfl

end HomologyClass

/-! ### Comparison with the derived category -/

section DerivedCategory

variable [HasDerivedCategory.{w''} X.Modules]

open _root_.DerivedCategory in
/-- The object of the derived category given by a strict complex with support in `Y = V(𝒥)` is
bounded, with homology in `Coh_Y(X)`. -/
theorem bounded_inf_homologyIn_Q_obj {E : CochainComplex X.Modules ℤ} (hE : 𝒥.strictComplexes E) :
    (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported) (Q.obj E) := by
  obtain ⟨s, hs⟩ := exists_finset_isZero_homology hE
  exact ⟨bounded_iff_exists_finset_isZero_homology.2 ⟨s, fun n hn ↦
    (hs n hn).of_iso ((homologyFunctorFactors X.Modules n).app E)⟩, (homologyIn_iff _).2 fun n ↦
      𝒥.cohSupported.prop_of_iso ((homologyFunctorFactors X.Modules n).app E).symm
        (cohSupported_homology hE n)⟩

/-- The homology class of a strict complex is that of the object it defines in the derived
category. -/
theorem homologyClass_of_eq_homologyClass_Q_obj
    [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]
    [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]
    (E : 𝒥.strictComplexes.FullSubcategory) :
    homologyClass 𝒥 (.of E) =
      (_root_.DerivedCategory.homologyClass (bounded_inf_homologyIn_Q_obj E.property) :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) := by
  obtain ⟨s, hs⟩ := exists_finset_isZero_homology E.property
  rw [homologyClass_of E hs, _root_.DerivedCategory.homologyClass_eq_sum _ fun n hn ↦
    (hs n hn).of_iso ((_root_.DerivedCategory.homologyFunctorFactors X.Modules n).app E.obj)]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (AbelianK0.of_congr (ObjectProperty.isoMk _
    ((_root_.DerivedCategory.homologyFunctorFactors X.Modules n).app E.obj).symm))

end DerivedCategory

end TauCeti.FormalScheme.IdealSheafData
