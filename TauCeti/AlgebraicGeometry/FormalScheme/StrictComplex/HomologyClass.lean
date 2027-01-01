/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Pullback
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Pullback
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.HomologyClass
public import TauCeti.CategoryTheory.GrothendieckGroup.QuasiIso.Homology

import TauCeti.Algebra.Homology.CochainComplex.Double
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
It is the general homology class map `TauCeti.QuasiIsoK0.homologyClass`: quasi-isomorphisms preserve
homology, and a degreewise short exact sequence of strict complexes has a long exact homology
sequence in `Coh_Y(X)`. The relation is needed in `Coh_Y(X)` itself and not only in `K₀(Coh(X))`,
since `K₀(Coh_Y(X))` need not inject into `K₀(Coh(X))`: on `Spf ℤ_p` with `Y = V(p)`, the class of
`𝔽_p` generates `K₀(Coh_Y(X)) ≅ ℤ`, but is zero in `K₀(Coh(X))`. For noetherian `Y`, dévissage
(`TauCeti.FormalScheme.cohK0EquivCohSupported`) identifies `K₀(Coh_Y(X))` with the Grothendieck
group `K′₀(Y)` of coherent modules on `Y`.

The map is compatible with enlargement of supports: for `Y ⊆ Y'`, enlarging the support of a strict
complex and then taking its homology class is the same as taking the homology class and then
regarding `Coh_Y(X)` as a subcategory of `Coh_{Y'}(X)` (`homologyClass_strictK0Enlarge`). It is also
compatible with inverse image along a flat morphism between formal schemes with coherent structure
sheaves, in particular with restriction to an open formal subscheme
(`homologyClass_strictK0Pullback`). Flatness cannot be dropped: inverse image along
`Spec 𝔽_p → Spf ℤ_p` sends the strict complex `p : 𝒪 ⟶ 𝒪`, which has homology class `[𝔽_p]`, to
`0 : 𝒪 ⟶ 𝒪`, which has homology class `0`, although the inverse image of `𝔽_p` is not zero.

Complexes are graded cohomologically, so that the homology class of a chain complex `E` is
`∑ i, (-1)ⁱ [Hᵢ(E)]` with `Hᵢ(E) = H⁻ⁱ(E)`, the sign convention of Gillet and Soulé.

## Main definitions

* `homologyClass 𝒥`: the homology class map `K₀^Y(X) →+ K₀(Coh_Y(X))` for `Y = V(𝒥)`.

## Main results

* `cohSupported_homology`: the homology of a strict complex with support in `Y` lies in
  `Coh_Y(X)`.
* `homologyClass_of`: the homology class of a strict complex is the alternating sum of the classes
  of its homology modules, over any finite set of degrees outside which the homology vanishes.
* `homologyClass_of_quasiIso_single`: a resolution of a module `F` has homology class `[F]`.
* `homologyClass_strictK0Enlarge`: compatibility with enlargement of supports.
* `homologyClass_strictK0Pullback`: compatibility with flat inverse image, and
  `cohK0EquivCohSupported_symm_homologyClass_strictK0Pullback`, the same statement for the classes
  in `K′₀(Y)`.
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

universe w w' w'' w₁ w₂ w₃ w₄ u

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
  QuasiIsoK0.homologyClass (P := 𝒥.strictComplexes) (S := 𝒥.cohSupported)
    (fun _ hE ↦ cohSupported_homology hE) fun _ hE ↦ exists_finset_isZero_homology hE

/-- The homology class map of a formal scheme is the homology class map of the class of strict
complexes, whose homology lies in `Coh_Y(X)`. -/
theorem homologyClass_def : homologyClass.{w, w'} 𝒥 =
    QuasiIsoK0.homologyClass (P := 𝒥.strictComplexes) (S := 𝒥.cohSupported)
      (fun _ hE ↦ cohSupported_homology hE) (fun _ hE ↦ exists_finset_isZero_homology hE) :=
  (rfl)

/-- The homology class of a strict complex `E` is `∑ n ∈ s, (-1)ⁿ [Hⁿ(E)]`, for any finite set `s`
of degrees outside which the homology of `E` vanishes. -/
theorem homologyClass_of (E : 𝒥.strictComplexes.FullSubcategory) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (E.obj.homology n)) :
    homologyClass 𝒥 (.of E) = ∑ n ∈ s, (n.negOnePow : ℤ) •
      (AbelianK0.of ⟨E.obj.homology n, cohSupported_homology E.property n⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) := by
  rw [homologyClass_def, QuasiIsoK0.homologyClass_of _ _ E hs]

/-- A strict complex quasi-isomorphic to a module `F` in `Coh_Y(X)` placed in degree `n`, for
instance a resolution of `F`, has homology class `(-1)ⁿ [F]`. -/
theorem homologyClass_of_quasiIso_single {E : CochainComplex X.Modules ℤ}
    (hE : 𝒥.strictComplexes E) {F : X.Modules} (hF : 𝒥.cohSupported F) {n : ℤ}
    (f : E ⟶ (single X.Modules (.up ℤ) n).obj F) [QuasiIso f] :
    homologyClass 𝒥 (.of ⟨E, hE⟩) = (n.negOnePow : ℤ) •
      (AbelianK0.of ⟨F, hF⟩ : AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) := by
  rw [homologyClass_def, QuasiIsoK0.homologyClass_of_quasiIso_single _ _ hE hF f]

/-- A finite locally free module `F` formally supported on `Y`, placed in degree `n`, is a strict
complex with support in `Y` whose homology class is `(-1)ⁿ [F]`. -/
theorem homologyClass_of_single {F : X.Modules}
    (hF : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F) (hF' : 𝒥.formallySupported F)
    (n : ℤ) :
    homologyClass 𝒥
        (.of ⟨(single X.Modules (.up ℤ) n).obj F, strictComplexes_single_iff.mpr ⟨hF, hF'⟩⟩) =
      (n.negOnePow : ℤ) • (AbelianK0.of ⟨F, cohSupported_iff.mpr ⟨hF.2, hF'⟩⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) :=
  homologyClass_of_quasiIso_single _ _ (𝟙 _)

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
  rw [homologyClass_def, homologyClass_def, QuasiIsoK0.map_ιOfLE_homologyClass, strictK0Enlarge_def,
    QuasiIsoK0.homologyClass_ofLE]

end HomologyClass

/-! ### Flat inverse images -/

section Pullback

variable {X' : FormalScheme.{u}} [X'.sheaf.IsCoherentRing] {ℒ : X'.IdealSheafData}
  [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₁} ℒ.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₂} ℒ.cohSupported.FullSubcategory]

/-- **The homology class map commutes with flat inverse image.** Let `f : X' ⟶ X` be a flat
morphism, for instance the inclusion of an open formal subscheme, where `X` and `X'` have coherent
structure sheaves, and let `Y = V(𝒥)` and `Y' = V(ℒ)` be closed formal subschemes of `X` and `X'`
with `f⁻¹ Y ⊆ Y'`. Then the homology class of `f^* x` in `K₀(Coh_{Y'}(X'))` is the inverse image of
the homology class of `x` in `K₀(Coh_Y(X))`. -/
theorem homologyClass_strictK0Pullback (f : X' ⟶ X) [Flat f] (h : ℒ ≤ 𝒥.extension f)
    (x : StrictK0 𝒥) :
    homologyClass ℒ (strictK0Pullback f h x) =
      (cohSupportedK0Pullback f h
        (homologyClass 𝒥 x : AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) :
          AbelianK0.{w₂} ℒ.cohSupported.FullSubcategory) := by
  rw [homologyClass_def, homologyClass_def, strictK0Pullback_def, cohSupportedK0Pullback_def]
  exact QuasiIsoK0.homologyClass_map _ _ (Modules.pullback f) _ _ _ _
    (eqToIso (cohSupportedPullback_comp_ι f h)) x

/-- **The homology class map `K₀^W(X) →+ K′₀(W)` commutes with flat inverse image.** Let
`i : W ⟶ X` be a noetherian closed formal subscheme, `f : X' ⟶ X` a flat morphism and `i' : W' ⟶ X'`
the inverse image of `W`, also noetherian, where `X` and `X'` have coherent structure sheaves. Then
the projection `g : W' ⟶ W` is flat (`TauCeti.FormalScheme.Flat.of_ker_le_extension`). If the
homology classes of `x` and of `f^* x` are regarded as classes in `K′₀(W)` and `K′₀(W')` by
dévissage, then that of `f^* x` is the inverse image along `g` of that of `x`. -/
theorem cohK0EquivCohSupported_symm_homologyClass_strictK0Pullback {W W' : FormalScheme.{u}}
    [W.IsLocallyNoetherian] [CompactSpace W] [W'.IsLocallyNoetherian] [CompactSpace W']
    [EssentiallySmall.{w₃} W.Coh] [EssentiallySmall.{w₄} W'.Coh] (i : W ⟶ X) (i' : W' ⟶ X')
    [IsClosedImmersion i] [IsClosedImmersion i'] (f : X' ⟶ X) (g : W' ⟶ W) [Flat f]
    (hg : i' ≫ f = g ≫ i) (hW' : ker i' ≤ (ker i).extension f)
    (hi : (ker i).formallySupported = 𝒥.formallySupported)
    (hi' : (ker i').formallySupported = ℒ.formallySupported) (h : ℒ ≤ 𝒥.extension f)
    (x : StrictK0 𝒥) :
    haveI := Flat.of_ker_le_extension hg hW'
    (cohK0EquivCohSupported i' hi').symm
        (homologyClass.{w₁, w₂} ℒ (strictK0Pullback f h x)) =
      (cohK0Pullback g ((cohK0EquivCohSupported i hi).symm
        (homologyClass.{w, w'} 𝒥 x) : CohK0 W) : CohK0 W') := by
  rw [homologyClass_strictK0Pullback.{w, w'},
    cohK0EquivCohSupported_symm_cohSupportedK0Pullback i i' f g hg hW' hi hi']

end Pullback

/-! ### Comparison with the derived category -/

section DerivedCategory

variable [HasDerivedCategory.{w''} X.Modules]

open _root_.DerivedCategory in
/-- The object of the derived category given by a strict complex with support in `Y = V(𝒥)` is
bounded, with homology in `Coh_Y(X)`. -/
theorem bounded_inf_homologyIn_Q_obj {E : CochainComplex X.Modules ℤ} (hE : 𝒥.strictComplexes E) :
    (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported) (Q.obj E) :=
  bounded_inf_homologyIn_Q_obj_iff.2 ⟨exists_finset_isZero_homology hE, cohSupported_homology hE⟩

/-- The homology class of a strict complex is that of the object it defines in the derived
category. -/
theorem homologyClass_of_eq_homologyClass_Q_obj
    [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]
    [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]
    (E : 𝒥.strictComplexes.FullSubcategory) :
    homologyClass 𝒥 (.of E) =
      (_root_.DerivedCategory.homologyClass (bounded_inf_homologyIn_Q_obj E.property) :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) := by
  rw [homologyClass_def, QuasiIsoK0.homologyClass_of_eq_homologyClass_Q_obj]

end DerivedCategory

end TauCeti.FormalScheme.IdealSheafData
