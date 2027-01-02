/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Higher direct image base change on affine opens

In a commutative square whose original morphism `f : X ⟶ Y` and new morphism `f' : X' ⟶ Y'` are
quasi-compact and quasi-separated, and with quasi-coherent coefficients, the comparison on sections
over an affine open `V` of the new base `Y'` agrees with the cohomology comparison on the inverse
images of `V` and an affine open `U` of the original base `Y`, where `V ≤ g ⁻¹ᵁ U` for
`g : Y' ⟶ Y`.

Let the square be cartesian, with `f` quasi-compact and quasi-separated. Bijectivity of these
cohomology comparisons on an affine cover of the new base implies that the sheaf comparison
is an isomorphism, and it is enough to consider the affine opens of `Y'` lying over members of a
family of affine opens of `Y` whose inverse images cover `Y'`. Surjectivity on sections over `V` is
likewise surjectivity of the cohomology comparison.

Over affine bases, for quasi-coherent coefficients and quasi-compact and quasi-separated
structure morphisms,
`isIso_higherDirectImageBaseChange_app_iff_bijective_cohomologyBaseChange` identifies the
isomorphism condition with bijectivity of `cohomologyBaseChange`. The ring map need not be flat.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules TensorProduct

universe u

noncomputable section

namespace CategoryTheory

open Scheme.Modules Scheme.Hom TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

namespace CommSq

variable (H : CommSq g' f' f g) (q : ℕ) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] (M : X.Modules) [M.IsQuasicoherent]

/-- In a commutative square with `f` and `f'` quasi-compact and quasi-separated, let `M` be
quasi-coherent, and let `U` and `V ≤ g⁻¹ U` be affine opens of the original base `Y` and the new
base `Y'`. After the affine sections and restriction identifications, higher direct image base
change on sections over `V` agrees on all tensors with the canonical cohomology base change map for
the restrictions over `U` and `V`. -/
theorem higherDirectImageSectionsLinearEquiv_comp_higherDirectImageBaseChange_appₗ
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) :
    let N := (f.higherDirectImage q).obj M
    let := (g.appLE U V hVU).hom.toAlgebra
    let := Module.compHom Γ((pullback g).obj N, V) (g.appLE U V hVU).hom
    let := IsScalarTower.of_compHom Γ(Y, U) Γ(Y', V) Γ((pullback g).obj N, V)
    let := f.preimageOverAffineOpen hU
    let := f'.preimageOverAffineOpen hV
    let hle := H.preimage_le_preimage_of_le hVU
    let H₀ : CommSq (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) hle)
        ((f' ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(Y', V))) ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(Y, U)))
        (Spec.map (g.appLE U V hVU)) := by
      rw [f.preimageOverAffineOpen_over hU, f'.preimageOverAffineOpen_over hV, hU.isoSpec_hom,
        hV.isoSpec_hom]
      exact H.commSq_resLE_preimage hVU
    f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV ∘
        ((higherDirectImageBaseChange H.w q).app M).appₗ V ∘
        (g.isBaseChange_pullbackSectionsLE_appLE N hU hV hVU).equiv =
      g'.cohomologyResLETransport M q hle ∘
        cohomologyOnBaseChange H₀ _ q ⊤ ∘
        LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _
          (f.higherDirectImageSectionsLinearEquiv M q hU) := by
  intro N _ _ _ _ _ hle H₀
  funext z
  simp only [Function.comp_apply]
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a s =>
    obtain ⟨c, rfl⟩ := (f.higherDirectImageSectionsAddEquiv M q hU).surjective s
    rw [IsBaseChange.equiv_tmul, LinearMap.coe_toLinearMapOfCompHom,
      LinearMap.map_smul, LinearEquiv.map_smul,
      LinearEquiv.baseChange_tmul,
      cohomologyOnBaseChange_tmul (R := Γ(Y, U)) (R' := Γ(Y', V)) H₀,
      cohomologyResLETransport_smul,
      higherDirectImageSectionsLinearEquiv_higherDirectImageSectionsAddEquiv]
    let κ := f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV
    let φ := (higherDirectImageBaseChange H.w q).app M
    rw [higherDirectImageSectionsAddEquiv_eq_cohomologyOnToHigherDirectImage]
    exact congrArg (a • ·) ((congrArg κ (φ.appₗ_apply V _)).trans
        (higherDirectImageSectionsLinearEquiv_higherDirectImageBaseChange_app_app H.w q M
          hV hVU c))

end CommSq

namespace IsPullback

/-- Bijectivity of the degree-`q` cohomology comparison after extending scalars from the
coordinate ring of `U` on the original base `Y` to that of `V` on the new base `Y'`. The
coefficients are restricted to the inverse image of `U` and pulled back to the inverse image
of `V`. -/
abbrev BijectiveCohomologyBaseChangeOfAffineOpens
    (H : IsPullback g' f' f g) (q : ℕ) (M : X.Modules)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) : Prop :=
  let := (g.appLE U V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  let H₀ := H.isPullback_resLE_preimage hU hV hVU
  Function.Bijective (cohomologyBaseChange H₀.toCommSq
    ((pullback (f ⁻¹ᵁ U).ι).obj M) q)

variable (H : IsPullback g' f' f g) (q : ℕ) [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent]

/-- On sections over the affine open `V` of the new base `Y'`, the canonical higher direct image
comparison is identified, by bijections of its source and target, with the canonical cohomology
comparison for the restrictions over `U` and `V`. Hence one is bijective, respectively surjective,
exactly when the other is. -/
private theorem bijective_iff_and_surjective_iff_higherDirectImageBaseChange_app_app
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := (g.appLE U V hVU).hom.toAlgebra
    letI := f.preimageOverAffineOpen hU
    letI := f'.preimageOverAffineOpen hV
    (Function.Bijective (((higherDirectImageBaseChange H.w q).app M).app V) ↔
      H.BijectiveCohomologyBaseChangeOfAffineOpens q M hU hV hVU) ∧
    (Function.Surjective (((higherDirectImageBaseChange H.w q).app M).app V) ↔
      Function.Surjective (cohomologyBaseChange (H.isPullback_resLE_preimage hU hV hVU).toCommSq
        ((pullback (f ⁻¹ᵁ U).ι).obj M) q)) := by
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  let hle := H.toCommSq.preimage_le_preimage_of_le hVU
  let C := (pullback (f ⁻¹ᵁ U).ι).obj M
  let N := (f.higherDirectImage q).obj M
  let φ := (higherDirectImageBaseChange H.w q).app M
  -- `f'⁻¹ V ⟶ f⁻¹ U` is the base change of `f⁻¹ U` along `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`.
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj N, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(Y, U) Γ(Y', V) Γ((pullback g).obj N, V)
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  let H₀ := (H.isPullback_resLE_preimage hU hV hVU).toCommSq
  let eS := (g.isBaseChange_pullbackSectionsLE_appLE N hU hV hVU).equiv
  let κ := f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV
  let eU := (f.higherDirectImageSectionsLinearEquiv M q hU).baseChange Γ(Y, U) Γ(Y', V) _ _
  let eC := (cohomologyOnTopBaseLinearEquiv C Γ(Y, U) q).baseChange Γ(Y, U) Γ(Y', V) _ _
  let eC' := cohomologyOnTopBaseLinearEquiv
    ((pullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) hle)).obj C) Γ(Y', V) q
  let t := Equiv.ofBijective _ (g'.bijective_cohomologyResLETransport M q hle)
  let a := (eS.symm.trans (eU.trans eC)).toEquiv
  let b := κ.toEquiv.trans (t.symm.trans eC'.toEquiv)
  suffices h : b ∘ φ.app V = cohomologyBaseChange H₀ C q ∘ a from
    ⟨(EquivLike.comp_bijective _ b).symm.trans
        ((iff_of_eq (congrArg _ h)).trans (EquivLike.bijective_comp a _)),
      (EquivLike.comp_surjective _ b).symm.trans
        ((iff_of_eq (congrArg _ h)).trans (EquivLike.surjective_comp a _))⟩
  funext x
  obtain ⟨x, rfl⟩ := eS.surjective x
  have h₁ := congrFun
    (H.toCommSq.higherDirectImageSectionsLinearEquiv_comp_higherDirectImageBaseChange_appₗ
      q M hU hV hVU) x
  have h₂ := LinearMap.congr_fun (cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange H₀ C q)
    (eU x)
  have h₃ : t.symm (κ (φ.app V (eS x))) = cohomologyOnBaseChange H₀ C q ⊤ (eU x) :=
    t.symm_apply_eq.mpr ((congrArg κ (φ.appₗ_apply V _)).symm.trans h₁)
  have h₄ : eS.symm (eS x) = x := eS.symm_apply_apply x
  exact (congrArg eC' h₃).trans
    (h₂.trans (congrArg (fun y ↦ cohomologyBaseChange H₀ C q (eC (eU y))) h₄.symm))

/-- The affine cohomology comparison is bijective exactly when the canonical higher direct
image comparison is bijective on sections over the affine open `V` of the new base `Y'`. -/
theorem
    bijective_higherDirectImageBaseChange_app_app_iff_bijectiveCohomologyBaseChangeOfAffineOpens
    {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    Function.Bijective (((higherDirectImageBaseChange H.w q).app M).app V) ↔
      H.BijectiveCohomologyBaseChangeOfAffineOpens q M hU hV hVU :=
  (H.bijective_iff_and_surjective_iff_higherDirectImageBaseChange_app_app q M hU hV hVU).1

/-- The affine cohomology comparison is surjective exactly when the canonical higher direct
image comparison is surjective on sections over the affine open `V` of the new base `Y'`. -/
theorem surjective_higherDirectImageBaseChange_app_app_iff_surjective_cohomologyBaseChange
    {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := (g.appLE U V hVU).hom.toAlgebra
    letI := f.preimageOverAffineOpen hU
    letI := f'.preimageOverAffineOpen hV
    Function.Surjective (((higherDirectImageBaseChange H.w q).app M).app V) ↔
      Function.Surjective (cohomologyBaseChange (H.isPullback_resLE_preimage hU hV hVU).toCommSq
        ((pullback (f ⁻¹ᵁ U).ι).obj M) q) :=
  (H.bijective_iff_and_surjective_iff_higherDirectImageBaseChange_app_app q M hU hV hVU).2

/-- To check higher direct image base change, choose an affine cover `V` of the new base `Y'`
and, for each member `V j`, an affine open `U (i j)` of the original base `Y` with
`V j ≤ g ⁻¹ᵁ U (i j)`. It suffices to check the associated comparison on each `V j`. -/
theorem isIso_higherDirectImageBaseChange_app_of_baseAffineCover
    {ι J : Type*} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (V : J → Y'.Opens) (hV : ∀ j, IsAffineOpen (V j)) (hcov : ⨆ j, V j = ⊤)
    (i : J → ι) (hVU : ∀ j, V j ≤ g ⁻¹ᵁ U (i j))
    (hBC : ∀ j, H.BijectiveCohomologyBaseChangeOfAffineOpens q M (hU (i j)) (hV j) (hVU j)) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  refine Scheme.Modules.Hom.isIso_of_bijective_app
    (M := (pullback g).obj ((f.higherDirectImage q).obj M))
    (N := (f'.higherDirectImage q).obj ((pullback g').obj M)) _ hV hcov fun j ↦ ?_
  have hiff :=
    H.bijective_higherDirectImageBaseChange_app_app_iff_bijectiveCohomologyBaseChangeOfAffineOpens
      q M (hU (i j)) (hV j) (hVU j)
  exact hiff.mpr (hBC j)

/-- To check higher direct image base change along `g : Y' ⟶ Y`, it suffices to choose affine
opens `U i` of `Y` whose inverse images cover `Y'`, and to check the cohomology comparison for
every affine open `V` of `Y'` contained in some `g ⁻¹ᵁ U i`. -/
theorem isIso_higherDirectImageBaseChange_app_of_forall_affineOpens
    {ι : Type*} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, g ⁻¹ᵁ U i = ⊤)
    (hBC : ∀ (i) (V : Y'.Opens) (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U i),
      H.BijectiveCohomologyBaseChangeOfAffineOpens q M (hU i) hV hVU) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) :=
  let J := {p : Y'.Opens × ι // IsAffineOpen p.1 ∧ p.1 ≤ g ⁻¹ᵁ U p.2}
  H.isIso_higherDirectImageBaseChange_app_of_baseAffineCover q M (J := J) U hU
    (fun j ↦ j.val.1) (fun j ↦ j.property.1)
    (Y'.isBasis_affineOpens.isOpenCover_mem_and_le hcov)
    (fun j ↦ j.val.2) (fun j ↦ j.property.2) fun j ↦ hBC _ _ j.property.1 j.property.2

end IsPullback

end CategoryTheory

namespace CategoryTheory.CommSq

open scoped ChangeOfRings
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Hom

variable {X X' : Scheme.{u}} {g' : X' ⟶ X}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))]

local notation "f₀" => X ↘ Spec (CommRingCat.of R)
local notation "f₁" => X' ↘ Spec (CommRingCat.of S)
local notation "g₀" => Spec.map (CommRingCat.ofHom (algebraMap R S))

variable (H : CommSq g' (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (M : X.Modules) [M.IsQuasicoherent]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
  [QuasiCompact (X' ↘ Spec (.of S))] [QuasiSeparated (X' ↘ Spec (.of S))]

private theorem higherDirectImageBaseChange_app_app_top_pullbackSections
    (q : ℕ) (x : Cohomology M q) :
    ((higherDirectImageBaseChange H.w q).app M).app ⊤
        ((g₀).pullbackSections _ ⊤
          ((f₀).cohomologyHigherDirectImageGlobalSectionsLinearEquiv M q R x)) =
      (f₁).cohomologyHigherDirectImageGlobalSectionsLinearEquiv ((pullback g').obj M) q S
        (g'.cohomologyPullback M q x) := by
  rw [cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply,
    cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply,
    ← Scheme.Hom.pullbackSectionsLE_top]
  refine (higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv H.w q M
    (isAffineOpen_top _) (isAffineOpen_top _) (g₀).preimage_top.ge _).trans ?_
  let M' := (pullback g').obj M
  apply congrArg ((f₁).higherDirectImageSectionsAddEquiv M' q (isAffineOpen_top _))
  let e := cohomologyOnTopBaseLinearEquiv M R q
  let e' := cohomologyOnTopBaseLinearEquiv M' S q
  let z : cohomologyOn M' q ⊤ := g'.cohomologyOnPullback M q ⊤ (e.symm x)
  have hz : e' z = g'.cohomologyPullback M q (e (e.symm x)) :=
    g'.cohomologyOnTopBaseLinearEquiv_cohomologyOnPullback R S M q (e.symm x)
  -- The inverse images `f₁ ⁻¹ᵁ ⊤` and `g' ⁻¹ᵁ (f₀ ⁻¹ᵁ ⊤)` are definitionally `⊤`.
  -- Thus the restriction is the identity, and `e'` acts on this same top-open cohomology.
  refine (congrArg (fun k ↦ k z) (cohomologyOnRes_refl M' q ⊤)).trans ?_
  exact (LinearEquiv.eq_symm_apply e').2 (hz.trans (congrArg _ (e.apply_symm_apply x)))

/-- In a commuting square over affine bases, for quasi-coherent coefficients and quasi-compact,
quasi-separated structure morphisms, the higher direct image comparison is an isomorphism
exactly when the canonical scalar extension map on cohomology is bijective. In a cartesian
square this gives the affine reduction used in
[Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH). -/
theorem isIso_higherDirectImageBaseChange_app_iff_bijective_cohomologyBaseChange
    (q : ℕ) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) ↔
      Function.Bijective (cohomologyBaseChange H M q) := by
  let N := ((f₀).higherDirectImage q).obj M
  let P := (pullback g₀).obj N
  let Q := ((f₁).higherDirectImage q).obj ((pullback g').obj M)
  let φ : P ⟶ Q := (higherDirectImageBaseChange H.w q).app M
  let α := CommRingCat.ofHom (algebraMap R S)
  let t := (ModuleCat.extendScalarsAlgebraMapIso (S := S) (moduleSpecΓFunctor.obj N)).symm
  let eBC := (α.moduleSpecΓPullbackIso N).toLinearEquiv
  let a := ((M.cohomologyHigherDirectImageSpecΓLinearEquiv R q).baseChange R S _ _).trans
    (t.toLinearEquiv.trans eBC)
  let b := ((pullback g').obj M).cohomologyHigherDirectImageSpecΓLinearEquiv S q
  let ψ := (moduleSpecΓFunctor (R := .of S)).map φ
  -- The affine scalar extension comparison reduces the square to pullback on unit tensors.
  have hc : ψ.hom ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ cohomologyBaseChange H M q := by
    refine LinearMap.ext_one_tmul fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, cohomologyBaseChange_tmul, one_smul, a, b]
    let s := M.cohomologyHigherDirectImageSpecΓLinearEquiv R q x
    have ht : t.toLinearEquiv (1 ⊗ₜ[R] s) = (1 : S) ⊗ₜ[R, algebraMap R S] s :=
      (Iso.toLinearEquiv_apply t _).trans (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ 1 s)
    -- Forget the scalar action before applying the comparison on sections of the top open.
    apply Q.moduleSpecΓAddEquiv.injective
    rw [ht, φ.moduleSpecΓAddEquiv_naturality]
    have hpb : P.moduleSpecΓAddEquiv (eBC ((1 : S) ⊗ₜ[R, algebraMap R S] s)) =
        (g₀).pullbackSections N ⊤ (N.moduleSpecΓAddEquiv s) := by
      refine (congrArg P.moduleSpecΓAddEquiv
        (Iso.toLinearEquiv_apply (α.moduleSpecΓPullbackIso N) _)).trans ?_
      rw [α.moduleSpecΓPullbackIso_hom]
      simpa only [AddEquiv.symm_apply_apply, Scheme.Hom.pullbackSectionsLE_top] using
        α.moduleSpecΓPullback_app_one_tmul_eq_pullbackSectionsLE N (N.moduleSpecΓAddEquiv s)
    refine (congrArg (φ.app ⊤) hpb).trans ?_
    simpa only [s, N, Q, cohomologyHigherDirectImageSpecΓLinearEquiv_apply,
      Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv_apply, AddEquiv.apply_symm_apply,
      Scheme.Hom.cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply] using
      H.higherDirectImageBaseChange_app_app_top_pullbackSections M q x
  -- Global sections detect isomorphisms here; the two equivalences then cancel.
  have : P.IsQuasicoherent := inferInstanceAs ((pullback g₀).obj N).IsQuasicoherent
  have : Q.IsQuasicoherent := inferInstanceAs
    (((f₁).higherDirectImage q).obj ((pullback g').obj M)).IsQuasicoherent
  have hIso : IsIso φ ↔ IsIso ψ :=
    ⟨fun _ ↦ inferInstanceAs (IsIso ((moduleSpecΓFunctor (R := .of S)).map φ)),
      fun (_ : IsIso ((moduleSpecΓFunctor (R := .of S)).map φ)) ↦
        Scheme.Modules.isIso_of_isIso_moduleSpecΓFunctor_map φ⟩
  exact hIso.trans ((ConcreteCategory.isIso_iff_bijective ψ).trans
    (LinearEquiv.bijective_iff_of_comp_eq a b hc.symm))

end CategoryTheory.CommSq
