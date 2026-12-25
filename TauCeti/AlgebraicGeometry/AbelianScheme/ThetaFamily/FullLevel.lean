/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.GlobalSections
public import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.UnramifiedTorsion
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator

/-!
# Full level structures on objects of theta families

Let `X` be a theta family for PEL data `D` over a CM field `E`. This file defines full
level structures on the objects of `X` over a ring `R`, and shows that they pull back along local
homomorphisms from `R` to fields of characteristic zero, such as `ℂ`.

A full level structure on an object `x` over `R` is an injective `𝓞_E`-linear map from
`(𝔸_f / Ô)ⁿ` to the sections of the abelian scheme of `x` that extends the level points, together
with the Weil pairing: for every ring map `κ : R → ℂ` there is a unit `ε` of the integral finite
adeles of `ℚ` such that, for `y, z ∈ 𝔸_fⁿ` whose classes are killed by `m`, lifts of the
translations by the sections at these classes to the `m`-th tensor power of the line bundle commute
on the products of `m` coordinates up to a scalar `c` with `κ c = ψ_f (ε m ξ zᴴ y)`.

## Main definitions

* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure`: full level structures.

## Main results

* `TauCeti.PELData.ThetaFamily.Object.leftTranslation_comp_pullbackLeftPullbackSndIso_inv_fst`:
  the comparison map from the abelian scheme of `b ≫ x` to that of `x` intertwines the
  translations by a pulled-back section and by the section.
* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure.exists_isSectionLift`: over a local ring,
  translations by torsion sections lift linearly to tensor powers of the line bundle.
* `apply_apply_tensorPowProdSection_eq_smul_apply_apply_pullback` (in
  `TauCeti.PELData.ThetaFamily.Object`): commutators of lifts of translations on products of
  coordinates pull back along ring homomorphisms from `R` to a field.
* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure.exists_pullback`: full level structures
  pull back along local homomorphisms to fields of characteristic zero.

## References

* Adapted from `New.ThetaObject.baseHom`, `New.ThetaObject.FullLevelStructure`,
  `New.ThetaObject.FullLevelStructure.exists_isTranslationLift` and
  `New.ThetaObject.FullLevelStructure.exists_pullback` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField TauCeti.AlgebraicGeometry
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.PELData.ThetaFamily.Object

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type u} [Fintype n] {D : PELData E Φ φ₀ n} {S T T' : Scheme.{u}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}

/-- The comparison map from the abelian scheme of `b ≫ x` to that of `x` intertwines the
translation by a pulled-back section with the translation by the section. -/
theorem leftTranslation_comp_pullbackLeftPullbackSndIso_inv_fst (x : X.Object T) (b : T' ⟶ T)
    (z : 𝟙_ (Over T) ⟶ x.datum.toOver) :
    (leftTranslation (x.pullSection b z)).hom.left ≫
        (Limits.pullbackLeftPullbackSndIso X.toThetaDatum.toOver.hom x b).inv ≫
          Limits.pullback.fst _ _ =
      ((Limits.pullbackLeftPullbackSndIso X.toThetaDatum.toOver.hom x b).inv ≫
        Limits.pullback.fst _ _) ≫ (leftTranslation z).hom.left := by
  rw [leftTranslation_hom, leftTranslation_hom]
  exact TauCeti.MonObj.mulLeft_left_comp_pullbackLeftPullbackSndIso_inv_fst _ _
    (pullSection_left_fst x b z)


variable (X) in
/-- **Full level structures**. A full level structure on an object `x` over a ring `R` is
an injective `𝓞_E`-linear map from `(𝔸_f / Ô)ⁿ` to the sections of the abelian scheme of `x` that
extends the level points, such that for every ring map `κ : R → ℂ` there is a unit `ε` of the
integral finite adeles of `ℚ` with: for `y, z ∈ 𝔸_fⁿ` whose classes are killed by `m`, lifts of
the translations by the sections at these classes to the `m`-th tensor power of the line bundle
commute on the products of `m` coordinates up to a scalar `c` with `κ c = ψ_f (ε m ξ zᴴ y)`. -/
@[ext]
structure FullLevelStructure {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) where
  /-- The sections at all torsion classes. -/
  torsionPoint :
    (n → AdeleQuotient (𝓞 E) E) →+ Additive (𝟙_ (Over (Spec (.of R))) ⟶ x.datum.toOver)
  /-- The sections are `𝓞_E`-linear through the action. -/
  torsionPoint_smul (a : 𝓞 E) (l : n → AdeleQuotient (𝓞 E) E) :
    (torsionPoint (a • l)).toMul = (torsionPoint l).toMul ≫ (x.datum.action a).asHom.hom.hom.hom
  /-- Distinct classes have distinct sections. -/
  torsionPoint_injective : Function.Injective torsionPoint
  /-- The sections extend the level points. -/
  torsionPoint_levelTorsion (l : D.levelTorsion) : torsionPoint l = x.datum.levelPoint l
  /-- The Weil pairing, read through commutators of lifts of translations. -/
  exists_zhatUnit_weilPairing (κ : R →+* ℂ) : ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ (m : ℕ)
      (y z : n → FiniteAdeleRing (𝓞 E) E), m • adelicClass y = 0 → m • adelicClass z = 0 →
    ∃ c : R, (κ c : ℂ) = GlobalNumberFields.finiteAdeleAddChar E
        (zhatUnitsMap E ε * (m * (algebraMap E (FiniteAdeleRing (𝓞 E) E) D.xi * (star z ⬝ᵥ y)))) ∧
      ∀ Φ' Ψ' : Γ(TauCeti.tensorPow x.datum.lineBundle.obj m, ⊤) →
          Γ(TauCeti.tensorPow x.datum.lineBundle.obj m, ⊤),
        (leftTranslation (torsionPoint (adelicClass y)).toMul).hom.left.IsSectionLift
          (TauCeti.tensorPow x.datum.lineBundle.obj m) (TauCeti.tensorPow x.datum.lineBundle.obj m)
          Φ' →
        (leftTranslation (torsionPoint (adelicClass z)).toMul).hom.left.IsSectionLift
          (TauCeti.tensorPow x.datum.lineBundle.obj m) (TauCeti.tensorPow x.datum.lineBundle.obj m)
          Ψ' →
        ∀ i : Fin m → D.dualTorsion,
          Φ' (Ψ' (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i))) =
            c • Ψ' (Φ' (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i)))

/-- The section of a full level structure at a class killed by `m` is killed by `m`. -/
theorem FullLevelStructure.torsionPoint_pow_eq_one {R : Type u} [CommRing R]
    {x : X.Object (Spec (.of R))} (e : FullLevelStructure X x) {m : ℕ}
    {l : n → AdeleQuotient (𝓞 E) E} (hl : m • l = 0) : (e.torsionPoint l).toMul ^ m = 1 := by
  have := congrArg Additive.toMul (map_nsmul e.torsionPoint m l)
  rw [hl, map_zero, toMul_zero, toMul_nsmul] at this
  exact this.symm

/-- Over a local ring, the translation by a section of a full level structure at a class killed by
`m` lifts linearly to the `m`-th tensor power of the line bundle. -/
theorem FullLevelStructure.exists_isSectionLift {R : Type u} [CommRing R] [IsLocalRing R]
    {x : X.Object (Spec (.of R))} (e : FullLevelStructure X x) {m : ℕ}
    {l : n → AdeleQuotient (𝓞 E) E} (hl : m • l = 0) :
    ∃ Φ' : Γ(TauCeti.tensorPow x.datum.lineBundle.obj m, ⊤) →ₗ[R]
        Γ(TauCeti.tensorPow x.datum.lineBundle.obj m, ⊤),
      (leftTranslation (e.torsionPoint l).toMul).hom.left.IsSectionLift
        (TauCeti.tensorPow x.datum.lineBundle.obj m) (TauCeti.tensorPow x.datum.lineBundle.obj m)
        Φ' := by
  rw [← InvertibleSheaf.tensorPow_obj]
  refine exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing.2 ?_
  rw [LineBundleClass.mk_tensorPow]
  exact x.hasClassLaws.parallelogramLaw.mem_pairingKernel_pow (e.torsionPoint_pow_eq_one hl)

/-- The pull-back of the sections of a full level structure along a local homomorphism `R → K` to
a field of characteristic zero is injective. -/
theorem FullLevelStructure.pullSection_comp_torsionPoint_injective {R : Type u} [CommRing R]
    [IsLocalRing R] {x : X.Object (Spec (.of R))} (e : FullLevelStructure X x) {K : Type u}
    [Field K] [CharZero K] (φ : R →+* K) [IsLocalHom φ] :
    Function.Injective ((MonoidHom.toAdditive
      (x.pullSection (Spec.map (CommRingCat.ofHom φ)))).comp e.torsionPoint) := by
  -- a section killed by `m ≠ 0` that becomes trivial over `K` is trivial, since `m` is invertible
  -- in `R`
  set b := Spec.map (CommRingCat.ofHom φ)
  refine (injective_iff_map_eq_zero _).2 fun l hl ↦
    (injective_iff_map_eq_zero e.torsionPoint).1 e.torsionPoint_injective l ?_
  obtain ⟨m, hm0, hm⟩ := NumberField.FiniteAdeleRing.exists_nsmul_adeleQuotient_eq_zero l
  have hmR : IsUnit ((m : ℤ) : R) := by
    rw [Int.cast_natCast]
    exact isUnit_of_map_unit φ _ (by simpa using hm0)
  have hn : IsUnit ((m : ℤ) : Γ(Spec (.of R), ⊤)) :=
    (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) _).2 hmR
  have : PreconnectedSpace (𝟙_ (Over (Spec (.of R)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  have : Nonempty (Over.mk b).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hs : (e.torsionPoint l).toMul ^ (m : ℤ) = 1 := by
    rw [zpow_natCast]
    exact e.torsionPoint_pow_eq_one hm
  have h1 : x.pullSection b (e.torsionPoint l).toMul = 1 := congrArg Additive.toMul hl
  have key := x.datum.toAbelianScheme.eq_of_zpow_eq_one_of_comp_eq hn hs (one_zpow _)
    (SemiCartesianMonoidalCategory.toUnit (Over.mk b)) (hom_ext_fst (X := X) x ?_)
  · exact congrArg Additive.ofMul key
  · have h2 := pullSection_left_fst x b (e.torsionPoint l).toMul
    rw [h1] at h2
    have h3 := GroupScheme.pullback_mapGrp_one_left_fst (b ≫ x) (Grp.mk X.toThetaDatum.toOver)
      (𝟙_ (Over (Spec (.of K))))
    have h4 := GroupScheme.pullback_mapGrp_one_left_fst x (Grp.mk X.toThetaDatum.toOver)
      (Over.mk b)
    rw [MonObj.comp_one]
    -- `x.datum.toOver.left` is the pullback of `X.toThetaDatum.toOver.left` along `x` only up to
    -- unfolding, so neither the goal nor `h3` is type-correct for `rw`. The steps below use
    -- definitional equalities: `Over.comp_left` and `Over.toUnit_left` on the goal, which make
    -- `Category.assoc` apply; `Over.tensorUnit_hom`, which makes `(𝟙_ (Over _)).hom ≫ f` an
    -- instance of `Category.id_comp`; `Over.mk_hom` in `h4`; and `Grp.mk X.toThetaDatum.toOver`
    -- having `X.toThetaDatum.toOver` as underlying object, so that `h3` and `h4` are about the
    -- pullbacks in `h2` and in the goal.
    refine (Category.assoc _ _ _).trans (h2.symm.trans (h3.trans ?_))
    refine (Category.id_comp _).trans ((Category.assoc _ _ _).trans h4.symm)

/-- **Commutators of lifts of translations pull back to fields.** Let `x` be an object over a ring
`R`, `φ : R → K` a ring homomorphism to a field and `z`, `w` sections of the abelian scheme of
`x`. If lifts `Φ`, `Ψ` of the translations by `z`, `w` to the `m`-th tensor power of the line
bundle commute on a product of `m` coordinates up to `c`, then any lifts `Φ'`, `Ψ'` of the
translations by the pulled-back sections commute on the corresponding product of coordinates up
to `φ c`. -/
theorem apply_apply_tensorPowProdSection_eq_smul_apply_apply_pullback {R : Type u} [CommRing R]
    (x : X.Object (Spec (.of R))) {K : Type u} [Field K] (φ : R →+* K) {m : ℕ}
    {z w : 𝟙_ (Over (Spec (.of R))) ⟶ x.datum.toOver}
    {Φ Ψ : Γ(TauCeti.tensorPow x.datum.lineBundle.obj m, ⊤) →
      Γ(TauCeti.tensorPow x.datum.lineBundle.obj m, ⊤)}
    (hΦ : (leftTranslation z).hom.left.IsSectionLift (TauCeti.tensorPow x.datum.lineBundle.obj m)
      (TauCeti.tensorPow x.datum.lineBundle.obj m) Φ)
    (hΨ : (leftTranslation w).hom.left.IsSectionLift (TauCeti.tensorPow x.datum.lineBundle.obj m)
      (TauCeti.tensorPow x.datum.lineBundle.obj m) Ψ)
    {Φ' Ψ' : Γ(TauCeti.tensorPow
        (Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).lineBundle.obj m, ⊤) →
      Γ(TauCeti.tensorPow
        (Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).lineBundle.obj m, ⊤)}
    (hΦ' : Scheme.Hom.IsSectionLift
      (leftTranslation (x.pullSection (Spec.map (CommRingCat.ofHom φ)) z)).hom.left
      (TauCeti.tensorPow
        (Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).lineBundle.obj m)
      (TauCeti.tensorPow
        (Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).lineBundle.obj m) Φ')
    (hΨ' : Scheme.Hom.IsSectionLift
      (leftTranslation (x.pullSection (Spec.map (CommRingCat.ofHom φ)) w)).hom.left
      (TauCeti.tensorPow
        (Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).lineBundle.obj m)
      (TauCeti.tensorPow
        (Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).lineBundle.obj m) Ψ')
    {c : R} (i : Fin m → D.dualTorsion)
    (hc : Φ (Ψ (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i))) =
      c • Ψ (Φ (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i)))) :
    Φ' (Ψ' (Scheme.Modules.tensorPowProdSection
        ((Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).coordinate ∘ i))) =
      φ c • Ψ' (Φ' (Scheme.Modules.tensorPowProdSection
        ((Object.datum (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x)).coordinate ∘ i))) := by
  set b := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨P₁, hP₁, hP₁c⟩ := (isSectionLift_fst (X := X) x).exists_isSectionLift_comp_eq
    ((isSectionLift_fst (X := X) (b ≫ x)).of_eq
      ((Category.assoc _ _ _).trans (Limits.pullbackLeftPullbackSndIso_inv_fst _ _ _)).symm)
  obtain ⟨P, hP, hPc⟩ := hP₁.exists_isSectionLift_tensorPow m
  have hs : P (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i)) =
      Scheme.Modules.tensorPowProdSection ((Object.datum (X := X) (b ≫ x)).coordinate ∘ i) :=
    (hPc _).trans (congrArg _ (funext fun j ↦ hP₁c _))
  have hK := (AbelianScheme.baseRingToGlobalSections_bijective
    (Object.datum (X := X) (b ≫ x)).toAbelianScheme).2
  -- the instance arguments are anonymous, and the abelian schemes are pullbacks only up to
  -- definitional unfolding, so the structure maps are passed explicitly
  have key := @Scheme.Hom.IsSectionLift.apply_apply_eq_smul_apply_apply R K _ _
    x.datum.toOver.left (Object.datum (X := X) (b ≫ x)).toOver.left
    (OverClass.fromOver x.datum.toOver)
    (OverClass.fromOver (Object.datum (X := X) (b ≫ x)).toOver) φ _ _ _ P
    (SheafOfModules.isInvertible_tensorPow _ m)
    hK hP ((Category.assoc _ _ _).trans (Limits.pullbackLeftPullbackSndIso_inv_fst_snd _ _ _))
    _ _ _ _
    (leftTranslation_comp_pullbackLeftPullbackSndIso_inv_fst x b _)
    (leftTranslation_comp_pullbackLeftPullbackSndIso_inv_fst x b _) _ _ _ _ _ _
    hΦ hΨ hΦ' hΨ' _ _ hc
  rw [← hs]
  exact key

/-- **Full level structures pull back to fields**. A full level structure on an object
over a local ring `R` pulls back to one on the pull-back of the object along a local homomorphism
`φ : R → K` to a field of characteristic zero, whose sections are the pulled-back sections. -/
theorem FullLevelStructure.exists_pullback {R : Type u} [CommRing R] [IsLocalRing R]
    {x : X.Object (Spec (.of R))} (e : FullLevelStructure X x) {K : Type u} [Field K] [CharZero K]
    (φ : R →+* K) [IsLocalHom φ] :
    ∃ e' : FullLevelStructure X (Spec.map (CommRingCat.ofHom φ) ≫ x),
      ∀ l, (e'.torsionPoint l).toMul =
        x.pullSection (Spec.map (CommRingCat.ofHom φ)) (e.torsionPoint l).toMul := by
  set b := Spec.map (CommRingCat.ofHom φ)
  refine ⟨{ torsionPoint := (MonoidHom.toAdditive (x.pullSection b)).comp e.torsionPoint
            torsionPoint_smul := fun a l ↦
              (congrArg (x.pullSection b) (e.torsionPoint_smul a l)).trans
                (pullSection_comp_action x b _ a)
            torsionPoint_injective := e.pullSection_comp_torsionPoint_injective φ
            torsionPoint_levelTorsion := fun l ↦
              (congrArg (fun p ↦ x.pullSection b (Additive.toMul p))
                (e.torsionPoint_levelTorsion l)).trans (pullSection_levelPoint x b l)
            exists_zhatUnit_weilPairing := fun κ ↦ ?_ }, fun l ↦ rfl⟩
  obtain ⟨ε, hε⟩ := e.exists_zhatUnit_weilPairing (κ.comp φ)
  refine ⟨ε, fun m y z hy hz ↦ ?_⟩
  obtain ⟨c, hc, hcomm⟩ := hε m y z hy hz
  obtain ⟨Φ₀, hΦ₀⟩ := e.exists_isSectionLift hy
  obtain ⟨Ψ₀, hΨ₀⟩ := e.exists_isSectionLift hz
  exact ⟨φ c, hc, fun Φ' Ψ' hΦ' hΨ' i ↦
    apply_apply_tensorPowProdSection_eq_smul_apply_apply_pullback x φ hΦ₀ hΨ₀ hΦ' hΨ' i
      (hcomm Φ₀ Ψ₀ hΦ₀ hΨ₀ i)⟩

end TauCeti.PELData.ThetaFamily.Object
