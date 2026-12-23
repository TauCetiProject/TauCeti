/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.RingTheory.Algebraic.Integral
public import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.Rigidity
public import TauCeti.AlgebraicGeometry.AbelianScheme.UnramifiedTorsion
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Translation
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.TensorPow
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Full level structures on objects of theta families

Let `X` be a theta family for PEL data `D` over a CM field `E` (AS 6.1). This file defines full
level structures on the objects of `X` over a ring `R`, and shows that they pull back along local
homomorphisms `R → ℂ` (AS 6.1 (a)).

A full level structure on an object `x` over `R` is an injective `𝓞_E`-linear map from
`(𝔸_f / Ô)ⁿ` to the sections of the abelian scheme of `x` that extends the level points, together
with the Weil pairing: for every ring map `κ : R → ℂ` there is a unit `ε` of the integral finite
adeles of `ℚ` such that, for `y, z ∈ 𝔸_fⁿ` whose classes are killed by `m`, lifts of the
translations by the sections at these classes to the `m`-th tensor power of the line bundle commute
on the products of `m` coordinates up to a scalar `c` with `κ c = ψ_f (ε m ξ zᴴ y)`.

## Main definitions

* `TauCeti.PELData.ThetaFamily.Object.baseHom`: the structure map `𝓞_E → R` of an object over
  `Spec R`.
* `TauCeti.PELData.ThetaFamily.Object.pullSection`: pull-back of sections of the abelian scheme of
  an object `x` along `b : T' ⟶ T`, to sections of that of `b ≫ x`.
* `TauCeti.PELData.ThetaFamily.Object.pullbackMap`: the comparison map from the abelian scheme of
  `b ≫ x` to that of `x`.
* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure`: full level structures.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.surjective_baseRingToGlobalSections_of_isAlgClosed`:
  global functions on an abelian variety over an algebraically closed field are constant.
* `NumberField.exists_nsmul_adeleQuotient_eq_zero`: `(𝔸_f / Ô)ⁿ` is torsion.
* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.mem_pairingKernel_pow`: under the
  parallelogram law, a point killed by `m` is in the kernel of the pairing of `cᵐ`.
* `TauCeti.PELData.ThetaFamily.Object.leftTranslation_comp_pullbackMap`: the comparison map
  intertwines the translations by a pulled-back section and by the section.
* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure.exists_isSectionLift`: over a local ring,
  translations by torsion sections lift linearly to tensor powers of the line bundle.
* `TauCeti.PELData.ThetaFamily.Object.apply_apply_tensorPowProdSection_pullback`: commutators of
  lifts of translations on products of coordinates pull back along `R → ℂ`.
* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure.exists_pullback`: **AS 6.1 (a)**, full
  level structures pull back along local homomorphisms to `ℂ`.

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

namespace TauCeti.AlgebraicGeometry.AbelianScheme

/-- Every global function on an abelian variety over an algebraically closed field `k` is constant:
the map from `k` to the global functions is surjective. -/
theorem surjective_baseRingToGlobalSections_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    (A : AbelianScheme (Spec (.of k))) :
    Function.Surjective (Scheme.Modules.baseRingToGlobalSections k A.toOver.left) := by
  have := A.isProper
  have := A.smooth
  have := A.geometricallyConnected
  have : UniversallyClosed (A.toOver.left ↘ Spec (.of k)) :=
    inferInstanceAs (UniversallyClosed A.toOver.hom)
  have : IsReduced A.toOver.left := A.toOver.hom.isReduced_of_smooth
  have hc := A.toOver.hom.isConnected_preimage_singleton (IsLocalRing.closedPoint k)
  have : ConnectedSpace A.toOver.left := connectedSpace_iff_univ.2 (by
    convert hc using 1
    exact (Set.eq_univ_of_forall fun p ↦ Subsingleton.elim (α := PrimeSpectrum k) _ _).symm)
  exact (Scheme.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace
    A.toOver.left k).2

end TauCeti.AlgebraicGeometry.AbelianScheme

namespace NumberField

variable {E : Type*} [Field E] [NumberField E] {n : Type*}

/-- Every element of `(𝔸_f / Ô)ⁿ`, for finite `n`, is killed by a nonzero natural number. -/
theorem exists_nsmul_adeleQuotient_eq_zero [Finite n]
    (l : n → AdeleQuotient (𝓞 E) E) : ∃ m : ℕ, m ≠ 0 ∧ m • l = 0 := by
  have h1 (a : AdeleQuotient (𝓞 E) E) : ∃ m : ℕ, m ≠ 0 ∧ m • a = 0 := by
    obtain ⟨q, rfl⟩ := (quotientEquivQuotientIntegralAdeles (𝓞 E) E).surjective a
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, hint⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
      (Algebra.IsAlgebraic.isAlgebraic k)).exists_integral_multiple
    refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy, natAbs_nsmul_eq_zero.2 ?_⟩
    rw [← map_zsmul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_one.2 ⟨(⟨y • k, hint⟩ : 𝓞 E), rfl⟩ : y • k ∈ (1 : Submodule (𝓞 E) E)),
      map_zero]
  choose m hm0 hm using fun i ↦ h1 (l i)
  cases nonempty_fintype n
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hm0 i, funext fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [Pi.smul_apply, hk, mul_nsmul, hm i, nsmul_zero, Pi.zero_apply]

end NumberField

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {c : LineBundleClass G.left}

/-- Under the parallelogram law, a point killed by `m` is in the kernel of the pairing of `cᵐ`. -/
theorem ParallelogramLaw.mem_pairingKernel_pow (hc : ParallelogramLaw c) {T : Over S}
    {z : T ⟶ G} {m : ℕ} (hz : z ^ m = 1) : z ∈ pairingKernel (c ^ m) T := by
  rw [mem_pairingKernel_iff, pairing_pow, ← hc.pairing_pow_left, ← MonObj.comp_pow, hz,
    MonObj.comp_one, pairing_one_left]

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.PELData.ThetaFamily.Object

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type u} [Fintype n] {D : PELData E Φ φ₀ n} {S T T' : Scheme.{u}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}

/-- The *structure map* `𝓞_E → R` of an object over `Spec R`: the ring map of `x ≫ τ`. -/
noncomputable def baseHom {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) : 𝓞 E →+* R :=
  (Spec.preimage (x ≫ τ)).hom

/-- The structure map of an object over `Spec R` is the ring map of `x ≫ τ`. -/
theorem baseHom_apply {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) (c : 𝓞 E) :
    x.baseHom c = (Spec.preimage (x ≫ τ)).hom c :=
  (rfl)

/-- **Pull-back of sections of objects.** A section of the abelian scheme of an object `x` over
`T` pulls back along `b : T' ⟶ T` to a section of the abelian scheme of the object `b ≫ x`. -/
noncomputable def pullSection (x : X.Object T) (b : T' ⟶ T) :
    (𝟙_ (Over T) ⟶ x.datum.toOver) →* (𝟙_ (Over T') ⟶ (Object.datum (X := X) (b ≫ x)).toOver) :=
  let G := Grp.mk X.toThetaDatum.toOver
  let pre : (Over.mk x ⟶ G.X) →* (Over.mk (b ≫ x) ⟶ G.X) :=
    { toFun p := (Over.homMk b : Over.mk (b ≫ x) ⟶ Over.mk x) ≫ p
      map_one' := MonObj.comp_one _
      map_mul' p q := MonObj.comp_mul _ _ _ }
  (GroupScheme.baseChangeSectionMulEquiv (b ≫ x) G).symm.toMonoidHom.comp
    (pre.comp (GroupScheme.baseChangeSectionMulEquiv x G).toMonoidHom)

/-- The pull-back of a section of `x` along `b`, followed by the projection to the abelian scheme of
the family, is `b` followed by the section and the projection. -/
@[reassoc]
theorem pullSection_left_fst (x : X.Object T) (b : T' ⟶ T) (p : 𝟙_ (Over T) ⟶ x.datum.toOver) :
    (x.pullSection b p).left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom (b ≫ x) =
      b ≫ p.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x := by
  let G := Grp.mk X.toThetaDatum.toOver
  have h1 := GroupScheme.baseChangeSectionMulEquiv_apply_left (b ≫ x) G (x.pullSection b p)
  have h2 : GroupScheme.baseChangeSectionMulEquiv (b ≫ x) G (x.pullSection b p) =
      (Over.homMk b : Over.mk (b ≫ x) ⟶ Over.mk x) ≫ GroupScheme.baseChangeSectionMulEquiv x G p :=
    (GroupScheme.baseChangeSectionMulEquiv (b ≫ x) G).apply_symm_apply _
  refine h1.symm.trans ?_
  rw [h2, Over.comp_left]
  exact congrArg (b ≫ ·) (GroupScheme.baseChangeSectionMulEquiv_apply_left x G p)


/-- Morphisms to the abelian scheme of an object are determined by their projections to the
abelian scheme of the family. -/
theorem hom_ext_fst (x : X.Object T) {W : Over T} {f g : W ⟶ x.datum.toOver}
    (h : f.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x =
      g.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x) : f = g :=
  Over.OverMorphism.ext (Limits.pullback.hom_ext h ((Over.w f).trans (Over.w g).symm))

/-- The action on an object, followed by the projection to the family, is the projection followed
by the action on the family. -/
@[reassoc]
theorem action_left_fst (x : X.Object T) (a : 𝓞 E) :
    (x.datum.action a).asHom.hom.hom.hom.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x =
      Limits.pullback.fst X.toThetaDatum.toOver.hom x ≫
        (X.toThetaDatum.action a).asHom.hom.hom.hom.left := by
  change ((X.toThetaDatum.toAbelianScheme.endBaseChange x)
    (X.toThetaDatum.action a)).asHom.hom.hom.hom.left ≫ _ = _
  rw [AbelianScheme.endBaseChange_apply_asHom_hom_hom_hom]
  simp only [Over.pullback_map_left]
  exact Limits.pullback.lift_fst _ _ _

/-- Pull-back of sections commutes with the action. -/
theorem pullSection_comp_action (x : X.Object T) (b : T' ⟶ T) (p : 𝟙_ (Over T) ⟶ x.datum.toOver)
    (a : 𝓞 E) :
    x.pullSection b (p ≫ (x.datum.action a).asHom.hom.hom.hom) =
      x.pullSection b p ≫ ((Object.datum (X := X) (b ≫ x)).action a).asHom.hom.hom.hom := by
  refine hom_ext_fst (X := X) (b ≫ x) ?_
  calc _ = b ≫ (p ≫ (x.datum.action a).asHom.hom.hom.hom).left ≫
        Limits.pullback.fst X.toThetaDatum.toOver.hom x := pullSection_left_fst x b _
    _ = b ≫ p.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x ≫
        (X.toThetaDatum.action a).asHom.hom.hom.hom.left :=
      congrArg (b ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (p.left ≫ ·) (action_left_fst x a)))
    _ = (x.pullSection b p).left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom (b ≫ x) ≫
        (X.toThetaDatum.action a).asHom.hom.hom.hom.left :=
      (pullSection_left_fst_assoc x b p _).symm
    _ = _ := (congrArg ((x.pullSection b p).left ≫ ·)
        (action_left_fst (X := X) (b ≫ x) a).symm).trans (Category.assoc _ _ _).symm

/-- Pull-back of sections carries the level points to the level points. -/
theorem pullSection_levelPoint (x : X.Object T) (b : T' ⟶ T) (l : D.levelTorsion) :
    x.pullSection b (x.datum.levelPoint l).toMul =
      ((Object.datum (X := X) (b ≫ x)).levelPoint l).toMul := by
  refine hom_ext_fst (X := X) (b ≫ x) ?_
  rw [pullSection_left_fst, levelPoint_left_fst, levelPoint_left_fst (X := X) (b ≫ x),
    Category.assoc]

/-- The comparison map from the abelian scheme of `b ≫ x` to that of `x`. -/
noncomputable def pullbackMap (x : X.Object T) (b : T' ⟶ T) :
    (Object.datum (X := X) (b ≫ x)).toOver.left ⟶ x.datum.toOver.left :=
  GroupScheme.pullbackCompMap x b X.toThetaDatum.toOver

@[reassoc]
theorem pullbackMap_fst (x : X.Object T) (b : T' ⟶ T) :
    x.pullbackMap b ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x =
      Limits.pullback.fst X.toThetaDatum.toOver.hom (b ≫ x) :=
  GroupScheme.pullbackCompMap_fst x b _

@[reassoc]
theorem pullbackMap_snd (x : X.Object T) (b : T' ⟶ T) :
    x.pullbackMap b ≫ Limits.pullback.snd X.toThetaDatum.toOver.hom x =
      Limits.pullback.snd X.toThetaDatum.toOver.hom (b ≫ x) ≫ b :=
  GroupScheme.pullbackCompMap_snd x b _

/-- The comparison map intertwines the translation by a pulled-back section with the translation
by the section. -/
theorem leftTranslation_comp_pullbackMap (x : X.Object T) (b : T' ⟶ T)
    (z : 𝟙_ (Over T) ⟶ x.datum.toOver) :
    (leftTranslation (x.pullSection b z)).hom.left ≫ x.pullbackMap b =
      x.pullbackMap b ≫ (leftTranslation z).hom.left := by
  rw [leftTranslation_hom, leftTranslation_hom]
  exact GroupScheme.mulLeft_left_comp_pullbackCompMap (pullSection_left_fst x b z)


/-- The class of a vector of finite adeles in `(𝔸_f / Ô)ⁿ`. -/
noncomputable abbrev adelicClass (y : n → FiniteAdeleRing (𝓞 E) E) : n → AdeleQuotient (𝓞 E) E :=
  Submodule.Quotient.mk ∘ y

variable (X) in
/-- **Full level structures** (AS 6.1). A full level structure on an object `x` over a ring `R` is
an injective `𝓞_E`-linear map from `(𝔸_f / Ô)ⁿ` to the sections of the abelian scheme of `x` that
extends the level points, such that for every ring map `κ : R → ℂ` there is a unit `ε` of the
integral finite adeles of `ℚ` with: for `y, z ∈ 𝔸_fⁿ` whose classes are killed by `m`, lifts of
the translations by the sections at these classes to the `m`-th tensor power of the line bundle
commute on the products of `m` coordinates up to a scalar `c` with `κ c = ψ_f (ε m ξ zᴴ y)`. -/
structure FullLevelStructure {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) where
  /-- The sections at all torsion classes. -/
  torsionPoint :
    (n → AdeleQuotient (𝓞 E) E) →+ Additive (𝟙_ (Over (Spec (.of R))) ⟶ x.datum.toOver)
  /-- The sections are `𝓞_E`-linear through the action. -/
  torsionPoint_smul (a : 𝓞 E) (l : n → AdeleQuotient (𝓞 E) E) :
    (torsionPoint (a • l)).toMul = (torsionPoint l).toMul ≫ (x.datum.action a).asHom.hom.hom.hom
  /-- Distinct classes have distinct sections. -/
  injective : Function.Injective torsionPoint
  /-- The sections extend the level points. -/
  torsionPoint_levelTorsion (l : D.levelTorsion) : torsionPoint l = x.datum.levelPoint l
  /-- The Weil pairing, read through commutators of lifts of translations. -/
  weilPairing (κ : R →+* ℂ) : ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ (m : ℕ)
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
  have hz : (e.torsionPoint l).toMul ^ m = 1 := by
    have := congrArg Additive.toMul (map_nsmul e.torsionPoint m l)
    rw [hl, map_zero, toMul_zero, toMul_nsmul] at this
    exact this.symm
  rw [← InvertibleSheaf.tensorPow_obj]
  refine exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing.2 ?_
  rw [LineBundleClass.mk_tensorPow]
  exact x.hasClassLaws.parallelogramLaw.mem_pairingKernel_pow hz

end TauCeti.PELData.ThetaFamily.Object

namespace TauCeti.PELData.ThetaFamily.Object

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] {D : PELData E Φ φ₀ n} {S : Scheme.{0}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}

/-- The pull-back of the sections of a full level structure along a local homomorphism `R → ℂ` is
injective: a section killed by `m ≠ 0` that becomes trivial over `ℂ` is trivial, since `m` is
invertible in `R`. -/
theorem FullLevelStructure.injective_pullSection {R : Type} [CommRing R] [IsLocalRing R]
    {x : X.Object (Spec (.of R))} (e : FullLevelStructure X x) (φ : R →+* ℂ) [IsLocalHom φ] :
    Function.Injective ((MonoidHom.toAdditive
      (x.pullSection (Spec.map (CommRingCat.ofHom φ)))).comp e.torsionPoint) := by
  set b := Spec.map (CommRingCat.ofHom φ)
  refine (injective_iff_map_eq_zero _).2 fun l hl ↦
    (injective_iff_map_eq_zero e.torsionPoint).1 e.injective l ?_
  obtain ⟨m, hm0, hm⟩ := exists_nsmul_adeleQuotient_eq_zero l
  have hmR : IsUnit ((m : ℤ) : R) := by
    rw [Int.cast_natCast]
    exact isUnit_of_map_unit φ _ (by simpa using hm0)
  have hn : IsUnit ((m : ℤ) : Γ(Spec (.of R), ⊤)) :=
    (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) _).2 hmR
  have : PreconnectedSpace (𝟙_ (Over (Spec (.of R)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  have : Nonempty (Over.mk b).left := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  have hs : (e.torsionPoint l).toMul ^ (m : ℤ) = 1 := by
    have := congrArg Additive.toMul (map_nsmul e.torsionPoint m l)
    rw [hm, map_zero, toMul_zero, toMul_nsmul] at this
    rw [zpow_natCast]
    exact this.symm
  have h1 : x.pullSection b (e.torsionPoint l).toMul = 1 := congrArg Additive.toMul hl
  have key := x.datum.toAbelianScheme.eq_of_zpow_eq_one_of_comp_eq hn hs (one_zpow _)
    (SemiCartesianMonoidalCategory.toUnit (Over.mk b)) (hom_ext_fst (X := X) x ?_)
  · exact congrArg Additive.ofMul key
  · have h2 := pullSection_left_fst x b (e.torsionPoint l).toMul
    rw [h1] at h2
    have h3 := GroupScheme.pullback_mapGrp_one_left_fst (b ≫ x) (Grp.mk X.toThetaDatum.toOver)
      (𝟙_ (Over (Spec (.of ℂ))))
    have h4 := GroupScheme.pullback_mapGrp_one_left_fst x (Grp.mk X.toThetaDatum.toOver)
      (Over.mk b)
    rw [MonObj.comp_one]
    refine (Category.assoc _ _ _).trans (h2.symm.trans (h3.trans ?_))
    refine (Category.id_comp _).trans ((Category.assoc _ _ _).trans h4.symm)

/-- **Commutators of lifts of translations pull back to `ℂ`.** Let `x` be an object over a ring
`R`, `φ : R → ℂ` a ring homomorphism and `z`, `w` sections of the abelian scheme of `x`. If lifts
`Φ`, `Ψ` of the translations by `z`, `w` to the `m`-th tensor power of the line bundle commute on
a product of `m` coordinates up to `c`, then any lifts `Φ'`, `Ψ'` of the translations by the
pulled-back sections commute on the corresponding product of coordinates up to `φ c`. -/
theorem apply_apply_tensorPowProdSection_pullback {R : Type} [CommRing R]
    (x : X.Object (Spec (.of R))) (φ : R →+* ℂ) {m : ℕ}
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
    ((isSectionLift_fst (X := X) (b ≫ x)).of_eq (pullbackMap_fst x b).symm)
  obtain ⟨P, hP, hPc⟩ := hP₁.exists_isSectionLift_tensorPow m
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Object.datum (X := X) (b ≫ x)).toOver.left
      (TauCeti.tensorPow (Object.datum (X := X) (b ≫ x)).lineBundle.obj m) := by
    rw [← InvertibleSheaf.tensorPow_obj]
    infer_instance
  have hs : P (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i)) =
      Scheme.Modules.tensorPowProdSection ((Object.datum (X := X) (b ≫ x)).coordinate ∘ i) :=
    (hPc _).trans (congrArg _ (funext fun j ↦ hP₁c _))
  have hK := AbelianScheme.surjective_baseRingToGlobalSections_of_isAlgClosed
    (Object.datum (X := X) (b ≫ x)).toAbelianScheme
  have key := @Scheme.Hom.IsSectionLift.apply_apply_eq_smul_apply_apply R ℂ _ _
    x.datum.toOver.left (Object.datum (X := X) (b ≫ x)).toOver.left
    (OverClass.fromOver x.datum.toOver)
    (OverClass.fromOver (Object.datum (X := X) (b ≫ x)).toOver) φ _ _ _ P hInv
    hK hP (pullbackMap_snd x b) _ _ _ _
    (leftTranslation_comp_pullbackMap x b _) (leftTranslation_comp_pullbackMap x b _) _ _ _ _ _ _
    hΦ hΨ hΦ' hΨ' _ _ hc
  rw [← hs]
  exact key

/-- **Full level structures pull back to `ℂ`** (AS 6.1 (a)). A full level structure on an object
over a local ring `R` pulls back to one on the pull-back of the object along a local homomorphism
`φ : R → ℂ`, whose sections are the pulled-back sections. -/
theorem FullLevelStructure.exists_pullback {R : Type} [CommRing R] [IsLocalRing R]
    {x : X.Object (Spec (.of R))} (e : FullLevelStructure X x) (φ : R →+* ℂ) [IsLocalHom φ] :
    ∃ e' : FullLevelStructure X (Spec.map (CommRingCat.ofHom φ) ≫ x),
      ∀ l, (e'.torsionPoint l).toMul =
        x.pullSection (Spec.map (CommRingCat.ofHom φ)) (e.torsionPoint l).toMul := by
  set b := Spec.map (CommRingCat.ofHom φ)
  refine ⟨{ torsionPoint := (MonoidHom.toAdditive (x.pullSection b)).comp e.torsionPoint
            torsionPoint_smul := fun a l ↦
              (congrArg (x.pullSection b) (e.torsionPoint_smul a l)).trans
                (pullSection_comp_action x b _ a)
            injective := e.injective_pullSection φ
            torsionPoint_levelTorsion := fun l ↦
              (congrArg (fun p ↦ x.pullSection b (Additive.toMul p))
                (e.torsionPoint_levelTorsion l)).trans (pullSection_levelPoint x b l)
            weilPairing := fun κ ↦ ?_ }, fun l ↦ rfl⟩
  obtain ⟨ε, hε⟩ := e.weilPairing (κ.comp φ)
  refine ⟨ε, fun m y z hy hz ↦ ?_⟩
  obtain ⟨c, hc, hcomm⟩ := hε m y z hy hz
  obtain ⟨Φ₀, hΦ₀⟩ := e.exists_isSectionLift hy
  obtain ⟨Ψ₀, hΨ₀⟩ := e.exists_isSectionLift hz
  exact ⟨φ c, hc, fun Φ' Ψ' hΦ' hΨ' i ↦
    apply_apply_tensorPowProdSection_pullback x φ hΦ₀ hΨ₀ hΦ' hΨ' i (hcomm Φ₀ Ψ₀ hΦ₀ hΨ₀ i)⟩

end TauCeti.PELData.ThetaFamily.Object
