/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Perfectoid
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.VectorSpace
public import TauCeti.RingTheory.Perfectoid.BDeRham.QuotientPow

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow

/-!
# The period Vector Spaces `B_dR⁺`, `B_m` and `B_dR`

Let `C` be a normed extension of `ℚ_p`. The closed unit ball `Λ°` of a sympathetic algebra `Λ` over
`C` is an integral perfectoid ring (`TauCeti.SympatheticAlgebra.isPerfectoidTateRing`), so
Fontaine's period rings are available for it. They are functorial in `Λ` and give sympathetic
Vector Spaces

* `B_dR⁺ : Λ ↦ B_dR⁺(Λ°)`, the completion of `W(Λ°♭)[1/p]` along the kernel of Fontaine's map `θ`,
* `B_m : Λ ↦ B_dR⁺(Λ°) / (ker θ)^m`,
* `B_dR : Λ ↦ B_dR(Λ°)`,

and Fontaine's map gives a morphism `θ : B_dR⁺ ⟶ 𝕍¹`.

Suppose moreover that `C` is itself perfectoid, for instance complete and algebraically closed
(`TauCeti.Perfectoid.isPerfectoidTateRing_of_normedAlgebra_padic`). Then the ring `B_dR⁺(C)` acts on
`B_dR⁺` and `B_m` by natural endomorphisms. The kernel of `θ` on `B_dR⁺(C)` has a generator `t`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span`,
`TauCeti.ker_fontaineThetaBDeRhamPlus_eq_span`). Its image in every `B_dR⁺(Λ°)` is a nonzerodivisor
generating the kernel of `θ`, which yields short exact sequences of Vector Spaces

* `0 ⟶ B_dR⁺ --t^n--> B_dR⁺ ⟶ B_n ⟶ 0`,
* `0 ⟶ B_dR⁺ --t--> B_dR⁺ --θ--> 𝕍¹ ⟶ 0`,
* `0 ⟶ B_m --t^n--> B_{n + m} ⟶ B_n ⟶ 0`.

As `B_1 ≅ 𝕍¹`, the last sequence exhibits `B_m` as an iterated extension of copies of `𝕍¹`.

## Main definitions

* `TauCeti.SympatheticAlgebra.bDeRhamTheta`: the surjection `θ : B_dR⁺(Λ°) → Λ`.
* `TauCeti.SympatheticVectorSpace.bDeRhamPlus`,
  `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPow`,
  `TauCeti.SympatheticVectorSpace.bDeRham`: the Vector Spaces `B_dR⁺`, `B_m` and `B_dR`.
* `TauCeti.SympatheticVectorSpace.bDeRhamPlusToQuotientPow`,
  `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPowFactor`,
  `TauCeti.SympatheticVectorSpace.bDeRhamPlusToBDeRham`: the maps `B_dR⁺ ⟶ B_m`, `B_n ⟶ B_m` for
  `m ≤ n`, and `B_dR⁺ ⟶ B_dR`.
* `TauCeti.SympatheticVectorSpace.bDeRhamPlusTheta`,
  `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPowTheta`: the maps `θ` from `B_dR⁺` and from
  `B_m`, `m ≠ 0`, to `𝕍¹`.
* `TauCeti.SympatheticVectorSpace.bDeRhamPlusAction`,
  `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPowAction`: the actions of `B_dR⁺(C)`.
* `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPowMul`: the map `B_m ⟶ B_{n + m}` given by
  multiplication by an element of `(ker θ)^n`.

## Main results

* `TauCeti.SympatheticVectorSpace.mono_bDeRhamPlusToBDeRham`: `B_dR⁺ ⟶ B_dR` is a monomorphism.
* `TauCeti.SympatheticVectorSpace.isZero_bDeRhamPlusQuotientPow_zero`,
  `TauCeti.SympatheticVectorSpace.isIso_bDeRhamPlusQuotientPowTheta_one`: `B_0 = 0` and
  `B_1 ≅ 𝕍¹`.
* `TauCeti.SympatheticVectorSpace.shortExact_bDeRhamPlusAction_toQuotientPow`,
  `TauCeti.SympatheticVectorSpace.shortExact_bDeRhamPlusAction_theta`,
  `TauCeti.SympatheticVectorSpace.shortExact_bDeRhamPlusQuotientPowMul_factor`: the three short
  exact sequences.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–111.
-/

public section

universe u v

open CategoryTheory Ideal TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti

section

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [NormedAlgebra ℚ_[p] C]

namespace SympatheticAlgebra

variable (Λ : SympatheticAlgebra.{u, v} p C) {Λ' : SympatheticAlgebra.{u, v} p C}

/-- **Fontaine's map `θ : B_dR⁺(Λ) → Λ`** of a sympathetic algebra: Fontaine's map
`B_dR⁺(Λ°) → Λ°[1/p]` followed by the identification `Λ°[1/p] ≃ Λ`. -/
noncomputable def bDeRhamTheta : BDeRhamPlus (powerBoundedSubring Λ) p →+* Λ :=
  (integersAwayEquiv Λ : _ →+* Λ).comp (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p)

/-- `θ : B_dR⁺(Λ) → Λ` is Fontaine's map on `B_dR⁺(Λ°)` followed by `Λ°[1/p] ≃ Λ`. -/
theorem bDeRhamTheta_apply (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    bDeRhamTheta Λ x = integersAwayEquiv Λ (fontaineThetaBDeRhamPlus _ p x) := (rfl)

/-- On `W(Λ°♭)`, the map `θ : B_dR⁺(Λ) → Λ` is Fontaine's map `W(Λ°♭) → Λ°`. -/
@[simp]
theorem bDeRhamTheta_toBDeRhamPlus (x : WittVector p (PreTilt (powerBoundedSubring Λ) p)) :
    bDeRhamTheta Λ (toBDeRhamPlus _ p x) = WittVector.fontaineTheta _ p x := by
  simp [bDeRhamTheta_apply, Algebra.algebraMap_ofSubsemiring_apply]

/-- `θ : B_dR⁺(Λ) → Λ` is surjective. -/
theorem bDeRhamTheta_surjective : Function.Surjective (bDeRhamTheta Λ) :=
  (integersAwayEquiv Λ).surjective.comp (surjective_fontaineThetaBDeRhamPlus _ p
    IsIntegralPerfectoid.surjective_fontaineTheta)

/-- `θ : B_dR⁺(Λ) → Λ` has the same kernel as Fontaine's map `B_dR⁺(Λ°) → Λ°[1/p]`. -/
@[simp]
theorem ker_bDeRhamTheta : RingHom.ker (bDeRhamTheta Λ) =
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) :=
  RingHom.ker_comp_of_injective _ (integersAwayEquiv Λ).injective

variable {Λ} in
/-- `θ : B_dR⁺(Λ) → Λ` is natural in the sympathetic algebra `Λ`. -/
@[simp]
theorem bDeRhamTheta_bDeRhamPlusMap (f : Λ ⟶ Λ')
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    bDeRhamTheta Λ' (bDeRhamPlusMap p (integersMap f) x) = f.hom (bDeRhamTheta Λ x) := by
  simp [bDeRhamTheta_apply]

/-- `θ : B_dR⁺(Λ) → Λ` is `ℚ_p`-linear. -/
@[simp]
theorem bDeRhamTheta_algebraMap (x : ℚ_[p]) :
    bDeRhamTheta Λ (algebraMap ℚ_[p] _ x) = algebraMap C Λ (algebraMap ℚ_[p] C x) := by
  let c : ℚ_[p] →+* Λ := (algebraMap C Λ).comp (algebraMap ℚ_[p] C)
  -- The restriction of `c` to `ℤ_p` lands in `Λ°`, where ring homomorphisms from `ℤ_p` are unique.
  let c₀ : ℤ_[p] →+* powerBoundedSubring Λ :=
    (c.comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict _ fun y ↦
      mem_powerBoundedSubring.mpr <| isPowerBounded_iff_norm_le_one.mpr <| by
        simpa [c] using y.norm_le_one
  have h₀ := PadicInt.ringHom_eq_of_isHausdorff ((WittVector.fontaineTheta _ p).comp
    (WittVector.padicIntHom p (PreTilt (powerBoundedSubring Λ) p))) c₀
  have h : (bDeRhamTheta Λ).comp (algebraMap ℚ_[p] _) = c :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) <| RingHom.ext fun y ↦ by
      simp only [RingHom.comp_apply, PadicInt.algebraMap_apply, algebraMap_bDeRhamPlus_padicInt,
        bDeRhamTheta_toBDeRhamPlus]
      exact congr(($h₀ y : Λ))
  exact congr($h x)

/-- `θ : B_dR⁺(Λ) → Λ` commutes with scalars from `ℚ_p`, which act on `Λ` through `C`. -/
theorem bDeRhamTheta_smul (a : ℚ_[p]) (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    bDeRhamTheta Λ (a • x) = algebraMap ℚ_[p] C a • bDeRhamTheta Λ x := by
  simp [Algebra.smul_def]

end SympatheticAlgebra

namespace SympatheticVectorSpace

open SympatheticAlgebra

variable (p C)

/-- **The sympathetic Vector Space `B_dR⁺ : Λ ↦ B_dR⁺(Λ)`**. -/
@[simps]
noncomputable abbrev bDeRhamPlus : SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p)
  map f := ModuleCat.ofHom (bDeRhamPlusMapₐ p (integersMap f)).toLinearMap
  map_id Λ := by ext; simp
  map_comp f g := by ext; simp [integersMap_comp, bDeRhamPlusMap_comp]

/-- **The sympathetic Vector Space `B_m : Λ ↦ B_dR⁺(Λ) / (ker θ)^m`**. -/
@[simps]
noncomputable abbrev bDeRhamPlusQuotientPow (m : ℕ) : SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p ⧸
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ m)
  map f := ModuleCat.ofHom (bDeRhamPlusQuotientPowMapₐ p m (integersMap f)).toLinearMap
  map_id Λ := by
    rw [integersMap_id, bDeRhamPlusQuotientPowMapₐ_id]
    rfl
  map_comp f g := by
    rw [integersMap_comp, bDeRhamPlusQuotientPowMapₐ_comp]
    rfl

/-- **The sympathetic Vector Space `B_dR : Λ ↦ B_dR(Λ)`**. -/
@[simps]
noncomputable abbrev bDeRham : SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p] (BDeRham (powerBoundedSubring Λ) p)
  map f := ModuleCat.ofHom (bDeRhamMapₐ p (integersMap f)
    (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p (integersMap f))).toLinearMap
  map_id Λ := by ext; simp
  map_comp f g := by
    ext
    simp [integersMap_comp, bDeRhamMap_comp p (integersMap g) (integersMap f)
      (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p _)
      (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p _)]

/-- The quotient map `B_dR⁺ ⟶ B_m`. -/
@[simps]
noncomputable abbrev bDeRhamPlusToQuotientPow (m : ℕ) :
    bDeRhamPlus.{u, v} p C ⟶ bDeRhamPlusQuotientPow p C m where
  app Λ := ModuleCat.ofHom (Ideal.Quotient.mkₐ ℚ_[p] _).toLinearMap

/-- The projection `B_n ⟶ B_m` for `m ≤ n`. -/
@[simps]
noncomputable abbrev bDeRhamPlusQuotientPowFactor {m n : ℕ} (h : m ≤ n) :
    bDeRhamPlusQuotientPow.{u, v} p C n ⟶ bDeRhamPlusQuotientPow p C m where
  app Λ := ModuleCat.ofHom (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right h)).toLinearMap
  naturality Λ Λ' f := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp

/-- `B_dR⁺ ⟶ B_n ⟶ B_m` is the quotient map. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusToQuotientPow_comp_factor {m n : ℕ} (h : m ≤ n) :
    bDeRhamPlusToQuotientPow.{u, v} p C n ≫ bDeRhamPlusQuotientPowFactor p C h =
      bDeRhamPlusToQuotientPow p C m := (rfl)

/-- The projections `B_n ⟶ B_m` compose. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusQuotientPowFactor_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    bDeRhamPlusQuotientPowFactor.{u, v} p C h' ≫ bDeRhamPlusQuotientPowFactor p C h =
      bDeRhamPlusQuotientPowFactor p C (h.trans h') :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun _ ↦ rfl

/-- The inclusion `B_dR⁺ ⟶ B_dR`. -/
@[simps]
noncomputable abbrev bDeRhamPlusToBDeRham : bDeRhamPlus.{u, v} p C ⟶ bDeRham p C where
  app Λ := ModuleCat.ofHom (IsScalarTower.toAlgHom ℚ_[p] _ _).toLinearMap

/-- `θ : B_dR⁺ ⟶ 𝕍¹`. -/
@[simps]
noncomputable abbrev bDeRhamPlusTheta : bDeRhamPlus.{u, v} p C ⟶ affine p C 1 where
  app Λ := ModuleCat.ofHom (Y := (affine p C 1).obj Λ)
    { toFun x _ := bDeRhamTheta Λ x
      map_add' x y := funext fun _ ↦ map_add _ x y
      map_smul' a x := funext fun _ ↦ bDeRhamTheta_smul Λ a x }
  naturality _ Λ' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun _ ↦
    (congrArg (bDeRhamTheta Λ') (bDeRhamPlusMapₐ_apply p _ x)).trans
      (bDeRhamTheta_bDeRhamPlusMap f x)

/-- `θ : B_dR⁺ ⟶ 𝕍¹` is surjective on every sympathetic algebra. -/
theorem bDeRhamPlusTheta_app_surjective (Λ : SympatheticAlgebra.{u, v} p C) :
    Function.Surjective ((bDeRhamPlusTheta p C).app Λ) := fun y ↦
  let ⟨x, hx⟩ := bDeRhamTheta_surjective Λ (y 0)
  ⟨x, funext fun i ↦ Subsingleton.elim 0 i ▸ hx⟩

/-- `θ : B_m ⟶ 𝕍¹` for `m ≠ 0`, induced by `θ : B_dR⁺ ⟶ 𝕍¹`. -/
@[simps]
noncomputable abbrev bDeRhamPlusQuotientPowTheta (m : ℕ) (hm : m ≠ 0) :
    bDeRhamPlusQuotientPow.{u, v} p C m ⟶ affine p C 1 where
  app Λ := ModuleCat.ofHom (Y := (affine p C 1).obj Λ)
    { toFun x _ := Ideal.Quotient.lift _ (bDeRhamTheta Λ) (fun _ h ↦ RingHom.mem_ker.mp <|
        ker_bDeRhamTheta Λ ▸ Ideal.pow_le_self hm h) x
      map_add' x y := funext fun _ ↦ map_add _ x y
      map_smul' a x := funext fun _ ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact bDeRhamTheta_smul Λ a x }
  naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ funext fun _ ↦
      (congrArg _ (bDeRhamPlusQuotientPowMapₐ_mk p m _ x)).trans (bDeRhamTheta_bDeRhamPlusMap f x)

/-- `B_dR⁺ ⟶ B_m ⟶ 𝕍¹` is `θ`. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusToQuotientPow_theta (m : ℕ) (hm : m ≠ 0) :
    bDeRhamPlusToQuotientPow.{u, v} p C m ≫ bDeRhamPlusQuotientPowTheta p C m hm =
      bDeRhamPlusTheta p C := (rfl)

/-- **`B_1 ≅ 𝕍¹`**, through `θ`. -/
instance isIso_bDeRhamPlusQuotientPowTheta_one :
    IsIso (bDeRhamPlusQuotientPowTheta.{u, v} p C 1 one_ne_zero) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun Λ ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr <| Ideal.Quotient.mk_surjective.forall.mpr fun x h ↦ ?_
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, ← ker_bDeRhamTheta]
    exact congrFun h 0
  · obtain ⟨x, hx⟩ := bDeRhamPlusTheta_app_surjective p C Λ y
    exact ⟨Ideal.Quotient.mk _ x, hx⟩

/-- `B_0` is the zero Vector Space. -/
theorem isZero_bDeRhamPlusQuotientPow_zero : Limits.IsZero (bDeRhamPlusQuotientPow.{u, v} p C 0) :=
  Functor.isZero _ fun Λ ↦
    have : Subsingleton (BDeRhamPlus (powerBoundedSubring Λ) p ⧸
        RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    ModuleCat.isZero_of_subsingleton _

/-- `B_dR⁺ ⟶ B_dR` is a monomorphism. -/
instance mono_bDeRhamPlusToBDeRham : Mono (bDeRhamPlusToBDeRham.{u, v} p C) :=
  have (Λ : SympatheticAlgebra.{u, v} p C) : Mono ((bDeRhamPlusToBDeRham p C).app Λ) :=
    (ModuleCat.mono_iff_injective _).mpr (IsIntegralPerfectoid.algebraMap_bDeRhamPlus_injective p)
  NatTrans.mono_of_mono_app _

end SympatheticVectorSpace

end

namespace SympatheticVectorSpace

open SympatheticAlgebra

section Constants

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra ℚ_[p] C] [IsPerfectoidTateRing p C]

/-- `B_dR⁺(C) → B_dR⁺(Λ)` is compatible with morphisms of sympathetic algebras. -/
theorem bDeRhamPlusMap_bDeRhamPlusMap_integersAlgebraMap {Λ Λ' : SympatheticAlgebra.{u, v} p C}
    (f : Λ ⟶ Λ') (b : BDeRhamPlus (powerBoundedSubring C) p) :
    bDeRhamPlusMap p (integersMap f) (bDeRhamPlusMap p (integersAlgebraMap Λ) b) =
      bDeRhamPlusMap p (integersAlgebraMap Λ') b := by
  rw [← RingHom.comp_apply, ← bDeRhamPlusMap_comp, integersMap_comp_integersAlgebraMap]

variable (p C) in
/-- **The action of `B_dR⁺(C)` on `B_dR⁺`** by natural endomorphisms: `b` acts on `B_dR⁺(Λ)` as
multiplication by its image under `B_dR⁺(C) → B_dR⁺(Λ)`. -/
noncomputable def bDeRhamPlusAction :
    BDeRhamPlus (powerBoundedSubring C) p →+* End (bDeRhamPlus.{u, v} p C) where
  toFun b := .of
    { app Λ := ModuleCat.ofHom
        (LinearMap.mulLeft ℚ_[p] (bDeRhamPlusMap p (integersAlgebraMap Λ) b))
      naturality Λ Λ' f := by
        ext x
        simp [bDeRhamPlusMap_bDeRhamPlusMap_integersAlgebraMap] }
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]

variable (p C) in
/-- **The action of `B_dR⁺(C)` on `B_m`** by natural endomorphisms. -/
noncomputable def bDeRhamPlusQuotientPowAction (m : ℕ) :
    BDeRhamPlus (powerBoundedSubring C) p →+* End (bDeRhamPlusQuotientPow.{u, v} p C m) where
  toFun b := .of
    { app Λ := ModuleCat.ofHom (LinearMap.mulLeft ℚ_[p]
        (Ideal.Quotient.mk _ (bDeRhamPlusMap p (integersAlgebraMap Λ) b)))
      naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        have h := map_mul (bDeRhamPlusQuotientPowMapₐ p m (integersMap f))
          (Ideal.Quotient.mk _ (bDeRhamPlusMap p (integersAlgebraMap Λ) b)) x
        rw [bDeRhamPlusQuotientPowMapₐ_mk,
          bDeRhamPlusMap_bDeRhamPlusMap_integersAlgebraMap] at h
        exact h.symm }
  map_one' := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| by
    rw [End.one_asHom, NatTrans.id_app, ModuleCat.hom_id, ModuleCat.hom_ofHom, map_one, map_one,
      LinearMap.mulLeft_one]
  map_mul' a b := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| by
    rw [End.mul_asHom, NatTrans.comp_app, ModuleCat.hom_comp, ModuleCat.hom_ofHom, map_mul,
      map_mul, LinearMap.mulLeft_mul]
    rfl
  map_zero' := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, map_zero, map_zero, LinearMap.mulLeft_zero_eq_zero]
    rfl
  map_add' a b := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      rw [ModuleCat.hom_ofHom, map_add, map_add, LinearMap.mulLeft_apply, add_mul]
      rfl

/-- `b ∈ B_dR⁺(C)` acts on `B_dR⁺(Λ)` as multiplication by its image. -/
@[simp]
theorem bDeRhamPlusAction_asHom_app (b : BDeRhamPlus (powerBoundedSubring C) p)
    (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusAction p C b).asHom.app Λ = ModuleCat.ofHom
      (LinearMap.mulLeft ℚ_[p] (bDeRhamPlusMap p (integersAlgebraMap Λ) b)) := (rfl)

/-- `b ∈ B_dR⁺(C)` acts on `B_m(Λ)` as multiplication by the class of its image. -/
@[simp]
theorem bDeRhamPlusQuotientPowAction_asHom_app (m : ℕ)
    (b : BDeRhamPlus (powerBoundedSubring C) p) (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusQuotientPowAction p C m b).asHom.app Λ = ModuleCat.ofHom
      (LinearMap.mulLeft ℚ_[p]
        (Ideal.Quotient.mk _ (bDeRhamPlusMap p (integersAlgebraMap Λ) b))) := (rfl)

/-- The quotient map `B_dR⁺ ⟶ B_m` commutes with the actions of `B_dR⁺(C)`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_toQuotientPow (m : ℕ)
    (b : BDeRhamPlus (powerBoundedSubring C) p) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusToQuotientPow p C m =
      bDeRhamPlusToQuotientPow p C m ≫ (bDeRhamPlusQuotientPowAction p C m b).asHom := by
  ext Λ x
  simp

/-- Multiplication by an element of the `n`-th power of the kernel of `θ` vanishes in `B_n`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_toQuotientPow_eq_zero {n : ℕ}
    {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusToQuotientPow p C n = 0 :=
  NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right x _
        (ker_fontaineThetaBDeRhamPlus_pow_le_comap p n (integersAlgebraMap Λ) hb))

/-- Multiplication by an element of the kernel of `θ` is killed by `θ`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_theta_eq_zero {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p)) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusTheta p C = 0 := by
  rw [← bDeRhamPlusToQuotientPow_theta p C 1 one_ne_zero,
    bDeRhamPlusAction_comp_toQuotientPow_eq_zero_assoc (by rwa [pow_one]), Limits.zero_comp]

/-- For `b` in the `n`-th power of the kernel of `θ` on `B_dR⁺(C)`, the map `B_m ⟶ B_{n + m}`
induced by multiplication by `b`. -/
noncomputable def bDeRhamPlusQuotientPowMul {n : ℕ} (b : BDeRhamPlus (powerBoundedSubring C) p)
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ) :
    bDeRhamPlusQuotientPow.{u, v} p C m ⟶ bDeRhamPlusQuotientPow p C (n + m) where
  app Λ := ModuleCat.ofHom <| (Submodule.mapQ _ _
    (LinearMap.mulLeft (BDeRhamPlus (powerBoundedSubring Λ) p)
      (bDeRhamPlusMap p (integersAlgebraMap Λ) b))
    (le_comap_mulLeft_pow_add
      (ker_fontaineThetaBDeRhamPlus_pow_le_comap p n (integersAlgebraMap Λ) hb) m)).restrictScalars
        ℚ_[p]
  naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by
      have h := congrArg (Ideal.Quotient.mk (RingHom.ker (fontaineThetaBDeRhamPlus _ p) ^ (n + m)))
        (map_mul (bDeRhamPlusMap p (integersMap f)) (bDeRhamPlusMap p (integersAlgebraMap Λ) b) x)
      rw [bDeRhamPlusMap_bDeRhamPlusMap_integersAlgebraMap] at h
      exact (congrArg _ (bDeRhamPlusQuotientPowMapₐ_mk p m _ x)).trans
        (h.symm.trans (bDeRhamPlusQuotientPowMapₐ_mk p (n + m) _ _).symm)

/-- `bDeRhamPlusQuotientPowMul b hb m` sends the class of `x` to the class of `b x`. -/
theorem bDeRhamPlusQuotientPowMul_app_mk {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ)
    (Λ : SympatheticAlgebra.{u, v} p C) (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    (bDeRhamPlusQuotientPowMul b hb m).app Λ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (bDeRhamPlusMap p (integersAlgebraMap Λ) b * x) := (rfl)

/-- `B_dR⁺ ⟶ B_m ⟶ B_{n + m}` is multiplication by `b` followed by the quotient map. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusToQuotientPow_comp_mul {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ) :
    bDeRhamPlusToQuotientPow.{u, v} p C m ≫ bDeRhamPlusQuotientPowMul b hb m =
      (bDeRhamPlusAction p C b).asHom ≫ bDeRhamPlusToQuotientPow p C (n + m) := (rfl)

/-- The composite `B_m ⟶ B_{n + m} ⟶ B_n` is zero. -/
@[reassoc]
theorem bDeRhamPlusQuotientPowMul_comp_factor {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ) :
    bDeRhamPlusQuotientPowMul.{u, v} b hb m ≫
      bDeRhamPlusQuotientPowFactor p C (Nat.le_add_right n m) = 0 :=
  NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right x _
        (ker_fontaineThetaBDeRhamPlus_pow_le_comap p n (integersAlgebraMap Λ) hb))

section Exact

variable {t : BDeRhamPlus (powerBoundedSubring C) p}
  (ht : RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) = span {t})

include ht in
/-- The powers of the kernel of `θ` on `B_dR⁺(Λ)` are generated by the powers of `t`. -/
private theorem ker_pow_eq_span (Λ : SympatheticAlgebra.{u, v} p C) (m : ℕ) :
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ m =
      span {bDeRhamPlusMap p (integersAlgebraMap Λ) (t ^ m)} := by
  rw [IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_map p (integersAlgebraMap Λ) ht,
    span_singleton_pow, map_pow]

include ht in
/-- The powers of `t` are nonzerodivisors of `B_dR⁺(Λ)`. -/
private theorem isRegular_map_pow (Λ : SympatheticAlgebra.{u, v} p C) (m : ℕ) :
    IsRegular (bDeRhamPlusMap p (integersAlgebraMap Λ) (t ^ m)) := by
  rw [map_pow]
  exact (IsIntegralPerfectoid.isRegular_of_ker_fontaineThetaBDeRhamPlus_eq_span
    (IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_map p _ ht)).pow m

/-- **`0 ⟶ B_dR⁺ ⟶ B_dR⁺ ⟶ B_n ⟶ 0` is a short exact sequence of Vector Spaces**, the first map
being multiplication by `t ^ n` for a generator `t` of the kernel of `θ` on `B_dR⁺(C)`. -/
theorem shortExact_bDeRhamPlusAction_toQuotientPow (n : ℕ) :
    (ShortComplex.mk (bDeRhamPlusAction.{u, v} p C (t ^ n)).asHom (bDeRhamPlusToQuotientPow p C n)
      (bDeRhamPlusAction_comp_toQuotientPow_eq_zero
        (pow_mem_pow (ht ▸ mem_span_singleton_self t) n))).ShortExact := by
  refine (ShortComplex.shortExact_iff_forall_evaluation _).mpr fun Λ ↦
    ModuleCat.shortComplex_shortExact _ (fun x ↦ ?_) (isRegular_map_pow ht Λ n).left
      (Ideal.Quotient.mk_surjective (I := RingHom.ker (fontaineThetaBDeRhamPlus _ p) ^ n))
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  rw [ker_pow_eq_span ht Λ n, mem_span_singleton]
  exact exists_congr fun y ↦ eq_comm

/-- **`0 ⟶ B_dR⁺ ⟶ B_dR⁺ ⟶ 𝕍¹ ⟶ 0` is a short exact sequence of Vector Spaces**, the maps being
multiplication by a generator `t` of the kernel of `θ` on `B_dR⁺(C)`, and `θ`. -/
theorem shortExact_bDeRhamPlusAction_theta :
    (ShortComplex.mk (bDeRhamPlusAction.{u, v} p C t).asHom (bDeRhamPlusTheta p C)
      (bDeRhamPlusAction_comp_theta_eq_zero (ht ▸ mem_span_singleton_self t))).ShortExact := by
  refine (ShortComplex.shortExact_iff_forall_evaluation _).mpr fun Λ ↦ ?_
  have hreg := (isRegular_map_pow ht Λ 1).left
  have hker := ker_pow_eq_span ht Λ 1
  rw [pow_one] at hreg
  rw [pow_one, pow_one] at hker
  refine ModuleCat.shortComplex_shortExact _ (fun x ↦ ?_) hreg
    (bDeRhamPlusTheta_app_surjective p C Λ)
  refine (Function.const_injective.eq_iff (a := bDeRhamTheta Λ x) (b := 0)).trans ?_
  rw [← RingHom.mem_ker, ker_bDeRhamTheta, hker, mem_span_singleton]
  exact exists_congr fun y ↦ eq_comm

/-- **`0 ⟶ B_m ⟶ B_{n + m} ⟶ B_n ⟶ 0` is a short exact sequence of Vector Spaces**, the first map
being multiplication by `t ^ n` for a generator `t` of the kernel of `θ` on `B_dR⁺(C)`. -/
theorem shortExact_bDeRhamPlusQuotientPowMul_factor (n m : ℕ) :
    (ShortComplex.mk
      (bDeRhamPlusQuotientPowMul.{u, v} (t ^ n)
        (pow_mem_pow (ht ▸ mem_span_singleton_self t) n) m)
      (bDeRhamPlusQuotientPowFactor p C (Nat.le_add_right n m))
      (bDeRhamPlusQuotientPowMul_comp_factor
        (pow_mem_pow (ht ▸ mem_span_singleton_self t) n) m)).ShortExact := by
  refine (ShortComplex.shortExact_iff_forall_evaluation _).mpr fun Λ ↦
    ModuleCat.shortComplex_shortExact _ (exact_mapQ_mulLeft_pow_add (ker_pow_eq_span ht Λ n) m)
      (mapQ_mulLeft_pow_add_injective (isRegular_map_pow ht Λ n).left (ker_pow_eq_span ht Λ n) m)
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_add_right n m)))

end Exact

end Constants

end SympatheticVectorSpace

end TauCeti
