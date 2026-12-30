/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Perfectoid.Basic
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.VectorSpace
public import TauCeti.RingTheory.Perfectoid.BDeRham.QuotientPow

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RingTheory.Ideal.Quotient.PowTransition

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

If the closed unit ball `C°` of `C` is `p`-adically complete, then the ring `B_dR⁺(C)` is defined
and acts on `B_dR⁺`, `B_m` and `B_dR` by natural endomorphisms. Suppose moreover that `C` is itself
perfectoid, for instance complete and algebraically closed
(`TauCeti.Perfectoid.isPerfectoidTateRing_of_isAlgClosed_of_normedAlgebra_padic`). Then the kernel
of `θ` on `B_dR⁺(C)` has a generator `t`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span`,
`TauCeti.ker_fontaineThetaBDeRhamPlus_eq_span`). Its image in every `B_dR⁺(Λ°)` is a nonzerodivisor
generating the kernel of `θ`, and `t` acts invertibly on `B_dR`. This yields short exact sequences
of Vector Spaces

* `0 ⟶ B_dR⁺ --t^n--> B_dR⁺ ⟶ B_n ⟶ 0`,
* `0 ⟶ B_dR⁺ --t--> B_dR⁺ --θ--> 𝕍¹ ⟶ 0`,
* `0 ⟶ B_m --t^n--> B_{n + m} ⟶ B_n ⟶ 0`.

As `B_1 ≅ 𝕍¹`, the last sequence exhibits `B_m` as an iterated extension of copies of `𝕍¹`.

## Main definitions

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
  `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPowAction`,
  `TauCeti.SympatheticVectorSpace.bDeRhamAction`: the actions of `B_dR⁺(C)`.
* `TauCeti.SympatheticVectorSpace.bDeRhamLocalizedAction`: the action of `B_dR(C)` on `B_dR`,
  extending that of `B_dR⁺(C)`.
* `TauCeti.SympatheticVectorSpace.bDeRhamPlusQuotientPowMul`: the map `B_m ⟶ B_{n + m}` given by
  multiplication by an element of `(ker θ)^n`.

## Main results

* `TauCeti.SympatheticAlgebra.bDeRhamPlusResidue_bDeRhamPlusMap_powerBoundedMap`: the surjection
  `θ : B_dR⁺(Λ°) → Λ` (`TauCeti.bDeRhamPlusResidue`) is natural in `Λ`.
* `TauCeti.SympatheticAlgebra.isRegular_bDeRhamPlusMap_powerBoundedAlgebraMap`: the image in
  `B_dR⁺(Λ)` of a generator of the kernel of `θ` on `B_dR⁺(C)` is a nonzerodivisor.
* `TauCeti.SympatheticVectorSpace.mono_bDeRhamPlusToBDeRham`: `B_dR⁺ ⟶ B_dR` is a monomorphism.
* `TauCeti.SympatheticVectorSpace.hom_ext_bDeRhamPlusToQuotientPow`: `B_dR⁺` is separated, that is,
  a map into `B_dR⁺` is determined by its composites with the maps `B_dR⁺ ⟶ B_m`.
* `TauCeti.SympatheticVectorSpace.isZero_bDeRhamPlusQuotientPow_zero`,
  `TauCeti.SympatheticVectorSpace.isIso_bDeRhamPlusQuotientPowTheta_one`: `B_0 = 0` and
  `B_1 ≅ 𝕍¹`.
* `TauCeti.SympatheticVectorSpace.shortExact_bDeRhamPlusAction_toQuotientPow`,
  `TauCeti.SympatheticVectorSpace.shortExact_bDeRhamPlusAction_theta`,
  `TauCeti.SympatheticVectorSpace.shortExact_bDeRhamPlusQuotientPowMul_factor`: the three short
  exact sequences.
* `TauCeti.SympatheticVectorSpace.isIso_bDeRhamAction`: a generator of the kernel of `θ` acts on
  `B_dR` as an isomorphism.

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

instance nontrivial_bDeRhamPlus : Nontrivial (BDeRhamPlus (powerBoundedSubring Λ) p) :=
  (bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ).domain_nontrivial

variable {Λ} in
/-- Fontaine's map `θ : B_dR⁺(Λ°) → Λ` is natural in the sympathetic algebra `Λ`. -/
@[simp]
theorem bDeRhamPlusResidue_bDeRhamPlusMap_powerBoundedMap (f : Λ ⟶ Λ')
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    bDeRhamPlusResidue (powerBoundedSubring Λ') p Λ' (bDeRhamPlusMap p (powerBoundedMap f) x) =
      f.hom (bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x) :=
  bDeRhamPlusResidue_bDeRhamPlusMap p (g := (f.hom : Λ →+* Λ'))
    (RingHom.ext fun y ↦ by simp [Algebra.algebraMap_ofSubsemiring_apply]) x

/-- Fontaine's map `θ : B_dR⁺(Λ°) → Λ` is `ℚ_p`-linear. -/
@[simp]
theorem bDeRhamPlusResidue_algebraMap_padic (x : ℚ_[p]) :
    bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ (algebraMap ℚ_[p] _ x) =
      algebraMap C Λ (algebraMap ℚ_[p] C x) := by
  -- The structure map `ℚ_p → Λ` carries `ℤ_p` into `Λ°`.
  let c : ℚ_[p] →+* Λ := (algebraMap C Λ).comp (algebraMap ℚ_[p] C)
  let c₀ : ℤ_[p] →+* powerBoundedSubring Λ :=
    (c.comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict _ fun y ↦
      mem_powerBoundedSubring.mpr <| isPowerBounded_iff_norm_le_one.mpr <| by
        simpa [c] using y.norm_le_one
  exact congr($(bDeRhamPlusResidue_comp_algebraMap_padic _ p (c := c) (c₀ := c₀) rfl) x)

/-- Fontaine's map `θ : B_dR⁺(Λ°) → Λ` commutes with scalars from `ℚ_p`, which act on `Λ` through
`C`. -/
@[simp]
theorem bDeRhamPlusResidue_smul (a : ℚ_[p]) (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ (a • x) =
      algebraMap ℚ_[p] C a • bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x := by
  simp [Algebra.smul_def]

end SympatheticAlgebra

namespace SympatheticVectorSpace

open SympatheticAlgebra

variable (p C)

/-- **The sympathetic Vector Space `B_dR⁺ : Λ ↦ B_dR⁺(Λ)`**. -/
@[simps]
noncomputable abbrev bDeRhamPlus : SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p)
  map f := ModuleCat.ofHom (bDeRhamPlusMapₐ p (powerBoundedMap f)).toLinearMap
  map_id Λ := by simp
  map_comp f g := by simp [powerBoundedMap_comp, bDeRhamPlusMapₐ_comp]

/-- **The sympathetic Vector Space `B_m : Λ ↦ B_dR⁺(Λ) / (ker θ)^m`**. -/
@[simps]
noncomputable abbrev bDeRhamPlusQuotientPow (m : ℕ) : SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p ⧸
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ m)
  map f := ModuleCat.ofHom (bDeRhamPlusQuotientPowMapₐ p m (powerBoundedMap f)).toLinearMap
  map_id Λ := by simp
  map_comp f g := by simp [powerBoundedMap_comp, bDeRhamPlusQuotientPowMapₐ_comp]

/-- **The sympathetic Vector Space `B_dR : Λ ↦ B_dR(Λ)`**. -/
@[simps]
noncomputable abbrev bDeRham : SympatheticVectorSpace.{u, v} p C where
  obj Λ := ModuleCat.of ℚ_[p] (BDeRham (powerBoundedSubring Λ) p)
  map f := ModuleCat.ofHom (bDeRhamMapₐ p (powerBoundedMap f)
    (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p (powerBoundedMap f))).toLinearMap
  map_id Λ := by simp
  map_comp f g := by
    simp [powerBoundedMap_comp, bDeRhamMapₐ_comp p (powerBoundedMap g) (powerBoundedMap f)
      (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p _)
      (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p _)]

/-- The quotient map `B_dR⁺ ⟶ B_m`. -/
noncomputable def bDeRhamPlusToQuotientPow (m : ℕ) :
    bDeRhamPlus.{u, v} p C ⟶ bDeRhamPlusQuotientPow p C m where
  app Λ := ModuleCat.ofHom (Ideal.Quotient.mkₐ ℚ_[p] _).toLinearMap

@[simp]
theorem bDeRhamPlusToQuotientPow_app (m : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusToQuotientPow p C m).app Λ =
      ModuleCat.ofHom (Ideal.Quotient.mkₐ ℚ_[p] _).toLinearMap := (rfl)

/-- `B_dR⁺ ⟶ B_m` is an epimorphism. -/
instance epi_bDeRhamPlusToQuotientPow (m : ℕ) : Epi (bDeRhamPlusToQuotientPow.{u, v} p C m) :=
  have (Λ : SympatheticAlgebra.{u, v} p C) : Epi ((bDeRhamPlusToQuotientPow p C m).app Λ) :=
    (ModuleCat.epi_iff_surjective _).mpr <| by
      simpa using Submodule.Quotient.mk_surjective _
  NatTrans.epi_of_epi_app _

variable {p C} in
/-- `B_dR⁺` is separated: a map of Vector Spaces into `B_dR⁺` is determined by its composites with
the quotient maps `B_dR⁺ ⟶ B_m`. -/
theorem hom_ext_bDeRhamPlusToQuotientPow {W : SympatheticVectorSpace.{u, v} p C}
    {f g : W ⟶ bDeRhamPlus p C}
    (h : ∀ m, f ≫ bDeRhamPlusToQuotientPow p C m = g ≫ bDeRhamPlusToQuotientPow p C m) :
    f = g :=
  NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| DFunLike.coe_injective <|
    IsHausdorff.funext' (RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p))
      fun m x ↦ by simpa using congr(($(h m).app Λ).hom x)

/-- The projection `B_n ⟶ B_m` for `m ≤ n`. -/
noncomputable def bDeRhamPlusQuotientPowFactor {m n : ℕ} (h : m ≤ n) :
    bDeRhamPlusQuotientPow.{u, v} p C n ⟶ bDeRhamPlusQuotientPow p C m where
  app Λ := ModuleCat.ofHom (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right h)).toLinearMap
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by simp

@[simp]
theorem bDeRhamPlusQuotientPowFactor_app {m n : ℕ} (h : m ≤ n)
    (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusQuotientPowFactor p C h).app Λ =
      ModuleCat.ofHom (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right h)).toLinearMap :=
  (rfl)

/-- `B_dR⁺ ⟶ B_n ⟶ B_m` is the quotient map. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusToQuotientPow_comp_factor {m n : ℕ} (h : m ≤ n) :
    bDeRhamPlusToQuotientPow.{u, v} p C n ≫ bDeRhamPlusQuotientPowFactor p C h =
      bDeRhamPlusToQuotientPow p C m := by
  ext Λ x
  simp

/-- The projection `B_n ⟶ B_m` is an epimorphism. -/
instance epi_bDeRhamPlusQuotientPowFactor {m n : ℕ} (h : m ≤ n) :
    Epi (bDeRhamPlusQuotientPowFactor.{u, v} p C h) :=
  have : Epi (bDeRhamPlusToQuotientPow.{u, v} p C n ≫ bDeRhamPlusQuotientPowFactor p C h) := by
    rw [bDeRhamPlusToQuotientPow_comp_factor]
    infer_instance
  epi_of_epi (bDeRhamPlusToQuotientPow p C n) _

/-- The projection `B_m ⟶ B_m` is the identity. -/
@[simp]
theorem bDeRhamPlusQuotientPowFactor_refl (m : ℕ) :
    bDeRhamPlusQuotientPowFactor.{u, v} p C (le_refl m) = 𝟙 _ :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by simp

/-- The projections `B_n ⟶ B_m` compose. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusQuotientPowFactor_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    bDeRhamPlusQuotientPowFactor.{u, v} p C h' ≫ bDeRhamPlusQuotientPowFactor p C h =
      bDeRhamPlusQuotientPowFactor p C (h.trans h') :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by simp

/-- The inclusion `B_dR⁺ ⟶ B_dR`. -/
noncomputable def bDeRhamPlusToBDeRham : bDeRhamPlus.{u, v} p C ⟶ bDeRham p C where
  app Λ := ModuleCat.ofHom (IsScalarTower.toAlgHom ℚ_[p] _ _).toLinearMap

@[simp]
theorem bDeRhamPlusToBDeRham_app (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusToBDeRham p C).app Λ =
      ModuleCat.ofHom (IsScalarTower.toAlgHom ℚ_[p] _ _).toLinearMap := (rfl)

/-- `θ : B_dR⁺ ⟶ 𝕍¹`. -/
noncomputable def bDeRhamPlusTheta : bDeRhamPlus.{u, v} p C ⟶ affine p C 1 where
  app Λ := ModuleCat.ofHom (Y := (affine p C 1).obj Λ)
    { toFun x _ := bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x
      map_add' x y := funext fun _ ↦ map_add _ x y
      map_smul' a x := funext fun _ ↦ bDeRhamPlusResidue_smul Λ a x }
  -- Both sides send `x` to a constant tuple by definition, so the values are compared.
  naturality _ Λ' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun _ ↦
    (congrArg (bDeRhamPlusResidue (powerBoundedSubring Λ') p Λ')
      (bDeRhamPlusMapₐ_apply p _ x)).trans (bDeRhamPlusResidue_bDeRhamPlusMap_powerBoundedMap f x)

-- The functors reduce to structure instances, whose values `simp` cannot index, hence `no_index`.
/-- On every sympathetic algebra `Λ`, the map `θ : B_dR⁺ ⟶ 𝕍¹` is Fontaine's map to `Λ`. -/
@[simp]
theorem bDeRhamPlusTheta_app_apply (Λ : SympatheticAlgebra.{u, v} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    DFunLike.coe (F := no_index _) (α := no_index _) ((bDeRhamPlusTheta p C).app Λ).hom x =
      fun _ : Fin 1 ↦ bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x := (rfl)

/-- `θ : B_dR⁺ ⟶ 𝕍¹` is surjective on every sympathetic algebra. -/
theorem bDeRhamPlusTheta_app_surjective (Λ : SympatheticAlgebra.{u, v} p C) :
    Function.Surjective ((bDeRhamPlusTheta p C).app Λ) := fun y ↦
  let ⟨x, hx⟩ := surjective_bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ
    IsIntegralPerfectoid.surjective_fontaineTheta (y 0)
  ⟨x, (bDeRhamPlusTheta_app_apply p C Λ x).trans <|
    funext fun i ↦ hx.trans (congrArg y (Subsingleton.elim 0 i))⟩

/-- `θ : B_dR⁺ ⟶ 𝕍¹` is an epimorphism. -/
instance epi_bDeRhamPlusTheta : Epi (bDeRhamPlusTheta.{u, v} p C) :=
  have (Λ : SympatheticAlgebra.{u, v} p C) : Epi ((bDeRhamPlusTheta p C).app Λ) :=
    (ModuleCat.epi_iff_surjective _).mpr (bDeRhamPlusTheta_app_surjective p C Λ)
  NatTrans.epi_of_epi_app _

/-- `θ : B_m ⟶ 𝕍¹` for `m ≠ 0`, induced by `θ : B_dR⁺ ⟶ 𝕍¹`. -/
noncomputable def bDeRhamPlusQuotientPowTheta (m : ℕ) (hm : m ≠ 0) :
    bDeRhamPlusQuotientPow.{u, v} p C m ⟶ affine p C 1 where
  app Λ := ModuleCat.ofHom (Y := (affine p C 1).obj Λ)
    { toFun x _ := Ideal.Quotient.lift _ (bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ)
        (fun _ h ↦ RingHom.mem_ker.mp <|
          ker_bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ ▸ Ideal.pow_le_self hm h) x
      map_add' x y := funext fun _ ↦ map_add _ x y
      map_smul' a x := funext fun _ ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        -- `Ideal.Quotient.lift` sends the class of `x` to its residue by definition.
        exact bDeRhamPlusResidue_smul Λ a x }
  -- Both sides send the class of `x` to a constant tuple by definition; the values are compared.
  naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ funext fun _ ↦
      (congrArg _ (bDeRhamPlusQuotientPowMapₐ_mk p m _ x)).trans
        (bDeRhamPlusResidue_bDeRhamPlusMap_powerBoundedMap f x)

/-- `θ : B_m ⟶ 𝕍¹` sends the class of `x` to `θ(x)`. -/
@[simp]
theorem bDeRhamPlusQuotientPowTheta_app_mk (m : ℕ) (hm : m ≠ 0)
    (Λ : SympatheticAlgebra.{u, v} p C) (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      ((bDeRhamPlusQuotientPowTheta p C m hm).app Λ).hom (Ideal.Quotient.mk _ x) =
      fun _ : Fin 1 ↦ bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x := (rfl)

/-- `B_dR⁺ ⟶ B_m ⟶ 𝕍¹` is `θ`. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusToQuotientPow_comp_theta (m : ℕ) (hm : m ≠ 0) :
    bDeRhamPlusToQuotientPow.{u, v} p C m ≫ bDeRhamPlusQuotientPowTheta p C m hm =
      bDeRhamPlusTheta p C :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun i ↦ by simp

/-- `θ : B_m ⟶ 𝕍¹` is an epimorphism. -/
instance epi_bDeRhamPlusQuotientPowTheta (m : ℕ) (hm : m ≠ 0) :
    Epi (bDeRhamPlusQuotientPowTheta.{u, v} p C m hm) :=
  have : Epi (bDeRhamPlusToQuotientPow.{u, v} p C m ≫ bDeRhamPlusQuotientPowTheta p C m hm) := by
    rw [bDeRhamPlusToQuotientPow_comp_theta]
    infer_instance
  epi_of_epi (bDeRhamPlusToQuotientPow p C m) _

/-- `B_n ⟶ B_m ⟶ 𝕍¹` is `θ`. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusQuotientPowFactor_comp_theta {m n : ℕ} (h : m ≤ n) (hm : m ≠ 0) :
    bDeRhamPlusQuotientPowFactor.{u, v} p C h ≫ bDeRhamPlusQuotientPowTheta p C m hm =
      bDeRhamPlusQuotientPowTheta p C n (Nat.ne_zero_of_lt (hm.bot_lt.trans_le h)) := by
  rw [← cancel_epi (bDeRhamPlusToQuotientPow p C n)]
  simp

/-- **`B_1 ≅ 𝕍¹`**, through `θ`. -/
instance isIso_bDeRhamPlusQuotientPowTheta_one :
    IsIso (bDeRhamPlusQuotientPowTheta.{u, v} p C 1 one_ne_zero) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun Λ ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr <| Ideal.Quotient.mk_surjective.forall.mpr fun x h ↦ ?_
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, ← ker_bDeRhamPlusResidue _ p Λ,
      RingHom.mem_ker]
    -- The zero of `𝕍¹(Λ)` is the zero tuple by definition.
    exact congrFun ((bDeRhamPlusQuotientPowTheta_app_mk p C 1 one_ne_zero Λ x).symm.trans h) 0
  · obtain ⟨x, hx⟩ := bDeRhamPlusTheta_app_surjective p C Λ y
    exact ⟨Ideal.Quotient.mk _ x, (bDeRhamPlusQuotientPowTheta_app_mk p C 1 one_ne_zero Λ x).trans
      ((bDeRhamPlusTheta_app_apply p C Λ x).symm.trans hx)⟩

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
    (ModuleCat.mono_iff_injective _).mpr <| by
      simpa using IsIntegralPerfectoid.algebraMap_bDeRhamPlus_injective p (powerBoundedSubring Λ)
  NatTrans.mono_of_mono_app _

end SympatheticVectorSpace

end

namespace SympatheticAlgebra

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]

/-- `B_dR⁺(C) → B_dR⁺(Λ)` is compatible with morphisms of sympathetic algebras. -/
@[simp]
theorem bDeRhamPlusMap_bDeRhamPlusMap_powerBoundedAlgebraMap {Λ Λ' : SympatheticAlgebra.{u, v} p C}
    (f : Λ ⟶ Λ') (b : BDeRhamPlus (powerBoundedSubring C) p) :
    bDeRhamPlusMap p (powerBoundedMap f) (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b) =
      bDeRhamPlusMap p (powerBoundedAlgebraMap Λ') b := by
  rw [← RingHom.comp_apply, ← bDeRhamPlusMap_comp, powerBoundedMap_comp_powerBoundedAlgebraMap]

/-- Fontaine's map `θ` is compatible with the structure maps `B_dR⁺(C) → B_dR⁺(Λ)` and `C → Λ`. -/
@[simp]
theorem bDeRhamPlusResidue_bDeRhamPlusMap_powerBoundedAlgebraMap (Λ : SympatheticAlgebra.{u, v} p C)
    (b : BDeRhamPlus (powerBoundedSubring C) p) :
    bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ
      (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b) =
        algebraMap C Λ (bDeRhamPlusResidue (powerBoundedSubring C) p C b) :=
  bDeRhamPlusResidue_bDeRhamPlusMap p
    (RingHom.ext fun y ↦ by simp [Algebra.algebraMap_ofSubsemiring_apply]) b

/-- The structure map `C° → Λ°` carries the kernel of `θ` on `W(C°♭)[1/p]` onto the kernel of `θ`
on `W(Λ°♭)[1/p]`, so it induces a map `B_dR(C) → B_dR(Λ)`. -/
theorem map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap (Λ : SympatheticAlgebra.{u, v} p C) :
    (RingHom.ker (fontaineThetaInvertP (powerBoundedSubring C) p)).map
        (Localization.awayNatCastMap p
          (WittVector.map (PreTilt.map p (powerBoundedAlgebraMap Λ)))) =
      RingHom.ker (fontaineThetaInvertP (powerBoundedSubring Λ) p) := by
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  exact IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p _

/-- `B_dR(C) → B_dR(Λ)` is compatible with morphisms of sympathetic algebras. -/
@[simp]
theorem bDeRhamMap_bDeRhamMap_powerBoundedAlgebraMap {Λ Λ' : SympatheticAlgebra.{u, v} p C}
    (f : Λ ⟶ Λ') (b : BDeRham (powerBoundedSubring C) p) :
    bDeRhamMap p (powerBoundedMap f) (IsIntegralPerfectoid.map_ker_fontaineThetaInvertP p _)
        (bDeRhamMap p (powerBoundedAlgebraMap Λ)
          (map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ) b) =
      bDeRhamMap p (powerBoundedAlgebraMap Λ')
        (map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ') b := by
  rw [← RingHom.comp_apply, ← bDeRhamMap_comp]
  · simp_rw [powerBoundedMap_comp_powerBoundedAlgebraMap]
  · rw [powerBoundedMap_comp_powerBoundedAlgebraMap]
    exact map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ'

/-- If `t` generates the kernel of `θ` on `B_dR⁺(C)`, then its image in `B_dR⁺(Λ)` is a
nonzerodivisor, for every sympathetic algebra `Λ`. -/
theorem isRegular_bDeRhamPlusMap_powerBoundedAlgebraMap
    (Λ : SympatheticAlgebra.{u, v} p C) {t : BDeRhamPlus (powerBoundedSubring C) p}
    (ht : RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) = span {t}) :
    IsRegular (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) t) := by
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  exact IsIntegralPerfectoid.isRegular_of_ker_fontaineThetaBDeRhamPlus_eq_span
    (IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p _ ht)

end SympatheticAlgebra

namespace SympatheticVectorSpace

open SympatheticAlgebra

section Constants

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]

variable (p C) in
/-- **The action of `B_dR⁺(C)` on `B_dR⁺`** by natural endomorphisms: `b` acts on `B_dR⁺(Λ)` as
multiplication by its image under `B_dR⁺(C) → B_dR⁺(Λ)`. -/
noncomputable def bDeRhamPlusAction :
    BDeRhamPlus (powerBoundedSubring C) p →+* End (bDeRhamPlus.{u, v} p C) where
  toFun b := .of
    { app Λ := ModuleCat.ofHom
        (LinearMap.mulLeft ℚ_[p] (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b))
      naturality Λ Λ' f := by
        ext x
        simp }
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
        (Ideal.Quotient.mk _ (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b)))
      naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by simp }
  map_one' := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by simp
  map_mul' a b := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by simp
  map_zero' := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by simp
  map_add' a b := End.ext <| NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by simp [add_mul]

variable (p C) in
/-- **The action of `B_dR⁺(C)` on `B_dR`** by natural endomorphisms. -/
noncomputable def bDeRhamAction :
    BDeRhamPlus (powerBoundedSubring C) p →+* End (bDeRham.{u, v} p C) where
  toFun b := .of
    { app Λ := ModuleCat.ofHom (LinearMap.mulLeft ℚ_[p]
        (algebraMap _ (BDeRham (powerBoundedSubring Λ) p)
          (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b)))
      naturality Λ Λ' f := by
        ext x
        simp }
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]

variable (p C) in
/-- **The action of `B_dR(C)` on `B_dR`** by natural endomorphisms: `b` acts on `B_dR(Λ)` as
multiplication by its image under `B_dR(C) → B_dR(Λ)`. It extends the action of `B_dR⁺(C)`
(`TauCeti.SympatheticVectorSpace.bDeRhamLocalizedAction_algebraMap`). -/
noncomputable def bDeRhamLocalizedAction :
    BDeRham (powerBoundedSubring C) p →+* End (bDeRham.{u, v} p C) where
  toFun b := .of
    { app Λ := ModuleCat.ofHom (LinearMap.mulLeft ℚ_[p] (bDeRhamMap p (powerBoundedAlgebraMap Λ)
        (map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ) b))
      naturality Λ Λ' f := by
        ext x
        simp }
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]

/-- `b ∈ B_dR⁺(C)` acts on `B_dR⁺(Λ)` as multiplication by its image. -/
@[simp]
theorem bDeRhamPlusAction_asHom_app (b : BDeRhamPlus (powerBoundedSubring C) p)
    (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusAction p C b).asHom.app Λ = ModuleCat.ofHom
      (LinearMap.mulLeft ℚ_[p] (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b)) := (rfl)

/-- `b ∈ B_dR⁺(C)` acts on `B_m(Λ)` as multiplication by the class of its image. -/
@[simp]
theorem bDeRhamPlusQuotientPowAction_asHom_app (m : ℕ)
    (b : BDeRhamPlus (powerBoundedSubring C) p) (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamPlusQuotientPowAction p C m b).asHom.app Λ = ModuleCat.ofHom
      (LinearMap.mulLeft ℚ_[p]
        (Ideal.Quotient.mk _ (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b))) := (rfl)

/-- `b ∈ B_dR⁺(C)` acts on `B_dR(Λ)` as multiplication by its image. -/
@[simp]
theorem bDeRhamAction_asHom_app (b : BDeRhamPlus (powerBoundedSubring C) p)
    (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamAction p C b).asHom.app Λ = ModuleCat.ofHom
      (LinearMap.mulLeft ℚ_[p] (algebraMap _ (BDeRham (powerBoundedSubring Λ) p)
        (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b))) := (rfl)

/-- `b ∈ B_dR(C)` acts on `B_dR(Λ)` as multiplication by its image. -/
@[simp]
theorem bDeRhamLocalizedAction_asHom_app (b : BDeRham (powerBoundedSubring C) p)
    (Λ : SympatheticAlgebra.{u, v} p C) :
    (bDeRhamLocalizedAction p C b).asHom.app Λ = ModuleCat.ofHom
      (LinearMap.mulLeft ℚ_[p] (bDeRhamMap p (powerBoundedAlgebraMap Λ)
        (map_ker_fontaineThetaInvertP_powerBoundedAlgebraMap Λ) b)) := (rfl)

/-- The action of `B_dR(C)` on `B_dR` extends the action of `B_dR⁺(C)`. -/
@[simp]
theorem bDeRhamLocalizedAction_algebraMap (b : BDeRhamPlus (powerBoundedSubring C) p) :
    bDeRhamLocalizedAction.{u, v} p C (algebraMap _ _ b) = bDeRhamAction p C b := by
  ext
  simp

/-- The inclusion `B_dR⁺ ⟶ B_dR` commutes with the actions of `B_dR⁺(C)`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_toBDeRham (b : BDeRhamPlus (powerBoundedSubring C) p) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusToBDeRham p C =
      bDeRhamPlusToBDeRham p C ≫ (bDeRhamAction p C b).asHom := by
  ext Λ x
  simp

/-- The quotient map `B_dR⁺ ⟶ B_m` commutes with the actions of `B_dR⁺(C)`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_toQuotientPow (m : ℕ)
    (b : BDeRhamPlus (powerBoundedSubring C) p) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusToQuotientPow p C m =
      bDeRhamPlusToQuotientPow p C m ≫ (bDeRhamPlusQuotientPowAction p C m b).asHom := by
  ext Λ x
  simp

/-- The projection `B_n ⟶ B_m` commutes with the actions of `B_dR⁺(C)`. -/
@[reassoc]
theorem bDeRhamPlusQuotientPowAction_comp_factor {m n : ℕ} (h : m ≤ n)
    (b : BDeRhamPlus (powerBoundedSubring C) p) :
    (bDeRhamPlusQuotientPowAction.{u, v} p C n b).asHom ≫ bDeRhamPlusQuotientPowFactor p C h =
      bDeRhamPlusQuotientPowFactor p C h ≫ (bDeRhamPlusQuotientPowAction p C m b).asHom :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by simp

/-- The image in `B_n(Λ)` of an element of the `n`-th power of the kernel of `θ` on `B_dR⁺(C)`
vanishes. -/
private theorem mk_bDeRhamPlusMap_eq_zero {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n)
    (Λ : SympatheticAlgebra.{u, v} p C) :
    Ideal.Quotient.mk (RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ n)
      (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (ker_fontaineThetaBDeRhamPlus_pow_le_comap p n (powerBoundedAlgebraMap Λ) hb)

/-- Multiplication by an element of the `n`-th power of the kernel of `θ` vanishes in `B_n`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_toQuotientPow_eq_zero {n : ℕ}
    {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusToQuotientPow p C n = 0 :=
  NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp [mk_bDeRhamPlusMap_eq_zero hb]

/-- **`θ(b x) = θ(b) θ(x)`** for `b ∈ B_dR⁺(C)` acting on `x ∈ B_dR⁺(Λ)`, with `θ(b) ∈ C`. -/
theorem bDeRhamPlusAction_comp_theta_app_apply (b : BDeRhamPlus (powerBoundedSubring C) p)
    (Λ : SympatheticAlgebra.{u, v} p C) (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (((bDeRhamPlusAction p C b).asHom ≫ bDeRhamPlusTheta p C).app Λ).hom x =
      fun _ : Fin 1 ↦ bDeRhamPlusResidue (powerBoundedSubring C) p C b •
        bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x :=
  -- The action sends `x` to the product of the image of `b` and `x` by definition.
  (bDeRhamPlusTheta_app_apply p C Λ (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b * x)).trans <|
    funext fun _ ↦ by simp [Algebra.smul_def]

/-- **`θ(b x) = θ(b) θ(x)`** for `b ∈ B_dR⁺(C)` acting on the class of `x` in `B_m(Λ)`. -/
theorem bDeRhamPlusQuotientPowAction_comp_theta_app_mk (m : ℕ) (hm : m ≠ 0)
    (b : BDeRhamPlus (powerBoundedSubring C) p) (Λ : SympatheticAlgebra.{u, v} p C)
    (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (((bDeRhamPlusQuotientPowAction p C m b).asHom ≫
        bDeRhamPlusQuotientPowTheta p C m hm).app Λ).hom (Ideal.Quotient.mk _ x) =
      fun _ : Fin 1 ↦ bDeRhamPlusResidue (powerBoundedSubring C) p C b •
        bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ x :=
  -- The action sends the class of `x` to the class of the product by definition.
  (bDeRhamPlusQuotientPowTheta_app_mk p C m hm Λ
    (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b * x)).trans <|
      funext fun _ ↦ by simp [Algebra.smul_def]

/-- Multiplication by an element of the kernel of `θ` is killed by `θ`. -/
@[reassoc]
theorem bDeRhamPlusAction_comp_theta_eq_zero {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p)) :
    (bDeRhamPlusAction.{u, v} p C b).asHom ≫ bDeRhamPlusTheta p C = 0 := by
  rw [← bDeRhamPlusToQuotientPow_comp_theta p C 1 one_ne_zero,
    bDeRhamPlusAction_comp_toQuotientPow_eq_zero_assoc (by rwa [pow_one]), Limits.zero_comp]

/-- For `b` in the `n`-th power of the kernel of `θ` on `B_dR⁺(C)`, the map `B_m ⟶ B_{n + m}`
induced by multiplication by `b`. -/
noncomputable def bDeRhamPlusQuotientPowMul {n : ℕ} (b : BDeRhamPlus (powerBoundedSubring C) p)
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ) :
    bDeRhamPlusQuotientPow.{u, v} p C m ⟶ bDeRhamPlusQuotientPow p C (n + m) where
  app Λ := ModuleCat.ofHom <| LinearMap.restrictScalars ℚ_[p] <| Submodule.mapQ _ _
    (LinearMap.mulLeft (BDeRhamPlus (powerBoundedSubring Λ) p)
      (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b))
    (le_comap_mulLeft_pow_add
      (ker_fontaineThetaBDeRhamPlus_pow_le_comap p n (powerBoundedAlgebraMap Λ) hb) m)
  naturality Λ Λ' f := ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by
      -- `Submodule.mapQ` sends the class of `x` to the class of the product by definition.
      have h := congrArg (Ideal.Quotient.mk (RingHom.ker (fontaineThetaBDeRhamPlus _ p) ^ (n + m)))
        (map_mul (bDeRhamPlusMap p (powerBoundedMap f))
          (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b) x)
      rw [bDeRhamPlusMap_bDeRhamPlusMap_powerBoundedAlgebraMap] at h
      exact (congrArg _ (bDeRhamPlusQuotientPowMapₐ_mk p m _ x)).trans
        (h.symm.trans (bDeRhamPlusQuotientPowMapₐ_mk p (n + m) _ _).symm)

/-- `bDeRhamPlusQuotientPowMul b hb m` sends the class of `x` to the class of `b x`. -/
@[simp]
theorem bDeRhamPlusQuotientPowMul_app_mk {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ)
    (Λ : SympatheticAlgebra.{u, v} p C) (x : BDeRhamPlus (powerBoundedSubring Λ) p) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      ((bDeRhamPlusQuotientPowMul b hb m).app Λ).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) b * x) := (rfl)

/-- `B_dR⁺ ⟶ B_m ⟶ B_{n + m}` is multiplication by `b` followed by the quotient map. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusToQuotientPow_comp_mul {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ) :
    bDeRhamPlusToQuotientPow.{u, v} p C m ≫ bDeRhamPlusQuotientPowMul b hb m =
      (bDeRhamPlusAction p C b).asHom ≫ bDeRhamPlusToQuotientPow p C (n + m) := by
  ext Λ x
  simp

/-- Multiplication by `b`, as a map `B_m ⟶ B_{n + m}`, commutes with the actions of `B_dR⁺(C)`. -/
@[reassoc]
theorem bDeRhamPlusQuotientPowAction_comp_mul {n : ℕ} {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ)
    (c : BDeRhamPlus (powerBoundedSubring C) p) :
    (bDeRhamPlusQuotientPowAction.{u, v} p C m c).asHom ≫ bDeRhamPlusQuotientPowMul b hb m =
      bDeRhamPlusQuotientPowMul b hb m ≫ (bDeRhamPlusQuotientPowAction p C (n + m) c).asHom :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by simp [← map_mul, mul_left_comm]

/-- The composite `B_m ⟶ B_{n + m} ⟶ B_n` is zero. -/
@[reassoc (attr := simp)]
theorem bDeRhamPlusQuotientPowMul_comp_factor_eq_zero {n : ℕ}
    {b : BDeRhamPlus (powerBoundedSubring C) p}
    (hb : b ∈ RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) ^ n) (m : ℕ) :
    bDeRhamPlusQuotientPowMul.{u, v} b hb m ≫
      bDeRhamPlusQuotientPowFactor p C (Nat.le_add_right n m) = 0 :=
  NatTrans.ext <| funext fun Λ ↦ ModuleCat.hom_ext <| LinearMap.ext <|
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by simp [mk_bDeRhamPlusMap_eq_zero hb]

end Constants

section Exact

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]
  {t : BDeRhamPlus (powerBoundedSubring C) p}
  (ht : RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring C) p) = span {t})

include ht in
/-- The powers of the kernel of `θ` on `B_dR⁺(Λ)` are generated by the powers of `t`. -/
private theorem ker_pow_eq_span (Λ : SympatheticAlgebra.{u, v} p C) (m : ℕ) :
    RingHom.ker (fontaineThetaBDeRhamPlus (powerBoundedSubring Λ) p) ^ m =
      span {bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) (t ^ m)} := by
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  rw [IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p
    (powerBoundedAlgebraMap Λ) ht, span_singleton_pow, map_pow]

include ht in
/-- The powers of `t` are nonzerodivisors of `B_dR⁺(Λ)`. -/
private theorem isRegular_map_pow (Λ : SympatheticAlgebra.{u, v} p C) (m : ℕ) :
    IsRegular (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) (t ^ m)) := by
  rw [map_pow]
  exact (Λ.isRegular_bDeRhamPlusMap_powerBoundedAlgebraMap ht).pow m

/-- **`0 ⟶ B_dR⁺ ⟶ B_dR⁺ ⟶ B_n ⟶ 0` is a short exact sequence of Vector Spaces**, the first map
being multiplication by `t ^ n` for a generator `t` of the kernel of `θ` on `B_dR⁺(C)`. -/
theorem shortExact_bDeRhamPlusAction_toQuotientPow (n : ℕ) :
    (ShortComplex.mk (bDeRhamPlusAction.{u, v} p C (t ^ n)).asHom (bDeRhamPlusToQuotientPow p C n)
      (bDeRhamPlusAction_comp_toQuotientPow_eq_zero
        (pow_mem_pow (ht ▸ mem_span_singleton_self t) n))).ShortExact := by
  -- On `Λ`, the maps of the complex are the two linear maps below by definition.
  refine (ShortComplex.shortExact_iff_forall_evaluation _).mpr fun Λ ↦
    ModuleCat.shortComplex_shortExact _ ?_ (isRegular_map_pow ht Λ n).left
      (Ideal.Quotient.mk_surjective (I := RingHom.ker (fontaineThetaBDeRhamPlus _ p) ^ n))
  have h := exact_mulLeft_mkₐ_span_singleton (R := ℚ_[p])
    (bDeRhamPlusMap p (powerBoundedAlgebraMap Λ) (t ^ n))
  rwa [← ker_pow_eq_span ht Λ n] at h

/-- **`0 ⟶ B_dR⁺ ⟶ B_dR⁺ ⟶ 𝕍¹ ⟶ 0` is a short exact sequence of Vector Spaces**, the maps being
multiplication by a generator `t` of the kernel of `θ` on `B_dR⁺(C)`, and `θ`. -/
theorem shortExact_bDeRhamPlusAction_theta :
    (ShortComplex.mk (bDeRhamPlusAction.{u, v} p C t).asHom (bDeRhamPlusTheta p C)
      (bDeRhamPlusAction_comp_theta_eq_zero (ht ▸ mem_span_singleton_self t))).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (shortExact_bDeRhamPlusAction_toQuotientPow ht 1)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (asIso (bDeRhamPlusQuotientPowTheta p C 1 one_ne_zero)) (by simp) (by simp)

/-- **`0 ⟶ B_m ⟶ B_{n + m} ⟶ B_n ⟶ 0` is a short exact sequence of Vector Spaces**, the first map
being multiplication by `t ^ n` for a generator `t` of the kernel of `θ` on `B_dR⁺(C)`. -/
theorem shortExact_bDeRhamPlusQuotientPowMul_factor (n m : ℕ) :
    (ShortComplex.mk
      (bDeRhamPlusQuotientPowMul.{u, v} (t ^ n)
        (pow_mem_pow (ht ▸ mem_span_singleton_self t) n) m)
      (bDeRhamPlusQuotientPowFactor p C (Nat.le_add_right n m))
      (bDeRhamPlusQuotientPowMul_comp_factor_eq_zero
        (pow_mem_pow (ht ▸ mem_span_singleton_self t) n) m)).ShortExact := by
  -- On `Λ`, the maps of the complex are `Submodule.mapQ` and `Ideal.Quotient.factor` by definition.
  refine (ShortComplex.shortExact_iff_forall_evaluation _).mpr fun Λ ↦
    ModuleCat.shortComplex_shortExact _ (exact_mapQ_mulLeft_pow_add (ker_pow_eq_span ht Λ n) m)
      (mapQ_mulLeft_pow_add_injective (isRegular_map_pow ht Λ n).left (ker_pow_eq_span ht Λ n) m)
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_add_right n m)))

include ht in
/-- **A generator `t` of the kernel of `θ` on `B_dR⁺(C)` acts on `B_dR` as an isomorphism.** -/
theorem isIso_bDeRhamAction : IsIso (bDeRhamAction.{u, v} p C t).asHom :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun Λ ↦ (ConcreteCategory.isIso_iff_bijective _).mpr <| by
    obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
    rw [bDeRhamAction_asHom_app]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp <|
      IsIntegralPerfectoid.isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span
        (IsIntegralPerfectoid.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p _ ht)

end Exact

end SympatheticVectorSpace

end TauCeti
