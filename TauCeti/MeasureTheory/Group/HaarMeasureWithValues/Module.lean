/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic

/-!
# The module of Haar measures with values in a ring

Let `G` be a topological group and `A` a commutative ring. The `A`-valued Haar measures on `G`
(`TauCeti.HaarMeasureWithValues A G`) add and rescale volume by volume, so they form an `A`-module
`Haar(G, A)`. When `G` has a compact open subgroup `U₀` of pro-order invertible in `A`, a Haar
measure is determined by its volume of `U₀`, and every value is attained, by a multiple of the
measure normalised on `U₀`. So `Haar(G, A)` is free of rank one, with basis the normalised measure.

Right translation `(g • μ)(K) = μ(K g)` carries left-invariant volumes to left-invariant volumes,
because left and right translations of compact open sets commute. It makes `Haar(G, A)` a
representation of `G` (`TauCeti.HaarMeasureWithValues.rightTranslation`). As `Haar(G, A)` is free of
rank one, `G` acts through a character `χ_G : G →* Aˣ`
(`TauCeti.HaarMeasureWithValues.rightTranslationCharacter`): `χ_G(g)` is the normalised volume of
`U₀ g`, that is of the conjugate `g⁻¹ U₀ g`, and equals `[g⁻¹ U₀ g : g⁻¹ U₀ g ∩ U₀]` times the
inverse of `[U₀ : g⁻¹ U₀ g ∩ U₀]`. So `χ_G` is the inverse of the modular character of `G`, and it
is trivial on `U₀`.

The module `Haar(G, A)` and its dual are the coefficients through which Haar measures enter the
exceptional operations on the classifying stack of a locally profinite group: the exceptional
pullback of the coefficient ring along the point of the classifying stack is `Haar(G, A)` with this
action of `G`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.instModule`: the `A`-module structure of `Haar(G, A)`.
* `TauCeti.HaarMeasureWithValues.volumeEquiv`: for a compact open subgroup `U₀` of invertible
  pro-order, the isomorphism `Haar(G, A) ≃ A`, `μ ↦ μ(U₀)`.
* `TauCeti.HaarMeasureWithValues.basisNormalized`: the basis of `Haar(G, A)` consisting of the
  normalised measure.
* `TauCeti.HaarMeasureWithValues.rightTranslation`: the representation `(g • μ)(K) = μ(K g)` of
  `G` on `Haar(G, A)`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter`: the character `χ_G` by which `G`
  acts on `Haar(G, A)`.

## Main results

* `TauCeti.HaarMeasureWithValues.free_of_hasUnitProOrder`,
  `TauCeti.HaarMeasureWithValues.finrank_eq_one`: `Haar(G, A)` is free of rank one.
* `TauCeti.HaarMeasureWithValues.rightTranslation_apply_eq_smul`: right translation by `g`
  multiplies every Haar measure by `χ_G(g)`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq`: `χ_G` does not depend on `U₀`.
* `TauCeti.HaarMeasureWithValues.coe_rightTranslationCharacter_apply_eq_relIndex`: the index
  formula for `χ_G(g)`.

## References

* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Examples 4.2.2 and 4.2.4, for the module of Haar measures with its
  right translation action as the exceptional pullback along the point of a classifying stack.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §3.1, for Haar
  measures on locally profinite groups and their uniqueness.
-/

public section

open TopologicalSpace MulOpposite
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [Group G] [TopologicalSpace G]

/-! ### The module structure -/

section AddCommMonoid

variable [ContinuousConstSMul G G] [AddCommMonoid A]

/-- The sum of two Haar measures, `(μ + ν)(K) = μ(K) + ν(K)`. -/
instance : Add (HaarMeasureWithValues A G) :=
  ⟨fun μ ν ↦
    { toFun := ⇑μ + ⇑ν
      map_bot' := by simp
      map_sup' := fun K L h ↦ by simp [μ.apply_sup h, ν.apply_sup h, add_add_add_comm]
      map_smul' := fun g K ↦ by simp }⟩

@[simp]
theorem add_apply (μ ν : HaarMeasureWithValues A G) (K : CompactOpens G) :
    (μ + ν) K = μ K + ν K :=
  (rfl)

@[simp, norm_cast]
theorem coe_add (μ ν : HaarMeasureWithValues A G) : ⇑(μ + ν) = ⇑μ + ⇑ν :=
  (rfl)

@[simp, norm_cast]
theorem coe_zero : ⇑(0 : HaarMeasureWithValues A G) = 0 :=
  (rfl)

@[simp, norm_cast]
theorem coe_smul {R : Type*} [DistribSMul R A] (c : R) (μ : HaarMeasureWithValues A G) :
    ⇑(c • μ) = c • ⇑μ :=
  funext (smul_apply μ c)

instance : AddCommMonoid (HaarMeasureWithValues A G) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ ↦ coe_smul _ _

/-- The **module of `A`-valued Haar measures**: Haar measures are added and rescaled volume by
volume. -/
instance instModule {R : Type*} [Semiring R] [Module R A] :
    Module R (HaarMeasureWithValues A G) :=
  DFunLike.coe_injective.module R
    (⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ : HaarMeasureWithValues A G →+ (CompactOpens G → A))
    coe_smul

end AddCommMonoid

section AddCommGroup

variable [ContinuousConstSMul G G] [AddCommGroup A]

/-- The negative of a Haar measure, `(-μ)(K) = -μ(K)`. -/
instance : Neg (HaarMeasureWithValues A G) :=
  ⟨fun μ ↦
    { toFun := -⇑μ
      map_bot' := by simp
      map_sup' := fun K L h ↦ by simp [μ.apply_sup h, add_comm]
      map_smul' := fun g K ↦ by simp }⟩

@[simp]
theorem neg_apply (μ : HaarMeasureWithValues A G) (K : CompactOpens G) : (-μ) K = -μ K :=
  (rfl)

@[simp, norm_cast]
theorem coe_neg (μ : HaarMeasureWithValues A G) : ⇑(-μ) = -⇑μ :=
  (rfl)

/-- The difference of two Haar measures, `(μ - ν)(K) = μ(K) - ν(K)`. -/
instance : Sub (HaarMeasureWithValues A G) :=
  ⟨fun μ ν ↦ μ + -ν⟩

@[simp]
theorem sub_apply (μ ν : HaarMeasureWithValues A G) (K : CompactOpens G) :
    (μ - ν) K = μ K - ν K :=
  (sub_eq_add_neg (μ K) (ν K)).symm

@[simp, norm_cast]
theorem coe_sub (μ ν : HaarMeasureWithValues A G) : ⇑(μ - ν) = ⇑μ - ⇑ν :=
  funext (sub_apply μ ν)

instance : AddCommGroup (HaarMeasureWithValues A G) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ coe_smul _ _) fun _ _ ↦ coe_smul _ _

end AddCommGroup

/-! ### Free of rank one -/

section Free

variable [IsTopologicalGroup G] [CommSemiring A] {U₀ : OpenSubgroup G}

variable (A) in
/-- For a compact open subgroup `U₀` of pro-order invertible in `A`, the isomorphism
`Haar(G, A) ≃ A` sending a Haar measure to its volume of `U₀`. Its inverse sends `a` to `a` times
the measure normalised on `U₀`. -/
noncomputable def volumeEquiv (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) :
    HaarMeasureWithValues A G ≃ₗ[A] A where
  toFun μ := μ (U₀.toCompactOpens hU₀)
  map_add' _ _ := add_apply _ _ _
  map_smul' _ _ := smul_apply _ _ _
  invFun a := a • normalized A U₀ hU₀ h
  left_inv μ := ext_of_apply_toCompactOpens_eq hU₀ h <| by simp [mul_one]
  right_inv a := by simp

variable (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

@[simp]
theorem volumeEquiv_apply (μ : HaarMeasureWithValues A G) :
    volumeEquiv A hU₀ h μ = μ (U₀.toCompactOpens hU₀) :=
  (rfl)

@[simp]
theorem volumeEquiv_symm_apply (a : A) :
    (volumeEquiv A hU₀ h).symm a = a • normalized A U₀ hU₀ h :=
  (rfl)

/-- Every `A`-valued Haar measure is its volume of `U₀` times the measure normalised on `U₀`. -/
theorem eq_smul_normalized (μ : HaarMeasureWithValues A G) :
    μ = μ (U₀.toCompactOpens hU₀) • normalized A U₀ hU₀ h :=
  ((volumeEquiv A hU₀ h).symm_apply_apply μ).symm

variable (A) in
/-- The basis of the module of `A`-valued Haar measures consisting of the measure normalised on a
compact open subgroup `U₀` of invertible pro-order. -/
noncomputable def basisNormalized (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) :
    Module.Basis Unit A (HaarMeasureWithValues A G) :=
  (Module.Basis.singleton Unit A).map (volumeEquiv A hU₀ h).symm

@[simp]
theorem basisNormalized_apply (i : Unit) : basisNormalized A hU₀ h i = normalized A U₀ hU₀ h := by
  simp [basisNormalized]

include hU₀ h in
/-- The module of `A`-valued Haar measures is free when `G` has a compact open subgroup of
pro-order invertible in `A`. -/
theorem free_of_hasUnitProOrder : Module.Free A (HaarMeasureWithValues A G) :=
  .of_basis (basisNormalized A hU₀ h)

include hU₀ h in
/-- The module of `A`-valued Haar measures has rank one when `G` has a compact open subgroup of
pro-order invertible in `A`. -/
theorem finrank_eq_one [StrongRankCondition A] :
    Module.finrank A (HaarMeasureWithValues A G) = 1 := by
  rw [Module.finrank_eq_card_basis (basisNormalized A hU₀ h), Fintype.card_unit]

end Free

/-! ### Right translation -/

section RightTranslation

variable [SeparatelyContinuousMul G]

/-- The right translate `K ↦ μ(K g)` of a Haar measure `μ`, again left invariant since left and
right translations commute. -/
private def rightTranslate [AddCommMonoid A] (g : G) (μ : HaarMeasureWithValues A G) :
    HaarMeasureWithValues A G where
  toFun K := μ (op g • K)
  map_bot' := by rw [CompactOpens.smul_bot, apply_bot]
  map_sup' K L hKL := by
    rw [CompactOpens.smul_sup, μ.apply_sup]
    simpa [CompactOpens.coe_smul, Set.disjoint_smul_set] using hKL
  map_smul' h K := by rw [smul_comm, apply_smul]

private theorem rightTranslate_apply [AddCommMonoid A] (g : G) (μ : HaarMeasureWithValues A G)
    (K : CompactOpens G) : rightTranslate g μ K = μ (op g • K) :=
  (rfl)

variable [CommSemiring A]

variable (A G) in
/-- **Right translation** of Haar measures, `(g • μ)(K) = μ(K g)`: a representation of `G` on the
module of `A`-valued Haar measures. -/
noncomputable def rightTranslation : Representation A G (HaarMeasureWithValues A G) where
  toFun g :=
    { toFun := rightTranslate g
      map_add' _ _ := ext fun _ ↦ by simp [rightTranslate_apply]
      map_smul' _ _ := ext fun _ ↦ by simp [rightTranslate_apply] }
  map_one' := LinearMap.ext fun μ ↦ ext fun K ↦ by simp [rightTranslate_apply]
  map_mul' g h := LinearMap.ext fun μ ↦ ext fun K ↦ by simp [rightTranslate_apply, mul_smul]

@[simp]
theorem rightTranslation_apply_apply (g : G) (μ : HaarMeasureWithValues A G) (K : CompactOpens G) :
    rightTranslation A G g μ K = μ (op g • K) :=
  (rfl)

end RightTranslation

/-! ### The character of right translation -/

section Character

variable [IsTopologicalGroup G] [CommSemiring A] {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- Right translation by `g` multiplies every Haar measure by the normalised volume of `U₀ g`. -/
private theorem rightTranslation_eq_normalized_smul (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation A G g μ = normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀) • μ :=
  ext_of_apply_toCompactOpens_eq hU₀ h <| by
    rw [rightTranslation_apply_apply, smul_apply, smul_eq_mul, μ.apply_eq_normalized_mul hU₀ h]

variable (A) in
/-- The **character of right translation** `χ_G : G →* Aˣ`: right translation by `g` multiplies
every `A`-valued Haar measure by `χ_G(g)` (`rightTranslation_apply_eq_smul`). It is computed as the
volume of `U₀ g` for the measure normalised on a compact open subgroup `U₀` of invertible pro-order,
and does not depend on that choice (`rightTranslationCharacter_eq`). -/
noncomputable def rightTranslationCharacter : G →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun g := normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀)
      map_one' := by simp
      map_mul' g g' := by
        have key := congr($(rightTranslation_eq_normalized_smul hU₀ h (g * g')
          (normalized A U₀ hU₀ h)) (U₀.toCompactOpens hU₀))
        rw [map_mul, mul_apply_eq_comp, rightTranslation_eq_normalized_smul hU₀ h g',
          map_smul, rightTranslation_eq_normalized_smul hU₀ h g] at key
        simpa [mul_comm] using key.symm }

@[simp]
theorem coe_rightTranslationCharacter_apply (g : G) :
    (rightTranslationCharacter A hU₀ h g : A) =
      normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀) :=
  (rfl)

/-- **Right translation acts through a character**: `(g • μ)(K) = μ(K g)` defines the Haar measure
`χ_G(g) • μ`. -/
theorem rightTranslation_apply_eq_smul (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation A G g μ = (rightTranslationCharacter A hU₀ h g : A) • μ :=
  rightTranslation_eq_normalized_smul hU₀ h g μ

/-- The character of right translation does not depend on the compact open subgroup of invertible
pro-order used to compute it. -/
theorem rightTranslationCharacter_eq {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G))
    (h₁ : HasUnitProOrder A U₁) :
    rightTranslationCharacter A hU₀ h = rightTranslationCharacter A hU₁ h₁ := by
  ext g
  have key := congr($(rightTranslation_apply_eq_smul hU₀ h g (normalized A U₁ hU₁ h₁))
    (U₁.toCompactOpens hU₁))
  rw [rightTranslation_apply_eq_smul hU₁ h₁ g] at key
  simpa using key.symm

/-- Right translation by an element of `U₀` fixes every Haar measure. -/
theorem rightTranslationCharacter_apply_of_mem {g : G} (hg : g ∈ U₀) :
    rightTranslationCharacter A hU₀ h g = 1 := by
  have : op g • U₀.toCompactOpens hU₀ = U₀.toCompactOpens hU₀ :=
    CompactOpens.ext (by simpa using op_smul_coe_set hg)
  ext
  simp [this]

/-- **Index formula for the character of right translation.** For the conjugate
`U = g⁻¹ U₀ g`, `χ_G(g) = [U : U ∩ U₀] * [U₀ : U ∩ U₀]⁻¹`, the inverse of the modular character
`[g U₀ g⁻¹ : g U₀ g⁻¹ ∩ U₀] * [U₀ : g U₀ g⁻¹ ∩ U₀]⁻¹` at `g`. -/
theorem coe_rightTranslationCharacter_apply_eq_relIndex (g : G) :
    (rightTranslationCharacter A hU₀ h g : A) =
      ((U₀ : Subgroup G).relIndex (ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)) : A) *
        Ring.inverse
          ((ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)).relIndex (U₀ : Subgroup G) : A) := by
  -- The coset `U₀ g` is the left translate `g • V` of the conjugate `V = g⁻¹ U₀ g`.
  set V : Subgroup G := ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)
  have hVo : IsOpen (V : Set G) := by
    rw [Subgroup.coe_pointwise_smul]
    exact U₀.isOpen.smul _
  have hVc : IsCompact (V : Set G) := by
    rw [Subgroup.coe_pointwise_smul]
    exact hU₀.smul _
  let U : OpenSubgroup G := ⟨V, hVo⟩
  have hcoset : op g • U₀.toCompactOpens hU₀ = g • U.toCompactOpens hVc := by
    refine CompactOpens.ext (Set.ext fun x ↦ ?_)
    simp only [CompactOpens.coe_smul, OpenSubgroup.coe_toCompactOpens,
      Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]
    -- Membership in `U` is membership in the conjugate subgroup `V`.
    refine Iff.trans ?_ (Subgroup.mem_pointwise_smul_iff_inv_smul_mem
      (a := ConjAct.toConjAct g⁻¹) (S := (U₀ : Subgroup G)) (x := g⁻¹ • x)).symm
    simp [ConjAct.smul_def, mul_assoc]
  rw [coe_rightTranslationCharacter_apply, hcoset, apply_smul,
    normalized_apply_toCompactOpens]

end Character

end TauCeti.HaarMeasureWithValues
