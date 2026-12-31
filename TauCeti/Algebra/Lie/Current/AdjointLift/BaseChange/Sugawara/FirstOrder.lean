/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.InnerTwist
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.FirstOrder
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Sugawara
import TauCeti.Algebra.Central.TensorProduct

/-!
# Infinitesimal loops and the derivations of differentials on `PGL₂`-opers

Let `K` be a field, let `𝔤` be the Lie algebra of an affine group `G` over `K`, with nondegenerate
Killing form, and let `Û` be the completed enveloping algebra at the critical level. A continuous
differential `ξ` on `PGL₂`-opers gives a derivation `D_ξ` of `Û`, and conjugating its coefficient
extension by a loop `g` with coefficients in a finite-dimensional commutative `K`-algebra `S` adds
the inner derivation of the correction `b (g, ξ)`
(`TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection`).

Let `e` and `f` be scalars of `S` of square zero, for instance `ε` and `η` in `S = K[ε, η]`. This
file treats the infinitesimal loops `g = 1 + f z`, for `z ∈ S ⊗[K] 𝔤((t))`. Such a loop acts on
`S ⊗[K] Û` by `1 + f [ι(z), -]`, so that multiplication by `1 + f ι(z)` is an isomorphism `θ` from
the twist `T_g M` of a module to `M`. The correction is `b (g, ξ) = -f D_ξ(ι z)`, in accordance with
the identity `[D_ξ, ad ι(z)] = ad D_ξ(ι z)`, and the lineators `T_g F_ξ M ≅ F_ξ T_g M` of the
restriction of scalars `F_ξ` along `1 + e D_ξ` are multiplication by `1 + e f D_ξ(ι z)`, with
inverses multiplication by `1 - e f D_ξ(ι z)`. The isomorphism `θ` for `F_ξ M` is the composite of
this lineator with `F_ξ θ`.

For infinitesimal loops this needs no assumption that loops fix the center of `Û`, so the
equivariant structure exists for every `G`, and over fields of positive characteristic. For `SLₙ` in
characteristic zero the same comparison holds for the equivariant structure on `F_ξ` for the whole
loop group.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopCompletedEnvelopingRingAut`: the action of the
  infinitesimal loops on `S ⊗[K] Û`.
* `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperFirstOrderLoop`: the equivariant structure on
  `F_ξ` for the infinitesimal loops.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom`: the correction
  of an infinitesimal loop.
* `baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center`, in the namespace
  `TauCeti.CurrentAlgebra`: infinitesimal loops fix the center of `Û`.
* `isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_firstOrderLoop`, in
  the namespace `TauCeti.CurrentAlgebra`: these elements are an inner correction of `D_ξ`.
* `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperFirstOrderLoop_μₗ_twistElem`,
  `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperFirstOrderLoop_δₗ_twistElem` and
  `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperFirstOrderLoop_μₗ_comp_firstOrderTwistIso`:
  the lineators and their inverses, and their compatibility with `θ`.
* `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperSpecialLinear_μₗ_twistElem_firstOrderLoop`,
  `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperSpecialLinear_δₗ_twistElem_firstOrderLoop`
  and `leftLinearRestrictScalarsOperSpecialLinear_μₗ_comp_firstOrderTwistIso`, in the same
  namespace: the same for all loops of `SLₙ`, at an infinitesimal loop.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

universe v

open scoped LaurentSeries TensorProduct
open LieAlgebra TauCeti.LaurentCoordinateAlgebra TauCeti.SpecialLinear
  TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)
open CategoryTheory (Discrete)
open scoped CategoryTheory
open CategoryTheory.Functor.LaxLeftLinear (μₗ)
open CategoryTheory.Functor.OplaxLeftLinear (δₗ)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section General

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))]
  {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K _) {e f : S} (he : e * e = 0) (hf : f * f = 0)

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)
-- The coefficient extension of `D_ξ`, and the generators `ι(z)` of `S ⊗[K] Û`.
local notation "DS" ξ => derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û)
local notation "ιS" => LinearMap.baseChange S (LinearMap.comp
  (AlgHom.toLinearMap (toCompletedEnveloping Φ hΦ hΦs a))
    (envelopingι (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs) a))
-- The infinitesimal loops `1 + f z`, and their action on `S ⊗[K] Û`.
local notation "γ" => baseChangeFirstOrderLoopHom f hf hΦ
local notation "ρ" => baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a

/-- **The correction at an infinitesimal loop**: `b (1 + f z, ξ) = -f (S ⊗ D_ξ) (ι z)`. -/
@[simp]
theorem baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom (ξ : CompletedDifferential Unit K)
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤)) :
    baseChangeLoopOperCorrection S (hΦ := hΦ) (hΦs := hΦs) h ξ (γ z) =
      -(f • ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
        (ιS z.toAdd)) :=
  baseChangeLoopOperCorrection_of_logDeriv_eq_smul h ξ hf (by simp)

variable (S hΦ hΦs a) in
/-- The action of the infinitesimal loops `1 + f z` on `S ⊗[K] Û`: the restriction of the loop
action `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut` along
`TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopHom`. -/
def baseChangeFirstOrderLoopCompletedEnvelopingRingAut :
    Multiplicative (S ⊗[K] currentAlgebra K 𝔤) →* RingAut (S ⊗[K] Û) :=
  (ρ).comp γ

local notation "ργ" => baseChangeFirstOrderLoopCompletedEnvelopingRingAut S hΦ hΦs a hf

omit [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))] in
@[simp]
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_apply
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤)) : ργ z = (ρ) (γ z) :=
  (rfl)

omit [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))] in
/-- The infinitesimal loop `1 + f z` acts on `S ⊗[K] Û` by `1 + f • ad (ι z)`. -/
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤)) (x : S ⊗[K] Û) :
    ργ z x = derivationLieAlgebra.firstOrderAlgEquiv f hf
      (innerDerivation S (ιS z.toAdd)) x :=
  baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z x

omit [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))] in
/-- Infinitesimal loops fix the coefficients `S`. -/
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_algebraMap
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤)) (s : S) :
    ργ z (algebraMap S (S ⊗[K] Û) s) = algebraMap S (S ⊗[K] Û) s := by
  rw [baseChangeFirstOrderLoopCompletedEnvelopingRingAut_apply]
  exact baseChangeLoopCompletedEnvelopingRingAut_algebraMap _ s

omit [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))] in
/-- The inverses of the actions of infinitesimal loops on `S ⊗[K] Û` are coefficientwise
continuous. -/
theorem isCoefficientwiseContinuous_baseChangeFirstOrderLoopCompletedEnvelopingRingAut_symm
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤)) :
    IsCoefficientwiseContinuous fun x : Û ↦ (ργ z).symm ((1 : S) ⊗ₜ[K] x) := by
  rw [baseChangeFirstOrderLoopCompletedEnvelopingRingAut_apply]
  exact isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm _

omit [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))] in
/-- **Infinitesimal loops fix the center of `Û`**, for every group and every level. -/
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center
    (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤)) (w : Subalgebra.center K Û) :
    ργ z ((1 : S) ⊗ₜ[K] (w : Û)) = 1 ⊗ₜ[K] (w : Û) := by
  have hw : (1 : S) ⊗ₜ[K] (w : Û) ∈ Subalgebra.center S (S ⊗[K] Û) :=
    Algebra.TensorProduct.tmul_mem_center_baseChange 1 w.property
  rw [baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv,
    derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation, LieAlgebra.ad_apply,
    Ring.lie_def, Subalgebra.mem_center_iff.1 hw, sub_self, smul_zero, add_zero]

/-- **Infinitesimal loops correct `D_ξ` for every group.** Conjugating the extension of `D_ξ` to
`S ⊗[K] Û` by the loop `1 + f z` adds the inner derivation of `b (1 + f z, ξ)`, and
`b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`. Unlike the statement for all loops, this needs no
assumption that loops fix the center of `Û`. -/
theorem isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_firstOrderLoop
    (ξ : CompletedDifferential Unit K) :
    derivationLieAlgebra.IsInnerCorrection ργ (DS ξ)
      fun z ↦ baseChangeLoopOperCorrection S h ξ (γ z) := by
  simp only [baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom]
  exact derivationLieAlgebra.isInnerCorrection_neg_smul_apply hf
    (y := fun z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤) ↦ ιS z.toAdd)
    (baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a)
    (fun z w ↦ by rw [toAdd_mul, map_add]) _

/-- **Restriction of scalars along `1 + e (S ⊗ D_ξ)` is equivariant for infinitesimal loops.** At
the critical level, for every group `G`, it commutes coherently with the twists by the loops
`1 + f z`, for `z ∈ S ⊗[K] 𝔤((t))`. -/
@[instance_reducible]
def leftLinearRestrictScalarsOperFirstOrderLoop (ξ : CompletedDifferential Unit K) :
    letI := (ργ).restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom).LeftLinear
        (Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) :=
  derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder he (a := ργ)
    (fun z ↦ baseChangeLoopCompletedEnvelopingRingAut_algebraMap (γ z))
    (isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_firstOrderLoop
      h hf ξ)

/-- The lineator `T_g F_ξ M ⟶ F_ξ T_g M` for the infinitesimal loop `g = 1 + f z` multiplies the
elements of `M` by `1 + e f (S ⊗ D_ξ) (ι z)`. -/
theorem leftLinearRestrictScalarsOperFirstOrderLoop_μₗ_twistElem (ξ : CompletedDifferential Unit K)
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) (M : ModuleCat.{v} (S ⊗[K] Û))
    (x : M) :
    letI := (ργ).restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsOperFirstOrderLoop.{v} h he hf ξ
    (μₗ (ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom) c M).hom
        ((ργ).twistElem c (X := (ModuleCat.restrictScalars _).obj M) x) =
      (ργ).twistElem c ((1 + (e * f) •
        ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
          (ιS c.as.toAdd)) • x) :=
  -- The structure is by definition the one of `leftLinearRestrictScalarsFirstOrder`.
  derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder_μₗ_twistElem_of_eq_neg_smul he hf
    (a := ργ) (c := c)
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as) _ _
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M x

/-- The inverse lineator `F_ξ T_g M ⟶ T_g F_ξ M` for the infinitesimal loop `g = 1 + f z` multiplies
the elements of `M` by `1 - e f (S ⊗ D_ξ) (ι z)`. -/
theorem leftLinearRestrictScalarsOperFirstOrderLoop_δₗ_twistElem (ξ : CompletedDifferential Unit K)
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) (M : ModuleCat.{v} (S ⊗[K] Û))
    (x : M) :
    letI := (ργ).restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsOperFirstOrderLoop.{v} h he hf ξ
    (δₗ (ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom) c M).hom ((ργ).twistElem c x) =
      (ργ).twistElem c (X := (ModuleCat.restrictScalars _).obj M) ((1 - (e * f) •
        ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
          (ιS c.as.toAdd)) • x) :=
  -- The structure is by definition the one of `leftLinearRestrictScalarsFirstOrder`.
  derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder_δₗ_twistElem_of_eq_neg_smul he hf
    (a := ργ) (c := c)
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as) _ _
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M x

/-- **The infinitesimal equivariance of `F_ξ`.** For the infinitesimal loop `g = 1 + f z`, let
`θ : T_g M ≅ M` be multiplication by `1 + f ι(z)`. Then `θ` for `F_ξ M` is the composite of the
lineator `T_g F_ξ M ⟶ F_ξ T_g M` with `F_ξ θ`. -/
theorem leftLinearRestrictScalarsOperFirstOrderLoop_μₗ_comp_firstOrderTwistIso
    (ξ : CompletedDifferential Unit K)
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) (M : ModuleCat.{v} (S ⊗[K] Û)) :
    letI := (ργ).restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsOperFirstOrderLoop.{v} h he hf ξ
    letI F := ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom
    letI θ := derivationLieAlgebra.firstOrderTwistIso.{v} hf ργ c (ιS c.as.toAdd)
      (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as)
    μₗ F c M ≫ F.map (θ.hom.app M) = θ.hom.app (F.obj M) :=
  -- The structure is by definition the one of `leftLinearRestrictScalarsFirstOrder`.
  derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder_μₗ_comp_firstOrderTwistIso he hf
    (a := ργ) (c := c) _ _ _
    (baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom h hf ξ c.as) M

end General

/-! ### Infinitesimal loops of the special linear group -/

section SpecialLinear

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {S : Type*} [CommRing S] [Algebra K S]
  [Module.Finite K S]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K _) {e f : S} (he : e * e = 0)
  (hf : f * f = 0)

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n))
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)
local notation "DS" ξ => derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û)
local notation "ιS" => LinearMap.baseChange S (LinearMap.comp
  (AlgHom.toLinearMap (toCompletedEnveloping Φ hΦ hΦs a))
    (envelopingι (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs) a))
local notation "γ" => baseChangeFirstOrderLoopHom f hf hΦ
local notation "ρ" => baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a

/-- For the equivariant structure on `F_ξ` under all loops of `SLₙ` with coefficients in `S`, the
lineator `T_g F_ξ M ⟶ F_ξ T_g M` at the infinitesimal loop `g = 1 + f z` multiplies the elements of
`M` by `1 + e f (S ⊗ D_ξ) (ι z)`. -/
theorem leftLinearRestrictScalarsOperSpecialLinear_μₗ_twistElem_firstOrderLoop
    (ξ : CompletedDifferential Unit K) (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤))
    (M : ModuleCat.{v} (S ⊗[K] Û)) (x : M) :
    letI := (ρ).restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsOperSpecialLinear.{v} h he ξ
    (μₗ (ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom) (Discrete.mk (γ z)) M).hom
        ((ρ).twistElem (Discrete.mk (γ z)) (X := (ModuleCat.restrictScalars _).obj M) x) =
      (ρ).twistElem (Discrete.mk (γ z)) ((1 + (e * f) •
        ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
          (ιS z.toAdd)) • x) := by
  have hb : 1 - e • ((ρ) (γ z)).symm (baseChangeLoopOperCorrection S h ξ (γ z)) =
      1 + (e * f) • ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
        (ιS z.toAdd) := by
    rw [baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom,
      derivationLieAlgebra.smul_symm_apply_neg_smul_of_eq_firstOrderAlgEquiv
        (baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z),
      sub_neg_eq_add]
  exact (leftLinearRestrictScalarsOperSpecialLinear_μₗ_twistElem h he ξ (Discrete.mk (γ z)) M
    x).trans <| congrArg (fun t ↦ (ρ).twistElem (Discrete.mk (γ z)) (t • x)) hb

/-- For the equivariant structure on `F_ξ` under all loops of `SLₙ` with coefficients in `S`, the
inverse lineator `F_ξ T_g M ⟶ T_g F_ξ M` at the infinitesimal loop `g = 1 + f z` multiplies the
elements of `M` by `1 - e f (S ⊗ D_ξ) (ι z)`. -/
theorem leftLinearRestrictScalarsOperSpecialLinear_δₗ_twistElem_firstOrderLoop
    (ξ : CompletedDifferential Unit K) (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤))
    (M : ModuleCat.{v} (S ⊗[K] Û)) (x : M) :
    letI := (ρ).restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsOperSpecialLinear.{v} h he ξ
    (δₗ (ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom) (Discrete.mk (γ z)) M).hom ((ρ).twistElem (Discrete.mk (γ z)) x) =
      (ρ).twistElem (Discrete.mk (γ z)) (X := (ModuleCat.restrictScalars _).obj M) ((1 - (e * f) •
        ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
          (ιS z.toAdd)) • x) := by
  have hb : 1 + e • ((ρ) (γ z)).symm (baseChangeLoopOperCorrection S h ξ (γ z)) =
      1 - (e * f) • ((DS ξ : derivationLieAlgebra S (S ⊗[K] Û)) : Module.End S (S ⊗[K] Û))
        (ιS z.toAdd) := by
    rw [baseChangeLoopOperCorrection_baseChangeFirstOrderLoopHom,
      derivationLieAlgebra.smul_symm_apply_neg_smul_of_eq_firstOrderAlgEquiv
        (baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z),
      ← sub_eq_add_neg]
  exact (leftLinearRestrictScalarsOperSpecialLinear_δₗ_twistElem h he ξ (Discrete.mk (γ z)) M
    x).trans <| congrArg (fun t ↦ (ρ).twistElem (Discrete.mk (γ z))
      (X := (ModuleCat.restrictScalars _).obj M) (t • x)) hb

/-- **The equivariance of `F_ξ` under loops of `SLₙ`, at an infinitesimal loop.** For
`g = 1 + f z`, let `θ : T_g M ≅ M` be multiplication by `1 + f ι(z)`. Then `θ` for `F_ξ M` is the
composite of the lineator `T_g F_ξ M ⟶ F_ξ T_g M` with `F_ξ θ`. -/
theorem leftLinearRestrictScalarsOperSpecialLinear_μₗ_comp_firstOrderTwistIso
    (ξ : CompletedDifferential Unit K) (z : Multiplicative (S ⊗[K] currentAlgebra K 𝔤))
    (M : ModuleCat.{v} (S ⊗[K] Û)) :
    letI := (ρ).restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsOperSpecialLinear.{v} h he ξ
    letI F := ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (DS ξ)).toRingHom
    letI θ := derivationLieAlgebra.firstOrderTwistIso.{v} hf ρ (Discrete.mk (γ z)) (ιS z.toAdd)
      (baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z)
    μₗ F (Discrete.mk (γ z)) M ≫ F.map (θ.hom.app M) = θ.hom.app (F.obj M) :=
  derivationLieAlgebra.comp_restrictScalars_map_firstOrderTwistIso he hf
    (c := Discrete.mk (γ z)) _ M _
    (leftLinearRestrictScalarsOperSpecialLinear_μₗ_twistElem_firstOrderLoop h he hf ξ z M)

end SpecialLinear

end TauCeti.CurrentAlgebra
