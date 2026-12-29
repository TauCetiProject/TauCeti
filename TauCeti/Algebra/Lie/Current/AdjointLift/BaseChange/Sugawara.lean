/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Twist
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.SpecialLinear
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.VectorField
public import TauCeti.Algebra.Lie.Current.Sugawara.CompletedDifferential
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.Topology.Algebra.Ring.Basic

/-!
# Conjugating the derivations of differentials on opers by loops with coefficients

Let `K` be a field, let `𝔤` be the Lie algebra of an affine group `G` over `K`, with nondegenerate
Killing form `κ`, and let `Û` be the completed enveloping algebra at the critical level
`2 a Φ = κ`. A continuous differential `ξ = ∑ⱼ f_j dq_j` on opers gives the derivation
`D_ξ = ∑ⱼ ψ (f_j) (6 / dim 𝔤) a⁻¹ t^{-j-1} d/dt` of `Û`, where `ψ` sends the coordinate `q_j` to the
central element `(6 / dim 𝔤) S_{-j-2}`
(`TauCeti.CurrentAlgebra.hasSum_completedLevelDividedDerivation_sugawaraOperLift`).

Let `S` be a finite-dimensional commutative `K`-algebra, such as an algebra of dual numbers. Loops
`g ∈ G(S((t)))` which preserve `Φ` act on `S ⊗[K] Û`. This file shows that the series

`b (g, ξ) = ∑ⱼ (1 ⊗ ψ (f_j)) (6 / dim 𝔤) a⁻¹ c_j(g)`

converges, where `c_j(g)` is the correction of the vector field `t^{-j-1} d/dt` under `g`
(`TauCeti.CurrentAlgebra.baseChangeLoopVectorFieldCorrection`), and that, for loops which fix the
elements `1 ⊗ ψ y`,

`g ∘ (S ⊗ D_ξ) ∘ g⁻¹ = S ⊗ D_ξ + ad (b (g, ξ))` and `b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`.

Convergence is meant in the completed enveloping algebra over `S`, which is isomorphic to
`S ⊗[K] Û`. In characteristic zero every loop of `SLₙ` with coefficients in `S` fixes `S ⊗ Z(Û)`, so
the formulas hold for all of them. As a consequence, for `e ∈ S` of square zero, restriction of
scalars along the first-order automorphism `1 + e (S ⊗ D_ξ)` is an equivariant functor on the
`S ⊗[K] Û`-modules, for the action of these loops by twisting.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection`: the elements `b (g, ξ)`.
* `TauCeti.CurrentAlgebra.leftLinearRestrictScalarsOperSpecialLinear`: the equivariant structure on
  restriction of scalars along `1 + e (S ⊗ D_ξ)`, for loops of `SLₙ`.

## Main results

* `TauCeti.CurrentAlgebra.hasSum_baseChangeLoopOperCorrection`: the series for `b (g, ξ)`
  converges.
* `isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift` and its version
  `isInnerCorrection_baseChange_completedLevelDividedDerivation_specialLinear` for loops of `SLₙ`,
  in the namespace `TauCeti.CurrentAlgebra`: the conjugation formula and the product law.
* `TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection_adjointFormStabilizerMap`: for loops over `K`
  the elements `b (g, ξ)` are `1 ⊗ b` for the correction `b` over `K`.
* `TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection_of_logDeriv_eq_smul`: the value
  `-e (S ⊗ D_ξ) (ι x)` at an infinitesimal loop, with `dlog g = e x′`.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra TauCeti.SpecialLinear
  TauCeti.UniversalEnvelopingAlgebra Topology
open LieAlgebra.ofTwoCocycle (envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section General

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))]
  (S : Type*) [CommRing S] [Algebra K S] [Module.Finite K S]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K _)

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping (Φ.baseChange S) (hΦ.baseChange S)
  (LinearMap.BilinForm.isSymm_baseChange S hΦs) (algebraMap K S a)
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
local notation "ψ" => sugawaraOperHom hΦ hΦs h
local notation "λ₀" => (6 / Module.finrank K 𝔤 * a⁻¹ : K)
local notation "D[" p "]" => vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
  (HahnSeries.single (-Prod.snd p - 1) 1)
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)

omit [Module.Finite K S] in
/-- **The extension of `D_ξ` to `S ⊗[K] Û` as a convergent series**, in the completed enveloping
algebra over `S`. -/
theorem hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift
    (ξ : CompletedDifferential Unit K) (z : S ⊗[K] Û) :
    HasSum (fun p : Unit × ℤ ↦ E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û) *
        (derivationLieAlgebra.baseChange S (λ₀ • D[p]) : Module.End S (S ⊗[K] Û)) z))
      (E ((derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û) :
        Module.End S (S ⊗[K] Û)) z)) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add, mul_add] using hz.add hw
  | tmul s x =>
    have := (hasSum_completedLevelDividedDerivation_sugawaraOperLift hΦ hΦs h ξ x).map
      ((E).toLinearMap.toAddMonoidHom.comp (TensorProduct.mk K S Û s).toAddMonoidHom)
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s)
    simp only [derivationLieAlgebra.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      SetLike.val_smul, LinearMap.smul_apply]
    exact this

/-- Series `∑ⱼ (1 ⊗ ψ (f_j)) m_j` converge in the completed enveloping algebra over `S` if the `m_j`
tend to zero as `j → -∞`. -/
private theorem summable_sugawaraOperHom_mul {m : Unit × ℤ → ÛS}
    (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) (ξ : CompletedDifferential Unit K) :
    Summable fun p : Unit × ℤ ↦ E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û)) * m p := by
  let σ : LaurentCoordinateAlgebra Unit K →+* ÛS := (E : S ⊗[K] Û →+* ÛS).comp
    ((Algebra.TensorProduct.includeRight : Û →ₐ[K] S ⊗[K] Û).comp
      ((Subalgebra.center K Û).val.comp ψ) : _ →+* S ⊗[K] Û)
  refine (CompletedDifferential.hasSum_lift (σ := σ) (fun U hU ↦ ?_) hm ξ).summable
  -- `σ` is continuous with central values, and the topology is defined by left ideals.
  obtain ⟨V, hV, hVU⟩ := (IsLinearTopology.hasBasis_submodule ÛS).mem_iff.1 hU
  have hσ : Tendsto σ (𝓝 0) (𝓝 0) :=
    ((continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1).comp
      (continuous_subtypeVal.comp (continuous_sugawaraOperHom hΦ hΦs h))).tendsto' 0 0 (map_zero σ)
  obtain ⟨N, -, hN⟩ := LaurentCoordinateAlgebra.hasBasis_nhds_zero.tendsto_left_iff.1 hσ V hV
  refine ⟨N, fun f hf y ↦ hVU ?_⟩
  obtain ⟨y, rfl⟩ := completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a y
  have hcomm : σ f * E y = E y * σ f :=
    (map_mul _ _ _).symm.trans <| (congrArg E (Subalgebra.mem_center_iff.1
      (Algebra.TensorProduct.tmul_mem_center (one_mem _) (ψ f).property) y).symm).trans
        (map_mul _ _ _)
  rw [smul_eq_mul, hcomm]
  exact V.smul_mem _ (hN hf)

/-- **The correction `b (g, ξ)`** of the derivation `D_ξ` of a continuous differential
`ξ = ∑ⱼ f_j dq_j` on opers, under a loop `g` with coefficients in `S`: the element
`∑ⱼ (1 ⊗ ψ (f_j)) (6 / dim 𝔤) a⁻¹ c_j(g)` of `S ⊗[K] Û`, for the corrections `c_j(g)` of the vector
fields `t^{-j-1} d/dt`. The series converges in the completed enveloping algebra over `S`
(`TauCeti.CurrentAlgebra.hasSum_baseChangeLoopOperCorrection`). -/
def baseChangeLoopOperCorrection (ξ : CompletedDifferential Unit K)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) : S ⊗[K] Û :=
  (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm <| ∑' p : Unit × ℤ,
    E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û) *
      λ₀ • baseChangeLoopVectorFieldCorrection S hΦ hΦs a (a / 2)
        (HahnSeries.single (-p.2 - 1) 1) g)

/-- **The series for the correction `b (g, ξ)` converges** in the completed enveloping algebra over
`S`, for every loop `g` and every continuous differential `ξ`. -/
theorem hasSum_baseChangeLoopOperCorrection (ξ : CompletedDifferential Unit K)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    HasSum (fun p : Unit × ℤ ↦ E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û) *
        λ₀ • baseChangeLoopVectorFieldCorrection S hΦ hΦs a (a / 2)
          (HahnSeries.single (-p.2 - 1) 1) g))
      (E (baseChangeLoopOperCorrection S h ξ g)) := by
  rw [baseChangeLoopOperCorrection, ← completedEnvelopingBaseChangeEquiv_apply,
    AlgEquiv.apply_symm_apply]
  have hidx : Tendsto (fun p : Unit × ℤ ↦ -p.2 - 1) (comap Prod.snd atBot) atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_neg_atBot_atTop).comp tendsto_comap
  have hm : Tendsto (fun p : Unit × ℤ ↦ E (λ₀ • baseChangeLoopVectorFieldCorrection S hΦ hΦs a
      (a / 2) (HahnSeries.single (-p.2 - 1) 1) g)) (comap Prod.snd atBot) (𝓝 0) := by
    have := ((tendsto_baseChangeLoopVectorFieldCorrection_single (hΦ := hΦ) (hΦs := hΦs) (a := a)
      (a / 2) g).comp hidx).const_mul (algebraMap S ÛS (algebraMap K S λ₀))
    rw [mul_zero] at this
    refine this.congr fun p ↦ ?_
    rw [← algebraMap_smul S λ₀, map_smul, Algebra.smul_def, Function.comp_apply]
  simpa only [map_mul] using (summable_sugawaraOperHom_mul S h hm ξ).hasSum

/-- The correction vanishes at the identity. -/
@[simp]
theorem baseChangeLoopOperCorrection_one (ξ : CompletedDifferential Unit K) :
    baseChangeLoopOperCorrection S (hΦ := hΦ) (hΦs := hΦs) h ξ 1 = 0 := by
  simp [baseChangeLoopOperCorrection]

/-- The correction of the zero differential vanishes. -/
@[simp]
theorem baseChangeLoopOperCorrection_zero (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    baseChangeLoopOperCorrection S (hΦ := hΦ) (hΦs := hΦs) h 0 g = 0 := by
  simp [baseChangeLoopOperCorrection]

/-- The correction is additive in the differential. -/
theorem baseChangeLoopOperCorrection_add (ξ η : CompletedDifferential Unit K)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    baseChangeLoopOperCorrection S h (ξ + η) g =
      baseChangeLoopOperCorrection S (hΦ := hΦ) (hΦs := hΦs) h ξ g +
        baseChangeLoopOperCorrection S h η g := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [map_add, completedEnvelopingBaseChangeEquiv_apply]
  refine (hasSum_baseChangeLoopOperCorrection S h (ξ + η) g).unique <|
    ((hasSum_baseChangeLoopOperCorrection S h ξ g).add
      (hasSum_baseChangeLoopOperCorrection S h η g)).congr_fun fun p ↦ ?_
  simp only [map_add, Subalgebra.coe_add, TensorProduct.tmul_add, add_mul]

/-- The correction is semilinear in the differential, for the chart `ψ` of the center. -/
theorem baseChangeLoopOperCorrection_smul (f : LaurentCoordinateAlgebra Unit K)
    (ξ : CompletedDifferential Unit K) (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    baseChangeLoopOperCorrection S h (f • ξ) g =
      1 ⊗ₜ (ψ f : Û) * baseChangeLoopOperCorrection S h ξ g := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [completedEnvelopingBaseChangeEquiv_apply]
  rw [map_mul]
  refine (hasSum_baseChangeLoopOperCorrection S h (f • ξ) g).unique <|
    ((hasSum_baseChangeLoopOperCorrection S h ξ g).mul_left _).congr_fun fun p ↦ ?_
  rw [← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_smul, smul_eq_mul,
    map_mul ψ f, Subalgebra.coe_mul]

variable {S}

/-- **The correction at a loop over `K`** is the extension `1 ⊗ β` of the correction
`β = ∑ⱼ ψ (f_j) (6 / dim 𝔤) a⁻¹ c_j(g)` over `K`. For loops of `SLₙ` that series converges by
`TauCeti.CurrentAlgebra.hasSum_completedCorrection_sugawaraOperLift_specialLinear`. -/
theorem baseChangeLoopOperCorrection_adjointFormStabilizerMap {ξ : CompletedDifferential Unit K}
    {g : Derivation.adjointFormStabilizer K⸨X⸩ Φ} {β : Û}
    (hβ : HasSum (fun p : Unit × ℤ ↦ (ψ (CompletedDifferential.coeff p ξ) : Û) *
      λ₀ • (loopMaurerCartanAction K H Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
        (HahnSeries.single (-p.2 - 1) 1) g) β) :
    baseChangeLoopOperCorrection S h ξ
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId K S)) g) =
      1 ⊗ₜ β := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [completedEnvelopingBaseChangeEquiv_apply]
  refine (hasSum_baseChangeLoopOperCorrection S h ξ _).unique <| HasSum.congr_fun (hβ.map
    ((E).toLinearMap.toAddMonoidHom.comp (TensorProduct.mk K S Û 1).toAddMonoidHom)
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1)) fun p ↦ ?_
  rw [baseChangeLoopVectorFieldCorrection_adjointFormStabilizerMap, ← TensorProduct.tmul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- **The correction at an infinitesimal loop.** Let `e : S` have square zero, and let the loop `g`
have the logarithmic derivative `e x′`, for the current over `S` given by `x ∈ S ⊗[K] 𝔤((t))`. Then
`b (g, ξ) = -e (S ⊗ D_ξ) (ι x)`. -/
theorem baseChangeLoopOperCorrection_of_logDeriv_eq_smul (ξ : CompletedDifferential Unit K) {e : S}
    (he : e * e = 0) {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ} {x : S ⊗[K] currentAlgebra K 𝔤}
    (hg : baseChangeLoopLogDeriv K H S g =
      e • vectorFieldDerivation S (S ⊗[K] 𝔤) 1 (baseChangeHom K S 𝔤 x)) :
    baseChangeLoopOperCorrection S h ξ g =
      -(e • (derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û) :
        Module.End S (S ⊗[K] Û)) (((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
          envelopingι (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs) a).baseChange S x)) := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [completedEnvelopingBaseChangeEquiv_apply]
  rw [map_neg, map_smul, Algebra.smul_def]
  refine (hasSum_baseChangeLoopOperCorrection S h ξ g).unique <|
    ((hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift S h ξ _).mul_left
      _).neg.congr_fun fun p ↦ ?_
  rw [baseChangeLoopVectorFieldCorrection_of_logDeriv_eq_smul he _ _ hg, ← Algebra.smul_def,
    derivationLieAlgebra.baseChange_smul, SetLike.val_smul, LinearMap.smul_apply,
    ← algebraMap_smul S λ₀, map_mul E, map_mul E, map_smul E, map_smul E, map_neg E, map_smul E]
  simp only [smul_neg, mul_neg, mul_smul_comm, smul_comm e]

omit [IsKilling K 𝔤] in
/-- The inner correction of a multiple of a vector field under loops with coefficients in `S`. -/
private theorem isInnerCorrection_baseChange_smul_vectorField {r : K}
    (hr : (2 * r) • Φ = a • Φ) (s : K) (f : K⸨X⸩) :
    derivationLieAlgebra.IsInnerCorrection (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a)
      (derivationLieAlgebra.baseChange S
        (s • vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a f))
      fun g ↦ s • baseChangeLoopVectorFieldCorrection S hΦ hΦs a r f g := by
  rw [derivationLieAlgebra.baseChange_smul]
  have := (isInnerCorrection_baseChange_vectorFieldCompletedEnvelopingDerivation (S := S)
    (hΦ := hΦ) (hΦs := hΦs) hr f).smul baseChangeLoopCompletedEnvelopingRingAut_algebraMap
      (algebraMap K S s)
  convert this using 1
  exact funext fun g ↦ (algebraMap_smul S s _).symm

/-- **The inner correction of `D_ξ` under loops with coefficients in `S`.** Let a monoid `M` act
through loops with coefficients in `S` which fix `1 ⊗ ψ y` for every function `y` on opers. Then
conjugating the extension of `D_ξ` to `S ⊗[K] Û` by `g` adds the inner derivation of `b (g, ξ)`, and
`b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`. -/
theorem isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift
    {M : Type*} [Monoid M] (f : M →* Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (hfix : ∀ g y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g) (1 ⊗ₜ (ψ y : Û)) =
      1 ⊗ₜ (ψ y : Û)) (ξ : CompletedDifferential Unit K) :
    derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û))
      fun g ↦ baseChangeLoopOperCorrection S h ξ (f g) := by
  -- Give `S ⊗[K] Û` the topology of the completed enveloping algebra over `S`.
  let : TopologicalSpace (S ⊗[K] Û) := .induced E inferInstance
  have hE : IsInducing E := ⟨rfl⟩
  have : IsTopologicalRing (S ⊗[K] Û) := isTopologicalRing_induced E
  have : T2Space (S ⊗[K] Û) :=
    .of_injective_continuous (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
      hE.continuous
  let z (p : Unit × ℤ) : Subalgebra.center S (S ⊗[K] Û) :=
    ⟨1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û), Subalgebra.mem_center_iff.2 <|
      Subalgebra.mem_center_iff.1 <| Algebra.TensorProduct.tmul_mem_center (one_mem _)
        (ψ (CompletedDifferential.coeff p ξ)).property⟩
  refine .of_hasSum (fun g ↦ hE.continuous_iff.2 ?_)
    (δ := fun p ↦ z p • derivationLieAlgebra.baseChange S (λ₀ • D[p]))
    (b := fun p g ↦ (z p : S ⊗[K] Û) * λ₀ • baseChangeLoopVectorFieldCorrection S hΦ hΦs a (a / 2)
      (HahnSeries.single (-p.2 - 1) 1) (f g)) (fun p ↦ ?_) (fun x ↦ (hE.hasSum_iff _ _).1 ?_)
      fun g ↦ (hE.hasSum_iff _ _).1 (hasSum_baseChangeLoopOperCorrection S h ξ (f g))
  · exact ((MaurerCartanAction.continuous_completedEnvelopingAut
      (baseChangeLoopMaurerCartanAction S Φ) _ _ _ (f g)).comp hE.continuous).congr fun x ↦
        (completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g)
          x).symm.trans (congrArg E (baseChangeLoopCompletedEnvelopingRingAut_apply _ _).symm)
  · have hp := (isInnerCorrection_baseChange_smul_vectorField (S := S) (hΦ := hΦ) (hΦs := hΦs)
      (two_mul_half_smul_eq_of_smul_eq_killingForm h) λ₀ (HahnSeries.single (-p.2 - 1) 1)).comp f
    have hz (g : M) : ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f) g (z p) =
        z p := (baseChangeLoopCompletedEnvelopingRingAut_apply _ _).trans (hfix g _)
    exact hp.center_smul (z p) hz
  · exact hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift S h ξ x

end General

/-! ### Loops of the special linear group -/

section SpecialLinear

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {S : Type*} [CommRing S] [Algebra K S]
  [Module.Finite K S]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K _)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)

/-- **The inner correction of `D_ξ` under loops of `SLₙ` with coefficients in `S`.** At the critical
level, in characteristic zero, conjugating the extension of `D_ξ` to `S ⊗[K] Û` by any loop `g` with
coefficients in `S` adds the inner derivation of `b (g, ξ)`, and
`b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`. -/
theorem isInnerCorrection_baseChange_completedLevelDividedDerivation_specialLinear
    (ξ : CompletedDifferential Unit K) :
    derivationLieAlgebra.IsInnerCorrection (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a)
      (derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û))
      (baseChangeLoopOperCorrection S h ξ) := by
  let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
  exact isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift h (.id _)
    (fun g y ↦ (baseChangeLoopCompletedEnvelopingRingAut_apply g _).symm.trans <|
      baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center hΦ hΦs a g 1
        (sugawaraOperHom hΦ hΦs h y).property) ξ

universe v

/-- **First-order change of the oper is equivariant for loops of `SLₙ`.** At the critical level, in
characteristic zero, let `e : S` have square zero. Restriction of scalars along the first-order
automorphism `1 + e (S ⊗ D_ξ)` of `S ⊗[K] Û` commutes coherently with the twists by the loops of
`SLₙ` with coefficients in `S`. The lineators are multiplication by `1 - e g⁻¹ (b (g, ξ))`, by
`TauCeti.derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder_μₗ_twistElem`. -/
@[instance_reducible]
def leftLinearRestrictScalarsOperSpecialLinear {e : S} (he : e * e = 0)
    (ξ : CompletedDifferential Unit K) :
    letI := (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
      a).restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} (derivationLieAlgebra.firstOrderAlgEquiv e he
      (derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û))).toRingHom).LeftLinear
        (CategoryTheory.Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder he
    (a := baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a)
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    (isInnerCorrection_baseChange_completedLevelDividedDerivation_specialLinear h ξ)

end SpecialLinear

end TauCeti.CurrentAlgebra
