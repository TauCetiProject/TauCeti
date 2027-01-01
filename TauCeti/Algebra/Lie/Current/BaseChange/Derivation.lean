/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.CompletedDerivation
public import TauCeti.Algebra.Lie.Derivation.BaseChange

/-!
# Coefficient extension of derivations of the completed enveloping algebra

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
and let `Û` be the completed enveloping algebra of the residue central extension of the currents
`L((t))` at the central value `a`. For a commutative `R`-algebra `S` there is a comparison
`S ⊗[R] Û → Û_S` with the completed enveloping algebra of the extension of `Φ` to `S ⊗[R] L`
(`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom`).

A derivation `D` of `Û` extends to the derivation `S ⊗ D` of `S ⊗[R] Û`
(`TauCeti.derivationLieAlgebra.baseChange`). This file shows that the comparison intertwines `S ⊗ D`
with a derivation `D'` of `Û_S` as soon as both are continuous and correspond on currents. In
particular it intertwines the extension of the vector field `h d/dt`, for a Laurent series `h` over
`R`, with the vector field given by the image of `h` over `S`.

Convergent series of derivations of `Û`, with coefficients in `Û`, extend termwise to `S ⊗[R] Û`.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeHom_tmul_vectorFieldDerivation`: the comparison of currents
  commutes with vector fields.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom_baseChange_of_envelopingι`: the criterion
  for derivations.
* `completedEnvelopingBaseChangeHom_baseChange_vectorFieldCompletedEnvelopingDerivation`: the case
  of vector fields.
* `TauCeti.CurrentAlgebra.hasSum_completedEnvelopingBaseChangeHom_baseChange_derivation`: the
  extension of a convergent series of derivations.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6 and §2.1.2, for the affine Kac–Moody algebra and its completed enveloping algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L]

/-- The comparison `S ⊗[R] L((t)) → (S ⊗[R] L)((t))` carries the vector field `h d/dt` to the vector
field given by the image of `h` over `S`. -/
theorem baseChangeHom_tmul_vectorFieldDerivation (h : R⸨X⸩) (s : S) (u : currentAlgebra R L) :
    baseChangeHom R S L (s ⊗ₜ vectorFieldDerivation R L h u) =
      vectorFieldDerivation S (S ⊗[R] L) (HahnSeries.mapAlgHom (Algebra.ofId R S) h)
        (baseChangeHom R S L (s ⊗ₜ u)) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul f x =>
    simp only [vectorFieldDerivation_tmul, baseChangeHom_tmul_tmul, HahnSeries.mapAlgHom_ofId_apply]
    rw [map_smul, _root_.LaurentSeries.derivative_mapRingHom, map_mul, mul_smul_comm]

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

-- The extension of the form to `S ⊗[R] L`, its invariance and its symmetry.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
local notation "aS" => algebraMap R S a
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping ΦS hΦS hΦsS aS
local notation "cR" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "cS" => twoCocycleOfBilinear S (S ⊗[R] L) ΦS hΦS hΦsS

variable {S Φ hΦ hΦs a}

/-- **Coefficient extension of continuous derivations.** Let `D` and `D'` be continuous derivations
of the completed enveloping algebras `Û` over `R` and `Û_S` over `S`. If the comparison
`S ⊗[R] Û → Û_S` carries `1 ⊗ D x` to the value of `D'` at the image of `1 ⊗ x`, for the image `x`
of every current, then it intertwines the extension of `D` to `S ⊗[R] Û` with `D'`. -/
theorem completedEnvelopingBaseChangeHom_baseChange_of_envelopingι
    {D : derivationLieAlgebra R Û} {D' : derivationLieAlgebra S ÛS}
    (hD : Continuous (D : Module.End R Û)) (hD' : Continuous (D' : Module.End S ÛS))
    (h : ∀ u : currentAlgebra R L,
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ (D : Module.End R Û)
          (toCompletedEnveloping Φ hΦ hΦs a (envelopingι cR a u))) =
        (D' : Module.End S ÛS) (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
          (1 ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a (envelopingι cR a u)))) (z : S ⊗[R] Û) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        ((derivationLieAlgebra.baseChange S D : Module.End S (S ⊗[R] Û)) z) =
      (D' : Module.End S ÛS) (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z) := by
  have hcont := continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1
  have hclosed := isClosed_eq (hcont.comp hD) (hD'.comp hcont)
  -- The `x` with the property for `1 ⊗ x` form a closed subalgebra containing the currents.
  let A : Subalgebra R Û :=
    { carrier := {x | completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
          (1 ⊗ₜ (D : Module.End R Û) x) = (D' : Module.End S ÛS)
            (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ x))}
      mul_mem' {x y} hx hy := by
        have hmul (x y : Û) : (1 : S) ⊗ₜ[R] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by simp
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [derivationLieAlgebra.leibniz, TensorProduct.tmul_add, hmul, map_add, map_mul,
          hx, hy]
      add_mem' {x y} hx hy := by
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, TensorProduct.tmul_add, hx, hy]
      algebraMap_mem' r := by
        have hr : (1 : S) ⊗ₜ[R] algebraMap R Û r = algebraMap S (S ⊗[R] Û) (algebraMap R S r) :=
          (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
        rw [Set.mem_ofPred_eq, derivationLieAlgebra.map_algebraMap, TensorProduct.tmul_zero,
          map_zero, hr, AlgHom.commutes, derivationLieAlgebra.map_algebraMap] }
  have hmem (x : Û) : x ∈ A ↔ completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
      (1 ⊗ₜ (D : Module.End R Û) x) = (D' : Module.End S ÛS)
        (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ x)) := Iff.rfl
  have hA : A = ⊤ := by
    rw [eq_top_iff, ← topologicalClosure_adjoin_range_envelopingι Φ hΦ hΦs a]
    refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) hclosed
    rintro _ ⟨u, rfl⟩
    exact (hmem _).2 (h u)
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s x =>
    have hx : x ∈ A := hA ▸ Algebra.mem_top
    rw [derivationLieAlgebra.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul s x,
      TensorProduct.tmul_eq_smul_one_tmul s ((D : Module.End R Û) x),]
    simp only [map_smul, (hmem x).1 hx]

variable (S) in
/-- **The comparison `S ⊗[R] Û → Û_S` commutes with vector fields**: it intertwines the extension to
`S ⊗[R] Û` of the derivation `h d/dt` of `Û` with the derivation of `Û_S` given by the image of `h`
over `S`. -/
theorem completedEnvelopingBaseChangeHom_baseChange_vectorFieldCompletedEnvelopingDerivation
    (h : R⸨X⸩) (z : S ⊗[R] Û) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a ((derivationLieAlgebra.baseChange S
        (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h) : Module.End S (S ⊗[R] Û)) z) =
      (vectorFieldCompletedEnvelopingDerivation ΦS hΦS hΦsS aS
        (HahnSeries.mapAlgHom (Algebra.ofId R S) h) : Module.End S ÛS)
          (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z) := by
  refine completedEnvelopingBaseChangeHom_baseChange_of_envelopingι
    (continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h)
    (continuous_vectorFieldCompletedEnvelopingDerivation ΦS hΦS hΦsS aS _) (fun u ↦ ?_) z
  have hE (v : currentAlgebra R L) :
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
          (1 ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a (envelopingι cR a v)) =
        toCompletedEnveloping ΦS hΦS hΦsS aS
          (envelopingι cS aS (baseChangeHom R S L (1 ⊗ₜ v))) := by
    simp
  rw [vectorFieldCompletedEnvelopingDerivation_envelopingι, hE, hE,
    baseChangeHom_tmul_vectorFieldDerivation, vectorFieldCompletedEnvelopingDerivation_envelopingι]

local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a

variable (S) in
/-- **The extension of a convergent series of derivations.** If the series `∑ zₚ δₚ` of derivations
of `Û`, with coefficients `zₚ` in `Û`, converges pointwise to the derivation `D`, then the series
`∑ (1 ⊗ zₚ) (S ⊗ δₚ)` converges pointwise to `S ⊗ D`, in the completed enveloping algebra over
`S`. -/
theorem hasSum_completedEnvelopingBaseChangeHom_baseChange_derivation {ι : Type*} {z : ι → Û}
    {δ : ι → derivationLieAlgebra R Û} {D : derivationLieAlgebra R Û}
    (h : ∀ x, HasSum (fun p ↦ z p * (δ p : Module.End R Û) x) ((D : Module.End R Û) x))
    (y : S ⊗[R] Û) :
    HasSum (fun p ↦ E (1 ⊗ₜ z p *
        (derivationLieAlgebra.baseChange S (δ p) : Module.End S (S ⊗[R] Û)) y))
      (E ((derivationLieAlgebra.baseChange S D : Module.End S (S ⊗[R] Û)) y)) := by
  induction y using TensorProduct.inductionOn with
  | add y w hy hw => simpa only [map_add, mul_add] using hy.add hw
  | tmul s x =>
    have := (h x).map
      ((E).toLinearMap.toAddMonoidHom.comp (TensorProduct.mk R S Û s).toAddMonoidHom)
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s)
    simpa only [derivationLieAlgebra.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Function.comp_def, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      AlgHom.toLinearMap_apply, TensorProduct.mk_apply] using this

end TauCeti.CurrentAlgebra
