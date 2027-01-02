/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index

/-!
# Prime idele classes

Let `v` be a finite place of a number field `K`. The **prime idele class** `primeIdeleClass K v` is
the class of the idele with a chosen uniformizer of `K_v` at `v` and `1` at every other place. It is
the idelic counterpart of the prime ideal `v`.

The class depends on the uniformizer, but its image under a homomorphism `θ` on the idele class
group does not if `θ` is unramified at `v`, that is trivial on the classes of the local units at
`v`, which are the elements of `TauCeti.unitFiltration (v.adicCompletion K) 0`. For such `θ` this
file computes the values of `θ ∘ σ`, for a field automorphism `σ`, and of the restriction of `θ` to
the idele class group of a subfield at prime idele classes.

## Main definitions

* `TauCeti.ClassFieldTheory.primeIdeleClass K v`: the idele class of a chosen uniformizer at `v`.

## Main results

* `TauCeti.ClassFieldTheory.apply_ofAdicCompletion_eq_apply_primeIdeleClass`: an unramified `θ`
  takes the same value at the classes of all uniformizers at `v`.
* `TauCeti.ClassFieldTheory.apply_smul_primeIdeleClass`: the value of `θ ∘ σ` at the prime idele
  class at `w` is that of `θ` at the prime idele class at `σ w`.
* `TauCeti.ClassFieldTheory.apply_ideleClassExtension_primeIdeleClass`: the value of `θ` at the
  image of the prime idele class at `v` in an extension is the product of its values at the prime
  idele classes at the places `w` above `v`, to the powers `e(w ∣ v)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields IsDedekindDomain _root_.NumberField
open scoped AdeleGaloisAction AdicCompletionExtension Pointwise

variable (K : Type*) [Field K] [NumberField K]

/-- **The prime idele class at a finite place** `v` of a number field `K`: the class in the idele
class group of the idele whose component at `v` is a chosen uniformizer of `K_v` and whose other
components are `1`. -/
def primeIdeleClass (v : HeightOneSpectrum (𝓞 K)) : IdeleClassGroup (𝓞 K) K :=
  IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (exists_isUniformizer (v.adicCompletion K)).choose

/-- The prime idele class at `v` is the class of the idele concentrated at `v` with a uniformizer
of `K_v` as component. -/
theorem exists_isUniformizer_primeIdeleClass_eq (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : (v.adicCompletion K)ˣ, IsUniformizer (v.adicCompletion K) π ∧
      primeIdeleClass K v = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π :=
  ⟨_, (exists_isUniformizer (v.adicCompletion K)).choose_spec, rfl⟩

variable {K} {L : Type*} [Field L] [NumberField L] {A F : Type*}

/-- If `θ` is unramified at `v`, then its value at the class of an idele concentrated at `v` whose
component there has the valuation `n` is the `n`-th power of its value at the prime idele class. -/
theorem apply_ofAdicCompletion_eq_apply_primeIdeleClass_pow [Monoid A]
    [FunLike F (IdeleClassGroup (𝓞 K) K) A] [MonoidHomClass F (IdeleClassGroup (𝓞 K) K) A] {θ : F}
    {v : HeightOneSpectrum (𝓞 K)}
    (hθ : ∀ u ∈ unitFiltration (v.adicCompletion K) 0,
      θ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1)
    {x : (v.adicCompletion K)ˣ} {n : ℕ}
    (hx : normalizedValuation (v.adicCompletion K) x = .ofAdd (n : ℤ)) :
    θ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) = θ (primeIdeleClass K v) ^ n := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  have hu := mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def π).1 hπ) x
  rw [hx, toAdd_ofAdd, zpow_neg, zpow_natCast] at hu
  rw [h, ← inv_mul_cancel_right x (π ^ n), map_mul, map_mul, hθ _ hu, one_mul, map_pow, map_pow]

/-- **Independence of the uniformizer.** If `θ` is unramified at `v`, then it takes the same value
at the classes of all uniformizers at `v`, namely its value at the prime idele class. -/
theorem apply_ofAdicCompletion_eq_apply_primeIdeleClass [Monoid A]
    [FunLike F (IdeleClassGroup (𝓞 K) K) A] [MonoidHomClass F (IdeleClassGroup (𝓞 K) K) A] {θ : F}
    {v : HeightOneSpectrum (𝓞 K)}
    (hθ : ∀ u ∈ unitFiltration (v.adicCompletion K) 0,
      θ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1)
    {x : (v.adicCompletion K)ˣ} (hx : IsUniformizer (v.adicCompletion K) x) :
    θ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) = θ (primeIdeleClass K v) := by
  simpa using apply_ofAdicCompletion_eq_apply_primeIdeleClass_pow (n := 1) hθ
    ((isUniformizer_def x).1 hx)

/-- **The value at a conjugate of a prime idele class.** If `θ` is unramified at `σ w`, then its
value at the conjugate by `σ` of the prime idele class at `w` is its value at the prime idele class
at `σ w`. So this is the value of the conjugate character `θ ∘ σ` at the prime idele class at
`w`. -/
theorem apply_smul_primeIdeleClass {k : Type*} [Field k] [Algebra k L] [Monoid A]
    [FunLike F (IdeleClassGroup (𝓞 L) L) A] [MonoidHomClass F (IdeleClassGroup (𝓞 L) L) A] {θ : F}
    (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L))
    (hθ : ∀ u ∈ unitFiltration ((σ • w).adicCompletion L) 0,
      θ (IdeleClassGroup.ofAdicCompletion (𝓞 L) L (σ • w) u) = 1) :
    θ (σ • primeIdeleClass L w) = θ (primeIdeleClass L (σ • w)) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq L w
  have hσ := HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul (L := L) σ
    (HeightOneSpectrum.asIdeal_smul σ w)
  rw [h, IdeleClassGroup.smul_ofAdicCompletion σ hσ]
  exact apply_ofAdicCompletion_eq_apply_primeIdeleClass hθ <|
    (HeightOneSpectrum.isUniformizer_unitsMap_adicCompletionCongr_iff w (σ • w) σ.toRingEquiv hσ).2
      hπ

/-- **The restriction of a character to `C_K` at a prime.** If the homomorphism `θ` on `C_L` is
unramified at every place `w` of `L` above the place `v` of `K`, then the value of `θ` at the image
of the prime idele class at `v` is the product of its values at the prime idele classes at the
places `w` above `v`, to the powers `e(w ∣ v)`. -/
theorem apply_ideleClassExtension_primeIdeleClass [Algebra K L] [CommMonoid A]
    [FunLike F (IdeleClassGroup (𝓞 L) L) A] [MonoidHomClass F (IdeleClassGroup (𝓞 L) L) A] {θ : F}
    {v : HeightOneSpectrum (𝓞 K)}
    (hθ : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      ∀ u ∈ unitFiltration (w.adicCompletion L) 0,
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w u) = 1) :
    θ (ideleClassExtension K L (primeIdeleClass K v)) =
      ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        θ (primeIdeleClass L w.val) ^ w.val.asIdeal.ramificationIdx (𝓞 K) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h, ideleClassExtension_ofAdicCompletion]
  refine (map_finprod (M := IdeleClassGroup (𝓞 L) L) θ (Set.toFinite _)).trans
    (finprod_congr fun w ↦ ?_)
  refine apply_ofAdicCompletion_eq_apply_primeIdeleClass_pow (hθ _ w.property) ?_
  rw [HeightOneSpectrum.normalizedValuation_adicCompletionExtension, (isUniformizer_def π).1 hπ,
    ← ofAdd_nsmul, nsmul_one]

end TauCeti.ClassFieldTheory
