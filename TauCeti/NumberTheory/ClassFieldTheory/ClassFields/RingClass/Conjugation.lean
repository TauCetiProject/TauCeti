/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conjugation
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Conjugation of ring class fields and the dihedral relation

Let `O` be an order of a number field `K`, with ring class field `H = ringClassField O`, and let
`σ` be an automorphism of `K` preserving `O`. If `τ` is a ring automorphism of `H` restricting to
`σ` on `K`, then ring-class reciprocity `Art : Pic O ≃* Gal(H/K)` is equivariant
(`ringClassArtinEquiv_picClass_smul`): for every ideal `J` of `𝓞 K` prime to the conductor,

`Art([σJ ∩ O]) = τ ∘ Art([J ∩ O]) ∘ τ⁻¹`,

the right side being `RingEquiv.algAutCongr σ τ` applied to `Art([J ∩ O])`. For a prime `J` both
sides are arithmetic Frobenius elements at the prime `τQ` above `σJ`, for any prime `Q` of `H`
above `J`, and `H/K` is unramified there; both sides are multiplicative in `J`. This follows the
equivariance of the Artin isomorphism of the Hilbert class field
(`TauCeti.ClassFieldTheory.hilbertClassArtinEquiv_conj`), with Picard classes of contractions to
`O` in place of ideal classes.

For a quadratic field `K` and the nontrivial `σ ∈ Gal(K/ℚ)`, which preserves every order, `σ`
inverts Picard classes (`NumberFieldOrder.picClass_smul_eq_inv`). So every lift `τ` of `σ`
conjugates each `g ∈ Gal(H/K)` to its inverse (`algAutCongr_ringClassField_eq_inv`):
`τ g τ⁻¹ = g⁻¹`. Since `H/ℚ` is Galois (`isGalois_ringClassField_of_finrank_eq_two`), `Gal(H/ℚ)`
acts on `Gal(H/K)` through `Gal(K/ℚ)` by inversion: in `Gal(H/ℚ)`, every `τ` not fixing `K`
pointwise satisfies `τ g τ⁻¹ = g⁻¹` for all `g ∈ Gal(H/K)`
(`mul_restrictScalars_mul_inv_eq_of_ringClassField`). For `K` imaginary quadratic, this applies to
complex conjugation with respect to any complex embedding of `H`
(`mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj`). No ring class field is asserted to
be a CM field.

The dihedral relation is the input that makes Kolyvagin's derivative classes for Heegner points
eigenvectors for complex conjugation.

## Main results

* `TauCeti.ClassFieldTheory.ringClassArtinEquiv_picClass_smul`: ring-class reciprocity is
  equivariant for automorphisms of `K` preserving `O`.
* `TauCeti.ClassFieldTheory.algAutCongr_ringClassField_eq_inv`: in a quadratic field, any lift of
  the nontrivial automorphism of `K` conjugates `g ∈ Gal(H/K)` to `g⁻¹`.
* `TauCeti.ClassFieldTheory.mul_restrictScalars_mul_inv_eq_of_ringClassField`: the same relation
  in `Gal(H/ℚ)`, for every element not fixing `K`.
* `TauCeti.ClassFieldTheory.mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj`: the
  relation for complex conjugation when `K` is imaginary quadratic.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §9, Lemma 9.3 and its proof.
* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, L-functions and arithmetic (Durham,
  1989), §3, p. 238.
* R. Sharifi, *Iwasawa Theory*, lecture notes, Proposition 1.3.2.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped Pointwise

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : Gal(K/ℚ)}

section Equivariance

variable (hσ : ∀ x : K, σ x ∈ O.toSubalgebra ↔ x ∈ O.toSubalgebra)
  {τ : ringClassField O ≃+* ringClassField O}
  (hτ : ∀ x : K, τ (algebraMap K (ringClassField O) x) = algebraMap K (ringClassField O) (σ x))

/-- Equivariance of ring-class reciprocity at a prime `J`: both sides are arithmetic Frobenius
elements at the image under `τ` of any prime of the ring class field above `J`, a prime above `σJ`
at which the ring class field is unramified. -/
private theorem ringClassArtinEquiv_picClass_smul_of_isPrime
    (J : integralIdealsPrimeTo O.conductorModulus) (hJ : (J : Ideal (𝓞 K)).IsPrime) :
    ringClassArtinEquiv O (O.picClass ⟨σ • (J : Ideal (𝓞 K)),
        O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ J⟩) =
      RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ (ringClassArtinEquiv O (O.picClass J)) := by
  set J' : integralIdealsPrimeTo O.conductorModulus :=
    ⟨σ • (J : Ideal (𝓞 K)), O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ J⟩
  obtain ⟨hne, -⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J.property
  obtain ⟨hne', hcop'⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J'.property
  have := hJ.isMaximal hne
  have hJ' : (J' : Ideal (𝓞 K)) =
      (J : Ideal (𝓞 K)).map (RingOfIntegers.mapRingEquiv (σ : K ≃+* K)) :=
    smul_ideal_eq_map_mapRingEquiv σ _
  have hJ'prime : (J' : Ideal (𝓞 K)).IsPrime := hJ' ▸ Ideal.map_isPrime_of_equiv _
  obtain ⟨Q, _, _⟩ :=
    (inferInstance : Nonempty ((J : Ideal (𝓞 K)).primesOver (𝓞 (ringClassField O))))
  -- The prime `τ Q` lies over `σ J`, which does not divide the conductor.
  let Q' := Q.comap (RingOfIntegers.mapRingEquiv τ).symm
  have : Q'.LiesOver (J' : Ideal (𝓞 K)) :=
    ⟨by rw [hJ', RingEquiv.under_comap_mapRingEquiv_symm (σ : K ≃+* K) τ hτ,
      ← Ideal.over_def Q (J : Ideal (𝓞 K))]⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
    isUnramifiedAt_ringClassField O (v := ⟨J', hJ'prime, hne'⟩)
      (fun h ↦ hJ'prime.ne_top ((sup_eq_left.mpr (Ideal.le_of_dvd h)).symm.trans hcop')) Q'
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (isArithFrobAt_ringClassArtinEquiv_picClass O J' Q')
    (RingEquiv.isArithFrobAt_algAutCongr (σ : K ≃+* K) τ hτ
      (isArithFrobAt_ringClassArtinEquiv_picClass O J Q))

/-- **Equivariance of ring-class reciprocity.** Let `σ` be an automorphism of `K` preserving the
order `O`, and `τ` a ring automorphism of the ring class field `H` of `O` restricting to `σ` on
`K`. For every ideal `J` of `𝓞 K` prime to the conductor of `O`, the Artin symbol of the Picard
class of `σJ` is the conjugate `τ ∘ Art([J]) ∘ τ⁻¹` of the Artin symbol of the Picard class of `J`,
whose underlying ring automorphism is `τ.symm.trans (Art([J]).trans τ)`
(`RingEquiv.toRingEquiv_algAutCongr`). -/
theorem ringClassArtinEquiv_picClass_smul (J : integralIdealsPrimeTo O.conductorModulus) :
    ringClassArtinEquiv O (O.picClass ⟨σ • (J : Ideal (𝓞 K)),
        O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ J⟩) =
      RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ (ringClassArtinEquiv O (O.picClass J)) := by
  -- Both sides are multiplicative in `J`; factor `J` into primes.
  obtain ⟨I, hI⟩ := J
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp hI).1
  | h₂ u hu =>
    obtain rfl := Ideal.isUnit_iff.mp hu
    have h1 : (⟨⊤, hI⟩ : integralIdealsPrimeTo O.conductorModulus) = 1 :=
      Subtype.ext Ideal.one_eq_top.symm
    have h2 : (⟨σ • ⊤, O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ ⟨⊤, hI⟩⟩ :
        integralIdealsPrimeTo O.conductorModulus) = 1 :=
      Subtype.ext (by simp [Ideal.one_eq_top])
    simp only [h1, h2, map_one]
  | h₃ a p ha hp ih =>
    obtain ⟨-, hcop⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp hI
    have hp' : p ∈ integralIdealsPrimeTo O.conductorModulus :=
      O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hp.ne_zero,
        top_le_iff.mp (hcop ▸ sup_le_sup_right Ideal.mul_le_left _)⟩
    have ha' : a ∈ integralIdealsPrimeTo O.conductorModulus :=
      O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨ha,
        top_le_iff.mp (hcop ▸ sup_le_sup_right Ideal.mul_le_right _)⟩
    have h1 : (⟨p * a, hI⟩ : integralIdealsPrimeTo O.conductorModulus) = ⟨p, hp'⟩ * ⟨a, ha'⟩ :=
      (Submonoid.mk_mul_mk _ _ _ hp' ha').symm
    have h2 : (⟨σ • (p * a), O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ ⟨_, hI⟩⟩ :
        integralIdealsPrimeTo O.conductorModulus) =
          ⟨σ • p, O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ ⟨p, hp'⟩⟩ *
            ⟨σ • a, O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ ⟨a, ha'⟩⟩ :=
      Subtype.ext (smul_mul' σ p a)
    simp only [h1, h2, map_mul, ih ha',
      ringClassArtinEquiv_picClass_smul_of_isPrime hσ hτ ⟨p, hp'⟩
        ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp)]

end Equivariance

section Dihedral

/-- **The dihedral relation for a ring class field.** Let `O` be an order of a quadratic number
field `K`, `σ` the nontrivial element of `Gal(K/ℚ)` and `τ` a ring automorphism of the ring class
field `H` of `O` restricting to `σ` on `K`. Then `τ` conjugates every `g ∈ Gal(H/K)` to its
inverse: `τ ∘ g ∘ τ⁻¹ = g⁻¹`. -/
theorem algAutCongr_ringClassField_eq_inv (hK : Module.finrank ℚ K = 2) (hσ : σ ≠ 1)
    {τ : ringClassField O ≃+* ringClassField O}
    (hτ : ∀ x : K, τ (algebraMap K (ringClassField O) x) = algebraMap K (ringClassField O) (σ x))
    (g : Gal(ringClassField O/K)) : RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ g = g⁻¹ := by
  obtain ⟨c, rfl⟩ := (ringClassArtinEquiv O).surjective g
  obtain ⟨J, rfl⟩ := O.picClass_surjective c
  rw [← ringClassArtinEquiv_picClass_smul (O.apply_mem_iff_of_finrank_eq_two hK σ) hτ J,
    picClass_smul_eq_inv O hK hσ J, map_inv]

/-- **Elements of `Gal(H/ℚ)` outside `Gal(H/K)` act on `Gal(H/K)` by inversion.** Let `O` be an
order of a quadratic number field `K` with ring class field `H`. If `τ ∈ Gal(H/ℚ)` does not fix `K`
pointwise, then `τ g τ⁻¹ = g⁻¹` in `Gal(H/ℚ)` for every `g ∈ Gal(H/K)`. -/
theorem mul_restrictScalars_mul_inv_eq_of_ringClassField (hK : Module.finrank ℚ K = 2)
    {τ : Gal(ringClassField O/ℚ)}
    (hτ : ∃ x : K, τ (algebraMap K (ringClassField O) x) ≠ algebraMap K (ringClassField O) x)
    (g : Gal(ringClassField O/K)) :
    τ * g.restrictScalars ℚ * τ⁻¹ = (g⁻¹).restrictScalars ℚ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  -- The restriction of `τ` to `K` is the nontrivial automorphism of `K`.
  let σ' : Gal(K/ℚ) := τ.restrictNormal K
  have hσ' (x : K) : (τ : ringClassField O ≃+* ringClassField O) (algebraMap K _ x) =
      algebraMap K _ (σ' x) :=
    (τ.restrictNormal_commutes K x).symm
  have hσ'1 : σ' ≠ 1 := by
    rintro h
    obtain ⟨x, hx⟩ := hτ
    exact hx (by simpa [h] using hσ' x)
  ext y
  simpa [RingEquiv.algAutCongr_apply] using
    DFunLike.congr_fun (algAutCongr_ringClassField_eq_inv hK hσ'1 hσ' g) y

/-- **Complex conjugation acts on `Gal(H/K)` by inversion.** Let `O` be an order of an
imaginary quadratic field `K` with ring class field `H`, and let `τ ∈ Gal(H/ℚ)` induce complex
conjugation under a complex embedding `φ` of `H`. Then `τ g τ⁻¹ = g⁻¹` in `Gal(H/ℚ)` for every
`g ∈ Gal(H/K)`. -/
theorem mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj
    (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] {φ : ringClassField O →+* ℂ}
    {τ : Gal(ringClassField O/ℚ)}
    (hφ : ComplexEmbedding.IsConj φ τ) (g : Gal(ringClassField O/K)) :
    τ * g.restrictScalars ℚ * τ⁻¹ = (g⁻¹).restrictScalars ℚ := by
  -- If `τ` fixed `K`, the embedding `φ` would be real on `K`.
  refine mul_restrictScalars_mul_inv_eq_of_ringClassField hK ?_ g
  by_contra! h
  apply IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap K _))
  rw [ComplexEmbedding.isReal_iff]
  ext x
  simpa [h] using (hφ.eq (algebraMap K _ x)).symm

end Dihedral

end TauCeti.ClassFieldTheory
