/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# The global Artin symbol of a prime idele is arithmetic Frobenius

Let `L/K` be a finite Galois extension of number fields and `v` a finite place of `K`. The
**prime idele class** `primeIdeleClass K v ∈ C_K` is the class of the idele with a chosen
uniformizer of `K_v` at `v` and `1` at every other place. It is the idelic counterpart of the prime
ideal `v`.

If `v` is unramified in `L` and `σ ∈ Gal(L/K)` is an arithmetic Frobenius at a prime `Q` of `L`
above `v`, then the global Artin symbol of the class of the idele concentrated at `v` with
component `x ∈ K_vˣ` is the class of `σ` raised to the normalized valuation of `x`
(`globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt`). This combines the local–global
compatibility `globalArtinMap_local` with the unramified local computation
`localArtinAt_eq_of_isArithFrobAt`. In particular the Artin symbol of the prime idele class is
the class of Frobenius (`globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`). Taking `x` to be any
uniformizer of `K_v` in the formula above gives the same symbol, so the symbol does not depend on
the choice of uniformizer (even though the idele class itself does).

For `L/K` abelian, `Gal(L/K)` is its own abelianization, so this pins the Artin symbol down as an
automorphism: an automorphism whose class is the Artin symbol of the class of the idele with any
uniformizer of `K_v` at `v` and `1` at every other place is an arithmetic Frobenius at every prime
of `L` above `v` (`isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq`), in particular for the
prime idele class (`globalArtinMap_isArithFrobAt`). This is the arithmetic, rather than geometric,
normalization of the global Artin map. Since a Frobenius at an unramified prime has order the
residue degree, so does the Artin symbol of the prime idele class
(`addOrderOf_globalArtinMap_primeIdeleClass`); in particular the symbol is trivial exactly when `v`
splits completely. In a quadratic extension the symbol is the nontrivial automorphism exactly
when `v` is inert (`globalArtinMap_quadratic_prime`).

Consequently the global Artin map agrees with the ideal-theoretic Artin map
`TauCeti.NumberFieldArithmetic.artinHomAway` on the primes outside a finite set `S` containing
the ramified ones: for an abelian `L/K` and `v ∉ S`, the Artin symbol of the prime idele class at
`v` is the class of the value of `artinHomAway` at the prime `v` (`globalArtinMap_ideal`). Since
a homomorphism on the ideals prime to `S` is determined by its values on primes, every such
homomorphism whose prime values are the global Artin symbols of the prime idele classes is
`artinHomAway` itself (`eq_artinHomAway_of_globalArtinMap`).

## Main definitions

* `TauCeti.ClassFieldTheory.primeIdeleClass K v`: the idele class of a chosen uniformizer at `v`.

## Main results

* `TauCeti.ClassFieldTheory.exists_isUniformizer_smul_primeIdeleClass_eq` and
  `TauCeti.ClassFieldTheory.exists_isUniformizer_ideleClassExtension_primeIdeleClass_eq`: the
  conjugates of a prime idele class, and its image in the idele class group of an extension, in
  terms of uniformizers.
* `TauCeti.ClassFieldTheory.conjCharacter_apply_primeIdeleClass`,
  `TauCeti.ClassFieldTheory.apply_ideleClassExtension_primeIdeleClass`: the values at a prime idele
  class of a conjugate character, and of the restriction of a character to the idele class group of
  a subfield.
* `TauCeti.ClassFieldTheory.globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt`: at an
  unramified place, the global Artin symbol of `x ∈ K_vˣ` is Frobenius to the power `v(x)`.
* `TauCeti.ClassFieldTheory.globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`: the global Artin
  symbol of the prime idele class at an unramified place is the class of Frobenius.
* `TauCeti.ClassFieldTheory.isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq`: for `L/K`
  abelian, an automorphism representing the Artin symbol of the class of the idele with any
  uniformizer at an unramified `v` and `1` elsewhere is an arithmetic Frobenius at every prime of
  `L` above `v`.
* `TauCeti.ClassFieldTheory.globalArtinMap_isArithFrobAt` and
  `TauCeti.ClassFieldTheory.ideleClassArtinMap_isArithFrobAt`: the same for the prime idele class
  and for `ideleClassArtinMap`.
* `TauCeti.ClassFieldTheory.orderOf_ideleClassArtinMap_ofAdicCompletion_of_isUniformizer`: for
  `L/K` abelian and `v` unramified, the value of `ideleClassArtinMap` at any uniformizer has order
  the residue degree.
* `TauCeti.ClassFieldTheory.addOrderOf_globalArtinMap_primeIdeleClass` and
  `globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one`: for `L/K` abelian and `v`
  unramified, the Artin symbol of the prime idele class has order the residue degree, and is
  trivial exactly when the residue degree is `1`.
* `TauCeti.ClassFieldTheory.globalArtinMap_quadratic_prime`: in a quadratic extension, the Artin
  symbol of an unramified prime is the nontrivial automorphism exactly when the prime is inert.
* `TauCeti.ClassFieldTheory.ideleClassArtinMap_ofAdicCompletion_eq_artinHomAway`: for `L/K`
  abelian, the value of `ideleClassArtinMap` at any uniformizer at `v ∉ S` is the ideal-theoretic
  Artin symbol of `v`.
* `TauCeti.ClassFieldTheory.globalArtinMap_ideal`: for `L/K` abelian, the global Artin symbol of
  the prime idele class at `v ∉ S` is the class of the ideal-theoretic Artin symbol of `v`.
* `TauCeti.ClassFieldTheory.eq_artinHomAway_of_globalArtinMap`: a homomorphism on the ideals
  prime to `S` taking the global Artin symbols of the prime idele classes at the primes outside
  `S` is the ideal-theoretic Artin map.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §5 and §7 (the idelic and the
  ideal-theoretic Artin symbols).
* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §3 and §5 (Proposition 5.2,
  Theorem 5.3) and Chapter VII.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField
open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

/-- **The prime idele class at a finite place** `v` of a number field `K`: the class in the idele
class group of the idele whose component at `v` is a chosen uniformizer of `K_v` and whose other
components are `1`. At a place unramified in a finite Galois extension its global Artin symbol is
the class of Frobenius (`globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`), and the same holds
for the class of any uniformizer at `v` (`globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt`), so
the symbol does not depend on the choice. -/
def primeIdeleClass (v : HeightOneSpectrum (𝓞 K)) : IdeleClassGroup (𝓞 K) K :=
  IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (exists_isUniformizer (v.adicCompletion K)).choose

/-- The prime idele class at `v` is the class of the idele concentrated at `v` with a uniformizer
of `K_v` as component. -/
theorem exists_isUniformizer_primeIdeleClass_eq (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : (v.adicCompletion K)ˣ, IsUniformizer (v.adicCompletion K) π ∧
      primeIdeleClass K v = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π :=
  ⟨_, (exists_isUniformizer (v.adicCompletion K)).choose_spec, rfl⟩

section Extension

open GlobalNumberFields
open scoped AdeleGaloisAction AdicCompletionExtension Pointwise

variable {K} {L : Type} [Field L] [NumberField L] [Algebra K L]

/-- **Conjugates of a prime idele class.** An automorphism `σ` of `L/k` sends the prime idele class
at `w` to the class of a uniformizer at `σ w`. -/
theorem exists_isUniformizer_smul_primeIdeleClass_eq {k : Type*} [Field k] [Algebra k L]
    (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ x : ((σ • w).adicCompletion L)ˣ, IsUniformizer ((σ • w).adicCompletion L) x ∧
      σ • primeIdeleClass L w = IdeleClassGroup.ofAdicCompletion (𝓞 L) L (σ • w) x := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq L w
  have hσ := HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul (L := L) σ
    (HeightOneSpectrum.asIdeal_smul σ w)
  exact ⟨_, (HeightOneSpectrum.isUniformizer_unitsMap_adicCompletionCongr_iff w (σ • w)
    σ.toRingEquiv hσ).2 hπ, by rw [h, IdeleClassGroup.smul_ofAdicCompletion σ hσ]⟩

/-- **The value of a conjugate character at a prime idele class.** If `θ` takes the same value at
the classes of all uniformizers at `σ w`, then the value of `θ ∘ σ` at the prime idele class at `w`
is that of `θ` at the prime idele class at `σ w`. -/
theorem conjCharacter_apply_primeIdeleClass {k : Type*} [Field k] [Algebra k L]
    {A : Type*} [Monoid A] [TopologicalSpace A] (σ : L ≃ₐ[k] L)
    (w : HeightOneSpectrum (𝓞 L)) {θ : IdeleClassGroup (𝓞 L) L →ₜ* A}
    (hθ : ∀ x : ((σ • w).adicCompletion L)ˣ, IsUniformizer ((σ • w).adicCompletion L) x →
      θ (IdeleClassGroup.ofAdicCompletion (𝓞 L) L (σ • w) x) = θ (primeIdeleClass L (σ • w))) :
    conjCharacter σ θ (primeIdeleClass L w) = θ (primeIdeleClass L (σ • w)) := by
  obtain ⟨x, hx, h⟩ := exists_isUniformizer_smul_primeIdeleClass_eq σ w
  rw [conjCharacter_apply, h, hθ x hx]

/-- **The prime idele class in an extension.** If the place `v` of `K` is unramified in `L`, then
the image in `C_L` of the prime idele class at `v` is the product of the classes of uniformizers at
the places `w` of `L` above `v`. -/
theorem exists_isUniformizer_ideleClassExtension_primeIdeleClass_eq {v : HeightOneSpectrum (𝓞 K)}
    (hv : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    ∃ x : ∀ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        (w.val.adicCompletion L)ˣ,
      (∀ w, IsUniformizer (w.val.adicCompletion L) (x w)) ∧
        ideleClassExtension K L (primeIdeleClass K v) =
          ∏ᶠ w, IdeleClassGroup.ofAdicCompletion (𝓞 L) L w.val (x w) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  refine ⟨_, fun w ↦ ?_, h ▸ ideleClassExtension_ofAdicCompletion K L v π⟩
  have := hv w.val w.property
  exact HeightOneSpectrum.isUniformizer_adicCompletionExtension _ _ hπ

/-- **The restriction of a character to `C_K` at a prime.** If the place `v` of `K` is unramified in
`L`, and at every place `w` of `L` above `v` the character `θ` of `C_L` takes the same value at the
classes of all uniformizers, then the value of `θ` at the image of the prime idele class at `v` is
the product of its values at the prime idele classes at the places `w` above `v`. -/
theorem apply_ideleClassExtension_primeIdeleClass {v : HeightOneSpectrum (𝓞 K)}
    (hv : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    {A : Type*} [CommMonoid A] [TopologicalSpace A] {θ : IdeleClassGroup (𝓞 L) L →ₜ* A}
    (hθ : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      ∀ x : (w.adicCompletion L)ˣ, IsUniformizer (w.adicCompletion L) x →
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w x) = θ (primeIdeleClass L w)) :
    θ (ideleClassExtension K L (primeIdeleClass K v)) =
      ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        θ (primeIdeleClass L w.val) := by
  obtain ⟨x, hx, h⟩ := exists_isUniformizer_ideleClassExtension_primeIdeleClass_eq hv
  have := Fintype.ofFinite {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}
  rw [h, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]
  exact Fintype.prod_congr _ _ fun w ↦ hθ _ w.property _ (hx w)

end Extension

variable {K} (L : Type) [Field L] [NumberField L] [Algebra K L]

section Unramified

variable [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (v : HeightOneSpectrum (𝓞 K))
  (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) Q]

/-- **The global Artin symbol at an unramified place.** If `v` is unramified at a prime `Q` of `L`
above it and `σ ∈ Gal(L/K)` is an arithmetic Frobenius at `Q`, then the global Artin symbol of the
class of the idele concentrated at `v` with component `x ∈ K_vˣ` is the class of `σ` raised to the
normalized valuation of `x`. -/
theorem globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (x : (v.adicCompletion K)ˣ) :
    globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x)) =
      .ofMul (Group.Abelianization.of σ ^ (normalizedValuation (v.adicCompletion K) x).toAdd) := by
  -- The prime `Q` is a finite place of `L` above `v`.
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local,
    localArtinAt_eq_of_isArithFrobAt v w hσ]

/-- **The global Artin symbol of a prime idele class is Frobenius.** If `v` is unramified at a prime
`Q` of `L` above it and `σ ∈ Gal(L/K)` is an arithmetic Frobenius at `Q`, then the global Artin
symbol of the prime idele class at `v` is the class of `σ` in `Gal(L/K)^ab`. -/
theorem globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of σ) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h, globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt L ι v Q hσ, (isUniformizer_def π).1 hπ,
    toAdd_ofAdd, zpow_one]

/-- **Arithmetic Frobenius normalization of the global Artin map.** For a finite abelian extension
`L/K` of number fields and a finite place `v` of `K` unramified at a prime `Q` of `L` above it, an
automorphism `σ ∈ Gal(L/K)` whose class is the global Artin symbol of the class of the idele with a
uniformizer `π` of `K_v` at `v` and `1` at every other place is an arithmetic Frobenius at `Q`. -/
theorem isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq [IsMulCommutative Gal(L/K)]
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) {σ : Gal(L/K)}
    (hσ : globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) =
      .ofMul (Group.Abelianization.of σ)) :
    IsArithFrobAt (𝓞 K) σ Q := by
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt L ι v Q hτ, (isUniformizer_def π).1 hπ,
    toAdd_ofAdd, zpow_one] at hσ
  -- `Gal(L/K)` is commutative, so `Group.Abelianization.of` is injective on it.
  rwa [← Group.Abelianization.of_injective (Additive.ofMul.injective hσ)]

/-- **Arithmetic Frobenius normalization at the prime idele class.** For a finite abelian
extension `L/K` of number fields and a finite place `v` of `K` unramified at a prime `Q` of `L`
above it, an automorphism `σ ∈ Gal(L/K)` whose class is the global Artin symbol of the prime idele
class at `v` is an arithmetic Frobenius at `Q`. -/
theorem globalArtinMap_isArithFrobAt [IsMulCommutative Gal(L/K)] {σ : Gal(L/K)}
    (hσ : globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of
        σ)) :
    IsArithFrobAt (𝓞 K) σ Q := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  exact isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq L ι v Q hπ (h ▸ hσ)

omit [IsGalois K L] in
/-- **Arithmetic Frobenius normalization of `ideleClassArtinMap` at a prime.** For a finite abelian
extension `L/K` of number fields and a finite place `v` of `K` unramified at a prime `Q` of `L`
above it, `ideleClassArtinMap K L (primeIdeleClass K v)` is an arithmetic Frobenius at `Q`. -/
theorem ideleClassArtinMap_isArithFrobAt [IsAbelianGalois K L] :
    IsArithFrobAt (𝓞 K) (ideleClassArtinMap K L (primeIdeleClass K v)) Q :=
  globalArtinMap_isArithFrobAt L IsSepClosed.lift v Q
    (globalArtinMap_eq_ofMul_ideleClassArtinMap K L IsSepClosed.lift (primeIdeleClass K v))

omit [IsGalois K L] in
/-- **The Artin symbol of any uniformizer has order the residue degree.** For a finite abelian
extension `L/K` of number fields and a finite place `v` of `K` unramified at a prime `Q` of `L`
above it, let `π` be any uniformizer of `K_v`. The value of `ideleClassArtinMap` at the class of
the idele with `π` at `v` and `1` elsewhere has order `f(Q | v)`. -/
theorem orderOf_ideleClassArtinMap_ofAdicCompletion_of_isUniformizer [IsAbelianGalois K L]
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) :
    orderOf (ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) =
      Q.inertiaDeg (𝓞 K) :=
  Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q
    (isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq L IsSepClosed.lift v Q hπ
      (globalArtinMap_eq_ofMul_ideleClassArtinMap K L IsSepClosed.lift _))

/-- **The order of the Artin symbol of a prime is its residue degree.** For a finite abelian
extension `L/K` of number fields and a finite place `v` of `K` unramified at a prime `Q` of `L`
above it, the global Artin symbol of the prime idele class at `v` has order the residue degree
`f(Q | v)`. -/
theorem addOrderOf_globalArtinMap_primeIdeleClass [IsMulCommutative Gal(L/K)] :
    addOrderOf (globalArtinMap K L ι (.ofMul (primeIdeleClass K v))) = Q.inertiaDeg (𝓞 K) := by
  have : IsAbelianGalois K L := {}
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [globalArtinMap_eq_ofMul_ideleClassArtinMap, addOrderOf_ofMul_eq_orderOf,
    orderOf_injective _ Group.Abelianization.of_injective, h,
    orderOf_ideleClassArtinMap_ofAdicCompletion_of_isUniformizer L v Q hπ]

/-- **Splitting criterion through the Artin symbol.** For a finite abelian extension `L/K` of
number fields and a finite place `v` of `K` unramified at a prime `Q` of `L` above it, the global
Artin symbol of the prime idele class at `v` is trivial exactly when `Q` has residue degree `1`,
that is, when `v` splits completely in `L`. -/
theorem globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one [IsMulCommutative Gal(L/K)] :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = 0 ↔ Q.inertiaDeg (𝓞 K) = 1 := by
  rw [← addOrderOf_globalArtinMap_primeIdeleClass L ι v Q,
    AddMonoid.addOrderOf_eq_one_iff]

/-- **Artin symbols in a quadratic extension.** Let `L/K` be a quadratic extension of number
fields with nontrivial automorphism `τ`, and let `v` be a finite place of `K` unramified at a prime
`Q` of `L` above it. The global Artin symbol of the prime idele class at `v` is the class of `τ`
exactly when `Q` has residue degree `2`, that is, when `v` is inert in `L`. Otherwise it is trivial
(`globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one`). -/
theorem globalArtinMap_quadratic_prime (hL : Module.finrank K L = 2) {τ : Gal(L/K)} (hτ : τ ≠ 1) :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of τ) ↔
      Q.inertiaDeg (𝓞 K) = 2 := by
  have hcard : Nat.card Gal(L/K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hL]
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hcard ▸ Nat.prime_two⟩
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card rfl
  have hQ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  rw [globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt L ι v Q hσ,
    Additive.ofMul.injective.eq_iff, Group.Abelianization.of_injective.eq_iff,
    ← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ]
  -- In a group of order two, the nontrivial element is the unique element of order two.
  obtain ⟨u, -, hu⟩ := (Nat.card_eq_two_iff' (1 : Gal(L/K))).mp hcard
  refine ⟨fun h ↦ h ▸ orderOf_eq_prime (hcard ▸ pow_card_eq_one') hτ, fun h ↦ ?_⟩
  have hσ1 : σ ≠ 1 := fun h1 ↦ by simp [h1] at h
  exact (hu σ hσ1).trans (hu τ hτ).symm

end Unramified

section Ideal

variable [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

/-- **The Artin symbol of any uniformizer is the ideal-theoretic Artin symbol.** For a finite
abelian extension `L/K` of number fields, unramified outside a finite set `S` of finite places of
`K`, let `π` be any uniformizer at a finite place `v` whose prime ideal `I` is prime to `S`. The
value of `ideleClassArtinMap` at the class of the idele with `π` at `v` and `1` elsewhere is the
value of `NumberFieldArithmetic.artinHomAway` at `I`. -/
theorem ideleClassArtinMap_ofAdicCompletion_eq_artinHomAway {v : HeightOneSpectrum (𝓞 K)}
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π)
    (I : NumberFieldArithmetic.idealsAway K S)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π) =
      NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur I := by
  -- `I` is prime to `S` and has multiplicity one at `v`, so `v ∉ S`.
  have hv : v ∉ S := NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.property hI
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have := hur v hv Q
  exact (NumberFieldArithmetic.artinHomAway_apply_prime _ S hur I v hI Q _
    (isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq L IsSepClosed.lift v Q hπ
      (globalArtinMap_eq_ofMul_ideleClassArtinMap K L IsSepClosed.lift _))).symm

/-- **Comparison with the ideal-theoretic Artin map.** For a finite abelian extension `L/K` of
number fields, unramified outside a finite set `S` of finite places of `K`, and a finite place `v`
whose prime ideal `I` is prime to `S` (so `v ∉ S`), the global Artin symbol of the prime idele class
at `v` is the class of the value of `NumberFieldArithmetic.artinHomAway` at `I`, that is, of the
arithmetic Frobenius at `v`. -/
theorem globalArtinMap_ideal (v : HeightOneSpectrum (𝓞 K))
    (I : NumberFieldArithmetic.idealsAway K S)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) =
      .ofMul (Group.Abelianization.of
        (NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur I)) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [globalArtinMap_eq_ofMul_ideleClassArtinMap, h,
    ideleClassArtinMap_ofAdicCompletion_eq_artinHomAway L S hur hπ I hI]

/-- **The global Artin symbols of the prime idele classes determine the ideal-theoretic Artin
map.** For a finite abelian extension `L/K` of number fields, unramified outside a finite set `S`
of finite places of `K`, a homomorphism `φ` on the ideals prime to `S` whose value at each prime
`v ∉ S` represents the global Artin symbol of the prime idele class at `v` is
`NumberFieldArithmetic.artinHomAway`. -/
theorem eq_artinHomAway_of_globalArtinMap
    (φ : NumberFieldArithmetic.idealsAway K S →* (L ≃ₐ[K] L))
    (hφ : ∀ (I : NumberFieldArithmetic.idealsAway K S) (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
      globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of (φ
          I))) :
    φ = NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur := by
  refine NumberFieldArithmetic.artinHomAway_eq_of_apply_prime _ S hur φ ?_
  intro I v hv hI Q _ _ σ hσ
  have := hur v hv Q
  exact isArithFrobAt_eq_of_isUnramifiedAt
    (globalArtinMap_isArithFrobAt L ι v Q (hφ I v hv hI)) hσ

end Ideal

end TauCeti.ClassFieldTheory
