/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Orbit
public import TauCeti.NumberTheory.ModularForms.Newforms.Hecke.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.BigOperators
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.RingTheory.Norm.Charpoly.Embeddings

/-!
# Norm factorization of Hecke characteristic polynomials

The characteristic polynomial of the Hecke operator `Tₙ` on the new part `S_k(N, χ)ⁿᵉʷ` of
`S_k(N, χ)` is `∏_f (X - aₙ(f))` over the newforms `f` of nebentypus `χ`
(`TauCeti.charpoly_heckeTCuspNewCharEnd`). Grouping the newforms into Galois orbits refines this
factorization over `ℂ` to one over the character field `ℚ(χ)`:

`charpoly(Tₙ | S_k(N, χ)ⁿᵉʷ) = ∏_[f] N_{K_f/ℚ(χ)}(X - aₙ(f))`,

the product running over the orbits of the automorphisms of `ℂ` fixing `ℚ(χ)`, where
`N_{K_f/ℚ(χ)}(X - aₙ(f))` is the characteristic polynomial over `ℚ(χ)` of multiplication by
`aₙ(f)` on the coefficient field `K_f`
(`TauCeti.charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`). Over `ℚ`, take a set of
characters stable under the automorphisms of `ℂ`, such as the Galois orbit of a character. The
product of the characteristic polynomials of `Tₙ` on the spaces `S_k(N, ψ)ⁿᵉʷ`, for `ψ` in the set,
is the product of `N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits of the newforms with nebentypus in
the set (`TauCeti.prod_charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`). A factor may
occur more than once, and is a power of a minimal polynomial when `aₙ(f)` does not generate `K_f`.

Both rest on `HeckeRing.GL2.Newform.prod_orbit_X_sub_C_eq_map_charpoly_lmul`: the conjugates of
`f` over a field `K` correspond to the `K`-embeddings of the field `L` generated over `K` by the
coefficients of `f`, so `∏_g (X - aₙ(g))` over the orbit of `f` is `∏_σ (X - σ (aₙ(f)))` over these
embeddings, which is the characteristic polynomial of multiplication by `aₙ(f)` on `L`
(`TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`). A product over the newforms is grouped
into products over orbits by `MulAction.prod_subtype_eq_prod_orbit_out`.

## Main results

* `HeckeRing.GL2.Newform.prod_orbit_X_sub_C_eq_map_charpoly_lmul`: the product of `X - aₙ(g)`
  over the orbit of `f` over `K` is `N_{L/K}(X - aₙ(f))`.
* `HeckeRing.GL2.Newform.prod_X_sub_C_eq_prod_map_charpoly_lmul`: over a set of newforms stable
  under the automorphisms of `ℂ`, the product of `X - aₙ(f)` is the product of
  `N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits.
* `TauCeti.charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`: `charpoly(Tₙ | S_k(N, χ)ⁿᵉʷ)`
  is the product of `N_{K_f/ℚ(χ)}(X - aₙ(f))` over the orbits.
* `TauCeti.prod_charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`: over a Galois-stable set
  of characters, the product of the `charpoly(Tₙ | S_k(N, ψ)ⁿᵉʷ)` is the product of
  `N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 2.6.
-/

public section

open Polynomial UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The norm of `X - aₙ(f)`.** Let `L` be the field generated over `K` by the coefficients of a
newform `f`. The product of `X - aₙ(g)` over the conjugates `g` of `f` over `K` is
`N_{L/K}(X - aₙ(f))`, the characteristic polynomial over `K` of multiplication by `aₙ(f)` on
`L`. -/
theorem prod_orbit_X_sub_C_eq_map_charpoly_lmul {K : Type*} [Field K] [Algebra K ℂ]
    (f : Newform N k) {L : IntermediateField K ℂ}
    (hL : L = IntermediateField.adjoin K
      (Set.range fun n : ℕ+ ↦ (qExpansion 1 f.toCuspForm).coeff n))
    [Fintype (MulAction.orbit (ℂ ≃ₐ[K] ℂ) f)] (n : ℕ+) :
    haveI := finiteDimensional_of_eq_adjoin f hL
    ∏ g : MulAction.orbit (ℂ ≃ₐ[K] ℂ) f, (X - C ((qExpansion 1 g.val.toCuspForm).coeff n)) =
      (Algebra.lmul K L ⟨_, coeff_mem_of_eq_adjoin f hL n⟩).charpoly.map (algebraMap K ℂ) := by
  have := finiteDimensional_of_eq_adjoin f hL
  have : CharZero K := (RingHom.charZero_iff (algebraMap K ℂ).injective).mpr inferInstance
  rw [TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings]
  exact Fintype.prod_equiv (orbitEquivAlgHom f hL) _ _ fun g ↦ by
    rw [qExpansion_coeff_eq_orbitEquivAlgHom f hL g n]

/-- **Norm factorization over `ℚ`.** Let `P` be a property of newforms preserved by the
automorphisms of `ℂ`, such as having its nebentypus in a given Galois orbit of characters. The
product of `X - aₙ(f)` over the newforms `f` of level `N` and weight `k` with `P` is the product of
`N_{K_f/ℚ}(X - aₙ(f))` over their Galois orbits, a factorization in `ℚ[X]`. -/
theorem prod_X_sub_C_eq_prod_map_charpoly_lmul {P : Newform N k → Prop}
    (hP : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k), P f → P (σ • f)) [Fintype {f // P f}]
    [Fintype {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // P ω.out}] (n : ℕ+) :
    ∏ f : {f // P f}, (X - C ((qExpansion 1 f.val.toCuspForm).coeff n)) =
      ∏ ω : {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // P ω.out},
        (Algebra.lmul ℚ (CoefficientField ω.val.out)
          ⟨_, coeff_mem_CoefficientField ω.val.out n⟩).charpoly.map (algebraMap ℚ ℂ) := by
  have (ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) :=
    Fintype.ofFinite (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) ω.out)
  rw [MulAction.prod_subtype_eq_prod_orbit_out hP
    fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n)]
  exact Finset.prod_congr rfl fun ω _ ↦
    prod_orbit_X_sub_C_eq_map_charpoly_lmul ω.val.out (CoefficientField_def ω.val.out) n

end HeckeRing.GL2.Newform

namespace TauCeti

open HeckeRing.GL2 HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Norm factorization of Hecke characteristic polynomials** (Diamond–Shurman §6.5). The
characteristic polynomial of `Tₙ` on `S_k(N, χ)ⁿᵉʷ` is the product of `N_{K_f/ℚ(χ)}(X - aₙ(f))`
over the orbits of the newforms `f` of nebentypus `χ` under the automorphisms of `ℂ` fixing the
character field `ℚ(χ)`, a factorization in `ℚ(χ)[X]`. -/
theorem charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul {χ : (ZMod N)ˣ →* ℂˣ}
    [Fintype {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[CharacterField χ] ℂ) (Newform N k) //
      ω.out.χ = χ}] (n : ℕ+) :
    (heckeTCuspNewCharEnd k χ n).charpoly =
      ∏ ω : {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[CharacterField χ] ℂ) (Newform N k) //
          ω.out.χ = χ},
        (Algebra.lmul (CharacterField χ) (IntermediateField.extendScalars
          (CharacterField_le_CoefficientField_of_χ_eq ω.val.out ω.property))
          ⟨_, coeff_mem_CoefficientField ω.val.out n⟩).charpoly.map
            (algebraMap (CharacterField χ) ℂ) := by
  have := Fintype.ofFinite {f : Newform N k // f.χ = χ}
  have (ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[CharacterField χ] ℂ) (Newform N k)) :=
    Fintype.ofFinite (MulAction.orbit (ℂ ≃ₐ[CharacterField χ] ℂ) ω.out)
  rw [charpoly_heckeTCuspNewCharEnd, MulAction.prod_subtype_eq_prod_orbit_out
    (p := fun f : Newform N k ↦ f.χ = χ) (fun σ _ hf ↦ χ_smul_of_χ_eq σ hf)
    fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n)]
  exact Finset.prod_congr rfl fun ω _ ↦ prod_orbit_X_sub_C_eq_map_charpoly_lmul ω.val.out
    (extendScalars_CoefficientField_eq_adjoin ω.val.out ω.property) n

/-- **Norm factorization over `ℚ` on a character orbit** (Diamond–Shurman §6.5). Let `s` be a set
of characters stable under the automorphisms of `ℂ`, such as the Galois orbit of a character. The
product of the characteristic polynomials of `Tₙ` on `S_k(N, ψ)ⁿᵉʷ` over `ψ ∈ s` is the product of
`N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits of the newforms `f` with nebentypus in `s`, a
factorization in `ℚ[X]`. -/
theorem prod_charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul
    (s : Finset ((ZMod N)ˣ →* ℂˣ))
    (hs : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ ψ ∈ s, (Units.map (σ : ℂ →* ℂ)).comp ψ ∈ s)
    [Fintype {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // ω.out.χ ∈ s}]
    (n : ℕ+) :
    ∏ ψ ∈ s, (heckeTCuspNewCharEnd k ψ n).charpoly =
      ∏ ω : {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // ω.out.χ ∈ s},
        (Algebra.lmul ℚ (CoefficientField ω.val.out)
          ⟨_, coeff_mem_CoefficientField ω.val.out n⟩).charpoly.map (algebraMap ℚ ℂ) := by
  classical
  have := Fintype.ofFinite (Newform N k)
  refine Eq.trans ?_ (prod_X_sub_C_eq_prod_map_charpoly_lmul (P := fun f ↦ f.χ ∈ s)
    (fun σ f hf ↦ by rw [χ_smul]; exact hs σ _ hf) n)
  rw [← Finset.prod_subtype (p := fun f : Newform N k ↦ f.χ ∈ s) {f | f.χ ∈ s} (by simp)
      fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n),
    ← Finset.prod_fiberwise_of_maps_to (t := s) (g := fun f : Newform N k ↦ f.χ) (by simp)]
  refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
  rw [charpoly_heckeTCuspNewCharEnd]
  refine (Finset.prod_subtype (p := fun f : Newform N k ↦ f.χ = ψ) _ (fun f ↦ ?_)
    fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨h ▸ hψ, h⟩⟩

/-! ### Checks -/

/-- `Δ` has `K_f = ℚ`: every automorphism of `ℂ` fixes it, the identity being the only embedding
of `K_f`, and its Galois orbit has `[K_f : ℚ] = 1` element. -/
example : CoefficientField discriminantNewform = ⊥ ∧
    (∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ • discriminantNewform = discriminantNewform) ∧
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) discriminantNewform) = 1 := by
  have hcard : Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) discriminantNewform) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun g g' ↦ Subtype.ext ((eq_discriminantNewform _).trans
      (eq_discriminantNewform _).symm)⟩, ⟨⟨_, MulAction.mem_orbit_self _⟩⟩⟩
  refine ⟨?_, fun σ ↦ eq_discriminantNewform _, hcard⟩
  rw [← IntermediateField.finrank_eq_one_iff, ← natCard_orbit, hcard]

/-- In a quadratic coefficient field, `a = √2` has norm factor `N_{K_f/ℚ}(X - a) = X² - 2`, whose
roots `±√2` are the images of `a` under the two embeddings of `K_f` into `ℂ`. -/
example (f : Newform N k) (hf : Module.finrank ℚ (CoefficientField f) = 2)
    (a : CoefficientField f) (ha : (a : ℂ) = Real.sqrt 2) :
    (Algebra.lmul ℚ (CoefficientField f) a).charpoly = X ^ 2 - C 2 ∧
      ∏ σ : CoefficientField f →ₐ[ℚ] ℂ, (X - C (σ a)) =
        (X - C (Real.sqrt 2 : ℂ)) * (X + C (Real.sqrt 2 : ℂ)) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  -- `X² - 2` is irreducible over `ℚ`, as `√2` is irrational, so it is the minimal polynomial of `a`
  have hirr : Irreducible (X ^ 2 - C 2 : ℚ[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ irrational_sqrt_two ⟨|b|, by
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb, Rat.cast_ofNat]⟩
  have hmonic : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hroot : aeval a (X ^ 2 - C 2 : ℚ[X]) = 0 := by
    apply (algebraMap (CoefficientField f) ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, IntermediateField.algebraMap_apply, ha]
    simp [hsq]
  -- the characteristic polynomial is monic of degree `[K_f : ℚ] = 2` and has `a` as a root
  have hchar : (Algebra.lmul ℚ (CoefficientField f) a).charpoly = X ^ 2 - C 2 := by
    refine eq_of_monic_of_dvd_of_natDegree_le hmonic (LinearMap.charpoly_monic _) ?_
      (Eq.le (by rw [LinearMap.charpoly_natDegree, hf, natDegree_X_pow_sub_C]))
    rw [minpoly.eq_of_irreducible_of_monic hirr hroot hmonic]
    exact minpoly.dvd ℚ a (Algebra.aeval_self_charpoly_lmul a)
  refine ⟨hchar, ?_⟩
  rw [← TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings, hchar, Polynomial.map_sub,
    Polynomial.map_pow, map_X, map_C, map_ofNat, ← hsq, C_pow]
  ring

/-- In a quadratic coefficient field, `a = 1` does not generate `K_f`: its norm factor is the
square `(X - 1)²` of its minimal polynomial. -/
example (f : Newform N k) (hf : Module.finrank ℚ (CoefficientField f) = 2) :
    (Algebra.lmul ℚ (CoefficientField f) 1).charpoly = (X - 1) ^ 2 := by
  rw [map_one, LinearMap.charpoly_one, hf]

/-- For a quartic nebentypus with `χ(u) = i`, complex conjugation sends `f` to `f.conj`, whose
nebentypus `conj ∘ χ` takes the value `-i` at `u`. This is a Galois conjugate of `χ`, so the Galois
orbit of the character is kept, but it is not `χ`, so the space of nebentypus `χ` is not. -/
example (f : Newform N k) (u : (ZMod N)ˣ) (hu : (f.χ u : ℂ) = Complex.I) :
    Complex.conjAe • f = f.conj ∧ ((Complex.conjAe • f).χ u : ℂ) = -Complex.I ∧
      (Complex.conjAe • f).χ = (Units.map (Complex.conjAe : ℂ →* ℂ)).comp f.χ ∧
      (Complex.conjAe • f).χ ≠ f.χ := by
  have h : ((Complex.conjAe • f).χ u : ℂ) = -Complex.I := by
    rw [Newform.coe_χ_smul_apply, hu, Complex.conjAe_coe, Complex.conj_I]
  refine ⟨Newform.conjAe_smul f, h, Newform.χ_smul _ f, fun he ↦ Complex.I_ne_zero ?_⟩
  rw [he, hu] at h
  linear_combination h / 2

end TauCeti
