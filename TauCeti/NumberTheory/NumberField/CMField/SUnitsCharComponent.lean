/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.SUnitsMinusPart
public import TauCeti.RepresentationTheory.LinearCharacter.Permutation

/-!
# Character components of the S-units of a CM field

Let `L/K` be an extension of number fields with `L` a CM field, `S` a finite set of primes of `K`,
`U` the `S`-units of `L` and `X` the free abelian group on the primes of `L` above `S`, both
representations of `G = Aut(L/K)`. Suppose that some `c ∈ G` acts on `L` as its complex
conjugation, and let `χ : G →* Rˣ` be a linear character with `χ(c) = -1`, with values in a
`ℚ`-algebra `R`. The `χ`-components of `U` and `X` are the eigensubmodules

`(R ⊗ U)^χ = {u | σ u = χ(σ) u for all σ ∈ G}` and `(R ⊗ X)^χ`,

`Representation.charEigenspace`. Since `χ(c) = -1`, they lie in the minus parts, the
`-1`-eigenspaces of `c`, on which the valuation map `o : U → X` becomes an isomorphism after
tensoring with `R` (`TauCeti.ClassFieldTheory.sUnitsValuationMinusEquiv`).

The main result is that `R ⊗ o` restricts to an isomorphism of `χ`-components,

`(R ⊗ U)^χ ≃ (R ⊗ X)^χ`.

Injectivity is the minus-part argument: the kernel of `R ⊗ o` is fixed by `c`, and a vector fixed
by `c` on which `c` acts by `-1` vanishes because `2` is invertible. Surjectivity holds because
`R ⊗ o` is surjective and `|G|` is invertible in `R`, so taking `χ`-components preserves
surjections (`Representation.IntertwiningMap.charEigenspaceMap_surjective`).

The rank of `(R ⊗ X)^χ` is computed from the permutation structure of `X`
(`TauCeti.finrank_charEigenspace_baseChange_ofMulAction`): over a domain it is the number of
orbits of `G` on the primes of `L` above `S` all of whose stabilizers, the decomposition groups,
lie in `ker χ`. Hence the `χ`-component of the `S`-units has the same rank. For a Galois extension
`L/K` the orbits are the primes of `S`; for a faithful character `χ` the condition is that the
decomposition groups be trivial, so the rank is the number of primes of `S` that split completely
in `L`. With `S` the primes above `p` and `χ` replaced by `χ⁻¹`, this is the statement
`dim U_χ = dim X_χ = r` behind Gross's `p`-adic regulator.

## Main definitions and results

* `TauCeti.ClassFieldTheory.sUnitsValuationCharEquiv`: the isomorphism `(R ⊗ U)^χ ≃ (R ⊗ X)^χ`
  induced by `R ⊗ o`, for a character with `χ(c) = -1`.
* `TauCeti.ClassFieldTheory.finrank_charEigenspace_sUnits`: over a domain, `(R ⊗ U)^χ` has rank the
  number of orbits of primes above `S` whose decomposition groups lie in `ker χ`.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Ann. of Math. 188
  (2018), 833–870, §1, (5)–(6).
* B. H. Gross, *p-adic L-series at s = 0*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField LinearMap Representation
  MulAction
open scoped NumberField TensorProduct

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

variable (R : Type*) [CommRing R] [Algebra ℚ R] [IsCMField L] {c : L ≃ₐ[K] L}

omit [NumberField K] [NumberField L] [IsCMField L] in
/-- Multiplication by `χ(c) - 1 = -2` is injective on any `R`-module, when `χ(c) = -1`. -/
private theorem injective_smul_of_map_eq_neg_one {V : Type*} [AddCommGroup V] [Module R V]
    {χ : (L ≃ₐ[K] L) →* Rˣ} (hχ : χ c = -1) :
    Function.Injective fun v : V ↦ ((χ c : R) - 1) • v := by
  have h2 : IsUnit (2 : R) := by
    rw [← map_ofNat (algebraMap ℚ R) 2]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map _
  intro v w h
  rw [hχ, Units.val_neg, Units.val_one, ← neg_add', one_add_one_eq_two] at h
  exact h2.neg.smul_left_cancel.1 h

omit [IsCMField L] in
/-- The order of `Aut(L/K)` is a unit of any `ℚ`-algebra. -/
private theorem isUnit_natCard_algEquiv : IsUnit (Nat.card (L ≃ₐ[K] L) : R) := by
  rw [← map_natCast (algebraMap ℚ R)]
  exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')).map _

/-- **The valuation isomorphism on `χ`-components.** Let `L` be a CM field, `c ∈ Aut(L/K)` its
complex conjugation and `χ : Aut(L/K) →* Rˣ` a linear character with `χ(c) = -1`, with values in
a `ℚ`-algebra `R`. Then the valuation of `S`-units, tensored with `R`, restricts to an isomorphism
from the `χ`-component of `R ⊗ U` onto the `χ`-component of the free `R`-module `R ⊗ X` on the
primes of `L` above `S`. It is the restriction of the `Aut(L/K)`-equivariant map `R ⊗ o`
(`TauCeti.ClassFieldTheory.coe_sUnitsValuationCharEquiv_apply`). -/
def sUnitsValuationCharEquiv (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1) :
    ((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ ≃ₗ[R]
      ((Representation.ofMulAction ℤ (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S)).baseChange
        R).charEigenspace χ :=
  LinearEquiv.ofBijective (((sUnitsValuation S).hom.baseChange R).charEigenspaceMap χ)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext <| by
      have hv : (sUnitsValuation S).hom.toLinearMap.baseChange R v.val = 0 := by
        rw [← IntertwiningMap.toLinearMap_baseChange, IntertwiningMap.coe_toLinearMap,
          ← IntertwiningMap.coe_charEigenspaceMap_apply, hv, Submodule.coe_zero]
      have hker := ker_baseChange_sUnitsValuation_le S R hc hv
      rw [mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hker
      exact eq_zero_of_mem_charEigenspace_of_apply_eq_self _ χ
        (injective_smul_of_map_eq_neg_one R hχ) v.property
        (by rw [baseChange_apply]; exact hker.symm),
    IntertwiningMap.charEigenspaceMap_surjective χ (isUnit_natCard_algEquiv R) <| by
      rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.toLinearMap_baseChange]
      exact baseChange_sUnitsValuation_surjective S R⟩

/-- The isomorphism of `χ`-components is the restriction of the rationalized valuation map. -/
@[simp]
theorem coe_sUnitsValuationCharEquiv_apply (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1)
    (u : ((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) :
    (sUnitsValuationCharEquiv S R hc χ hχ u :
        R ⊗[ℤ] MonoidAlgebra ℤ (primesAbove (𝓞 K) (𝓞 L) ↑S)) =
      (sUnitsValuation S).hom.toLinearMap.baseChange R u := by
  -- `LinearEquiv.ofBijective` applies its underlying map definitionally.
  refine (IntertwiningMap.coe_charEigenspaceMap_apply χ _ u).trans ?_
  rw [← IntertwiningMap.toLinearMap_baseChange, IntertwiningMap.coe_toLinearMap]

/-- **The rank of a `χ`-component of the `S`-units.** Let `L` be a CM field, `c ∈ Aut(L/K)` its
complex conjugation and `χ : Aut(L/K) →* Rˣ` a linear character with `χ(c) = -1`, with values in
a `ℚ`-algebra `R` which is a domain. Then the `χ`-component of `R ⊗ U` has rank the number of
orbits of `Aut(L/K)` on the primes of `L` above `S` all of whose stabilizers lie in `ker χ`, the
rank of the `χ`-component of `R ⊗ X`. -/
theorem finrank_charEigenspace_sUnits [IsDomain R] (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1) :
    Module.finrank R (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) =
      Nat.card {ω : orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S) //
        ∀ w ∈ ω.orbit, stabilizer (L ≃ₐ[K] L) w ≤ χ.ker} := by
  have := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  rw [(sUnitsValuationCharEquiv S R hc χ hχ).finrank_eq,
    TauCeti.finrank_charEigenspace_baseChange_ofMulAction]

/-- **The valuation matrix of a basis of a `χ`-component is invertible.** Let `L` be a CM field,
`c ∈ Aut(L/K)` its complex conjugation and `χ : Aut(L/K) →* Rˣ` a linear character with
`χ(c) = -1`, with values in a `ℚ`-algebra `R` without zero divisors. Index by the orbits `ω` of
primes of `L` above `S` all of whose stabilizers lie in `ker χ`, choose a prime `𝔓 ω` in each such
orbit, and let `b` be a basis of the `χ`-component of `R ⊗ U` with the same index. Then the matrix
whose `(ω, j)` entry is the `𝔓 ω`-coordinate of the valuation vector `(R ⊗ o)(b j)`, the matrix
`O = (ord_{𝔓_i}(u_j))` of Gross's regulator, has unit determinant. -/
theorem isUnit_det_coeff_sUnitsValuation [NoZeroDivisors R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1)
    [Fintype {ω : orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S) //
      ∀ w ∈ ω.orbit, stabilizer (L ≃ₐ[K] L) w ≤ χ.ker}]
    [DecidableEq {ω : orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S) //
      ∀ w ∈ ω.orbit, stabilizer (L ≃ₐ[K] L) w ≤ χ.ker}]
    (b : Module.Basis {ω : orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S) //
      ∀ w ∈ ω.orbit, stabilizer (L ≃ₐ[K] L) w ≤ χ.ker} R
        (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ))
    (𝔓 : {ω : orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S) //
      ∀ w ∈ ω.orbit, stabilizer (L ≃ₐ[K] L) w ≤ χ.ker} → primesAbove (𝓞 K) (𝓞 L) ↑S)
    (h𝔓 : ∀ ω, 𝔓 ω ∈ ω.val.orbit) :
    IsUnit (Matrix.of fun ω j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 ω)).det := by
  have := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  -- The coordinates at the representatives `ω.out` form an isomorphism `f`; the coordinates at
  -- the chosen primes `𝔓 ω = g ω • ω.out` differ from them by the units `χ(g ω)⁻¹`.
  let f := ((sUnitsValuationCharEquiv S R hc χ hχ).trans
    ((TauCeti.baseChangeOfMulActionEquiv ℤ R _ _).charEigenspaceEquiv χ)).trans
      (TauCeti.charEigenspaceOfMulActionBasis R _ _ χ).equivFun
  choose g hg using fun ω ↦ (Quotient.exact' ((orbitRel.Quotient.mem_orbit.1 (h𝔓 ω)).trans
    (Quotient.out_eq' ω.val).symm) : 𝔓 ω ∈ orbit (L ≃ₐ[K] L) ω.val.out)
  have hM : Matrix.of (fun ω j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 ω)) =
      Matrix.diagonal (fun ω ↦ (χ (g ω)⁻¹ : R)) * LinearMap.toMatrix b (Pi.basisFun R _) f := by
    ext ω j
    rw [Matrix.diagonal_mul, LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.of_apply, ← hg ω,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Module.Basis.equivFun_apply,
      ← TauCeti.coeff_smul_out_eq_mul_repr, LinearEquiv.trans_apply,
      Representation.Equiv.coe_charEigenspaceEquiv_apply, coe_sUnitsValuationCharEquiv_apply]
  have hf : IsUnit (LinearMap.toMatrix b (Pi.basisFun R _) f).det :=
    Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix (Pi.basisFun R _) b f.symm) <| by
      rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, ← Units.coe_prod]
  exact (Units.isUnit _).mul hf

end TauCeti.ClassFieldTheory
