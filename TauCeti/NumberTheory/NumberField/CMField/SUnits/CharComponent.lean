/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.NumberTheory.NumberField.CMField.SUnits.MinusPart
public import TauCeti.NumberTheory.RamificationInertia.PrimesAboveOrbits
public import TauCeti.RepresentationTheory.OfMulAction.CharEigenspace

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
`L/K` the orbits are the primes of `S` (`TauCeti.orbitRelQuotientPrimesAboveEquiv`); for a faithful
character `χ` the condition is that the decomposition groups be trivial, so the rank is the number
of primes of `S` that split completely in `L`, those with `[L : K]` primes above them. With `S`
the primes above `p` and `χ` replaced by `χ⁻¹`, this is the statement `dim U_χ = dim X_χ = r`
behind Gross's `p`-adic regulator, and the valuation matrix `O = (ord_{𝔓_i}(u_j))` indexed by
the completely split primes `𝔮_i` and a chosen prime `𝔓_i` above each has unit determinant.

## Main definitions and results

* `TauCeti.ClassFieldTheory.sUnitsValuationCharEquiv`: the isomorphism `(R ⊗ U)^χ ≃ (R ⊗ X)^χ`
  induced by `R ⊗ o`, for a character with `χ(c) = -1`.
* `TauCeti.ClassFieldTheory.finrank_charEigenspace_sUnits`: over a domain, `(R ⊗ U)^χ` has rank the
  number of orbits of primes above `S` whose decomposition groups lie in `ker χ`.
* `TauCeti.ClassFieldTheory.isUnit_det_coeff_sUnitsValuation`: the valuation matrix of a basis of
  `(R ⊗ U)^χ`, at one chosen prime in each of those orbits, has unit determinant.
* `TauCeti.ClassFieldTheory.finrank_charEigenspace_sUnits_eq_card`: for a Galois extension and a
  faithful `χ` over a domain, `(R ⊗ U)^χ` has rank the number of primes of `S` that split
  completely in `L`.
* `TauCeti.ClassFieldTheory.isUnit_det_coeff_sUnitsValuation_of_injective`: the valuation matrix of
  a basis of `(R ⊗ U)^χ`, indexed by those primes and evaluated at a chosen prime of `L` above each,
  has unit determinant.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Ann. of Math. 188
  (2018), 833–870, §1, (5)–(6).
* B. H. Gross, *p-adic L-series at s = 0*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField LinearMap Representation
  MulAction Module
open scoped NumberField TensorProduct Finset

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

variable (R : Type*) [CommRing R] [Algebra ℚ R] [IsCMField L] {c : L ≃ₐ[K] L}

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
        rw [← IntertwiningMap.coe_baseChange, ← IntertwiningMap.coe_charEigenspaceMap_apply, hv,
          Submodule.coe_zero]
      have hker := ker_baseChange_sUnitsValuation_le S R hc hv
      rw [mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hker
      -- Multiplication by `χ(c) - 1 = -2` is injective, as `2` is a unit of `R`.
      have h2 : IsUnit ((χ c : R) - 1) := by
        have : (χ c : R) - 1 = -((2 : ℕ) : R) := by rw [hχ]; norm_num
        exact this ▸ (isUnit_natCast_of_ne_zero ℚ (A := R) two_ne_zero).neg
      exact eq_zero_of_mem_charEigenspace_of_apply_eq_self _ χ
        (fun _ _ h ↦ h2.smul_left_cancel.1 h) v.property
        (by rw [baseChange_apply]; exact hker.symm),
    IntertwiningMap.charEigenspaceMap_surjective χ
      (isUnit_natCast_of_ne_zero ℚ Nat.card_pos.ne') <| by
      rw [IntertwiningMap.coe_baseChange]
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
  rw [← IntertwiningMap.coe_baseChange]
  exact IntertwiningMap.coe_charEigenspaceMap_apply χ _ u

/-- **The rank of a `χ`-component of the `S`-units.** Let `L` be a CM field, `c ∈ Aut(L/K)` its
complex conjugation and `χ : Aut(L/K) →* Rˣ` a linear character with `χ(c) = -1`, with values in
a `ℚ`-algebra `R` which is a domain. Then the `χ`-component of `R ⊗ U` has rank the number of
orbits of `Aut(L/K)` on the primes of `L` above `S` all of whose stabilizers lie in `ker χ`, the
rank of the `χ`-component of `R ⊗ X`. -/
theorem finrank_charEigenspace_sUnits [IsDomain R] (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1) :
    Module.finrank R (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) =
      Nat.card (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) := by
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
    [Fintype (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ)]
    [DecidableEq (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ)]
    (b : Module.Basis (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) R
        (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ))
    (𝔓 : (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) → primesAbove (𝓞 K) (𝓞 L) ↑S)
    (h𝔓 : ∀ ω, 𝔓 ω ∈ ω.val.orbit) :
    IsUnit (Matrix.of fun ω j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 ω)).det := by
  have := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  -- The coordinates at the representatives `ω.out` form an isomorphism `f`; the coordinates at
  -- the chosen primes `𝔓 ω = g ω • ω.out` differ from them by the units `χ(g ω)⁻¹`.
  let e := (sUnitsValuationCharEquiv S R hc χ hχ).trans
    ((TauCeti.baseChangeOfMulActionEquiv ℤ R _ _).charEigenspaceEquiv χ)
  let f := e.trans (TauCeti.charEigenspaceOfMulActionBasis R _ _ χ).equivFun
  have he (u : ((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) :
      (e u : MonoidAlgebra R _) = TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
        ((sUnitsValuation S).hom.toLinearMap.baseChange R u.val) := by
    simp [e]
  choose g hg using fun ω : charTrivialOrbits _ χ ↦
    TauCeti.MulAction.exists_smul_out_eq (orbitRel.Quotient.mem_orbit.1 (h𝔓 ω))
  have hM : Matrix.of (fun ω j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 ω)) =
      Matrix.diagonal (fun ω ↦ (χ (g ω)⁻¹ : R)) * LinearMap.toMatrix b (Pi.basisFun R _) f := by
    ext ω j
    rw [Matrix.of_apply, ← hg ω, ← he, TauCeti.coeff_smul_out_eq_mul_repr]
    simp [Matrix.diagonal_mul, LinearMap.toMatrix_apply, f]
  have hf : IsUnit (LinearMap.toMatrix b (Pi.basisFun R _) f).det :=
    Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix (Pi.basisFun R _) b f.symm) <| by
      rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, ← Units.coe_prod]
  exact (Units.isUnit _).mul hf

/-! ### Faithful characters of Galois extensions -/

section Galois

omit [NumberField K] [Algebra ℚ R] in
/-- **A faithful character sends complex conjugation to `-1`.** Let `L` be a CM field and
`c ∈ Aut(L/K)` its complex conjugation. An injective character `χ : Aut(L/K) →* Rˣ` with values in
a ring without zero divisors sends `c` to `-1`, since `c` has order `2`. -/
theorem apply_eq_neg_one_of_injective [NoZeroDivisors R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ)
    (hχi : Function.Injective χ) : χ c = -1 := by
  have hc1 : c ≠ 1 := fun h ↦ IsCMField.complexConj_ne_one L
    (AlgEquiv.ext fun x ↦ by rw [← hc, h, AlgEquiv.one_apply, AlgEquiv.one_apply])
  have hcc : c * c = 1 := AlgEquiv.ext fun x ↦ by
    rw [AlgEquiv.mul_apply, hc, hc, IsCMField.complexConj_apply_apply, AlgEquiv.one_apply]
  have h : (χ c : R) * χ c = 1 := by rw [← Units.val_mul, ← map_mul, hcc, map_one, Units.val_one]
  rcases mul_self_eq_one_iff.1 h with h | h
  · exact absurd (hχi (by rw [map_one]; exact Units.ext h)) hc1
  · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

variable [IsGalois K L]

/-- **The rank of a `χ`-component of the `S`-units is the number of completely split primes.**
Let `L/K` be a Galois extension with `L` a CM field, `c ∈ Gal(L/K)` its complex conjugation and
`χ : Gal(L/K) →* Rˣ` a faithful character, with values in a `ℚ`-algebra `R` which is a domain
(so that `χ(c) = -1`). Then the `χ`-component of `R ⊗ U` has rank the number of primes of `S` that
split completely in `L`. -/
theorem finrank_charEigenspace_sUnits_eq_card [IsDomain R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ)
    (hχi : Function.Injective χ) :
    Module.finrank R (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) =
      #{v ∈ S | (v.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} := by
  rw [finrank_charEigenspace_sUnits S R hc χ (apply_eq_neg_one_of_injective R hc χ hχi),
    Nat.card_congr (charTrivialOrbitsPrimesAboveEquiv K L (↑S) χ hχi), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S)
    fun v ↦ (v.asIdeal.primesOver (𝓞 L)).ncard = finrank K L).trans
    (Equiv.subtypeEquivRight fun v ↦ by simp))

/-- **The valuation matrix at the completely split primes is invertible.** Let `L/K` be a Galois
extension with `L` a CM field, `c ∈ Gal(L/K)` its complex conjugation and `χ : Gal(L/K) →* Rˣ` a
faithful character, with values in a `ℚ`-algebra `R` without zero divisors (so that
`χ(c) = -1`). Index by the primes `v ∈ S` that split completely in `L`, choose a prime `𝔓 v` of `L`
above each, and let `b` be a basis of the `χ`-component of `R ⊗ U` with the same index. Then the
matrix whose `(v, j)` entry is the `𝔓 v`-coordinate of the valuation vector `(R ⊗ o)(b j)`, the
matrix `O = (ord_{𝔓_i}(u_j))` of Gross's regulator, has unit determinant. -/
theorem isUnit_det_coeff_sUnitsValuation_of_injective [NoZeroDivisors R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ)
    (hχi : Function.Injective χ)
    [Fintype {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L}]
    [DecidableEq {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L}]
    (b : Module.Basis {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} R
      (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ))
    (𝔓 : {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} →
      primesAbove (𝓞 K) (𝓞 L) ↑S)
    (h𝔓 : ∀ v, (𝔓 v).val.under (𝓞 K) = v.val.val) :
    IsUnit (Matrix.of fun v j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 v)).det := by
  let e := charTrivialOrbitsPrimesAboveEquiv K L (↑S) χ hχi
  let := Fintype.ofEquiv _ e.symm
  let := e.decidableEq
  -- The chosen prime above `e ω` lies in the orbit `ω`, since both lie over the same prime.
  have h𝔓' (ω : charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) : 𝔓 (e ω) ∈ ω.val.orbit := by
    rw [orbitRel.Quotient.mem_orbit]
    refine (orbitRelQuotientPrimesAboveEquiv K L ↑S).injective (Subtype.ext ?_)
    rw [coe_orbitRelQuotientPrimesAboveEquiv_mk, h𝔓, coe_charTrivialOrbitsPrimesAboveEquiv_apply]
  -- Reindexed along `e`, the matrix is the one of `isUnit_det_coeff_sUnitsValuation`.
  rw [← Matrix.det_submatrix_equiv_self e]
  convert isUnit_det_coeff_sUnitsValuation S R hc χ (apply_eq_neg_one_of_injective R hc χ hχi)
    (b.reindex e.symm) (𝔓 ∘ e) h𝔓' using 3
  ext ω j
  simp [Module.Basis.reindex_apply]

end Galois

end TauCeti.ClassFieldTheory
