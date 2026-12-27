/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.LinearAlgebra.Matrix.Nilpotent.Card
import TauCeti.RingTheory.Jacobson.TNilpotent
import TauCeti.RingTheory.Nilpotent.Card
import TauCeti.RingTheory.Nilpotent.Pi
import TauCeti.RingTheory.Semisimple.Wedderburn.Finite

/-!
# The ratio of nilpotent elements to units in a finite ring

Let `A` be a ring with a surjection `f : A →+* ∏ᵢ Mat_{nᵢ}(Kᵢ)` onto a finite product of matrix
rings over finite fields `Kᵢ` with `qᵢ` elements, whose kernel consists of nilpotent elements. The
radical factor `#ker f` cancels between nilpotents and units
(`RingHom.natCard_isNilpotent_mul_natCard_units`), both counts factor over the blocks, and the
Fine–Herstein count `#Nil(Mat_n(𝔽_q)) = q ^ (n (n - 1))` evaluates each block. Hence, for `A`
finite,

`#Nil(A) / #Aˣ = ∏ᵢ qᵢ ^ (nᵢ (nᵢ - 1)) / #GL_{nᵢ}(𝔽_{qᵢ})`.

Every finite ring has such a presentation, the quotient map onto its radical quotient: the
Jacobson radical of a finite ring is nilpotent, and the quotient is a finite product of matrix
rings over finite fields (`TauCeti.exists_ringEquiv_quotient_jacobson_pi_matrix_field`).

For a finite biproduct `M = ⊕ᵢ Mᵢ^{nᵢ}` in a preadditive category, with pairwise non-isomorphic
`Mᵢ` whose endomorphism rings are local with residue rings `Kᵢ`, the surjection
`End(M) →+* ∏ᵢ Mat_{nᵢ}(Kᵢ)` is
`CategoryTheory.Limits.Bicone.IsBilimit.endRingHomPiMatrixQuotientJacobson`. When `End(M)` is
finite, the identity `#End_nil(M) / #Aut(M) = ∏ᵢ qᵢ ^ (nᵢ (nᵢ - 1)) / #GL_{nᵢ}(𝔽_{qᵢ})` is
`CategoryTheory.Limits.Bicone.IsBilimit.natCard_isNilpotent_div_natCard_units_end`. Schiffmann uses
it for coherent sheaves on a curve over a finite field, to write the mass of nilpotent pairs as an
exponential of absolutely indecomposable counts. That application uses that `End(M)` is finite
(`AlgebraicGeometry.Scheme.Modules.finite_hom_of_isProper`) and that `M` is a finite direct sum of
indecomposables with local endomorphism rings.

## Main results

* `TauCeti.natCard_isNilpotent_pi_matrix`: `∏ᵢ Mat_{nᵢ}(Kᵢ)` has `∏ᵢ qᵢ ^ (nᵢ (nᵢ - 1))`
  nilpotent elements.
* `RingHom.natCard_isNilpotent_mul_prod_natCard_GL`: `#Nil(A) · ∏ᵢ #GL_{nᵢ}(Kᵢ) =
  #Aˣ · ∏ᵢ qᵢ ^ (nᵢ (nᵢ - 1))`.
* `RingHom.natCard_isNilpotent_div_natCard_units`: the same identity as a ratio, for finite `A`.
* `TauCeti.exists_natCard_isNilpotent_div_natCard_units_eq_prod`: consequently the ratio
  `#Nil(A) / #Aˣ` of every finite ring has the product form above.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §2.2, Lemma 2.4 and Corollary 2.5.
* N. J. Fine and I. N. Herstein, *The probability that a matrix be nilpotent*, Illinois J. Math.
  **2** (1958), 499–504.
-/

public section

universe u

variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, _root_.Finite (K i)] {n : ι → ℕ}

namespace TauCeti

/-- A finite product `∏ᵢ Mat_{nᵢ}(Kᵢ)` of matrix rings over finite fields has
`∏ᵢ #Kᵢ ^ (nᵢ (nᵢ - 1))` nilpotent elements. -/
theorem natCard_isNilpotent_pi_matrix :
    Nat.card {x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i) // IsNilpotent x} =
      ∏ i, Nat.card (K i) ^ (n i * (n i - 1)) := by
  simp only [Pi.natCard_isNilpotent, nilpotent_matrix_count]

end TauCeti

namespace RingHom

/-- **Nilpotents against units.** If a ring `A` surjects onto `∏ᵢ Mat_{nᵢ}(Kᵢ)`, with each `Kᵢ` a
finite field and with kernel consisting of nilpotent elements, then
`#Nil(A) · ∏ᵢ #GL_{nᵢ}(Kᵢ) = #Aˣ · ∏ᵢ #Kᵢ ^ (nᵢ (nᵢ - 1))`. -/
theorem natCard_isNilpotent_mul_prod_natCard_GL {A : Type*} [Ring A]
    (f : A →+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)) (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) :
    Nat.card {a : A // IsNilpotent a} * ∏ i, Nat.card (GL (Fin (n i)) (K i)) =
      Nat.card Aˣ * ∏ i, Nat.card (K i) ^ (n i * (n i - 1)) := by
  rw [← TauCeti.natCard_isNilpotent_pi_matrix, ← f.natCard_isNilpotent_mul_natCard_units hfs hf,
    Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]

/-- **The ratio of nilpotents to units.** If a finite ring `A` surjects onto `∏ᵢ Mat_{nᵢ}(Kᵢ)`,
with each `Kᵢ` a finite field and with kernel consisting of nilpotent elements, then
`#Nil(A) / #Aˣ = ∏ᵢ #Kᵢ ^ (nᵢ (nᵢ - 1)) / #GL_{nᵢ}(Kᵢ)`. -/
theorem natCard_isNilpotent_div_natCard_units {A : Type*} [Ring A] [_root_.Finite A]
    (f : A →+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)) (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) :
    (Nat.card {a : A // IsNilpotent a} : ℚ) / Nat.card Aˣ =
      ∏ i, (Nat.card (K i) : ℚ) ^ (n i * (n i - 1)) / Nat.card (GL (Fin (n i)) (K i)) := by
  rw [Finset.prod_div_distrib, div_eq_div_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  exact_mod_cast (f.natCard_isNilpotent_mul_prod_natCard_GL hfs hf).trans (mul_comm _ _)

end RingHom

namespace TauCeti

/-- **Every finite ring.** For a finite ring `A` there are finite fields `Kᵢ` and positive sizes
`nᵢ` with `#Nil(A) / #Aˣ = ∏ᵢ #Kᵢ ^ (nᵢ (nᵢ - 1)) / #GL_{nᵢ}(Kᵢ)`. -/
theorem exists_natCard_isNilpotent_div_natCard_units_eq_prod (A : Type u) [Ring A] [Finite A] :
    ∃ (r : ℕ) (K : Fin r → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i))
      (n : Fin r → ℕ), (∀ i, NeZero (n i)) ∧
      (Nat.card {a : A // IsNilpotent a} : ℚ) / Nat.card Aˣ =
        ∏ i, (Nat.card (K i) : ℚ) ^ (n i * (n i - 1)) / Nat.card (GL (Fin (n i)) (K i)) := by
  have : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨r, K, hK, hKf, n, hn, ⟨e⟩⟩ := exists_ringEquiv_quotient_jacobson_pi_matrix_field A
  let f := e.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson A))
  -- The kernel of `f` is the Jacobson radical, which is a nilpotent ideal of the Artinian ring `A`.
  have hf (x : A) (hx : x ∈ RingHom.ker f) : IsNilpotent x := by
    rw [RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker] at hx
    exact (IsLeftTNilpotent.of_isNilpotent (IsArtinianRing.isNilpotent_jacobson A)).isNilpotent hx
  exact ⟨r, K, hK, hKf, n, hn, f.natCard_isNilpotent_div_natCard_units
    (e.surjective.comp Ideal.Quotient.mk_surjective) hf⟩

end TauCeti
