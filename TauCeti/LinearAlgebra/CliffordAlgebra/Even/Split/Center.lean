/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.BaseChange
public import TauCeti.RepresentationTheory.Spin.Polarization.CliffordAction
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Ring.Semiconj
import TauCeti.Algebra.Algebra.Prod
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.HyperbolicPair
import TauCeti.LinearAlgebra.CliffordAlgebra.LowRank.Two
import TauCeti.RepresentationTheory.Spin.Structure

/-!
# The centre of the even Clifford algebra of the split even form

Let `R` be a commutative ring and `q = TauCeti.splitEvenForm R n` the standard split form
`(φ, x) ↦ φ x` of rank `2n` on `(Rⁿ)* × Rⁿ`. The vectors `eᵢ = (0, δᵢ)` and `fᵢ = (δᵢ*, 0)` form
`n` mutually orthogonal hyperbolic pairs, so in the Clifford algebra the elements `wᵢ = eᵢ fᵢ` are
commuting idempotents with `fᵢ eᵢ = 1 - wᵢ`. Conrad's idempotent is
`z = ½ (1 - ∏ᵢ (1 - 2 wᵢ))`, whose expansion `Σ wᵢ - 2 Σ wᵢ wⱼ + 4 Σ wᵢ wⱼ wₖ - ⋯` has integer
coefficients. This file builds `z` without dividing by `2`, adjoining one pair at a time by
`z ↦ z (1 - wᵢ) + (1 - z) wᵢ`, and computes the centre of the even Clifford algebra
`C₀(q) = CliffordAlgebra.even q` from it. No hypothesis on `2` is used.

The element `z` is idempotent, lies in `C₀(q)`, and every vector exchanges `z` and `1 - z`:
`v z = (1 - z) v`. So `z` commutes with every product of two vectors and is central in `C₀(q)`.
Conversely, for `n ≥ 1` every central element of `C₀(q)` is `a (1 - z) + b z`, with unique
`a, b : R`, so the centre is `R × R`. This is the split case of Conrad's Proposition C.2.2, and
Remark C.2.3 there gives `z`. In rank two (`n = 1`) the centre is all of `C₀(q)`.

For the converse let `x` be central in `C₀(q)` and `u = e₀ + f₀`, so that `u² = 1`. Moving `x`
past the even elements `u v` and `v u` gives `v x = (u x u) v` and `v (u x u) = x v` for every
vector `v`, so `x (1 - z) + (u x u) z` commutes with every vector and is central in `C(q)`. The
centre of `C(q)` is `R` over every commutative ring
(`TauCeti.center_cliffordAlgebra_eq_bot_of_line_eq_bot`, through the faithful Fock action of `C(q)`
on `⋀ Rⁿ`, `TauCeti.spinAction` for `TauCeti.splitEvenPolarization`). So that element is a scalar
`a`, and `x (1 - z) = a (1 - z)`; exchanging the roles of `x` and `u x u` gives `x z = b z`. The
coefficients are unique. Since `z` kills the vacuum `1 ∈ ⋀ Rⁿ` and `1 - z` fixes it,
`a (1 - z) + b z` acts on the vacuum by `a`, which recovers the coefficient of `1 - z` only.
Conjugation by `u = e₀ + f₀` exchanges `z` and `1 - z`, so it carries `b z` to `b (1 - z)`, whose
action on the vacuum then recovers `b`.

An isometry of `q` that swaps one pair `eⱼ ↔ fⱼ` and fixes the others sends `z` to `1 - z`, so it
exchanges the two factors `R (1 - z)` and `R z` of the centre; for `n = 1`, where `q = xy`, this is
the swap of the two coordinates, which over `𝔽₂` has determinant `1`. Along every algebra `R → S`
the base change map of even Clifford algebras sends `z` to `z`.

## Main definitions

* `TauCeti.splitEvenCentralIdempotent`: the idempotent `z ∈ C₀(q)`.
* `TauCeti.splitEvenProdEquivCenterEven`: for `n ≥ 1`, the `R`-algebra isomorphism from `R × R` onto
  the centre of `C₀(q)`, `(a, b) ↦ a (1 - z) + b z`, evaluated by
  `TauCeti.coe_splitEvenProdEquivCenterEven_apply`.

## Main results

* `TauCeti.isIdempotentElem_splitEvenCentralIdempotent`: `z` is idempotent, and
  `TauCeti.isIdempotentElem_coe_splitEvenCentralIdempotent`: so is its image in `C(q)`.
* `TauCeti.ι_mul_splitEvenCentralIdempotent`: `v z = (1 - z) v` for every vector `v`, and
  `TauCeti.ι_mul_one_sub_splitEvenCentralIdempotent`: `v (1 - z) = z v`.
* `TauCeti.commute_splitEvenCentralIdempotent_of_mem_evenOdd_zero`: `z` commutes with every even
  element, and `TauCeti.semiconjBy_splitEvenCentralIdempotent_of_mem_evenOdd_one`:
  `y z = (1 - z) y` for every odd element `y`.
* `TauCeti.splitEvenCentralIdempotent_mem_center`: `z` is central in `C₀(q)`.
* `TauCeti.spinAction_splitEvenCentralIdempotent_one`,
  `TauCeti.spinAction_one_sub_splitEvenCentralIdempotent_one`: `z` kills the vacuum `1 ∈ ⋀ Rⁿ` of
  the Fock module and `1 - z` fixes it.
* `TauCeti.mem_center_even_splitEvenForm_iff`: the centre of `C₀(q)` is `R (1 - z) + R z`.
* `AlgHom.map_splitEvenCentralIdempotent_of_swap`: an algebra endomorphism of `C(q)` exchanging
  the idempotents `eⱼ fⱼ`, `fⱼ eⱼ` of one pair and fixing those of the others sends `z` to `1 - z`;
  for instance the map induced by an isometry swapping `eⱼ` and `fⱼ` and fixing the others.
* `TauCeti.splitEvenEvenBaseChange_splitEvenCentralIdempotent`: `z` is compatible with base change.
* `TauCeti.coe_splitEvenCentralIdempotent_one`, `TauCeti.one_sub_coe_splitEvenCentralIdempotent_one`
  and `TauCeti.center_even_splitEvenForm_one_eq_top`: for `q = xy` the two idempotents are `e f` and
  `f e`, and `C₀(q)` is its own centre.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: Proposition C.2.2 (p. 309) and
  Remark C.2.3 (pp. 310–311).
-/

public section

open CliffordAlgebra QuadraticMap

namespace TauCeti

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The coordinate vector `eᵢ = (0, δᵢ)` of the first isotropic summand. -/
private noncomputable abbrev vecE (i : Fin n) : SplitEvenSpace R n := (0, Pi.single i 1)

/-- The dual coordinate vector `fᵢ = (δᵢ*, 0)` of the second isotropic summand. -/
private noncomputable abbrev vecF (i : Fin n) : SplitEvenSpace R n := (LinearMap.proj i, 0)

/-- The parity idempotent of the pairs listed in `l`: `0` for the empty list, and
`z fᵢ eᵢ + (1 - z) eᵢ fᵢ` after adjoining `i` to a list whose parity idempotent is `z`. Over
`ℤ[1/2]` it is `½ (1 - ∏_{i ∈ l} (1 - 2 eᵢ fᵢ))`. -/
private noncomputable def parity : List (Fin n) → even (splitEvenForm R n)
  | [] => 0
  | i :: l => parity l * (even.ι _).bilin (vecF R n i) (vecE R n i) +
      (1 - parity l) * (even.ι _).bilin (vecE R n i) (vecF R n i)

/-- **The central idempotent of the split even Clifford algebra.** For the hyperbolic pairs
`eᵢ = (0, δᵢ)`, `fᵢ = (δᵢ*, 0)` of `TauCeti.splitEvenForm R n` it is Conrad's
`z = ½ (1 - ∏ᵢ (1 - 2 eᵢ fᵢ))`, built without dividing by `2`: starting from `0`, each pair is
adjoined by `z ↦ z fᵢ eᵢ + (1 - z) eᵢ fᵢ`, which over `ℤ` gives the expansion
`Σ eᵢ fᵢ - 2 Σ_{i < j} eᵢ fᵢ eⱼ fⱼ + ⋯`. It is an idempotent of the even Clifford algebra, central
there (`TauCeti.splitEvenCentralIdempotent_mem_center`), exchanged with `1 - z` by every vector
(`TauCeti.ι_mul_splitEvenCentralIdempotent`), and it kills the vacuum of the Fock module `⋀ Rⁿ`
(`TauCeti.spinAction_splitEvenCentralIdempotent_one`).
For `n = 1` it is `e₀ f₀`; for `n = 0` it is `0`. -/
noncomputable def splitEvenCentralIdempotent : even (splitEvenForm R n) :=
  parity R n (List.finRange n)

variable {R n}

local notation "q" => splitEvenForm R n

variable (R) in
/-- The idempotent `eᵢ fᵢ` of the pair `i` in the Clifford algebra. -/
private noncomputable abbrev cEF (i : Fin n) : CliffordAlgebra (splitEvenForm R n) :=
  ι _ (vecE R n i) * ι _ (vecF R n i)

variable (R) in
/-- The complementary idempotent `fᵢ eᵢ = 1 - eᵢ fᵢ` of the pair `i`. -/
private noncomputable abbrev cFE (i : Fin n) : CliffordAlgebra (splitEvenForm R n) :=
  ι _ (vecF R n i) * ι _ (vecE R n i)

/-- The vector `δᵢ*` of `TauCeti.splitEvenDualBasis` is `vecF R n i = (δᵢ*, 0)`. -/
private theorem splitEvenDualBasis_inl_eq_vecF (i : Fin n) :
    splitEvenDualBasis R n (.inl i) = vecF R n i :=
  Prod.ext (LinearMap.ext fun y ↦ by simp) (by simp)

private theorem coe_parity_nil : ((parity R n [] : even q) : CliffordAlgebra q) = 0 := rfl

private theorem coe_parity_cons (i : Fin n) (l : List (Fin n)) :
    ((parity R n (i :: l) : even q) : CliffordAlgebra q) =
      (parity R n l : CliffordAlgebra q) * cFE R i +
        (1 - (parity R n l : CliffordAlgebra q)) * cEF R i := by
  simp only [parity, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub,
    Subalgebra.coe_one, coe_even_ι_bilin]

/-- `eᵢ fᵢ + fᵢ eᵢ = 1`. -/
private theorem cEF_add_cFE (i : Fin n) : (cEF R i : CliffordAlgebra q) + cFE R i = 1 :=
  ι_mul_ι_add_swap_of_polar_eq_one ((isHyperbolicFamily_splitEvenForm R n).polar_left_right i)

private theorem one_sub_cEF (i : Fin n) : 1 - (cEF R i : CliffordAlgebra q) = cFE R i := by
  rw [← cEF_add_cFE i, add_sub_cancel_left]

/-- The complement of `z fᵢ eᵢ + (1 - z) eᵢ fᵢ` is `z eᵢ fᵢ + (1 - z) fᵢ eᵢ`. -/
private theorem one_sub_parity_cons (i : Fin n) (l : List (Fin n)) :
    1 - ((parity R n (i :: l) : even q) : CliffordAlgebra q) =
      (parity R n l : CliffordAlgebra q) * cEF R i +
        (1 - (parity R n l : CliffordAlgebra q)) * cFE R i := by
  rw [coe_parity_cons, ← one_sub_cEF i]
  noncomm_ring

/-- `1 - fᵢ eᵢ = eᵢ fᵢ`. -/
private theorem one_sub_cFE (i : Fin n) : 1 - (cFE R i : CliffordAlgebra q) = cEF R i := by
  rw [← one_sub_cEF i, sub_sub_cancel]

/-- An element commuting with `eᵢ fᵢ` commutes with `fᵢ eᵢ = 1 - eᵢ fᵢ`. -/
private theorem commute_cFE_of_commute_cEF {g : CliffordAlgebra q} {i : Fin n}
    (h : Commute g (cEF R i)) : Commute g (cFE R i) := by
  rw [← one_sub_cEF]
  exact (Commute.one_right g).sub_right h

/-- An algebra endomorphism sends `fᵢ eᵢ = 1 - eᵢ fᵢ` to `1` minus the image of `eᵢ fᵢ`. -/
private theorem map_cFE (φ : CliffordAlgebra q →ₐ[R] CliffordAlgebra q) (i : Fin n) :
    φ (cFE R i) = 1 - φ (cEF R i) := by
  rw [← one_sub_cEF, map_sub, map_one]

/-- An element commuting with the idempotent `eᵢ fᵢ` of every pair in `l` commutes with the
parity element of `l`. -/
private theorem commute_parity_of_forall {g : CliffordAlgebra q} {l : List (Fin n)}
    (h : ∀ i ∈ l, Commute g (cEF R i)) : Commute g (parity R n l : CliffordAlgebra q) := by
  induction l with
  | nil => rw [coe_parity_nil]; exact Commute.zero_right g
  | cons i l ih =>
    have ih' := ih fun k hk ↦ h k (List.mem_cons_of_mem i hk)
    have hi := h i List.mem_cons_self
    rw [coe_parity_cons]
    exact (ih'.mul_right (commute_cFE_of_commute_cEF hi)).add_right
      (((Commute.one_right g).sub_right ih').mul_right hi)

/-- An element that swaps `eⱼ fⱼ` into `fⱼ eⱼ` and commutes with `eᵢ fᵢ` for every other pair
semiconjugates the parity element of a duplicate-free list containing `j` to its complement. -/
private theorem semiconjBy_parity {g : CliffordAlgebra q} {j : Fin n}
    (hj : SemiconjBy g (cEF R j) (cFE R j)) (h : ∀ i ≠ j, Commute g (cEF R i))
    {l : List (Fin n)} (hl : l.Nodup) (hjl : j ∈ l) :
    SemiconjBy g (parity R n l : CliffordAlgebra q) (1 - parity R n l) := by
  have hj' : SemiconjBy g (cFE R j) (cEF R j) := by
    simpa only [one_sub_cEF, one_sub_cFE] using (SemiconjBy.one_right g).sub_right hj
  induction l with
  | nil => simp at hjl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [one_sub_parity_cons, coe_parity_cons]
    rcases List.mem_cons.1 hjl with rfl | hjl
    · have hc : Commute g (parity R n l : CliffordAlgebra q) :=
        commute_parity_of_forall fun k hk ↦ h k (ne_of_mem_of_not_mem hk hl.1)
      exact (SemiconjBy.mul_right hc hj').add_right
        (SemiconjBy.mul_right ((Commute.one_right g).sub_right hc) hj)
    · have hij : i ≠ j := fun h ↦ hl.1 (h ▸ hjl)
      have ih' := ih hl.2 hjl
      have ih'' : SemiconjBy g (1 - (parity R n l : CliffordAlgebra q)) (parity R n l) := by
        simpa only [sub_sub_cancel] using SemiconjBy.sub_right (Commute.one_right g) ih'
      rw [add_comm ((parity R n l : CliffordAlgebra q) * cEF R i)]
      exact (SemiconjBy.mul_right ih' (commute_cFE_of_commute_cEF (h i hij))).add_right
        (SemiconjBy.mul_right ih'' (h i hij))

/-! ### The generators against the idempotents -/

/-- `eⱼ` commutes with the idempotents of every other pair. -/
private theorem commute_ι_vecE_cEF {i j : Fin n} (hij : i ≠ j) :
    Commute (ι q (vecE R n j)) (cEF R i) :=
  have h := isHyperbolicFamily_splitEvenForm R n
  (commute_ι_mul_ι_ι_of_isOrtho (isOrtho_polarBilin.mp (h.polar_left_left hij))
    (isOrtho_polarBilin.mp (h.polar_right_left_of_ne hij))).symm

/-- `fⱼ` commutes with the idempotents of every other pair. -/
private theorem commute_ι_vecF_cEF {i j : Fin n} (hij : i ≠ j) :
    Commute (ι q (vecF R n j)) (cEF R i) :=
  have h := isHyperbolicFamily_splitEvenForm R n
  (commute_ι_mul_ι_ι_of_isOrtho (isOrtho_polarBilin.mp (h.polar_left_right_of_ne hij))
    (isOrtho_polarBilin.mp (h.polar_right_right hij))).symm

/-- In the basis `TauCeti.splitEvenDualBasis`, the idempotent `ι δᵢ* ι δᵢ` of the pair `i` commutes
with the vector `ι δⱼ` of every other pair `j`. -/
theorem commute_ι_mul_ι_splitEvenDualBasis_inr_of_ne {i j : Fin n} (hij : i ≠ j) :
    Commute (ι q (splitEvenDualBasis R n (.inl i)) * ι q (splitEvenDualBasis R n (.inr i)))
      (ι q (splitEvenDualBasis R n (.inr j))) := by
  rw [splitEvenDualBasis_inl_eq_vecF, splitEvenDualBasis_inr, splitEvenDualBasis_inr]
  exact (commute_cFE_of_commute_cEF (commute_ι_vecE_cEF hij)).symm

/-- `eⱼ (eⱼ fⱼ) = 0 = (fⱼ eⱼ) eⱼ`. -/
private theorem semiconjBy_ι_vecE_cEF (j : Fin n) :
    SemiconjBy (ι q (vecE R n j)) (cEF R j) (cFE R j) := by
  rw [SemiconjBy, cEF, cFE, ← mul_assoc, mul_assoc _ _ (ι q (vecE R n j)), ι_sq_scalar,
    (isHyperbolicFamily_splitEvenForm R n).left_isotropic, map_zero, zero_mul, mul_zero]

/-- `fⱼ (eⱼ fⱼ) = (fⱼ eⱼ) fⱼ`. -/
private theorem semiconjBy_ι_vecF_cEF (j : Fin n) :
    SemiconjBy (ι q (vecF R n j)) (cEF R j) (cFE R j) :=
  (mul_assoc _ _ _).symm

/-! ### Idempotence -/

private theorem isIdempotentElem_cEF (i : Fin n) : IsIdempotentElem (cEF R i) :=
  isIdempotentElem_ι_mul_ι ((isHyperbolicFamily_splitEvenForm R n).polar_left_right i)
    (by rw [(isHyperbolicFamily_splitEvenForm R n).left_isotropic, zero_mul])

private theorem isIdempotentElem_cFE (i : Fin n) : IsIdempotentElem (cFE R i) := by
  rw [← one_sub_cEF]
  exact (isIdempotentElem_cEF i).one_sub

private theorem cEF_mul_cFE (i : Fin n) : cEF R i * cFE R i = 0 := by
  rw [← one_sub_cEF]
  exact (isIdempotentElem_cEF i).mul_one_sub_self

private theorem cFE_mul_cEF (i : Fin n) : cFE R i * cEF R i = 0 := by
  rw [← one_sub_cEF]
  exact (isIdempotentElem_cEF i).one_sub_mul_self

/-- The idempotents `eᵢ fᵢ` of all pairs commute with each other. -/
private theorem commute_cEF_cEF (i k : Fin n) : Commute (cEF R i) (cEF R k) := by
  rcases eq_or_ne k i with rfl | hki
  · exact Commute.refl _
  · exact (commute_ι_vecE_cEF hki).mul_left (commute_ι_vecF_cEF hki)

/-- Every parity element commutes with the idempotents of every pair. -/
private theorem commute_parity_cEF (i : Fin n) (l : List (Fin n)) :
    Commute (parity R n l : CliffordAlgebra q) (cEF R i) :=
  (commute_parity_of_forall fun k _ ↦ commute_cEF_cEF i k).symm

private theorem commute_parity_cFE (i : Fin n) (l : List (Fin n)) :
    Commute (parity R n l : CliffordAlgebra q) (cFE R i) :=
  commute_cFE_of_commute_cEF (commute_parity_cEF i l)

/-- Every parity element is idempotent. -/
private theorem isIdempotentElem_parity (l : List (Fin n)) :
    IsIdempotentElem (parity R n l : CliffordAlgebra q) := by
  induction l with
  | nil => rw [coe_parity_nil]; exact IsIdempotentElem.zero
  | cons i l hz =>
    have hEF := commute_parity_cEF (R := R) i l
    have hFE := commute_parity_cFE (R := R) i l
    have hFE' : Commute (1 - (parity R n l : CliffordAlgebra q)) (cFE R i) :=
      (Commute.one_left _).sub_left hFE
    have hEF' : Commute (1 - (parity R n l : CliffordAlgebra q)) (cEF R i) :=
      (Commute.one_left _).sub_left hEF
    have h₁ : (parity R n l : CliffordAlgebra q) * cFE R i *
        ((1 - (parity R n l : CliffordAlgebra q)) * cEF R i) = 0 := by
      rw [hFE'.symm.mul_mul_mul_comm, cFE_mul_cEF, mul_zero]
    have h₂ : (1 - (parity R n l : CliffordAlgebra q)) * cEF R i *
        ((parity R n l : CliffordAlgebra q) * cFE R i) = 0 := by
      rw [hEF.symm.mul_mul_mul_comm, cEF_mul_cFE, mul_zero]
    rw [coe_parity_cons]
    exact (hz.mul_of_commute hFE (isIdempotentElem_cFE i)).add
      (hz.one_sub.mul_of_commute hEF' (isIdempotentElem_cEF i)) (by rw [h₁, h₂, add_zero])

/-! ### The central idempotent -/

private theorem coe_splitEvenCentralIdempotent :
    ((splitEvenCentralIdempotent R n : even q) : CliffordAlgebra q) =
      parity R n (List.finRange n) :=
  rfl

/-- `z` is idempotent as an element of `C(q)`. -/
theorem isIdempotentElem_coe_splitEvenCentralIdempotent :
    IsIdempotentElem (splitEvenCentralIdempotent R n : CliffordAlgebra q) :=
  isIdempotentElem_parity (List.finRange n)

/-- The central idempotent of the split even Clifford algebra is idempotent. -/
theorem isIdempotentElem_splitEvenCentralIdempotent :
    IsIdempotentElem (splitEvenCentralIdempotent R n) :=
  Subtype.ext isIdempotentElem_coe_splitEvenCentralIdempotent

/-- Right multiplication by `1 - z` extracts the first summand of `X (1 - z) + Y z`. -/
private theorem add_mul_one_sub_splitEvenCentralIdempotent (X Y : CliffordAlgebra q) :
    (X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
        Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q)) *
      (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) =
      X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) := by
  have hz := isIdempotentElem_coe_splitEvenCentralIdempotent (R := R) (n := n)
  rw [add_mul, mul_assoc, mul_assoc, hz.one_sub.eq, hz.mul_one_sub_self, mul_zero, add_zero]

/-- Right multiplication by `z` extracts the second summand of `X (1 - z) + Y z`. -/
private theorem add_mul_splitEvenCentralIdempotent (X Y : CliffordAlgebra q) :
    (X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
        Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q)) *
      (splitEvenCentralIdempotent R n : CliffordAlgebra q) =
      Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
  have hz := isIdempotentElem_coe_splitEvenCentralIdempotent (R := R) (n := n)
  rw [add_mul, mul_assoc, mul_assoc, hz.one_sub_mul_self, hz.eq, mul_zero, zero_add]

/-- The coercion of `a (1 - z) + b z` from `C₀(q)` to `C(q)`. -/
private theorem coe_smul_one_sub_add_smul (a b : R) :
    ((a • (1 - splitEvenCentralIdempotent R n) + b • splitEvenCentralIdempotent R n : even q) :
        CliffordAlgebra q) =
      a • (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
        b • (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
  simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_one]

/-- **Vectors exchange the two central idempotents**: `v z = (1 - z) v` for every vector `v`. -/
theorem ι_mul_splitEvenCentralIdempotent (v : SplitEvenSpace R n) :
    ι q v * (splitEvenCentralIdempotent R n : CliffordAlgebra q) =
      (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) * ι q v := by
  have hproj (i : Fin n) : (Pi.basisFun R (Fin n)).coord i = LinearMap.proj i :=
    LinearMap.ext fun x ↦ by simp [Module.Basis.coord_apply]
  have hj (j : Fin n) : j ∈ List.finRange n := List.mem_finRange j
  have key := (splitEvenDualBasis R n).ext
    (f₁ := (LinearMap.mulRight R (splitEvenCentralIdempotent R n : CliffordAlgebra q)).comp
      (ι q))
    (f₂ := (LinearMap.mulLeft R (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q))).comp
      (ι q)) ?_
  · exact LinearMap.congr_fun key v
  rintro (j | j)
  · simp only [splitEvenDualBasis_inl, hproj, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, coe_splitEvenCentralIdempotent]
    exact semiconjBy_parity (semiconjBy_ι_vecF_cEF j) (fun i hij ↦ commute_ι_vecF_cEF hij)
      (List.nodup_finRange n) (hj j)
  · simp only [splitEvenDualBasis_inr, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, coe_splitEvenCentralIdempotent]
    exact semiconjBy_parity (semiconjBy_ι_vecE_cEF j) (fun i hij ↦ commute_ι_vecE_cEF hij)
      (List.nodup_finRange n) (hj j)

/-- The complement `1 - z` is exchanged with `z` by every vector: `v (1 - z) = z v`. -/
theorem ι_mul_one_sub_splitEvenCentralIdempotent (v : SplitEvenSpace R n) :
    SemiconjBy (ι q v) (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q))
      (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
  simpa only [sub_sub_cancel] using
    SemiconjBy.sub_right (Commute.one_right (ι q v)) (ι_mul_splitEvenCentralIdempotent v)

/-- Every even element commutes with `z`. -/
theorem commute_splitEvenCentralIdempotent_of_mem_evenOdd_zero {y : CliffordAlgebra q}
    (hy : y ∈ evenOdd q 0) : Commute y (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
  induction y, hy using even_induction with
  | algebraMap r => exact Algebra.commute_algebraMap_left r _
  | add x y _ _ hx hy => exact hx.add_left hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    exact (SemiconjBy.mul_left (ι_mul_one_sub_splitEvenCentralIdempotent m₁)
      (ι_mul_splitEvenCentralIdempotent m₂)).mul_left hx

/-- Every odd element exchanges `z` with its complement: `y z = (1 - z) y`. -/
theorem semiconjBy_splitEvenCentralIdempotent_of_mem_evenOdd_one {y : CliffordAlgebra q}
    (hy : y ∈ evenOdd q 1) :
    SemiconjBy y (splitEvenCentralIdempotent R n : CliffordAlgebra q)
      (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) := by
  induction y, hy using odd_induction with
  | ι v => exact ι_mul_splitEvenCentralIdempotent v
  | add x y _ _ hx hy => exact hx.add_left hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    exact (SemiconjBy.mul_left (ι_mul_splitEvenCentralIdempotent m₁)
      (ι_mul_one_sub_splitEvenCentralIdempotent m₂)).mul_left hx

/-- **The idempotent `z` is central in the even Clifford algebra.** -/
theorem splitEvenCentralIdempotent_mem_center :
    splitEvenCentralIdempotent R n ∈ Subalgebra.center R (even q) := by
  rw [Subalgebra.mem_center_iff]
  rintro ⟨y, hy⟩
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hy
  exact Subtype.ext (commute_splitEvenCentralIdempotent_of_mem_evenOdd_zero hy).eq

/-! ### The Fock action on the vacuum -/

private theorem vecF_mem_W' (i : Fin n) : vecF R n i ∈ (splitEvenPolarization R n).W' := by
  rw [splitEvenPolarization_W']
  simp [Submodule.mem_prod]

/-- `eᵢ fᵢ` kills the vacuum `1 ∈ ⋀W`: the contraction by `fᵢ` already does. -/
private theorem spinAction_cEF_one (i : Fin n) :
    spinAction q (splitEvenPolarization R n) (cEF R i) 1 = 0 := by
  have hf : vecF R n i =
      ((⟨vecF R n i, vecF_mem_W' i⟩ : (splitEvenPolarization R n).W') : SplitEvenSpace R n) := rfl
  rw [cEF, map_mul, mul_apply_eq_comp, hf, spinAction_ι_contract]
  simp

/-- `fᵢ eᵢ = 1 - eᵢ fᵢ` fixes the vacuum `1 ∈ ⋀W`. -/
private theorem spinAction_cFE_one (i : Fin n) :
    spinAction q (splitEvenPolarization R n) (cFE R i) 1 = 1 := by
  rw [← one_sub_cEF]
  simp only [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, spinAction_cEF_one, sub_zero]

/-- In the basis `TauCeti.splitEvenDualBasis`, the idempotent `ι δᵢ* ι δᵢ` fixes the vacuum
`1 ∈ ⋀W` of the Fock module. -/
theorem spinAction_ι_mul_ι_splitEvenDualBasis_one (i : Fin n) :
    spinAction q (splitEvenPolarization R n)
      (ι q (splitEvenDualBasis R n (.inl i)) * ι q (splitEvenDualBasis R n (.inr i))) 1 = 1 := by
  rw [splitEvenDualBasis_inl_eq_vecF, splitEvenDualBasis_inr]
  exact spinAction_cFE_one i

/-- The parity element kills the vacuum. -/
private theorem spinAction_parity_one (l : List (Fin n)) :
    spinAction q (splitEvenPolarization R n) (parity R n l) 1 = 0 := by
  induction l with
  | nil => simp only [coe_parity_nil, map_zero, LinearMap.zero_apply]
  | cons i l ih =>
    rw [coe_parity_cons]
    simp only [map_add, map_mul _ _ (cFE R i), map_mul _ _ (cEF R i), LinearMap.add_apply,
      mul_apply_eq_comp, spinAction_cFE_one, spinAction_cEF_one, ih, map_zero, add_zero]

/-- **`z` kills the vacuum** `1 ∈ ⋀ Rⁿ` of the Fock module of the split polarization. -/
@[simp]
theorem spinAction_splitEvenCentralIdempotent_one :
    spinAction q (splitEvenPolarization R n)
      (splitEvenCentralIdempotent R n : CliffordAlgebra q) 1 = 0 :=
  spinAction_parity_one _

/-- **`1 - z` fixes the vacuum** `1 ∈ ⋀ Rⁿ` of the Fock module of the split polarization. -/
theorem spinAction_one_sub_splitEvenCentralIdempotent_one :
    spinAction q (splitEvenPolarization R n)
      (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) 1 = 1 := by
  simp

/-- An element of `C(q)` commuting with every vector is a scalar. -/
private theorem exists_eq_algebraMap_of_forall_commute {X : CliffordAlgebra q}
    (hX : ∀ v, Commute (ι q v) X) : ∃ a : R, X = algebraMap R _ a := by
  have hc (y : CliffordAlgebra q) : Commute X y :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute
      (by rw [CliffordAlgebra.adjoin_range_ι]; trivial) (by rintro _ ⟨v, rfl⟩; exact (hX v).symm)
  have hX' : X ∈ Subalgebra.center R (CliffordAlgebra q) :=
    Subalgebra.mem_center_iff.2 fun y ↦ (hc y).eq.symm
  rw [center_cliffordAlgebra_eq_bot_of_line_eq_bot _ (splitEvenPolarization_line R n),
    Algebra.mem_bot] at hX'
  obtain ⟨a, rfl⟩ := hX'
  exact ⟨a, rfl⟩

/-- `a (1 - z) = 0` forces `a = 0`: apply the Fock action to the vacuum. -/
private theorem eq_zero_of_smul_one_sub_eq_zero {a : R}
    (h : a • (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) = 0) : a = 0 := by
  have := congrArg (fun x ↦ spinAction q (splitEvenPolarization R n) x 1) h
  simp only [map_smul, LinearMap.smul_apply, spinAction_one_sub_splitEvenCentralIdempotent_one,
    map_zero, LinearMap.zero_apply] at this
  rwa [Algebra.smul_def, mul_one, ExteriorAlgebra.algebraMap_eq_zero_iff] at this

/-! ### The centre -/

/-- The key step: if `X` and `Y` are exchanged by every vector, `X (1 - z) + Y z` is a scalar. -/
private theorem exists_mul_one_sub_add_mul_eq_algebraMap {X Y : CliffordAlgebra q}
    (hXY : ∀ v, ι q v * X = Y * ι q v) (hYX : ∀ v, ι q v * Y = X * ι q v) :
    ∃ a : R, X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
      Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q) = algebraMap R _ a := by
  refine exists_eq_algebraMap_of_forall_commute fun v ↦ ?_
  calc ι q v * (X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
        Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q))
      = ι q v * X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
          ι q v * Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
        rw [mul_add, mul_assoc, mul_assoc]
    _ = Y * (ι q v * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q))) +
          X * (ι q v * (splitEvenCentralIdempotent R n : CliffordAlgebra q)) := by
        rw [hXY, hYX, mul_assoc, mul_assoc]
    _ = Y * ((splitEvenCentralIdempotent R n : CliffordAlgebra q) * ι q v) +
          X * ((1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) * ι q v) := by
        rw [(ι_mul_one_sub_splitEvenCentralIdempotent v).eq, ι_mul_splitEvenCentralIdempotent]
    _ = (X * (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
          Y * (splitEvenCentralIdempotent R n : CliffordAlgebra q)) * ι q v := by
        rw [add_mul, mul_assoc, mul_assoc, add_comm]

/-- `ι (e₀ + f₀)` squares to `1`. -/
private theorem ι_mul_ι_vecE_add_vecF [NeZero n] :
    ι q (vecE R n 0 + vecF R n 0) * ι q (vecE R n 0 + vecF R n 0) = 1 := by
  rw [ι_sq_scalar, splitEvenForm_apply]
  simp

/-- In rank zero every element of `C(q)` is a scalar, and `z = 0`. -/
private theorem exists_eq_smul_add_smul_of_eq_zero (hn : n = 0) (X : CliffordAlgebra q) :
    ∃ a b : R, X = a • (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
      b • (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
  have hv (v : SplitEvenSpace R n) : v = 0 := by
    subst hn
    exact Subsingleton.elim v 0
  have hl : List.finRange n = [] := by
    subst hn
    exact List.finRange_zero
  obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_forall_commute (X := X)
    fun v ↦ by rw [hv v, map_zero]; exact Commute.zero_left _
  refine ⟨a, 0, ?_⟩
  rw [coe_splitEvenCentralIdempotent, hl, coe_parity_nil, ha, sub_zero, smul_zero, add_zero,
    Algebra.algebraMap_eq_smul_one]

/-- An element of `C(q)` commuting with every even element is `a (1 - z) + b z`. In rank zero
this is the previous lemma; otherwise, conjugating by the unit vector `u = e₀ + f₀`, the elements
`X` and `u X u` are exchanged by every vector, so the key step applies to both. -/
private theorem exists_eq_smul_add_smul_of_commute {X : CliffordAlgebra q}
    (hcomm : ∀ y ∈ evenOdd q 0, Commute y X) : ∃ a b : R,
      X = a • (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) +
        b • (splitEvenCentralIdempotent R n : CliffordAlgebra q) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact exists_eq_smul_add_smul_of_eq_zero hn X
  have : NeZero n := ⟨hn.ne'⟩
  set u := ι q (vecE R n 0 + vecF R n 0)
  have hu : u * u = 1 := ι_mul_ι_vecE_add_vecF
  have hXY : ∀ v, ι q v * X = (u * X * u) * ι q v := fun v ↦
    calc ι q v * X = u * u * ι q v * X := by rw [hu, one_mul]
      _ = u * ((u * ι q v) * X) := by simp only [mul_assoc]
      _ = u * (X * (u * ι q v)) := by rw [(hcomm _ (ι_mul_ι_mem_evenOdd_zero q _ _)).eq]
      _ = u * X * u * ι q v := by simp only [mul_assoc]
  have hYX : ∀ v, ι q v * (u * X * u) = X * ι q v := fun v ↦
    calc ι q v * (u * X * u) = (ι q v * u) * X * u := by simp only [mul_assoc]
      _ = X * (ι q v * u) * u := by rw [(hcomm _ (ι_mul_ι_mem_evenOdd_zero q _ _)).eq]
      _ = X * ι q v * (u * u) := by simp only [mul_assoc]
      _ = X * ι q v := by rw [hu, mul_one]
  obtain ⟨a, ha⟩ := exists_mul_one_sub_add_mul_eq_algebraMap hXY hYX
  obtain ⟨b, hb⟩ := exists_mul_one_sub_add_mul_eq_algebraMap hYX hXY
  refine ⟨a, b, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, ← ha, ← hb, add_mul_one_sub_splitEvenCentralIdempotent,
    add_mul_splitEvenCentralIdempotent, ← mul_add, sub_add_cancel, mul_one]

/-- **The centre of the split even Clifford algebra**: over every commutative ring, an element
of `C₀(q)` is central exactly when it is `a (1 - z) + b z` for scalars `a`, `b`. -/
theorem mem_center_even_splitEvenForm_iff {x : even q} :
    x ∈ Subalgebra.center R (even q) ↔ ∃ a b : R,
      x = a • (1 - splitEvenCentralIdempotent R n) + b • splitEvenCentralIdempotent R n := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hcomm : ∀ y ∈ evenOdd q 0, Commute y (x : CliffordAlgebra q) := fun y hy ↦ by
      have hy' : y ∈ even q := by rwa [← Subalgebra.mem_toSubmodule, even_toSubmodule]
      exact congrArg Subtype.val (Subalgebra.mem_center_iff.1 hx ⟨y, hy'⟩)
    obtain ⟨a, b, h⟩ := exists_eq_smul_add_smul_of_commute hcomm
    exact ⟨a, b, Subtype.ext (h.trans (coe_smul_one_sub_add_smul a b).symm)⟩
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.smul_mem _
      (sub_mem (one_mem _) splitEvenCentralIdempotent_mem_center) a)
      (Subalgebra.smul_mem _ splitEvenCentralIdempotent_mem_center b)

variable (R n) in
/-- The `R`-algebra map `R × R → C₀(q)`, `(a, b) ↦ a (1 - z) + b z`, attached by
`AlgHom.prodEquivIsIdempotentElem` to the idempotent `1 - z`. -/
private noncomputable abbrev prodToEven : R × R →ₐ[R] even q :=
  (AlgHom.prodEquivIsIdempotentElem (even q)).symm
    ⟨1 - splitEvenCentralIdempotent R n, isIdempotentElem_splitEvenCentralIdempotent.one_sub⟩

private theorem prodToEven_apply (x : R × R) :
    prodToEven R n x =
      x.1 • (1 - splitEvenCentralIdempotent R n) + x.2 • splitEvenCentralIdempotent R n := by
  rw [prodToEven, AlgHom.prodEquivIsIdempotentElem_symm_apply_apply, sub_sub_cancel,
    Algebra.smul_def, Algebra.smul_def]

private theorem prodToEven_injective [NeZero n] : Function.Injective (prodToEven R n) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  have h' := congrArg Subtype.val ((prodToEven_apply (a, b)).symm.trans h)
  rw [coe_smul_one_sub_add_smul, Subalgebra.coe_zero, Algebra.smul_def, Algebra.smul_def] at h'
  have ha : a • (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) = 0 := by
    rw [Algebra.smul_def, ← add_mul_one_sub_splitEvenCentralIdempotent _ (algebraMap R _ b), h',
      zero_mul]
  have hb : b • (splitEvenCentralIdempotent R n : CliffordAlgebra q) = 0 := by
    rw [Algebra.smul_def, ← add_mul_splitEvenCentralIdempotent (algebraMap R _ a), h', zero_mul]
  -- conjugating `b z = 0` by the unit vector `e₀ + f₀` gives `b (1 - z) = 0`
  set u := ι q (vecE R n 0 + vecF R n 0)
  have hb' : b • (1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q)) = 0 := by
    have := congrArg (fun y ↦ u * y * u) hb
    simp only [mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc] at this
    rwa [ι_mul_splitEvenCentralIdempotent, mul_assoc, ι_mul_ι_vecE_add_vecF, mul_one] at this
  rw [eq_zero_of_smul_one_sub_eq_zero ha, eq_zero_of_smul_one_sub_eq_zero hb', Prod.mk_zero_zero]

variable (R n) in
/-- **The centre of the split even Clifford algebra is `R × R`.** For `n ≥ 1` and over every
commutative ring, `(a, b) ↦ a (1 - z) + b z` is an isomorphism of `R`-algebras from `R × R` onto
the centre of `C₀(q)`, where `z = splitEvenCentralIdempotent R n`. -/
noncomputable def splitEvenProdEquivCenterEven [NeZero n] :
    (R × R) ≃ₐ[R] Subalgebra.center R (even (splitEvenForm R n)) :=
  AlgEquiv.ofBijective ((prodToEven R n).codRestrict _ fun x ↦
      mem_center_even_splitEvenForm_iff.2 ⟨x.1, x.2, prodToEven_apply x⟩)
    ⟨fun x y h ↦ prodToEven_injective (congrArg Subtype.val h), fun z ↦ by
      obtain ⟨a, b, h⟩ := mem_center_even_splitEvenForm_iff.1 z.property
      exact ⟨(a, b), Subtype.ext ((prodToEven_apply (a, b)).trans h.symm)⟩⟩

/-- The isomorphism `R × R ≃ Z(C₀(q))` sends `(a, b)` to `a (1 - z) + b z`. -/
@[simp]
theorem coe_splitEvenProdEquivCenterEven_apply [NeZero n] (x : R × R) :
    (splitEvenProdEquivCenterEven R n x : even q) =
      x.1 • (1 - splitEvenCentralIdempotent R n) + x.2 • splitEvenCentralIdempotent R n := by
  rw [splitEvenProdEquivCenterEven, ← prodToEven_apply]
  exact congrArg Subtype.val (congrFun (AlgEquiv.coe_ofBijective _ _) x)

/-! ### Isometries and base change -/

/-- An algebra endomorphism fixing `eᵢ fᵢ` for every pair in `l` fixes the parity element of
`l`. -/
private theorem map_parity_of_forall (φ : CliffordAlgebra q →ₐ[R] CliffordAlgebra q)
    {l : List (Fin n)} (h : ∀ i ∈ l, φ (cEF R i) = cEF R i) :
    φ (parity R n l : CliffordAlgebra q) = parity R n l := by
  induction l with
  | nil => rw [coe_parity_nil, map_zero]
  | cons i l ih =>
    rw [coe_parity_cons, map_add, map_mul φ _ (cFE R i), map_mul φ _ (cEF R i), map_sub, map_one,
      ih fun k hk ↦ h k (List.mem_cons_of_mem i hk), map_cFE, h i List.mem_cons_self,
      one_sub_cEF]

/-- An algebra endomorphism sending `eⱼ fⱼ` to `fⱼ eⱼ` and fixing `eᵢ fᵢ` for every other pair
sends the parity element of a duplicate-free list containing `j` to its complement. -/
private theorem map_parity_of_swap (φ : CliffordAlgebra q →ₐ[R] CliffordAlgebra q) {j : Fin n}
    (hj : φ (cEF R j) = cFE R j) (h : ∀ i ≠ j, φ (cEF R i) = cEF R i)
    {l : List (Fin n)} (hl : l.Nodup) (hjl : j ∈ l) :
    φ (parity R n l : CliffordAlgebra q) = 1 - parity R n l := by
  induction l with
  | nil => simp at hjl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [one_sub_parity_cons, coe_parity_cons, map_add, map_mul φ _ (cFE R i),
      map_mul φ _ (cEF R i), map_sub, map_one, map_cFE]
    rcases List.mem_cons.1 hjl with rfl | hjl
    · rw [map_parity_of_forall φ fun k hk ↦ h k (ne_of_mem_of_not_mem hk hl.1), hj,
        one_sub_cFE]
    · have hij : i ≠ j := fun h ↦ hl.1 (h ▸ hjl)
      rw [ih hl.2 hjl, h i hij, one_sub_cEF, sub_sub_cancel, add_comm]

/-- **An algebra endomorphism exchanging the idempotents of one hyperbolic pair exchanges the two
central idempotents.** Write `eᵢ = (0, δᵢ)` and `fᵢ = (δᵢ*, 0)`. If an `R`-algebra endomorphism
`φ` of `C(q)` sends `eⱼ fⱼ` to `fⱼ eⱼ` and fixes `eᵢ fᵢ` for `i ≠ j`, then `φ z = 1 - z`.

This applies to `CliffordAlgebra.map f` for an isometry `f` of `q` that swaps `eⱼ` and `fⱼ` and
fixes `eᵢ` and `fᵢ` for `i ≠ j`. For `n = 1`, where `q = xy`, such an `f` is the swap of the two
coordinates, so over every ring the swap exchanges the two idempotents `z` and `1 - z` of the centre
of `C₀(q)`, and with them its two factors, also over `𝔽₂`, where it has determinant `1`. -/
theorem _root_.AlgHom.map_splitEvenCentralIdempotent_of_swap
    (φ : CliffordAlgebra q →ₐ[R] CliffordAlgebra q) {j : Fin n}
    (hj : φ (ι q (0, Pi.single j 1) * ι q (LinearMap.proj j, 0)) =
      ι q (LinearMap.proj j, 0) * ι q (0, Pi.single j 1))
    (hi : ∀ i ≠ j, φ (ι q (0, Pi.single i 1) * ι q (LinearMap.proj i, 0)) =
      ι q (0, Pi.single i 1) * ι q (LinearMap.proj i, 0)) :
    φ (splitEvenCentralIdempotent R n : CliffordAlgebra q) =
      1 - (splitEvenCentralIdempotent R n : CliffordAlgebra q) :=
  map_parity_of_swap φ hj hi (List.nodup_finRange n) (List.mem_finRange j)

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

private theorem splitEvenSpaceBaseChange_vecE (i : Fin n) :
    splitEvenSpaceBaseChange R S n (vecE R n i) = vecE S n i := by
  refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun k ↦ ?_)
  · simp [splitEvenSpaceBaseChange_fst_apply]
  · rw [splitEvenSpaceBaseChange_snd]
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk]

private theorem splitEvenSpaceBaseChange_vecF (i : Fin n) :
    splitEvenSpaceBaseChange R S n (vecF R n i) = vecF S n i := by
  refine Prod.ext ((Pi.basisFun S (Fin n)).ext fun j ↦ ?_) (funext fun k ↦ ?_)
  · rw [Pi.basisFun_apply, splitEvenSpaceBaseChange_fst_single]
    simp [Pi.single_apply, apply_ite (algebraMap R S)]
  · simp

private theorem splitEvenEvenBaseChange_parity (l : List (Fin n)) :
    splitEvenEvenBaseChange R S n (parity R n l) = parity S n l := by
  induction l with
  | nil => simp only [parity, map_zero]
  | cons i l ih =>
    simp only [parity, map_add, map_mul, map_sub, map_one, ih, splitEvenEvenBaseChange_ι,
      splitEvenSpaceBaseChange_vecE, splitEvenSpaceBaseChange_vecF]

/-- **The central idempotent is compatible with base change**: along every algebra `R → S`, the
base change map of even Clifford algebras sends `z` over `R` to `z` over `S`. -/
@[simp]
theorem splitEvenEvenBaseChange_splitEvenCentralIdempotent :
    splitEvenEvenBaseChange R S n (splitEvenCentralIdempotent R n) =
      splitEvenCentralIdempotent S n :=
  splitEvenEvenBaseChange_parity S (List.finRange n)

end BaseChange

/-! ### Rank two -/

section RankTwo

/-- For `n = 1`, where `q = xy`, the central idempotent is `z = e f`, with `e = (0, δ₀)` and
`f = (δ₀*, 0)`. -/
theorem coe_splitEvenCentralIdempotent_one :
    (splitEvenCentralIdempotent R 1 : CliffordAlgebra (splitEvenForm R 1)) =
      ι _ (0, Pi.single 0 1) * ι _ (LinearMap.proj 0, 0) := by
  rw [coe_splitEvenCentralIdempotent, List.finRange_succ, List.finRange_zero, List.map_nil,
    coe_parity_cons, coe_parity_nil, zero_mul, zero_add, sub_zero, one_mul]

/-- For `n = 1` the complementary idempotent is `1 - z = f e`. -/
theorem one_sub_coe_splitEvenCentralIdempotent_one :
    1 - (splitEvenCentralIdempotent R 1 : CliffordAlgebra (splitEvenForm R 1)) =
      ι _ (LinearMap.proj 0, 0) * ι _ (0, Pi.single 0 1) := by
  rw [coe_splitEvenCentralIdempotent_one]
  exact one_sub_cEF 0

/-- **For `n = 1` the even Clifford algebra is its own centre**: `C₀(xy) = Z(C₀(xy)) ≅ R × R`. -/
theorem center_even_splitEvenForm_one_eq_top :
    Subalgebra.center R (even (splitEvenForm R 1)) = ⊤ := by
  have hspan : Submodule.span R {vecE R 1 0, vecF R 1 0} = ⊤ := by
    have hproj : (Pi.basisFun R (Fin 1)).coord 0 = LinearMap.proj 0 :=
      LinearMap.ext fun x ↦ by simp [Module.Basis.coord_apply]
    have hrange : Set.range (splitEvenDualBasis R 1) = {vecE R 1 0, vecF R 1 0} := by
      ext x
      simp only [Set.mem_range, Sum.exists, Fin.exists_fin_one, splitEvenDualBasis_inl,
        splitEvenDualBasis_inr, hproj, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor <;> rintro (rfl | rfl) <;> simp [vecE, vecF]
    rw [← hrange, (splitEvenDualBasis R 1).span_eq]
  have h := isHyperbolicFamily_splitEvenForm R 1
  refine eq_top_iff.2 fun x _ ↦ mem_center_even_splitEvenForm_iff.2 ?_
  obtain ⟨a, b, hx⟩ := exists_eq_smul_add_smul_of_mem_even_of_polar_eq_one hspan
    (h.left_isotropic 0) (h.right_isotropic 0) (h.polar_left_right 0) x.property
  refine ⟨a, b, Subtype.ext ?_⟩
  rw [coe_smul_one_sub_add_smul, one_sub_coe_splitEvenCentralIdempotent_one,
    coe_splitEvenCentralIdempotent_one]
  exact hx.trans (add_comm _ _)

end RankTwo

end TauCeti
