/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer.Complement

/-!
# The Fock operators and the Fischer pairing

On complex or real polynomials in the variables `z a c` (rows `a : I`, columns `c : I'`), the
Fock module of `TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`, this file relates
the operators of the dual pair to degrees and to the real Fischer pairing
`MvPolynomial.fischerRe`, and proves the algebraic steps of Howe's argument.

* The compact matrix units `E a b` (`ε a = ε b`) preserve degrees, and `E b a` is adjoint to
  `E a b`. So `E a b` maps the orthogonal complement of `G` in degree at most `j` into that of
  `N` when `E b a` maps `N` into `G`, and the orthogonal complement of a space containing the
  images of the compact lowering operators and of the `E a a - ν a` consists of `K`-highest
  vectors of weight `ν`.
* The Laplacian `fockRowLower a b` (`ε a ≠ ε b`) lowers degrees by two and is adjoint to
  multiplication by the raising polynomial `fockRowRaise b a`. So it kills every polynomial `P` of
  degree at most `j` orthogonal to a space `G` that contains the polynomials of lower degree and
  is stable under `E b a` at `fockRowLower a b P`.
* Since the compact matrix units act on the Laplacians as on matrix units
  (`TauCeti.fockRowHom_single_mul_fockRowLower_sub`, in `Oscillator/DualPair.lean`), the
  Laplacians of a `K`-highest vector vanish if none of them is a nonzero `K`-highest vector of the
  shifted weight.

The same holds for the columns, with `TauCeti.fockColHom_single_mul_fockColLower_sub`.

## Main results

* `TauCeti.fischerRe_oscRaise_mul_oscLower`, `TauCeti.oscRaise_mul_oscLower_mem_totalDegreeLE`:
  for two variables of the same parity, `R i' L i` is adjoint to `R i L i'`, which preserves
  degrees.
* `TauCeti.fischerRe_fockRowHom_single_of_eq`, `TauCeti.fischerRe_fockRowLower`: adjointness of
  the compact matrix units and of the Laplacians of the rows.
* `TauCeti.fockRowLower_eq_zero_of_mem_orthogonalDegreeLE`: the inductive step of Fischer's
  argument for the rows.
* `TauCeti.mapsTo_fockRowHom_single_orthogonalDegreeLE`,
  `TauCeti.isKHighest_fockRowHom_of_mem_orthogonalDegreeLE`: orthogonal complements and
  `K`-highest vectors.
* `TauCeti.fockRowLower_eq_zero_of_isKHighest`: the Laplacians of a `K`-highest vector vanish if
  none of them is a nonzero `K`-highest vector of the shifted weight.
* `TauCeti.fockColLower_eq_zero_of_mem_orthogonalDegreeLE`,
  `TauCeti.mapsTo_fockColHom_single_orthogonalDegreeLE`,
  `TauCeti.isKHighest_fockColHom_of_mem_orthogonalDegreeLE`,
  `TauCeti.fockColLower_eq_zero_of_isKHighest`: the column versions.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.

## Attribution

Adapted from `New.Fischer.fockLaplacian_eq_zero`, `New.Fischer.isLaplaceHarmonic_of_isKHighest` and
`New.Fischer.mapsTo_perpInDegree` in `src/Lib/DiscreteSeries/Theta/FockDualPair.lean`, and the
private `isKHighest_of_mem_perpInDegree` and `isLaplaceHarmonic_of_mem_perpInDegree` in
`src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0).
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial Finset Matrix

variable {K : Type*} {σ : Type*} {p : σ → Prop} [DecidablePred p]

/-! ### Degrees -/

section CommRing

variable [CommRing K]

/-- The degree bounds for `R i`. -/
theorem oscRaise_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial σ K}
    (hP : P ∈ totalDegreeLE K j) (i : σ) :
    oscRaise K p i P ∈ totalDegreeLE K (j + if p i then 1 else -1) := by
  by_cases hi : p i
  · simpa [hi] using X_mul_mem_totalDegreeLE hP i
  · simpa [hi, sub_eq_add_neg] using neg_mem (pderiv_mem_totalDegreeLE hP i)

/-- The degree bounds for `L i`. -/
theorem oscLower_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial σ K}
    (hP : P ∈ totalDegreeLE K j) (i : σ) :
    oscLower K p i P ∈ totalDegreeLE K (j - if p i then 1 else -1) := by
  by_cases hi : p i
  · simpa [hi] using pderiv_mem_totalDegreeLE hP i
  · simpa [hi, sub_neg_eq_add] using X_mul_mem_totalDegreeLE hP i

/-- For two variables `i`, `i'` of the same parity, `R i L i'` preserves the polynomials of degree
at most `j`. -/
theorem oscRaise_mul_oscLower_mem_totalDegreeLE {i i' : σ} (h : p i ↔ p i') {j : ℤ}
    {P : MvPolynomial σ K} (hP : P ∈ totalDegreeLE K j) :
    (oscRaise K p i * oscLower K p i') P ∈ totalDegreeLE K j := by
  have h' := oscRaise_mem_totalDegreeLE (p := p) (oscLower_mem_totalDegreeLE (p := p) hP i') i
  rw [mul_apply_eq_comp]
  simpa only [h, sub_add_cancel] using h'

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {ε : I → Bool} {ε' : I' → Bool}

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- The Laplacian of the rows lowers the degree by two. -/
theorem fockRowLower_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial (I × I') K}
    (hP : P ∈ totalDegreeLE K j) (a b : I) :
    fockRowLower K ε ε' a b P ∈ totalDegreeLE K (j - 2) := by
  rw [fockRowLower_apply]
  refine sum_mem fun c _ ↦ ?_
  have h := pderiv_mem_totalDegreeLE (pderiv_mem_totalDegreeLE hP (b, c)) (a, c)
  rwa [sub_sub, one_add_one_eq_two] at h

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- Multiplication by the raising polynomial of the rows raises the degree by two. -/
theorem fockRowRaise_mul_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial (I × I') K}
    (hP : P ∈ totalDegreeLE K j) (a b : I) :
    fockRowRaise K ε ε' a b * P ∈ totalDegreeLE K (j + 2) := by
  rw [fockRowRaise_def, sum_mul]
  refine sum_mem fun c _ ↦ ?_
  have h := X_mul_mem_totalDegreeLE (X_mul_mem_totalDegreeLE hP (b, c)) (a, c)
  rwa [← mul_assoc, add_assoc, one_add_one_eq_two] at h

omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- The Laplacian of the columns lowers the degree by two. -/
theorem fockColLower_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial (I × I') K}
    (hP : P ∈ totalDegreeLE K j) (c d : I') :
    fockColLower K ε ε' c d P ∈ totalDegreeLE K (j - 2) := by
  rw [fockColLower_apply]
  refine sum_mem fun a _ ↦ ?_
  have h := pderiv_mem_totalDegreeLE (pderiv_mem_totalDegreeLE hP (a, d)) (a, c)
  rwa [sub_sub, one_add_one_eq_two] at h

omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- Multiplication by the raising polynomial of the columns raises the degree by two. -/
theorem fockColRaise_mul_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial (I × I') K}
    (hP : P ∈ totalDegreeLE K j) (c d : I') :
    fockColRaise K ε ε' c d * P ∈ totalDegreeLE K (j + 2) := by
  rw [fockColRaise_def, sum_mul]
  refine sum_mem fun a _ ↦ ?_
  have h := X_mul_mem_totalDegreeLE (X_mul_mem_totalDegreeLE hP (a, d)) (a, c)
  rwa [← mul_assoc, add_assoc, one_add_one_eq_two] at h

end CommRing

/-! ### The compact matrix units -/

section Field

variable [Field K]

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {ε : I → Bool} {ε' : I' → Bool}

/-- For `ε a = ε b`, `E a b` preserves the polynomials of degree at most `j`. -/
theorem fockRowHom_single_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial (I × I') K}
    (hP : P ∈ totalDegreeLE K j) {a b : I} (hab : ε a = ε b) :
    fockRowHom K ε ε' (single a b 1) P ∈ totalDegreeLE K j := by
  rw [fockRowHom_single, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun c _ ↦
    oscRaise_mul_oscLower_mem_totalDegreeLE (isEvenPair_iff_of_eq hab c) hP) ?_
  split_ifs
  · exact Submodule.smul_mem _ _ hP
  · exact zero_mem _

/-- For `ε' c = ε' d`, `E c d` preserves the polynomials of degree at most `j`. -/
theorem fockColHom_single_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial (I × I') K}
    (hP : P ∈ totalDegreeLE K j) {c d : I'} (hcd : ε' c = ε' d) :
    fockColHom K ε ε' (single c d 1) P ∈ totalDegreeLE K j := by
  rw [fockColHom_single, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun a _ ↦
    oscRaise_mul_oscLower_mem_totalDegreeLE (isEvenPair_iff_of_eq' hcd a) hP) ?_
  split_ifs
  · exact Submodule.smul_mem _ _ hP
  · exact zero_mem _

/-- Let `P` be `K`-highest of weight `ν` for the rows. If no nonzero Laplacian
`fockRowLower a b P` (`ε a ≠ ε b`) is `K`-highest of weight `ν + e a - e b`, then all of them
vanish. -/
theorem fockRowLower_eq_zero_of_isKHighest {α : Type*} [Preorder α] {l : I → α} {ν : I → K}
    {P : MvPolynomial (I × I') K} (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (hzero : ∀ a b, ε a ≠ ε b →
      IsKHighest (fockRowHom K ε ε') ε l (ν + Pi.single a 1 - Pi.single b 1)
        (fockRowLower K ε ε' a b P) → fockRowLower K ε ε' a b P = 0)
    (a b : I) (hab : ε a ≠ ε b) : fockRowLower K ε ε' a b P = 0 := by
  -- The Laplacians form a tensor operator for the compact matrix units, so an extremal nonzero
  -- one, for the order below, would be `K`-highest of the shifted weight.
  obtain ⟨hw, hr⟩ := isKHighest_iff.1 hP
  have hcomm (x z a b : I) (hxz : ε x = ε z) (hab : ε a ≠ ε b) :
      fockRowHom K ε ε' (single x z 1) (fockRowLower K ε ε' a b P) =
        fockRowLower K ε ε' a b (fockRowHom K ε ε' (single x z 1) P) +
          ((if z = a then fockRowLower K ε ε' x b P else 0) -
            if b = x then fockRowLower K ε ε' a z P else 0) := by
    have h := LinearMap.congr_fun (fockRowHom_single_mul_fockRowLower_sub (ε' := ε') hxz hab) P
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp,
      apply_ite (fun f : Module.End K (MvPolynomial (I × I') K) ↦ f P)] at h
    rw [← h]
    abel
  suffices h : ∀ q : I × I, ε q.1 ≠ ε q.2 → fockRowLower K ε ε' q.1 q.2 P = 0 from h (a, b) hab
  intro q
  -- The order `f q' < f q`: `q'` is obtained from `q` by raising `l q.1` or lowering `l q.2`
  -- (weakly in both, strictly in at least one).
  let f : I × I → αᵒᵈ × α := fun q ↦ (OrderDual.toDual (l q.1), l q.2)
  refine (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) f)).induction
    (C := fun q : I × I ↦ ε q.1 ≠ ε q.2 → fockRowLower K ε ε' q.1 q.2 P = 0) q ?_
  rintro ⟨a, b⟩ ih hab
  refine hzero a b hab (isKHighest_iff.2 ⟨fun x ↦ ?_, fun x z hxz hlt ↦ ?_⟩)
  · rw [hcomm x x a b rfl hab, hw x, map_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, add_smul, sub_smul, ite_smul,
      one_smul, zero_smul, eq_comm (a := b)]
    split_ifs <;> subst_vars <;> abel
  · rw [hcomm x z a b hxz hab, hr x z hxz hlt, map_zero, zero_add]
    have h1 : z = a → fockRowLower K ε ε' x b P = 0 := fun h ↦ by
      subst h
      exact ih (x, b) (Prod.mk_lt_mk_iff_left.2 (OrderDual.toDual_lt_toDual.2 hlt))
        (show ε x ≠ ε b by rwa [hxz])
    have h2 : b = x → fockRowLower K ε ε' a z P = 0 := fun h ↦ by
      subst h
      exact ih (a, z) (Prod.mk_lt_mk_iff_right.2 hlt) (show ε a ≠ ε z by rwa [← hxz])
    split_ifs with ha hb hb
    · rw [h1 ha, h2 hb, sub_zero]
    · rw [h1 ha, sub_zero]
    · rw [h2 hb, zero_sub, neg_zero]
    · rw [sub_zero]

/-- Let `P` be `K`-highest of weight `ν` for the columns. If no nonzero Laplacian
`fockColLower a b P` (`ε' a ≠ ε' b`) is `K`-highest of weight `ν + e a - e b`, then all of them
vanish. -/
theorem fockColLower_eq_zero_of_isKHighest {α : Type*} [Preorder α] {l : I' → α} {ν : I' → K}
    {P : MvPolynomial (I × I') K} (hP : IsKHighest (fockColHom K ε ε') ε' l ν P)
    (hzero : ∀ a b, ε' a ≠ ε' b →
      IsKHighest (fockColHom K ε ε') ε' l (ν + Pi.single a 1 - Pi.single b 1)
        (fockColLower K ε ε' a b P) → fockColLower K ε ε' a b P = 0)
    (a b : I') (hab : ε' a ≠ ε' b) : fockColLower K ε ε' a b P = 0 := by
  obtain ⟨hw, hr⟩ := isKHighest_iff.1 hP
  have hcomm (x z a b : I') (hxz : ε' x = ε' z) (hab : ε' a ≠ ε' b) :
      fockColHom K ε ε' (single x z 1) (fockColLower K ε ε' a b P) =
        fockColLower K ε ε' a b (fockColHom K ε ε' (single x z 1) P) +
          ((if z = a then fockColLower K ε ε' x b P else 0) -
            if b = x then fockColLower K ε ε' a z P else 0) := by
    have h := LinearMap.congr_fun (fockColHom_single_mul_fockColLower_sub (ε := ε) hxz hab) P
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp,
      apply_ite (fun f : Module.End K (MvPolynomial (I × I') K) ↦ f P)] at h
    rw [← h]
    abel
  suffices h : ∀ q : I' × I', ε' q.1 ≠ ε' q.2 → fockColLower K ε ε' q.1 q.2 P = 0 from h (a, b) hab
  intro q
  -- the same order as for the rows
  let f : I' × I' → αᵒᵈ × α := fun q ↦ (OrderDual.toDual (l q.1), l q.2)
  refine (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) f)).induction
    (C := fun q : I' × I' ↦ ε' q.1 ≠ ε' q.2 → fockColLower K ε ε' q.1 q.2 P = 0) q ?_
  rintro ⟨a, b⟩ ih hab
  refine hzero a b hab (isKHighest_iff.2 ⟨fun x ↦ ?_, fun x z hxz hlt ↦ ?_⟩)
  · rw [hcomm x x a b rfl hab, hw x, map_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, add_smul, sub_smul, ite_smul,
      one_smul, zero_smul, eq_comm (a := b)]
    split_ifs <;> subst_vars <;> abel
  · rw [hcomm x z a b hxz hab, hr x z hxz hlt, map_zero, zero_add]
    have h1 : z = a → fockColLower K ε ε' x b P = 0 := fun h ↦ by
      subst h
      exact ih (x, b) (Prod.mk_lt_mk_iff_left.2 (OrderDual.toDual_lt_toDual.2 hlt))
        (show ε' x ≠ ε' b by rwa [hxz])
    have h2 : b = x → fockColLower K ε ε' a z P = 0 := fun h ↦ by
      subst h
      exact ih (a, z) (Prod.mk_lt_mk_iff_right.2 hlt) (show ε' a ≠ ε' z by rwa [← hxz])
    split_ifs with ha hb hb
    · rw [h1 ha, h2 hb, sub_zero]
    · rw [h1 ha, sub_zero]
    · rw [h2 hb, zero_sub, neg_zero]
    · rw [sub_zero]

end Field

/-! ### The Fischer pairing -/

variable [RCLike K]

/-- `R i` is adjoint to `± L i` for the Fischer pairing, with the sign `+` for even `i`. -/
theorem fischerRe_oscRaise_left (i : σ) (Q P : MvPolynomial σ K) :
    fischerRe (oscRaise K p i Q) P = (if p i then 1 else -1) * fischerRe Q (oscLower K p i P) := by
  by_cases hi : p i
  · simp [hi, fischerRe_X_mul_left]
  · simp [hi, fischerRe_X_mul_right]

/-- `L i` is adjoint to `± R i` for the Fischer pairing, with the sign `+` for even `i`. -/
theorem fischerRe_oscLower_left (i : σ) (Q P : MvPolynomial σ K) :
    fischerRe (oscLower K p i Q) P = (if p i then 1 else -1) * fischerRe Q (oscRaise K p i P) := by
  by_cases hi : p i
  · simp [hi, fischerRe_X_mul_right]
  · simp [hi, fischerRe_X_mul_left]

/-- For two variables of the same parity, `R i' L i` is adjoint to `R i L i'` for the Fischer
pairing. -/
theorem fischerRe_oscRaise_mul_oscLower {i i' : σ} (h : p i ↔ p i') (Q P : MvPolynomial σ K) :
    fischerRe ((oscRaise K p i' * oscLower K p i) Q) P =
      fischerRe Q ((oscRaise K p i * oscLower K p i') P) := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, fischerRe_oscRaise_left, fischerRe_oscLower_left]
  simp only [h]
  split_ifs <;> ring

section Fock

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {ε : I → Bool} {ε' : I' → Bool}

/-! #### The rows -/

/-- **The compact matrix units are adjoint**: for `ε a = ε b`, `E b a` is adjoint to `E a b` for
the Fischer pairing. -/
theorem fischerRe_fockRowHom_single_of_eq {a b : I} (hab : ε a = ε b)
    (Q P : MvPolynomial (I × I') K) :
    fischerRe (fockRowHom K ε ε' (single b a 1) Q) P =
      fischerRe Q (fockRowHom K ε ε' (single a b 1) P) := by
  simp only [fockRowHom_single, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum,
    LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  · exact sum_congr rfl fun c _ ↦ fischerRe_oscRaise_mul_oscLower (isEvenPair_iff_of_eq hab c) _ _
  · by_cases h : b = a
    · subst h
      simp [fischerRe_smul_right, map_ofNat]
    · simp [h, Ne.symm h]

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- For `ε a ≠ ε b`, the Laplacian `fockRowLower a b` is adjoint, for the Fischer pairing, to
multiplication by the raising polynomial `fockRowRaise b a`. -/
theorem fischerRe_fockRowLower {a b : I} (hab : ε a ≠ ε b) (Q P : MvPolynomial (I × I') K) :
    fischerRe Q (fockRowLower K ε ε' a b P) = fischerRe (fockRowRaise K ε ε' b a * Q) P := by
  have hfilt : filter (fun c ↦ ε a ≠ ε' c) univ = filter (fun c ↦ ε b = ε' c) univ :=
    filter_congr fun c _ ↦ by
      simpa only [isEvenPair_iff] using not_iff.1 (not_isEvenPair_iff_of_ne hab c)
  rw [fockRowLower_apply, fockRowRaise_def, hfilt, sum_mul, map_sum, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, fischerRe_X_mul_left, fischerRe_X_mul_left]

/-- **The inductive step of Fischer's argument for the rows.** Let `G` contain the polynomials of
degree less than `j`, let `P` be orthogonal to `G` in degree at most `j`, and let `ε a ≠ ε b`. If
`G` contains `E b a Q` for `Q = fockRowLower a b P` as soon as it contains `Q`, then `Q = 0`. -/
theorem fockRowLower_eq_zero_of_mem_orthogonalDegreeLE {j : ℤ}
    {G : Submodule K (MvPolynomial (I × I') K)} {P : MvPolynomial (I × I') K} {a b : I}
    (ih : ∀ k < j, totalDegreeLE K k ≤ G) (hP : P ∈ orthogonalDegreeLE j G) (hab : ε a ≠ ε b)
    (hG : fockRowLower K ε ε' a b P ∈ G →
      fockRowHom K ε ε' (single b a 1) (fockRowLower K ε ε' a b P) ∈ G) :
    fockRowLower K ε ε' a b P = 0 := by
  have hQ := fockRowLower_mem_totalDegreeLE (ε := ε) (ε' := ε') (mem_orthogonalDegreeLE.1 hP).1 a b
  have hQG := ih _ (by omega) hQ
  -- `E b a Q` is `fockRowRaise b a * Q` minus a polynomial of lower degree
  have hLow := ih _ (by omega) (fockRowLower_mem_totalDegreeLE (ε := ε) (ε' := ε') hQ b a)
  have hR := add_mem (hG hQG) hLow
  rw [fockRowHom_single_of_ne (Ne.symm hab), sub_add_cancel] at hR
  refine apply_eq_zero_of_mem_orthogonalDegreeLE (fun Q ↦ fischerRe_fockRowLower hab Q P) hP ?_ hR
  simpa using fockRowRaise_mul_mem_totalDegreeLE (ε := ε) (ε' := ε') hQ b a

/-- Let `ε a = ε b`. If `E b a` maps `N` into `G`, then `E a b` maps the orthogonal complement of
`G` in degree at most `j` into that of `N`. -/
theorem mapsTo_fockRowHom_single_orthogonalDegreeLE {j : ℤ}
    {N G : Submodule K (MvPolynomial (I × I') K)} {a b : I} (hab : ε a = ε b)
    (hN : ∀ Q ∈ N, fockRowHom K ε ε' (single b a 1) Q ∈ G) :
    Set.MapsTo (fockRowHom K ε ε' (single a b 1)) (orthogonalDegreeLE j G)
      (orthogonalDegreeLE j N) :=
  mapsTo_orthogonalDegreeLE (fun _ hP ↦ fockRowHom_single_mem_totalDegreeLE hP hab)
    (fun _ hP ↦ fockRowHom_single_mem_totalDegreeLE hP hab.symm)
    (fischerRe_fockRowHom_single_of_eq hab) hN

/-- If `G` contains the images of the compact lowering operators `E b a` (`ε a = ε b`,
`l b < l a`) and of the `E a a - ν a`, then every polynomial orthogonal to `G` in degree at most
`j` is `K`-highest of weight `ν` for the rows. -/
theorem isKHighest_fockRowHom_of_mem_orthogonalDegreeLE {α : Type*} [LT α] {j : ℤ}
    {G : Submodule K (MvPolynomial (I × I') K)} {Q : MvPolynomial (I × I') K} {l : I → α}
    {ν : I → K} (hQ : Q ∈ orthogonalDegreeLE j G)
    (hlower : ∀ a b, ε a = ε b → l b < l a → ∀ P, fockRowHom K ε ε' (single b a 1) P ∈ G)
    (hdiag : ∀ a P, fockRowHom K ε ε' (single a a 1) P - ν a • P ∈ G) :
    IsKHighest (fockRowHom K ε ε') ε l ν Q := by
  refine isKHighest_iff.2 ⟨fun a ↦ ?_, fun a b hab hl ↦ ?_⟩
  · have hst : ∀ P ∈ G, fockRowHom K ε ε' (single a a 1) P ∈ G := fun P hP ↦
      (G.sub_mem_iff_left (G.smul_mem _ hP)).1 (hdiag a P)
    exact sub_eq_zero.1 (eq_zero_of_mem_orthogonalDegreeLE
      (sub_mem (mapsTo_fockRowHom_single_orthogonalDegreeLE rfl hst hQ)
        (Submodule.smul_mem _ _ hQ)) (hdiag a Q))
  · exact eq_zero_of_mem_orthogonalDegreeLE (G := ⊤)
      (mapsTo_fockRowHom_single_orthogonalDegreeLE hab (fun P _ ↦ hlower a b hab hl P) hQ)
      Submodule.mem_top

/-! #### The columns -/

/-- For `ε' c = ε' d`, the compact matrix unit `E d c` of the columns is adjoint to `E c d` for
the Fischer pairing. -/
theorem fischerRe_fockColHom_single_of_eq {c d : I'} (hcd : ε' c = ε' d)
    (Q P : MvPolynomial (I × I') K) :
    fischerRe (fockColHom K ε ε' (single d c 1) Q) P =
      fischerRe Q (fockColHom K ε ε' (single c d 1) P) := by
  simp only [fockColHom_single, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum,
    LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  · exact sum_congr rfl fun a _ ↦
      fischerRe_oscRaise_mul_oscLower (isEvenPair_iff_of_eq' hcd a) _ _
  · by_cases h : d = c
    · subst h
      simp [fischerRe_smul_right, map_ofNat]
    · simp [h, Ne.symm h]

omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- For `ε' c ≠ ε' d`, the Laplacian `fockColLower c d` is adjoint, for the Fischer pairing, to
multiplication by the raising polynomial `fockColRaise d c`. -/
theorem fischerRe_fockColLower {c d : I'} (hcd : ε' c ≠ ε' d) (Q P : MvPolynomial (I × I') K) :
    fischerRe Q (fockColLower K ε ε' c d P) = fischerRe (fockColRaise K ε ε' d c * Q) P := by
  have hfilt : filter (fun a ↦ ε a ≠ ε' c) univ = filter (fun a ↦ ε a = ε' d) univ :=
    filter_congr fun a _ ↦ by
      simpa only [isEvenPair_iff] using not_iff.1 (not_isEvenPair_iff_of_ne' hcd a)
  rw [fockColLower_apply, fockColRaise_def, hfilt, sum_mul, map_sum, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc, fischerRe_X_mul_left, fischerRe_X_mul_left]

/-- **The inductive step of Fischer's argument for the columns.** Let `G` contain the polynomials
of degree less than `j`, let `P` be orthogonal to `G` in degree at most `j`, and let
`ε' c ≠ ε' d`. If `G` contains `E d c Q` for `Q = fockColLower c d P` as soon as it contains `Q`,
then `Q = 0`. -/
theorem fockColLower_eq_zero_of_mem_orthogonalDegreeLE {j : ℤ}
    {G : Submodule K (MvPolynomial (I × I') K)} {P : MvPolynomial (I × I') K} {c d : I'}
    (ih : ∀ k < j, totalDegreeLE K k ≤ G) (hP : P ∈ orthogonalDegreeLE j G) (hcd : ε' c ≠ ε' d)
    (hG : fockColLower K ε ε' c d P ∈ G →
      fockColHom K ε ε' (single d c 1) (fockColLower K ε ε' c d P) ∈ G) :
    fockColLower K ε ε' c d P = 0 := by
  have hQ := fockColLower_mem_totalDegreeLE (ε := ε) (ε' := ε') (mem_orthogonalDegreeLE.1 hP).1 c d
  have hQG := ih _ (by omega) hQ
  -- `E d c Q` is `fockColRaise d c * Q` minus a polynomial of lower degree
  have hLow := ih _ (by omega) (fockColLower_mem_totalDegreeLE (ε := ε) (ε' := ε') hQ d c)
  have hR := add_mem (hG hQG) hLow
  rw [fockColHom_single_of_ne (Ne.symm hcd), sub_add_cancel] at hR
  refine apply_eq_zero_of_mem_orthogonalDegreeLE (fun Q ↦ fischerRe_fockColLower hcd Q P) hP ?_ hR
  simpa using fockColRaise_mul_mem_totalDegreeLE (ε := ε) (ε' := ε') hQ d c

/-- Let `ε' c = ε' d`. If `E d c` maps `N` into `G`, then `E c d` maps the orthogonal complement
of `G` in degree at most `j` into that of `N`. -/
theorem mapsTo_fockColHom_single_orthogonalDegreeLE {j : ℤ}
    {N G : Submodule K (MvPolynomial (I × I') K)} {c d : I'} (hcd : ε' c = ε' d)
    (hN : ∀ Q ∈ N, fockColHom K ε ε' (single d c 1) Q ∈ G) :
    Set.MapsTo (fockColHom K ε ε' (single c d 1)) (orthogonalDegreeLE j G)
      (orthogonalDegreeLE j N) :=
  mapsTo_orthogonalDegreeLE (fun _ hP ↦ fockColHom_single_mem_totalDegreeLE hP hcd)
    (fun _ hP ↦ fockColHom_single_mem_totalDegreeLE hP hcd.symm)
    (fischerRe_fockColHom_single_of_eq hcd) hN

/-- If `G` contains the images of the compact lowering operators `E b a` (`ε' a = ε' b`,
`l b < l a`) and of the `E a a - ν a`, then every polynomial orthogonal to `G` in degree at most
`j` is `K`-highest of weight `ν` for the columns. -/
theorem isKHighest_fockColHom_of_mem_orthogonalDegreeLE {α : Type*} [LT α] {j : ℤ}
    {G : Submodule K (MvPolynomial (I × I') K)} {Q : MvPolynomial (I × I') K} {l : I' → α}
    {ν : I' → K} (hQ : Q ∈ orthogonalDegreeLE j G)
    (hlower : ∀ a b, ε' a = ε' b → l b < l a → ∀ P, fockColHom K ε ε' (single b a 1) P ∈ G)
    (hdiag : ∀ a P, fockColHom K ε ε' (single a a 1) P - ν a • P ∈ G) :
    IsKHighest (fockColHom K ε ε') ε' l ν Q := by
  refine isKHighest_iff.2 ⟨fun a ↦ ?_, fun a b hab hl ↦ ?_⟩
  · have hst : ∀ P ∈ G, fockColHom K ε ε' (single a a 1) P ∈ G := fun P hP ↦
      (G.sub_mem_iff_left (G.smul_mem _ hP)).1 (hdiag a P)
    exact sub_eq_zero.1 (eq_zero_of_mem_orthogonalDegreeLE
      (sub_mem (mapsTo_fockColHom_single_orthogonalDegreeLE rfl hst hQ)
        (Submodule.smul_mem _ _ hQ)) (hdiag a Q))
  · exact eq_zero_of_mem_orthogonalDegreeLE (G := ⊤)
      (mapsTo_fockColHom_single_orthogonalDegreeLE hab (fun P _ ↦ hlower a b hab hl P) hQ)
      Submodule.mem_top

end Fock

end TauCeti
