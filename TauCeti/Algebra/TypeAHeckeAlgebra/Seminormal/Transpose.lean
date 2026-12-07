/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Complement
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal
import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Basic

/-!
# Transposition of the seminormal representations

Let `K` be a field, `q : Kˣ`, `Q = q ^ 2` and `g_i = q T_i`. The complement automorphism
`TauCeti.TypeAHeckeAlgebra.complementEquiv` of the Hecke algebra sends `T_i` to `-T_i⁻¹`, that is
`g_i` to `Q - 1 - g_i`; it exchanges the two eigenvalues `q` and `-q⁻¹` of every generator. This
file proves that twisting the seminormal representation `TauCeti.TypeAHeckeAlgebra.seminormalRep`
of a Young diagram `μ` by the complement gives the seminormal representation of the transposed
diagram `μᵗ`, by an explicit diagonal change of the tableau bases.

Transposing a standard tableau negates the contents of its labels, hence its axial distances, and
the complement turns the diagonal coefficient `seminormalDiag Q d` of `g_i` into
`Q - 1 - seminormalDiag Q d = seminormalDiag Q (-d)`. The off-diagonal coefficients
`seminormalOffDiag Q d` of the seminormal form are not symmetric under `d ↦ -d`, so the vector of
a tableau `U` must be rescaled by the weight `seminormalTransposeWeight Q U`: the product, over
the pairs of labels `j < k` with `content j - content k = e > 1`, that is, with `k` at least two
diagonals below `j`, of `-seminormalOffDiag Q e`, which is `-Q [e + 1]_Q [e - 1]_Q / [e]_Q ^ 2`.
The map `seminormalTransposeMap Q μ` sends the vector of `U` to this weight times the vector of
the transposed tableau `Uᵗ` (`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_single`), and it
intertwines the complement twist of the representation of `μ` with the representation of `μᵗ`
(`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_complementEquiv`). This holds
under the hypothesis `[d]_Q ≠ 0`, `0 < d < n`, under which both representations are defined. Under
the split-semisimplicity criterion `[d]_Q ≠ 0`, `0 < d ≤ n`, every weight is nonzero and the map is
bijective (`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_bijective`).

When `q⁻¹ = q`, that is at `q = ±1`, the complement is `T_i ↦ -T_i`. Through the identification
`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv` of the Hecke algebra with the group algebra of the
symmetric group it is the twist by the sign character, and the intertwining
(`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq`) identifies, in
the seminormal bases and under the criterion, the sign twist of the representation of `μ` with
the representation of `μᵗ`. Since the seminormal representations at `q` and `-q` differ by the
sign twist `T_i ↦ -T_i` (`TauCeti.TypeAHeckeAlgebra.seminormalRep_neg_negEquiv`), the same map
identifies the representation of `μ` at `q` with that of `μᵗ` at `-q`
(`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq_of_eq_neg`).

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.seminormalTransposeWeight`: the rescaling weight of a tableau.
* `TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap`: the diagonal transposition map between the
  seminormal tableau spaces of `μ` and `μᵗ`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.seminormalOffDiag_neg_mul_seminormalTransposeWeight_swap`: the
  weights of a tableau and of the tableau with two consecutive labels exchanged differ by the
  ratio of the two off-diagonal coefficients.
* `TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_comp_seminormalRep_complementEquiv`: the
  transposition map intertwines the complement twist of the seminormal representation of `μ` with
  the seminormal representation of `μᵗ`.
* `TauCeti.TypeAHeckeAlgebra.seminormalTransposeWeight_ne_zero` and
  `TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap_bijective`: under the split-semisimplicity
  criterion the transposition map is a linear isomorphism.

## References

* A. Ram, *Seminormal representations of Weyl groups and Iwahori-Hecke algebras*, Proc. London
  Math. Soc. 75 (1997), 99–133.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*, University
  Lecture Series 15, AMS (1999), Chapter 3, for the complement involution `T_i ↦ -T_i⁻¹` and the
  conjugate partition.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau StandardYoungTableau

variable {K : Type*} [Field K]

/-! ### The rescaling weights -/

section Weight

variable {μ : YoungDiagram}

/-- The factor of a pair of labels `j < k` with contents differing by
`e = content j - content k` in `seminormalTransposeWeight`: `-seminormalOffDiag Q e` when `e > 1`,
that is, when `k` lies at least two diagonals below `j`, and `1` otherwise. -/
def seminormalTransposeFactor (Q : K) (e : ℤ) : K :=
  if 1 < e then -seminormalOffDiag Q e else 1

theorem seminormalTransposeFactor_def (Q : K) (e : ℤ) :
    seminormalTransposeFactor Q e = if 1 < e then -seminormalOffDiag Q e else 1 :=
  (rfl)

/-- The two off-diagonal coefficients at opposite axial distances, each multiplied by the factor
at the other one, are opposite. At `d > 1` and at `d < -1` this is the ratio of the off-diagonal
coefficients at `d` and at `-d`; at `|d| ≤ 1` both sides vanish. -/
theorem seminormalOffDiag_neg_mul_seminormalTransposeFactor (Q : K) (d : ℤ) :
    seminormalOffDiag Q (-d) * seminormalTransposeFactor Q d =
      -(seminormalOffDiag Q d * seminormalTransposeFactor Q (-d)) := by
  simp only [seminormalTransposeFactor_def]
  by_cases hd : d < -1
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), seminormalOffDiag_of_lt_neg_one hd]
    ring
  by_cases hd' : 1 < d
  · rw [ite_eq_left hd', ite_eq_right (by omega), seminormalOffDiag_of_lt_neg_one (by omega)]
    ring
  rw [seminormalOffDiag_of_abs_le_one (abs_le.mpr ⟨by omega, by omega⟩),
    seminormalOffDiag_of_abs_le_one (abs_le.mpr ⟨by omega, by omega⟩)]
  ring

/-- The **transposition weight** of a standard tableau `U`: the product, over the pairs of labels
`j < k`, of `seminormalTransposeFactor Q (content j - content k)`. Only the pairs with `k` at
least two diagonals below `j` contribute a factor other than `1`, namely
`-Q [e + 1]_Q [e - 1]_Q / [e]_Q ^ 2` with `e = content j - content k > 1`. -/
def seminormalTransposeWeight (Q : K) (U : StandardYoungTableau μ) : K :=
  ∏ p : Fin μ.card × Fin μ.card, if p.1 < p.2 then
    seminormalTransposeFactor Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2)
  else 1

theorem seminormalTransposeWeight_def (Q : K) (U : StandardYoungTableau μ) :
    seminormalTransposeWeight Q U = ∏ p : Fin μ.card × Fin μ.card, if p.1 < p.2 then
      seminormalTransposeFactor Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2)
    else 1 :=
  (rfl)

/-- Exchanging the labels `k` and `k + 1` only changes the relative position of these two
labels: the weights of `U` and of the exchanged tableau are the factors of the pair `k, k + 1`
in the two tableaux times a common product. -/
private theorem exists_seminormalTransposeWeight_swap (Q : K) (U : StandardYoungTableau μ)
    (k : ℕ) (hk : k + 1 < μ.card) (h) : ∃ R : K,
      seminormalTransposeWeight Q (U.swap k hk h) =
          seminormalTransposeFactor Q (axialDistance U.toTableau k hk) * R ∧
        seminormalTransposeWeight Q U =
          seminormalTransposeFactor Q (-axialDistance U.toTableau k hk) * R := by
  classical
  set a : Fin μ.card := ⟨k, by omega⟩
  set b : Fin μ.card := ⟨k + 1, hk⟩
  set c := labelContent U.toTableau
  have hab : a ⋖ b := Fin.covBy_of_val_add_one_eq rfl
  set σ := Equiv.swap a b
  set f : Fin μ.card × Fin μ.card → K := fun p =>
    if p.1 < p.2 then seminormalTransposeFactor Q (c p.1 - c p.2) else 1
  set g : Fin μ.card × Fin μ.card → K := fun p =>
    if σ p.1 < σ p.2 then seminormalTransposeFactor Q (c p.1 - c p.2) else 1
  set s := (Finset.univ.erase (a, b)).erase (b, a)
  -- split off the two pairs `(k, k + 1)` and `(k + 1, k)`
  have hsplit (F : Fin μ.card × Fin μ.card → K) :
      ∏ p, F p = F (a, b) * (F (b, a) * ∏ p ∈ s, F p) := by
    rw [Finset.mul_prod_erase _ _ (by simp [hab.lt.ne']),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  -- reindexing the pairs by the exchange computes the weight of the exchanged tableau
  have hg : seminormalTransposeWeight Q (U.swap k hk h) = ∏ p, g p := by
    rw [seminormalTransposeWeight_def, ← (Equiv.prodCongr σ σ).prod_comp]
    refine Fintype.prod_congr _ _ fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, toTableau_swap,
      labelContent_relabel, Equiv.swap_inv, g, σ, c, a, b, Equiv.swap_apply_self]
  -- away from these two pairs the exchange preserves the order of the labels
  have hfg : ∀ p ∈ s, g p = f p := fun p hp => by
    simp only [s, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hp
    simp only [f, g, σ, Equiv.swap_apply_lt_swap_apply_iff hab
      (fun h' => hp.2 (Prod.ext h'.1 h'.2)) (fun h' => hp.1 (Prod.ext h'.1 h'.2))]
  refine ⟨∏ p ∈ s, f p, ?_, ?_⟩
  · rw [hg, hsplit g, Finset.prod_congr rfl hfg, axialDistance_def]
    simp [g, σ, hab.lt, hab.lt.not_gt, a, b, c]
  · rw [seminormalTransposeWeight_def, hsplit, axialDistance_def]
    simp [hab.lt, hab.lt.not_gt, f, a, b, c]

/-- **The weights under an exchange of labels.** If the labels `k` and `k + 1` of `U` have axial
distance `d`, `|d| ≠ 1`, the weights of `U` and of the tableau with `k` and `k + 1` exchanged are
related by `seminormalOffDiag Q (-d) * w(s_k U) = -(seminormalOffDiag Q d * w(U))`. -/
theorem seminormalOffDiag_neg_mul_seminormalTransposeWeight_swap (Q : K)
    (U : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card) (h) :
    seminormalOffDiag Q (-axialDistance U.toTableau k hk) *
        seminormalTransposeWeight Q (U.swap k hk h) =
      -(seminormalOffDiag Q (axialDistance U.toTableau k hk) * seminormalTransposeWeight Q U) := by
  obtain ⟨R, hs, hU⟩ := exists_seminormalTransposeWeight_swap Q U k hk h
  rw [hs, hU]
  linear_combination R * seminormalOffDiag_neg_mul_seminormalTransposeFactor Q
    (axialDistance U.toTableau k hk)

/-- An integer `e` with `0 < e ≤ n` has nonzero additive content under the criterion
`[d]_Q ≠ 0` for the natural numbers `0 < d ≤ n`. -/
private theorem additiveContent_intCast_ne_zero {Q : K} {n : ℕ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent Q d ≠ 0) {e : ℤ} (he : 0 < e)
    (hen : e ≤ n) : additiveContent Q e ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he.le
  exact hn m (by omega) (by omega)

/-- **The weights are nonzero for `Q ≠ 0` under the split-semisimplicity criterion**
`[d]_Q ≠ 0` for `0 < d ≤ n`, `n` the number of cells: every factor
`-Q [e + 1]_Q [e - 1]_Q / [e]_Q ^ 2` has `1 < e < n`. -/
theorem seminormalTransposeWeight_ne_zero {Q : K} (hQ : Q ≠ 0)
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent Q d ≠ 0) (U : StandardYoungTableau μ) :
    seminormalTransposeWeight Q U ≠ 0 := by
  rw [seminormalTransposeWeight_def]
  refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
  split_ifs with hp
  · rw [seminormalTransposeFactor_def]
    split_ifs with he
    · have hlt := abs_lt.mp (abs_labelContent_sub_lt_card U.toTableau p.1 p.2)
      have h₀ := additiveContent_intCast_ne_zero hn (by omega : (0 : ℤ) < _) hlt.2.le
      rw [neg_ne_zero, seminormalOffDiag_of_one_lt he, add_seminormalDiag_mul_seminormalDiag_neg h₀]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hQ
        (additiveContent_intCast_ne_zero hn (by omega) (by omega)))
        (additiveContent_intCast_ne_zero hn (by omega) (by omega))) (pow_ne_zero 2 h₀)
    · exact one_ne_zero
  · exact one_ne_zero

end Weight

/-! ### The transposition map -/

section Map

variable (Q : K) (μ : YoungDiagram)

/-- The **transposition map** from the seminormal tableau space of `μ` to that of the transposed
diagram `μᵗ`: it sends the vector of a standard tableau `U` to `seminormalTransposeWeight Q U`
times the vector of the transposed tableau `Uᵗ`. -/
noncomputable def seminormalTransposeMap :
    (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau μ.transpose → K) :=
  LinearMap.funLeft K K (transposeEquiv μ).symm ∘ₗ
    LinearMap.mulLeft K (seminormalTransposeWeight Q (μ := μ))

variable {Q μ}

/-- The value of the transposition map at a tableau `V` of shape `μᵗ` is read off at the tableau
of shape `μ` whose transpose is `V`. -/
theorem seminormalTransposeMap_apply (ψ : StandardYoungTableau μ → K)
    (V : StandardYoungTableau μ.transpose) :
    seminormalTransposeMap Q μ ψ V =
      seminormalTransposeWeight Q ((transposeEquiv μ).symm V) * ψ ((transposeEquiv μ).symm V) :=
  (rfl)

/-- The value of the transposition map at a transposed tableau. -/
@[simp]
theorem seminormalTransposeMap_apply_transpose (ψ : StandardYoungTableau μ → K)
    (U : StandardYoungTableau μ) :
    seminormalTransposeMap Q μ ψ U.transpose = seminormalTransposeWeight Q U * ψ U := by
  rw [seminormalTransposeMap_apply, ← transposeEquiv_apply, Equiv.symm_apply_apply]

/-- The transposition map on the tableau basis: the vector of `U` goes to its weight times the
vector of `Uᵗ`. -/
theorem seminormalTransposeMap_single (U : StandardYoungTableau μ) :
    seminormalTransposeMap Q μ (Pi.single U 1) =
      seminormalTransposeWeight Q U • Pi.single U.transpose 1 := by
  funext V
  obtain ⟨W, rfl⟩ := (transposeEquiv μ).surjective V
  rw [transposeEquiv_apply, seminormalTransposeMap_apply_transpose, Pi.smul_apply, smul_eq_mul]
  by_cases hW : W = U
  · subst hW
    simp
  · have hW' : W.transpose ≠ U.transpose := fun h' =>
      hW ((transposeEquiv μ).injective (by simpa only [transposeEquiv_apply] using h'))
    rw [Pi.single_eq_of_ne hW, Pi.single_eq_of_ne hW', mul_zero, mul_zero]

/-- The transposition map is bijective as soon as every weight is nonzero, in particular for
`Q ≠ 0` under the split-semisimplicity criterion
(`TauCeti.TypeAHeckeAlgebra.seminormalTransposeWeight_ne_zero`). -/
theorem seminormalTransposeMap_bijective
    (hw : ∀ U : StandardYoungTableau μ, seminormalTransposeWeight Q U ≠ 0) :
    Function.Bijective (seminormalTransposeMap Q μ) := by
  refine ⟨fun ψ φ h => funext fun U => ?_, fun φ => ⟨fun U => (seminormalTransposeWeight Q U)⁻¹ *
    φ U.transpose, funext fun V => ?_⟩⟩
  · have := congrFun h U.transpose
    rw [seminormalTransposeMap_apply_transpose, seminormalTransposeMap_apply_transpose] at this
    exact mul_left_cancel₀ (hw U) this
  · obtain ⟨U, rfl⟩ := (transposeEquiv μ).surjective V
    rw [transposeEquiv_apply, seminormalTransposeMap_apply_transpose, mul_inv_cancel_left₀ (hw U)]

end Map

/-! ### Transposition of the seminormal representations -/

section Representation

variable {q : Kˣ} {μ : YoungDiagram}

/-- The transposition map intertwines the complement twist of a generator with the generator. -/
private theorem seminormalTransposeMap_seminormalRep_complementEquiv_T
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin (μ.card - 1)) (ψ : StandardYoungTableau μ → K) :
    seminormalTransposeMap ((q : K) ^ 2) μ
        (seminormalRep q μ hμ (complementEquiv q μ.card (T q i)) ψ) =
      seminormalRep q μ.transpose
        (additiveContent_ne_zero_of_card_le (YoungDiagram.card_transpose μ).le hμ)
        (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) (YoungDiagram.card_transpose μ).symm
          (T q i))
        (seminormalTransposeMap ((q : K) ^ 2) μ ψ) := by
  have hQ : (q : K) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hi : (i : ℕ) + 1 < μ.card := by omega
  funext V
  obtain ⟨U, rfl⟩ := (transposeEquiv μ).surjective V
  have hiT : (i : ℕ) + 1 < μ.transpose.card := by rw [YoungDiagram.card_transpose]; exact hi
  have hdT : axialDistance U.transpose.toTableau i hiT = -axialDistance U.toTableau i hi := by
    rw [transpose_toTableau, axialDistance_transpose]
  have hA := seminormalDiag_add_seminormalDiag_neg hQ
    (additiveContent_axialDistance_ne_zero hQ hμ U i hi)
  rw [complementEquiv_T, cast_T, map_sub, AlgHom.commutes, transposeEquiv_apply]
  simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, seminormalTransposeMap_apply_transpose, seminormalRep_T_apply, Fin.val_cast, hdT]
  have hqinv : (q : K) * ↑q⁻¹ = 1 := q.mul_inv
  set w := seminormalTransposeWeight ((q : K) ^ 2) U
  by_cases hd : |axialDistance U.toTableau i hi| = 1
  · simp only [abs_neg, hd, ↓reduceDIte]
    linear_combination (-(w * ψ U) * ↑q⁻¹) * hA + (-(w * ψ U) * ↑q) * hqinv
  · rw [dite_eq_right hd, dite_eq_right (by rwa [abs_neg]), ← transpose_swap U i hi hd,
      seminormalTransposeMap_apply_transpose]
    have key := seminormalOffDiag_neg_mul_seminormalTransposeWeight_swap ((q : K) ^ 2) U i hi hd
    linear_combination (-(w * ψ U) * ↑q⁻¹) * hA + (-(w * ψ U) * ↑q) * hqinv +
      (-(↑q⁻¹ : K) * ψ (U.swap i hi hd)) * key

/-- **Transposition of the seminormal representations.** Twisting the seminormal representation
of `μ` by the complement automorphism `T_i ↦ -T_i⁻¹` gives the seminormal representation of the
transposed diagram `μᵗ`: the transposition map intertwines the two actions of the Hecke algebra,
identified on `μ.card` and `μᵗ.card` strands. -/
theorem seminormalTransposeMap_comp_seminormalRep_complementEquiv
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (x : TypeAHeckeAlgebra K q μ.card) :
    seminormalTransposeMap ((q : K) ^ 2) μ ∘ₗ seminormalRep q μ hμ (complementEquiv q μ.card x) =
      seminormalRep q μ.transpose
          (additiveContent_ne_zero_of_card_le (YoungDiagram.card_transpose μ).le hμ)
          (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q)
            (YoungDiagram.card_transpose μ).symm x) ∘ₗ
        seminormalTransposeMap ((q : K) ^ 2) μ := by
  have hx : x ∈ Algebra.adjoin K (Set.range (T (n := μ.card) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact LinearMap.ext (seminormalTransposeMap_seminormalRep_complementEquiv_T hμ i)
  | algebraMap r =>
    refine LinearMap.ext fun ψ => ?_
    simp only [AlgEquiv.commutes, AlgHom.commutes, LinearMap.comp_apply,
      Module.algebraMap_end_apply, map_smul]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    refine LinearMap.ext fun ψ => ?_
    have hx' := LinearMap.congr_fun hx
    have hy' := LinearMap.congr_fun hy
    simp only [LinearMap.comp_apply] at hx' hy'
    simp only [map_mul, mul_apply_eq_comp, LinearMap.comp_apply, hx', hy']

/-- **The sign twist at `q = ±1`.** When `q⁻¹ = q`, the complement automorphism is
`T_i ↦ -T_i`, the twist by the sign character of the symmetric group, and the transposition map
turns the action of `T_i` on the seminormal representation of `μ` into the action of `-T_i` on
that of `μᵗ`. -/
theorem seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq (hq : ((q⁻¹ : Kˣ) : K) = q)
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin (μ.card - 1)) :
    seminormalTransposeMap ((q : K) ^ 2) μ ∘ₗ seminormalRep q μ hμ (T q i) =
      -(seminormalRep q μ.transpose
          (additiveContent_ne_zero_of_card_le (YoungDiagram.card_transpose μ).le hμ)
          (T q (Fin.cast (by rw [YoungDiagram.card_transpose]) i)) ∘ₗ
        seminormalTransposeMap ((q : K) ^ 2) μ) := by
  have hT : complementEquiv q μ.card (T q i) = -T q i := by simp [complementEquiv_T, hq]
  have h := seminormalTransposeMap_comp_seminormalRep_complementEquiv hμ
    (complementEquiv q μ.card (T q i))
  rw [complementEquiv_complementEquiv, hT, map_neg, cast_T] at h
  simpa using h

/-- **The sign twist at `q = ±1`, as a change of parameter.** When `q⁻¹ = q`, the seminormal
representations at `q` and at `q' = -q` have the same parameter `Q = q²`, and the transposition
map turns the action of `T_i` on the seminormal representation of `μ` at `q` into the action of
`T_i` on that of `μᵗ` at `q'`. At `q = -1` this compares the representation of `μ` at `-1` with
that of `μᵗ` at `1`. -/
theorem seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq_of_eq_neg
    (hq : ((q⁻¹ : Kˣ) : K) = q) {q' : Kˣ} (hq' : q' = -q)
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (hμ' : ∀ d : ℕ, 0 < d → d < μ.transpose.card → additiveContent ((q' : K) ^ 2) d ≠ 0)
    (i : Fin (μ.card - 1)) :
    seminormalTransposeMap ((q : K) ^ 2) μ ∘ₗ seminormalRep q μ hμ (T q i) =
      seminormalRep q' μ.transpose hμ'
          (T q' (Fin.cast (by rw [YoungDiagram.card_transpose]) i)) ∘ₗ
        seminormalTransposeMap ((q : K) ^ 2) μ := by
  subst hq'
  rw [seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq hq hμ i,
    ← seminormalRep_neg_negEquiv (μ := μ.transpose) (hμ' := hμ'), negEquiv_T, map_neg,
    LinearMap.neg_comp, neg_neg]

end Representation

end TauCeti.TypeAHeckeAlgebra
