/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Alternatization and interior products

For a continuous linear map `f : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F` and a vector `y`, the two ways
of combining the alternatization `ContinuousAlternatingMap.alternatizeUncurryFin` with the
interior product `ι_y = ContinuousAlternatingMap.curryLeft · y` add up to evaluation at `y`:

`alternatizeUncurryFin (ι_y ∘ f) + ι_y (alternatizeUncurryFin f) = f y`.

Applied to the derivative `f = Dω(x)` of a differential form, this is the pointwise form of
Cartan's formula `d ι_y + ι_y d = L_y` for the constant vector field `y`. It is the algebraic
identity behind the homotopy formula of the Poincaré lemma.

Up to the factor `n!`, `alternatizeUncurryFin f` is also the signed sum over all permutations of
the uncurried map `v ↦ f (v 0) (Fin.tail v)`. This expresses it as an alternatization and lets it
be combined with other permutation sums, such as those defining wedge products.

## Main declarations

* `ContinuousAlternatingMap.alternatizeUncurryFin_neg`,
  `ContinuousAlternatingMap.alternatizeUncurryFin_sub`: alternatization commutes with negation
  and subtraction, complementing Mathlib's `alternatizeUncurryFin_add`.
* `ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_add_curryLeft`: the identity
  above.
* `ContinuousAlternatingMap.sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric`: twice
  alternating a symmetric bilinear form times an alternating map gives zero, written as an
  explicit double sum.
* `ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp`: alternating contractions with
  `A v` gives the derivative at the identity, in the direction `A`, of pullback of alternating
  maps, over any nontrivially normed field.
* `ContinuousAlternatingMap.sum_neg_one_pow_smul_apply_vecCons_removeNth`: the same identity
  evaluated on a family of vectors.
* `ContinuousAlternatingMap.alternatizeUncurryFin_apply_vecCons`: the alternatization on a family
  with a distinguished first vector.
* `ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap`: alternatization
  commutes with pullback along a continuous linear map.
* `ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_apply`: the
  alternation of the derivative of pullback composed with a bilinear map `h` only sees the
  antisymmetric part of `h`.
* `ContinuousAlternatingMap.sub_compContinuousLinearMap_id_sub_smulRight`: for `P = id - l ⊗ e`,
  `f - f ∘ P = l ∧ ((ι_e f) ∘ P)`.
* `ContinuousAlternatingMap.factorial_smul_alternatizeUncurryFin_apply`: the permutation-sum
  formula.
* `ContinuousAlternatingMap.alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum`: the same
  formula normalized by `n!`, in characteristic zero.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ}

namespace ContinuousAlternatingMap

/-- Alternatization commutes with negation. -/
@[simp]
theorem alternatizeUncurryFin_neg (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (-f) = -alternatizeUncurryFin f :=
  map_neg (alternatizeUncurryFinCLM 𝕜 E F) f

/-- Alternatization commutes with subtraction. -/
@[simp]
theorem alternatizeUncurryFin_sub (f g : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (f - g) = alternatizeUncurryFin f - alternatizeUncurryFin g :=
  map_sub (alternatizeUncurryFinCLM 𝕜 E F) f g

/-- **Twice alternating a symmetric bilinear form gives zero.** Let `B` be a symmetric bilinear
form and `c` an alternating map of `n` vectors. Remove an entry `v j` from `v`, leaving `w`, and
then an entry `w i` from `w`. The sum over all `j` and `i` of `B (v j) (w i) • c (i.removeNth w)`,
with signs `(-1) ^ j` and `(-1) ^ i`, vanishes. This is
`alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric` for the symmetric bilinear map
`(a, b) ↦ B a b • c`, written out as a sum. -/
theorem sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric {B : E →L[𝕜] E →L[𝕜] 𝕜}
    (hB : ∀ a b, B a b = B b a) (c : E [⋀^Fin n]→L[𝕜] F) (v : Fin (n + 2) → E) :
    ∑ j : Fin (n + 2), (-1 : 𝕜) ^ (j : ℕ) • ∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) •
      (B (v j) (j.removeNth v i) • c (i.removeNth (j.removeNth v))) = 0 := by
  have h := congrArg (fun A ↦ A v)
    (alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      (f := ContinuousLinearMap.compL 𝕜 E 𝕜 _ ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c) ∘L B)
      fun a b ↦ by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, hB])
  simp only [zero_apply, alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply,
    alternatizeUncurryFinCLM_apply, smul_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h
  simpa only [← Int.cast_smul_eq_zsmul 𝕜, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-- Alternatizing the interior product with `y` of a family of forms, plus the interior product
with `y` of its alternatization, is evaluation of the family at `y`. This is the pointwise
constant-coefficient case of Cartan's formula `d ι_y + ι_y d = L_y`. -/
theorem alternatizeUncurryFin_curryLeft_comp_add_curryLeft
    (f : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F) (y : E) :
    alternatizeUncurryFin (curryLeftFlipL y ∘L f) + (alternatizeUncurryFin f).curryLeft y =
      f y := by
  ext v
  have hremove (i : Fin (n + 1)) :
      Fin.removeNth i.succ (Matrix.vecCons y v) = Matrix.vecCons y (Fin.removeNth i v) := by
    funext j
    rw [Fin.removeNth_apply, Matrix.vecCons, Matrix.vecCons, ← Fin.cons_comp_succ_succAbove y v i,
      Function.comp_apply]
  rw [add_apply, curryLeft_apply_apply, alternatizeUncurryFin_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ (n := n + 1)]
  simp [hremove, pow_succ]

/-- Alternatization commutes with pullback along a continuous linear map `L`: pulling back the
alternatization of `f` is alternatizing `f` with its argument and its values pulled back. Applied
to the derivative of a differential form, this is the pointwise linear case of the naturality of
the exterior derivative. -/
theorem alternatizeUncurryFin_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) (L : E' →L[𝕜] E) :
    (alternatizeUncurryFin f).compContinuousLinearMap L =
      alternatizeUncurryFin (compContinuousLinearMapCLM L ∘L f ∘L L) := by
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

/-- Up to the factor `n!`, the alternatization of a linear family of `n`-forms is the signed sum
over all permutations of the uncurried map: the entry moved to the first slot is fed to `f`, and
the remaining entries to the resulting form. -/
theorem factorial_smul_alternatizeUncurryFin_apply (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F)
    (v : Fin (n + 1) → E) :
    n.factorial • alternatizeUncurryFin f v =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        Equiv.Perm.sign σ • f (v (σ 0)) (fun i => v (σ i.succ)) := by
  -- Expand the signed sum along the entry moved to the first slot; each inner sum over
  -- rearrangements of the remaining entries contributes `n!` copies of the same term.
  have h := TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
    (fun u => f (u 0) (fun i => u i.succ)) v
  have hperm (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
      f (v j) (fun i => j.removeNth v (τ i)) = Equiv.Perm.sign τ • f (v j) (j.removeNth v) := by
    simpa [Function.comp_def] using (f (v j)).toAlternatingMap.map_perm (j.removeNth v) τ
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hperm, smul_smul,
    Int.units_mul_self, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at h
  rw [h, alternatizeUncurryFin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

/-- In characteristic zero, the alternatization of a linear family of `n`-forms is the signed sum
over all permutations of the uncurried map, normalized by `n!`. -/
theorem alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum [CharZero 𝕜]
    (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) (v : Fin (n + 1) → E) :
    alternatizeUncurryFin f v = (n.factorial : 𝕜)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        Equiv.Perm.sign σ • f (v (σ 0)) (fun i => v (σ i.succ)) := by
  rw [← factorial_smul_alternatizeUncurryFin_apply, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]

/-- The alternation of `D ∘ h`, for `D` the derivative of `L ↦ f.compContinuousLinearMap L` at `g`
and `h` a bilinear map, only sees the antisymmetric part `h a b - h b a` of `h`. This complements
Mathlib's `alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero` for symmetric `h`. -/
theorem alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_apply {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (f : F [⋀^Fin (n + 1)]→L[𝕜] G) (g : E →L[𝕜] F)
    (h : E →L[𝕜] E →L[𝕜] F) (v : Fin (n + 2) → E) :
    alternatizeUncurryFin (f.fderivCompContinuousLinearMap g ∘L h) v =
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        f (Matrix.vecCons (h (v i.castSucc) (v j.succ) - h (v j.succ) (v i.castSucc))
          (g ∘ j.removeNth (i.castSucc.removeNth v))) := by
  rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin, ContinuousLinearMap.comp_assoc,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [map_vecCons_sub]

open ContinuousLinearMap in
/-- The alternation of `D ∘ N`, for `D` the derivative of `L ↦ ω.compContinuousLinearMap L` at the
identity and `N` the Nijenhuis-type tensor
`N v w = A (J v) w + A v (J w) - A (J w) v - A w (J v)`, is twice the alternation of `D ∘ S`
for `S v = A (J v) + A v ∘ J`; this involves only the families `v ↦ D (A (J v))` and
`v ↦ D (A v ∘L J)`. -/
theorem alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_eq
    {J : E →L[𝕜] E} (ω : E [⋀^Fin n]→L[𝕜] F) {A N : E →L[𝕜] E →L[𝕜] E}
    (hN : ∀ v w, N v w = A (J v) w + A v (J w) - A (J w) v - A w (J v)) :
    alternatizeUncurryFin (ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L N) =
      alternatizeUncurryFin ((ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L A) ∘L J) +
        alternatizeUncurryFin (ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L
          ((compL 𝕜 E E E).flip J ∘L A)) +
      (alternatizeUncurryFin ((ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L A) ∘L J) +
        alternatizeUncurryFin (ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L
          ((compL 𝕜 E E E).flip J ∘L A))) := by
  set D := ω.fderivCompContinuousLinearMap (.id 𝕜 E)
  set S := A ∘L J + (compL 𝕜 E E E).flip J ∘L A
  -- The alternation of `D ∘ h` vanishes for the symmetric bilinear map `h v w = S v w + S w v`.
  have hsymm : alternatizeUncurryFin (D ∘L (S + S.flip)) = 0 :=
    alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero ω _ fun v w ↦ by
      simp only [_root_.add_apply, flip_apply, add_comm]
  have hNS : N = S - S.flip := by
    ext v w
    simp [S, hN, sub_sub]
  have hS : alternatizeUncurryFin (D ∘L S) =
      alternatizeUncurryFin ((D ∘L A) ∘L J) +
        alternatizeUncurryFin (D ∘L ((compL 𝕜 E E E).flip J ∘L A)) := by
    rw [← alternatizeUncurryFin_add]
    congr 1
    ext v
    simp [S]
  rw [comp_add, alternatizeUncurryFin_add] at hsymm
  rw [hNS, comp_sub, alternatizeUncurryFin_sub, eq_neg_of_add_eq_zero_right hsymm, sub_neg_eq_add,
    hS]

open Finset in
/-- **Splitting off one direction.** Let `P = id - l ⊗ e` be the linear map `v ↦ v - l v • e`.
For a continuous alternating map `f` of `n + 1` vectors, `f - f ∘ P` is the wedge
`l ∧ ((ι_e f) ∘ P)`, the alternatization of `v ↦ l v • (ι_e f) ∘ P`. When `l e = 1`, `P` is the
projection onto `ker l` along `e`, so this writes `f` as its pullback by that projection plus a
form divisible by `l`. -/
theorem sub_compContinuousLinearMap_id_sub_smulRight (f : E [⋀^Fin (n + 1)]→L[𝕜] F)
    (l : StrongDual 𝕜 E) (e : E) :
    f - f.compContinuousLinearMap (.id 𝕜 E - l.smulRight e) =
      alternatizeUncurryFin (l.smulRight
        ((f.curryLeft e).compContinuousLinearMap (.id 𝕜 E - l.smulRight e))) := by
  set P := ContinuousLinearMap.id 𝕜 E - l.smulRight e
  ext v
  -- Expand `f v = f (P ∘ v + h)`, `h i = l (v i) • e`, multilinearly around `P ∘ v`.
  have hexp : f ((P ∘ v) + fun i ↦ l (v i) • e) = f (P ∘ v) +
      ∑ i, f (Function.update (P ∘ v) i (l (v i) • e)) +
      ∑ s with 2 ≤ #s, f (s.piecewise (fun i ↦ l (v i) • e) (P ∘ v)) := by
    have h := f.toMultilinearMap.map_add_eq_map_add_linearDeriv_add (P ∘ v) fun i ↦ l (v i) • e
    rw [MultilinearMap.linearDeriv_apply] at h
    exact h
  have hv : (P ∘ v) + (fun i ↦ l (v i) • e) = v := by
    funext i
    simp [P]
  -- The terms with at least two copies of `e` vanish.
  have hzero : ∀ s ∈ univ.filter (2 ≤ #·),
      f (s.piecewise (fun i ↦ l (v i) • e) (P ∘ v)) = 0 := by
    intro s hs
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (mem_filter.1 hs).2
    have hpw : s.piecewise (fun i ↦ l (v i) • e) (P ∘ v) =
        s.piecewise (fun i ↦ l (v i) • s.piecewise (fun _ ↦ e) (P ∘ v) i)
          (s.piecewise (fun _ ↦ e) (P ∘ v)) := by
      funext m
      by_cases hm : m ∈ s <;> simp [hm]
    rw [hpw, f.map_piecewise_smul, f.map_eq_zero_of_eq _ (by simp [hi, hj]) hij, smul_zero]
  rw [hv, sum_eq_zero hzero, add_zero] at hexp
  rw [sub_apply, hexp, compContinuousLinearMap_apply, add_sub_cancel_left,
    alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  -- The `i`-th term moves `e` to the front at the cost of the sign `(-1) ^ i`.
  rw [← Fin.insertNth_removeNth, map_insertNth]
  congr 1
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, compContinuousLinearMap_apply,
    curryLeft_apply_apply, ← f.vecCons_smul]
  -- `Fin.removeNth i (P ∘ v)` and `P ∘ Fin.removeNth i v` are both `P ∘ v ∘ i.succAbove`.
  rfl

/-- Alternating the contractions `v ↦ ι_{A v} ω` gives the derivation of `A` on `ω`: the
derivative at the identity, in the direction `A`, of pullback of alternating maps. -/
theorem alternatizeUncurryFin_curryLeft_comp (ω : E [⋀^Fin (n + 1)]→L[𝕜] F) (A : E →L[𝕜] E) :
    alternatizeUncurryFin (ω.curryLeft ∘L A) = ω.fderivCompContinuousLinearMap (.id 𝕜 E) A := by
  ext v
  have h := congrArg (fun f ↦ f v) (AlternatingMap.alternatizeUncurryFin_curryLeft_comp
    ω.toAlternatingMap A.toLinearMap)
  simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.alternatingDerivation_apply] at h
  rw [alternatizeUncurryFin_apply, fderivCompContinuousLinearMap_apply]
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ congrArg ω (funext fun j ↦ ?_))
  simpa using (Function.apply_update (fun j (L : E →L[𝕜] E) ↦ L (v j))
    (fun _ ↦ ContinuousLinearMap.id 𝕜 E) i A j).symm

/-- The alternating sum of the contractions `ω(A vᵢ, v₀, …, v̂ᵢ, …, vₙ)` is the derivation of `A`
on `ω` evaluated at `v`, the sum of the values of `ω` with `A` applied to one argument at a time:
`alternatizeUncurryFin_curryLeft_comp` evaluated at `v`. -/
theorem sum_neg_one_pow_smul_apply_vecCons_removeNth (ω : E [⋀^Fin (n + 1)]→L[𝕜] F)
    (A : E →L[𝕜] E) (v : Fin (n + 1) → E) :
    ∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) • ω (Matrix.vecCons (A (v i)) (i.removeNth v)) =
      ∑ i, ω (Function.update v i (A (v i))) := by
  have h := congrArg (fun f ↦ f v) (AlternatingMap.alternatizeUncurryFin_curryLeft_comp
    ω.toAlternatingMap A.toLinearMap)
  simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.alternatingDerivation_apply,
    LinearMap.comp_apply, AlternatingMap.curryLeft_apply_apply] at h
  simpa [← Int.cast_smul_eq_zsmul 𝕜] using h

/-- The alternatization of `f` on a family `(e, v₀, …, vₙ)` with a distinguished first vector:
`f e v - ∑ᵢ (-1)ⁱ f(vᵢ)(e, v₀, …, v̂ᵢ, …, vₙ)`. -/
theorem alternatizeUncurryFin_apply_vecCons (f : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F) (e : E)
    (v : Fin (n + 1) → E) :
    alternatizeUncurryFin f (Matrix.vecCons e v) = f e v -
      ∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) • f (v i) (Matrix.vecCons e (i.removeNth v)) := by
  -- `Matrix.vecCons` is `Fin.cons`, so `Fin.removeNth_succ_cons` applies.
  have hrem (i : Fin (n + 1)) :
      Fin.removeNth i.succ (Matrix.vecCons e v) = Matrix.vecCons e (i.removeNth v) :=
    Fin.removeNth_succ_cons i e v
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Fin.tail_vecCons, Fin.val_succ, pow_succ, Matrix.cons_val_succ, hrem, mul_neg_one, neg_smul,
    ← Int.cast_smul_eq_zsmul 𝕜, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.sum_neg_distrib,
    sub_eq_add_neg]

end ContinuousAlternatingMap
