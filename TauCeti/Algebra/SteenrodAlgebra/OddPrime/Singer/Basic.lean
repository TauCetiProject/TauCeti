/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.Singer.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.SteenrodAlgebra.Singer.Expansion

/-!
# The Singer construction at an odd prime

Let `p` be an odd prime and `M` a module over the mod `p` Steenrod algebra. The *Singer
construction* `R₊(M)` is the suspension of `Λ(x) ⊗ 𝔽_p[y, y⁻¹] ⊗ M`, where `x` has degree one and
`y` has degree two. On the desuspension `Σ⁻¹ R₊(M)` the Steenrod algebra acts by
`β (x y^r ⊗ a) = y^(r + 1) ⊗ a`, `β (y^r ⊗ a) = 0` and

* `P^s (x y^r ⊗ a) = ∑_j (r - (p - 1) j choose s - p j) x y^(r + (p - 1) (s - j)) ⊗ P^j a`,
* `P^s (y^r ⊗ a) = ∑_j (r - (p - 1) j choose s - p j) y^(r + (p - 1) (s - j)) ⊗ P^j a
    + ∑_j (r - 1 - (p - 1) j choose s - 1 - p j) x y^(r - 1 + (p - 1) (s - j)) ⊗ β P^j a`,

in which the binomial coefficients have integral upper argument and vanish for negative lower
argument. The suspension changes the sign of `β`, since `β` has odd degree, and leaves `P^s`
unchanged. The action constructed in this file is the one on `R₊(M)`, so here
`β (x y^r ⊗ a) = -y^(r + 1) ⊗ a`.

With this sign there is a natural linear map `ε : R₊(M) → M`, the augmentation. For `n ≥ 0` it is
given by `ε (x y^((p - 1) n - 1) ⊗ a) = (-1)^n P^n a` and
`ε (y^((p - 1) n) ⊗ a) = -(-1)^n β P^n a`, and it vanishes on the other terms.

The underlying group `TauCeti.SingerModule M` is the same at every prime. It consists of the finite
sums of terms `t_d ⊗ a = TauCeti.SingerModule.single d a`, where `t_d` is the monomial of degree
`d`. At an odd prime, `t_(2 r) = y^r` and `t_(2 r + 1) = x y^r`. A grading of `M` induces the
grading `TauCeti.SingerModule.grading`, in which `t_d ⊗ a` has degree `d + 1 + |a|`. The modules
here need neither a grading nor an instability or finiteness condition: the sums above are finite
for every `M`. Nothing in this file needs `p` to be odd, but the Singer construction at the prime 2
is a module over a different algebra; see `TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Basic`.

## Main definitions

* `TauCeti.SingerModule.OddPrime.instModule`: the action of the mod `p` Steenrod algebra on
  `TauCeti.SingerModule M`.
* `TauCeti.SingerModule.OddPrime.map`: functoriality.
* `TauCeti.SingerModule.OddPrime.augmentation`: the augmentation `ε`.

## Main results

* `TauCeti.SingerModule.OddPrime.bockstein_smul_single_two_mul_add_one`,
  `TauCeti.SingerModule.OddPrime.reducedPower_smul_single_two_mul_add_one`,
  `TauCeti.SingerModule.OddPrime.reducedPower_succ_smul_single_two_mul`: Singer's formulas for the
  action.
* `TauCeti.SingerModule.OddPrime.reducedPower_smul_single_zmod`: the reduced powers on `R₊(𝔽_p)`.
* `TauCeti.SingerModule.OddPrime.map_exact`: the Singer construction preserves exact sequences.
* `TauCeti.SingerModule.OddPrime.augmentation_map`: the augmentation is natural.
* `TauCeti.SingerModule.OddPrime.exists_mem_ker_augmentation_map_eq`: a surjective map induces a
  surjective map between the kernels of the augmentations.
* `TauCeti.SingerModule.OddPrime.augmentation_surjective`: the augmentation is surjective.
* `TauCeti.SingerModule.OddPrime.map_augmentation_grading`: the augmentation is surjective in every
  degree.

## The proof

As at the prime 2, the Adem relations are checked on series which may be infinite in the negative
direction, with the action given by the Cartan formula, `P^i y^q = (q choose i) y^(q + (p - 1) i)`,
`P^i x = 0` for `i > 0` and `β x = y`. The module `R₊(M)` embeds into these series by

* `x y^r ⊗ a ↦ ∑_j (-1)^j x y^(r - (p - 1) j) ⊗ P^j a`,
* `y^r ⊗ a ↦ ∑_j (-1)^j (y^(r - (p - 1) j) ⊗ P^j a - x y^(r - 1 - (p - 1) j) ⊗ β P^j a)`.

This is the expansion of `TauCeti.Algebra.SteenrodAlgebra.Singer.Expansion`, followed by the change
of coordinates `1 - x y⁻¹ ⊗ β`. That it takes Singer's formulas to the Cartan formula is a form of
the two Adem relations with arbitrary parameters; for the terms with `β P^j` it is
`TauCeti.IsAdemFamily.sum_antidiagonal_choose_smul_add_eq`. The augmentation is the coefficient of
`x y⁻¹`.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Finset OddPrimeSteenrodAlgebra

namespace SingerModule

namespace OddPrime

variable {p : ℕ} {M N P : Type*} [AddCommGroup M] [Module (OddPrimeSteenrodAlgebra p) M]
  [AddCommGroup N] [Module (OddPrimeSteenrodAlgebra p) N] [AddCommGroup P]
  [Module (OddPrimeSteenrodAlgebra p) P]

/-! ### Operators on series -/

section Series

variable (p M) in
/-- The operator `β` on a module. -/
private def bocksteinAddHom : M →+ M :=
  DistribSMul.toAddMonoidHom M (bockstein : OddPrimeSteenrodAlgebra p)

variable (p M) in
/-- The operators `P^i` on a module. -/
private def powerAddHom (i : ℕ) : M →+ M :=
  DistribSMul.toAddMonoidHom M (reducedPower i : OddPrimeSteenrodAlgebra p)

private theorem bocksteinAddHom_bocksteinAddHom (a : M) :
    bocksteinAddHom p M (bocksteinAddHom p M a) = 0 := by
  simp [bocksteinAddHom]

private theorem powerAddHom_zero (a : M) : powerAddHom p M 0 a = a := by simp [powerAddHom]

private theorem isAdemFamily_powerAddHom (a : M) :
    IsAdemFamily p fun i j ↦ powerAddHom p M i (powerAddHom p M j a) := by
  simpa [powerAddHom] using isAdemFamily_reducedPower_smul a

variable (p M) in
/-- The commutators `P^i β - β P^i`. -/
private def commutatorAddHom (i : ℕ) : M →+ M :=
  (powerAddHom p M i).comp (bocksteinAddHom p M) - (bocksteinAddHom p M).comp (powerAddHom p M i)

private theorem commutatorAddHom_apply (i : ℕ) (a : M) : commutatorAddHom p M i a =
    powerAddHom p M i (bocksteinAddHom p M a) - bocksteinAddHom p M (powerAddHom p M i a) := by
  simp [commutatorAddHom]

private theorem commutatorAddHom_zero (a : M) : commutatorAddHom p M 0 a = 0 := by
  simp [commutatorAddHom_apply, powerAddHom_zero]

private theorem isAdemFamily_commutatorAddHom [Fact p.Prime] (a : M) :
    IsAdemFamily p fun i j ↦ commutatorAddHom p M (i + 1) (powerAddHom p M j a) := by
  simpa [commutatorAddHom, powerAddHom, bocksteinAddHom] using
    isAdemFamily_reducedPower_smul_bockstein_smul_sub a

variable (p M) in
/-- The Bockstein on the suspension of the group of series. It is given by the Cartan formula with
`β x = y`, with the opposite sign because of the suspension. -/
private def seriesBockstein : (ℤ → M) →+ (ℤ → M) :=
  AddMonoidHom.pi fun m ↦ if Even m then
    -(bocksteinAddHom p M).comp (Pi.evalAddMonoidHom (fun _ : ℤ ↦ M) m) -
      Pi.evalAddMonoidHom (fun _ : ℤ ↦ M) (m - 1)
  else (bocksteinAddHom p M).comp (Pi.evalAddMonoidHom (fun _ : ℤ ↦ M) m)

private theorem seriesBockstein_apply (F : ℤ → M) (m : ℤ) : seriesBockstein p M F m =
    if Even m then -bocksteinAddHom p M (F m) - F (m - 1) else bocksteinAddHom p M (F m) := by
  rw [seriesBockstein, AddMonoidHom.pi_apply]
  split_ifs <;> simp

/-- The commutator of `β` with the reduced powers, on series. -/
private theorem cartanHom_seriesBockstein_sub [Fact p.Prime] (s : ℕ) (F : ℤ → M) (m : ℤ) :
    (cartanHom p 2 (powerAddHom p M) (s + 1) (seriesBockstein p M F) -
        seriesBockstein p M (cartanHom p 2 (powerAddHom p M) (s + 1) F)) m =
      if Even m then -(cartanHom p 2 (fun i ↦ commutatorAddHom p M (i + 1)) s F m +
          cartanHom p 2 (powerAddHom p M) s F (m - 1 - (2 * (p - 1) : ℕ)))
        else cartanHom p 2 (fun i ↦ commutatorAddHom p M (i + 1)) s F m := by
  have hE (i : ℕ) : Even (m - (2 * (p - 1) : ℕ) * i) ↔ Even m := by simp [Int.even_sub]
  rw [← cartanHom_succ (T := commutatorAddHom p M) commutatorAddHom_zero, Pi.sub_apply,
    seriesBockstein_apply]
  split_ifs with hm
  · have hm' : m / (2 : ℕ) = (m - 1) / (2 : ℕ) + 1 := by have := hm.two_dvd; lia
    have h := cartanHom_succ_comp_sub_apply (powerAddHom p M) (Fact.out : p.Prime).pos hm' s F
    rw [← sub_eq_iff_eq_add'] at h
    rw [← h]
    simp only [cartanHom_apply, seriesBockstein_apply, hE, hm, ite_true, commutatorAddHom_apply,
      map_sub, map_neg, map_sum, map_zsmul, smul_sub, smul_neg, sum_sub_distrib, sum_neg_distrib]
    abel
  · simp only [cartanHom_apply, seriesBockstein_apply, hE, hm, ite_false, commutatorAddHom_apply,
      map_sum, map_zsmul, smul_sub, sum_sub_distrib]

/-- The second Adem relation on series. -/
private theorem isAdemFamily_cartanHom_seriesBockstein [Fact p.Prime] (F : ℤ → M) :
    IsAdemFamily p fun i j ↦
      cartanHom p 2 (powerAddHom p M) (i + 1)
          (seriesBockstein p M (cartanHom p 2 (powerAddHom p M) j F)) -
        seriesBockstein p M (cartanHom p 2 (powerAddHom p M) (i + 1)
          (cartanHom p 2 (powerAddHom p M) j F)) := by
  have hM (x : M) : p • x = 0 := OddPrimeSteenrodAlgebra.nsmul_eq_zero p x
  have h₁ := isAdemFamily_cartanHom (k := 2) two_ne_zero hM isAdemFamily_powerAddHom F
  have h₂ := isAdemFamily_cartanHom (k := 2) two_ne_zero hM isAdemFamily_commutatorAddHom F
  refine .pi fun m ↦ ?_
  simp only [cartanHom_seriesBockstein_sub]
  split_ifs with hm
  · exact ((h₂.map (Pi.evalAddMonoidHom _ m)).add (h₁.map (Pi.evalAddMonoidHom _ _))).map
      (-AddMonoidHom.id M)
  · exact h₂.map (Pi.evalAddMonoidHom _ m)

variable (p) in
/-- The change of coordinates `1 - x y⁻¹ ⊗ β` on series, which takes `y^r ⊗ a` to
`y^r ⊗ a - x y^(r - 1) ⊗ β a` and fixes `x y^r ⊗ a`. -/
private def shear : (ℤ → M) →+ (ℤ → M) :=
  AddMonoidHom.pi fun m ↦ Pi.evalAddMonoidHom (fun _ : ℤ ↦ M) m - if Even m then 0 else
    (bocksteinAddHom p M).comp (Pi.evalAddMonoidHom (fun _ : ℤ ↦ M) (m + 1))

private theorem shear_apply (F : ℤ → M) (m : ℤ) :
    shear p F m = F m - if Even m then 0 else bocksteinAddHom p M (F (m + 1)) := by
  rw [shear, AddMonoidHom.pi_apply]
  split_ifs <;> simp

private theorem shear_injective : Function.Injective (shear p (M := M)) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  have h (m : ℤ) (hm : Even m) : F m = 0 := by simpa [shear_apply, hm] using congrFun hF m
  funext m
  by_cases hm : Even m
  · exact h m hm
  · simpa [shear_apply, hm, h (m + 1) (by simpa [Int.even_add_one] using hm)] using congrFun hF m

end Series

/-! ### The action -/

section Action

/-- The operator `β` on the Singer construction: `x y^r ⊗ a ↦ -y^(r + 1) ⊗ a` and
`y^r ⊗ a ↦ 0`. -/
private def bocksteinHom : SingerModule M →+ SingerModule M :=
  liftAddHom fun d ↦ if Even d then 0 else -single (d + 1)

private theorem bocksteinHom_single (d : ℤ) (a : M) :
    bocksteinHom (single d a) = if Even d then 0 else -single (d + 1) a := by
  rw [bocksteinHom, liftAddHom_single]
  split_ifs <;> simp

variable (p) in
/-- The part of the operator `P^(s + 1)` on the Singer construction which involves `β P^j`. -/
private def powerBocksteinHom (s : ℕ) : SingerModule M →+ SingerModule M :=
  liftAddHom fun d ↦ if Even d then ∑ j ∈ range (s / p + 1),
    Ring.choose ((d - 1) / (2 : ℕ) - (p - 1) * j : ℤ) (s - p * j) •
      (single (d - 1 + (2 * (p - 1) : ℕ) * (s + 1 : ℕ) - (2 * (p - 1) : ℕ) * j)).comp
        ((bocksteinAddHom p M).comp (powerAddHom p M j)) else 0

private theorem powerBocksteinHom_single (s : ℕ) (d : ℤ) (a : M) :
    powerBocksteinHom p s (single d a) = if Even d then ∑ j ∈ range (s / p + 1),
      Ring.choose ((d - 1) / (2 : ℕ) - (p - 1) * j : ℤ) (s - p * j) •
        single (d - 1 + (2 * (p - 1) : ℕ) * (s + 1 : ℕ) - (2 * (p - 1) : ℕ) * j)
          (bocksteinAddHom p M (powerAddHom p M j a)) else 0 := by
  rw [powerBocksteinHom, liftAddHom_single]
  split_ifs <;> simp

variable (p) in
/-- The operator `P^s` on the Singer construction. -/
private def powerHom : ℕ → SingerModule M →+ SingerModule M
  | 0 => .id _
  | s + 1 => singerHom p 2 (powerAddHom p M) (s + 1) + powerBocksteinHom p s

variable (p) in
/-- The expansion of the Singer construction into series. -/
private def toSeries : SingerModule M →+ (ℤ → M) :=
  (shear p).comp (expansion (2 * (p - 1)) (powerAddHom p M))

/-- The expansion of `t_d ⊗ a` has only terms of the parity of `d`. -/
private theorem expansion_single_of_parity {d m : ℤ} (h : ¬(Even m ↔ Even d)) (a : M) :
    expansion (2 * (p - 1)) (powerAddHom p M) (single d a) m = 0 :=
  expansion_single_eq_zero _ (fun n hn ↦ h (by simp [hn, Int.even_sub])) a

private theorem nsmul_eq_zero' (v : SingerModule M) : p • v = 0 :=
  ext fun r ↦ by rw [map_nsmul, OddPrimeSteenrodAlgebra.nsmul_eq_zero, map_zero]

private theorem bocksteinHom_bocksteinHom (v : SingerModule M) :
    bocksteinHom (bocksteinHom v) = 0 := by
  suffices h : (bocksteinHom.comp bocksteinHom : SingerModule M →+ _) = 0 from
    DFunLike.congr_fun h v
  refine addHom_ext fun d ↦ AddMonoidHom.ext fun a ↦ ?_
  by_cases hd : Even d <;> simp [bocksteinHom_single, hd]

private theorem expansion_powerBocksteinHom_of_even {d m : ℤ} (hm : Even m) (s : ℕ) (a : M) :
    expansion (2 * (p - 1)) (powerAddHom p M) (powerBocksteinHom p s (single d a)) m = 0 := by
  rw [powerBocksteinHom_single]
  split_ifs with hd
  · refine expansion_sum_smul_single_eq_zero _ (fun n hn ↦ ?_) _ _ _
    exact (by simpa [hn, Int.even_sub, Int.even_add] using hm : ¬Even d) hd
  · simp

/-- If a series has no terms in degrees of the parity of `m`, the operators given by the Cartan
formula take it to a series with no term in degree `m`. -/
private theorem cartanHom_eq_zero_of_parity (s : ℕ) {F : ℤ → M} {m : ℤ}
    (hF : ∀ m', (Even m' ↔ Even m) → F m' = 0) :
    cartanHom p 2 (powerAddHom p M) s F m = 0 :=
  (cartanHom_congr (G := 0) _ fun i ↦ hF _ (by simp [Int.even_sub])).trans (by simp)

private theorem toSeries_bocksteinHom (v : SingerModule M) :
    toSeries p (bocksteinHom v) = seriesBockstein p M (toSeries p v) := by
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single d a =>
    funext m
    have hshift : expansion (2 * (p - 1)) (powerAddHom p M) (single (d + 1) a) m =
        expansion (2 * (p - 1)) (powerAddHom p M) (single d a) (m - 1) := by
      simp only [expansion_single, sub_le_iff_le_add, sub_sub_eq_add_sub, add_sub_right_comm]
    have hshift' : expansion (2 * (p - 1)) (powerAddHom p M) (single (d + 1) a) (m + 1) =
        expansion (2 * (p - 1)) (powerAddHom p M) (single d a) m := by
      simp only [expansion_single, add_le_add_iff_right, add_sub_add_right_eq_sub]
    have hm₁ : Even (m - 1) ↔ ¬Even m := by simp
    rw [bocksteinHom_single, seriesBockstein_apply]
    simp only [toSeries, AddMonoidHom.comp_apply]
    by_cases hd : Even d
    · -- Both sides vanish.
      rw [ite_eq_left hd, map_zero, map_zero, Pi.zero_apply]
      by_cases hm : Even m
      · have h : expansion (2 * (p - 1)) (powerAddHom p M) (single d a) (m - 1) = 0 :=
          expansion_single_of_parity (by simp [hm₁, hm, hd]) a
        simp [shear_apply, hm, hm₁, h]
      · have h : expansion (2 * (p - 1)) (powerAddHom p M) (single d a) m = 0 :=
          expansion_single_of_parity (by simp [hm, hd]) a
        simp only [shear_apply, hm, ite_false, h, zero_sub, map_neg,
          bocksteinAddHom_bocksteinAddHom, neg_zero]
    · rw [ite_eq_right hd, map_neg, map_neg, Pi.neg_apply]
      by_cases hm : Even m
      · -- Both sides are the coefficient of `t_(m - 1)`, up to the sign.
        have h : expansion (2 * (p - 1)) (powerAddHom p M) (single d a) m = 0 :=
          expansion_single_of_parity (by simp [hm, hd]) a
        simp [shear_apply, hm, hm₁, hshift, h]
      · -- Both sides are the image of the coefficient of `t_m` under `β`.
        have h : expansion (2 * (p - 1)) (powerAddHom p M) (single d a) (m - 1) = 0 :=
          expansion_single_of_parity (by simp [hm₁, hm, hd]) a
        simp only [shear_apply, hm, ite_false, hshift, hshift', h, zero_sub, neg_neg, map_sub,
          bocksteinAddHom_bocksteinAddHom, sub_zero]

private theorem toSeries_injective : Function.Injective (toSeries p (M := M)) :=
  shear_injective.comp (expansion_injective fun a b h ↦ by simpa [powerAddHom] using h)

variable [Fact p.Prime]

private theorem step_ne_zero (p : ℕ) [Fact p.Prime] : 2 * (p - 1) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'

/-- The second Adem relation in terms of the expansion of `t_d ⊗ a`, for even `d`. For odd `m` it
compares the coefficients of `t_m` in the two expressions for `P^(s + 1) (t_d ⊗ a)`; for even `m`
all terms vanish. -/
private theorem expansion_powerBocksteinHom_add {d : ℤ} (hd : Even d) (m : ℤ) (s : ℕ)
    (a : M) :
    expansion (2 * (p - 1)) (powerAddHom p M) (powerBocksteinHom p s (single d a)) m +
        cartanHom p 2 (powerAddHom p M) (s + 1) (fun i ↦ bocksteinAddHom p M
          (expansion (2 * (p - 1)) (powerAddHom p M) (single d a) (i + 1))) m =
      bocksteinAddHom p M (cartanHom p 2 (powerAddHom p M) (s + 1)
        (expansion (2 * (p - 1)) (powerAddHom p M) (single d a)) (m + 1)) := by
  have hp := (Fact.out : p.Prime).pos
  have hc := step_ne_zero p
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule (OddPrimeSteenrodAlgebra.nsmul_eq_zero p)
  rw [powerBocksteinHom_single, ite_eq_left hd]
  by_cases h : ∃ n : ℕ, m = d - 1 + (2 * (p - 1) : ℕ) * (s + 1 : ℕ) - (2 * (p - 1) : ℕ) * n
  · obtain ⟨n, rfl⟩ := h
    have hd' : d / (2 : ℕ) = (d - 1) / (2 : ℕ) + 1 := by have := hd.two_dvd; lia
    have he : d - 1 + (2 * (p - 1) : ℕ) * (s + 1 : ℕ) - (2 * (p - 1) : ℕ) * n + 1 =
      d + (2 * (p - 1) : ℕ) * (s + 1 : ℕ) - (2 * (p - 1) : ℕ) * n := by ring
    have h₁ (l : ℕ) : d - 1 - (2 * (p - 1) : ℕ) * l + 1 = d - (2 * (p - 1) : ℕ) * l := by ring
    have h₂ (l : ℕ) : d - 1 + (2 * (p - 1) : ℕ) * l + 1 = d + (2 * (p - 1) : ℕ) * l := by ring
    rw [he, expansion_sum_choose_smul_single_apply_sub _ hp hc
        (fun j ↦ bocksteinAddHom p M (powerAddHom p M j a)),
      cartanHom_apply_add_sub (S := fun l ↦ bocksteinAddHom p M (powerAddHom p M l a)) _
        (fun l ↦ by rw [h₁, expansion_single_apply_sub _ hc, map_zsmul])
        (fun l hl ↦ by rw [h₂, expansion_single_apply_add_eq_zero _ hc _ hl, map_zero]),
      cartanHom_apply_add_sub _ (fun l ↦ expansion_single_apply_sub _ hc d l a)
        (fun l hl ↦ expansion_single_apply_add_eq_zero _ hc d hl a), hd', map_sum]
    simp only [map_zsmul]
    exact IsAdemFamily.sum_antidiagonal_choose_smul_add_eq
      ((isAdemFamily_powerAddHom a).map (bocksteinAddHom p M))
      (b := fun i j ↦ powerAddHom p M i (bocksteinAddHom p M (powerAddHom p M j a)))
      (by simpa only [commutatorAddHom_apply] using! isAdemFamily_commutatorAddHom a)
      (fun j ↦ by simp [powerAddHom_zero]) n s _
  · push Not at h
    rw [cartanHom_apply_eq_zero (e := d - 1) _ (fun i hi ↦ ?_) h,
      cartanHom_apply_eq_zero (e := d) _ (fun i hi ↦ expansion_single_eq_zero _ hi a)
        fun n hn ↦ h n (by linear_combination hn), map_zero, add_zero]
    · exact expansion_sum_smul_single_eq_zero _ h _ _ _
    · rw [expansion_single_eq_zero, map_zero]
      exact fun l hl ↦ hi l (by linear_combination hl)

private theorem toSeries_powerHom (s : ℕ) (v : SingerModule M) :
    toSeries p (powerHom p s v) = cartanHom p 2 (powerAddHom p M) s (toSeries p v) := by
  rcases s with - | s
  · exact funext fun m ↦ by simp [powerHom, powerAddHom_zero]
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single d a =>
    funext m
    have hE (i : ℕ) : Even (m - (2 * (p - 1) : ℕ) * i) ↔ Even m := by simp [Int.even_sub]
    simp only [toSeries, powerHom, AddMonoidHom.comp_apply, add_apply, map_add, Pi.add_apply,
      shear_apply,
      expansion_singerHom two_ne_zero (OddPrimeSteenrodAlgebra.nsmul_eq_zero p)
        isAdemFamily_powerAddHom]
    by_cases hm : Even m
    · rw [ite_eq_left hm, ite_eq_left hm, expansion_powerBocksteinHom_of_even hm, sub_zero,
        sub_zero, add_zero]
      exact cartanHom_congr _ fun i ↦ by rw [shear_apply, ite_eq_left ((hE i).2 hm), sub_zero]
    have hm' : Even (m + 1) := Int.even_add_one.2 hm
    rw [ite_eq_right hm, ite_eq_right hm, expansion_powerBocksteinHom_of_even hm', map_zero,
      sub_zero]
    by_cases hd : Even d
    · have h : cartanHom p 2 (powerAddHom p M) (s + 1)
            (shear p (expansion (2 * (p - 1)) (powerAddHom p M) (single d a))) m =
          -cartanHom p 2 (powerAddHom p M) (s + 1) (fun i ↦ bocksteinAddHom p M
            (expansion (2 * (p - 1)) (powerAddHom p M) (single d a) (i + 1))) m := by
        rw [← Pi.neg_apply, ← map_neg]
        exact cartanHom_congr _ fun i ↦ by
          rw [shear_apply, ite_eq_right (by rwa [hE]), expansion_single_of_parity (by simp_all)]
          simp
      rw [h, ← expansion_powerBocksteinHom_add hd,
        cartanHom_eq_zero_of_parity _ fun i hi ↦ expansion_single_of_parity (by simp_all) a]
      abel
    · rw [powerBocksteinHom_single, ite_eq_right hd, map_zero, Pi.zero_apply, add_zero,
        cartanHom_eq_zero_of_parity (m := m + 1) _ fun i hi ↦
          expansion_single_of_parity (by simp_all) a, map_zero, sub_zero]
      exact cartanHom_congr _ fun i ↦ by
        rw [shear_apply, ite_eq_right (by rwa [hE]), expansion_single_of_parity (m := _ + 1)
          (by simp_all), map_zero, sub_zero]

private theorem isAdemFamily_powerHom (v : SingerModule M) :
    IsAdemFamily p fun i j ↦ powerHom p i (powerHom p j v) :=
  .of_map_injective (toSeries_injective (p := p)) <| by
    simpa only [toSeries_powerHom] using isAdemFamily_cartanHom two_ne_zero
      (OddPrimeSteenrodAlgebra.nsmul_eq_zero p) isAdemFamily_powerAddHom (toSeries p v)

private theorem isAdemFamily_powerHom_bocksteinHom_sub (v : SingerModule M) :
    IsAdemFamily p fun i j ↦ powerHom p (i + 1) (bocksteinHom (powerHom p j v)) -
      bocksteinHom (powerHom p (i + 1) (powerHom p j v)) :=
  .of_map_injective (toSeries_injective (p := p)) <| by
    simpa only [map_sub, toSeries_powerHom, toSeries_bocksteinHom] using
      isAdemFamily_cartanHom_seriesBockstein (toSeries p v)

/-- The Singer construction of a module over the mod `p` Steenrod algebra at an odd prime `p` is a
module over this algebra. The action is given by
`TauCeti.SingerModule.OddPrime.bockstein_smul_single_two_mul`,
`TauCeti.SingerModule.OddPrime.bockstein_smul_single_two_mul_add_one`,
`TauCeti.SingerModule.OddPrime.reducedPower_succ_smul_single_two_mul` and
`TauCeti.SingerModule.OddPrime.reducedPower_smul_single_two_mul_add_one`. -/
@[no_expose] instance instModule : Module (OddPrimeSteenrodAlgebra p) (SingerModule M) :=
  moduleOfOperations nsmul_eq_zero' bocksteinHom (powerHom p) bocksteinHom_bocksteinHom
    (fun _ ↦ rfl) isAdemFamily_powerHom isAdemFamily_powerHom_bocksteinHom_sub

private theorem bockstein_smul_eq (v : SingerModule M) :
    (bockstein : OddPrimeSteenrodAlgebra p) • v = bocksteinHom v :=
  moduleOfOperations_bockstein_smul _ _ _ _ _ _ _ v

private theorem reducedPower_smul_eq (s : ℕ) (v : SingerModule M) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • v = powerHom p s v :=
  moduleOfOperations_reducedPower_smul _ _ _ _ _ _ _ s v

/-- The operator `β` on the terms `y^r ⊗ a`, where `y^r` has degree `2 r`. -/
@[simp]
theorem bockstein_smul_single_two_mul (r : ℤ) (a : M) :
    (bockstein : OddPrimeSteenrodAlgebra p) • single (2 * r) a = 0 := by
  simp [bockstein_smul_eq, bocksteinHom_single]

/-- The operator `β` on the terms `x y^r ⊗ a`, where `x y^r` has degree `2 r + 1`. The sign comes
from the suspension. -/
@[simp]
theorem bockstein_smul_single_two_mul_add_one (r : ℤ) (a : M) :
    (bockstein : OddPrimeSteenrodAlgebra p) • single (2 * r + 1) a = -single (2 * (r + 1)) a := by
  rw [bockstein_smul_eq, bocksteinHom_single, ite_eq_right (by simp),
    show 2 * r + 1 + 1 = 2 * (r + 1) by ring]

private theorem natCast_step (p : ℕ) [Fact p.Prime] :
    ((2 * (p - 1) : ℕ) : ℤ) = 2 * ((p : ℤ) - 1) := by
  rw [Nat.cast_mul, Nat.cast_pred (Fact.out : p.Prime).pos, Nat.cast_ofNat]

/-- **Singer's formula** for the action of the reduced powers on the terms `x y^r ⊗ a`, where
`x y^r` has degree `2 r + 1`. -/
theorem reducedPower_smul_single_two_mul_add_one (s : ℕ) (r : ℤ) (a : M) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • single (2 * r + 1) a =
      ∑ j ∈ range (s / p + 1), Ring.choose (r - (p - 1) * j) (s - p * j) •
        single (2 * (r + (p - 1) * (s - j)) + 1)
          ((reducedPower j : OddPrimeSteenrodAlgebra p) • a) := by
  have h : powerHom p s (single (2 * r + 1) a) =
      singerHom p 2 (powerAddHom p M) s (single (2 * r + 1) a) := by
    rcases s with - | s
    · simp [powerHom, powerAddHom_zero]
    · simp [powerHom, powerBocksteinHom_single]
  rw [reducedPower_smul_eq, h, singerHom_single]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show (2 * r + 1) / (2 : ℕ) = r by lia, natCast_step,
    show 2 * r + 1 + 2 * ((p : ℤ) - 1) * s - 2 * (p - 1) * j = 2 * (r + (p - 1) * (s - j)) + 1 by
      ring]
  simp [powerAddHom]

/-- **Singer's formula** for the action of the reduced powers on the terms `y^r ⊗ a`, where `y^r`
has degree `2 r`. For `P^0 = 1` see `TauCeti.OddPrimeSteenrodAlgebra.reducedPower_zero`. -/
theorem reducedPower_succ_smul_single_two_mul (s : ℕ) (r : ℤ) (a : M) :
    (reducedPower (s + 1) : OddPrimeSteenrodAlgebra p) • single (2 * r) a =
      ∑ j ∈ range ((s + 1) / p + 1), Ring.choose (r - (p - 1) * j) (s + 1 - p * j) •
        single (2 * (r + (p - 1) * (s + 1 - j)))
          ((reducedPower j : OddPrimeSteenrodAlgebra p) • a) +
      ∑ j ∈ range (s / p + 1), Ring.choose (r - 1 - (p - 1) * j) (s - p * j) •
        single (2 * (r - 1 + (p - 1) * (s + 1 - j)) + 1)
          ((bockstein : OddPrimeSteenrodAlgebra p) •
            (reducedPower j : OddPrimeSteenrodAlgebra p) • a) := by
  rw [reducedPower_smul_eq, powerHom, add_apply, singerHom_single, powerBocksteinHom_single,
    ite_eq_left (by simp)]
  congr 1 <;> refine sum_congr rfl fun j _ ↦ ?_
  · rw [show (2 * r) / (2 : ℕ) = r by lia, natCast_step, Nat.cast_add_one,
      show 2 * r + 2 * ((p : ℤ) - 1) * (s + 1) - 2 * (p - 1) * j =
        2 * (r + (p - 1) * (s + 1 - j)) by ring]
    simp [powerAddHom]
  · rw [show (2 * r - 1) / (2 : ℕ) = r - 1 by lia, natCast_step, Nat.cast_add_one,
      show 2 * r - 1 + 2 * ((p : ℤ) - 1) * (s + 1) - 2 * (p - 1) * j =
        2 * (r - 1 + (p - 1) * (s + 1 - j)) + 1 by ring]
    simp [powerAddHom, bocksteinAddHom]

/-- If `β` and the reduced powers of positive degree vanish on `a`, then the reduced powers act on
`t_d ⊗ a` as they do on the monomial `t_d`, by `P^s t_d = (⌊d / 2⌋ choose s) t_(d + 2 (p - 1) s)`.
Here `⌊d / 2⌋` is the exponent of `y` in `t_d`. -/
theorem reducedPower_smul_single_of_forall {a : M}
    (hβ : (bockstein : OddPrimeSteenrodAlgebra p) • a = 0)
    (hP : ∀ i, 0 < i → (reducedPower i : OddPrimeSteenrodAlgebra p) • a = 0) (s : ℕ) (d : ℤ) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • single d a =
      Ring.choose (d / 2) s • single (d + 2 * (p - 1) * s) a := by
  have hP' (i : ℕ) (hi : i ≠ 0) : powerAddHom p M i a = 0 := by
    simpa [powerAddHom] using hP i (Nat.pos_of_ne_zero hi)
  have h : singerHom p 2 (powerAddHom p M) s (single d a) =
      Ring.choose (d / 2) s • single (d + 2 * (p - 1) * s) a := by
    rw [singerHom_single, sum_eq_single 0 (fun j _ hj ↦ by rw [hP' j hj, map_zero, smul_zero])
      (by simp), powerAddHom_zero, natCast_step]
    simp
  rw [reducedPower_smul_eq, ← h]
  rcases s with - | s
  · simp [powerHom, powerAddHom_zero]
  · rw [powerHom, add_apply, add_eq_left, powerBocksteinHom_single]
    split_ifs
    · refine sum_eq_zero fun j _ ↦ ?_
      obtain rfl | hj := eq_or_ne j 0
      · rw [powerAddHom_zero, show bocksteinAddHom p M a = 0 by simpa [bocksteinAddHom] using hβ,
          map_zero, smul_zero]
      · rw [hP' j hj, map_zero, map_zero, smul_zero]
    · rfl

/-- **The reduced powers on `R₊(𝔽_p)`**:
`P^s (t_d ⊗ a) = (⌊d / 2⌋ choose s) t_(d + 2 (p - 1) s) ⊗ a`.
Here `⌊d / 2⌋` is the exponent of `y` in `t_d`. -/
@[simp]
theorem reducedPower_smul_single_zmod (s : ℕ) (d : ℤ) (a : ZMod p) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • single d a =
      Ring.choose (d / 2) s • single (d + 2 * (p - 1) * s) a :=
  reducedPower_smul_single_of_forall (bockstein_smul_zmod p a)
    (fun _ hi ↦ reducedPower_smul_zmod p hi.ne' a) s d

/-! ### Coefficients -/

/-- The coefficients of `β v` at the monomials `y^r`. -/
@[simp]
theorem coeff_two_mul_bockstein_smul (r : ℤ) (v : SingerModule M) :
    coeff (2 * r) ((bockstein : OddPrimeSteenrodAlgebra p) • v) = -coeff (2 * r - 1) v := by
  rw [bockstein_smul_eq]
  induction v using induction with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, neg_add]
  | single d a =>
    rw [bocksteinHom_single, coeff_single]
    split_ifs with hd h h
    · obtain ⟨k, hk⟩ := hd
      lia
    · simp
    · simp [h]
    · simp [show d + 1 ≠ 2 * r by lia]

/-- The coefficients of `β v` at the monomials `x y^r` vanish. -/
@[simp]
theorem coeff_two_mul_add_one_bockstein_smul (r : ℤ) (v : SingerModule M) :
    coeff (2 * r + 1) ((bockstein : OddPrimeSteenrodAlgebra p) • v) = 0 := by
  rw [bockstein_smul_eq]
  induction v using induction with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single d a =>
    rw [bocksteinHom_single]
    split_ifs with hd
    · simp
    · rw [map_neg, coeff_single_of_ne (by grind), neg_zero]

private theorem coeff_powerBocksteinHom (s : ℕ) (t : ℤ) (v : SingerModule M) :
    coeff t (powerBocksteinHom p s v) = if Even t then 0 else ∑ j ∈ range (s / p + 1),
      Ring.choose (t / (2 : ℕ) - (p - 1) * (s + 1 : ℕ) : ℤ) (s - p * j) •
        bocksteinAddHom p M (powerAddHom p M j
          (coeff (t + 1 - 2 * (p - 1) * (s + 1 : ℕ) + 2 * (p - 1) * j) v)) := by
  induction v using induction with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, map_add, hv, hw]
    split_ifs <;> simp [sum_add_distrib]
  | single d a =>
    have hE (j : ℕ) (h : d = t + 1 - 2 * (p - 1) * (s + 1 : ℕ) + 2 * (p - 1) * j) :
        Even d ↔ ¬Even t := by
      rw [h]
      simp [Int.even_sub, Int.even_add]
    have hd' (j : ℕ) : d - 1 = t - 2 * (p - 1) * (s + 1 : ℕ) + 2 * (p - 1) * j ↔
        d = t + 1 - 2 * (p - 1) * (s + 1 : ℕ) + 2 * (p - 1) * j :=
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [powerBocksteinHom_single]
    by_cases hd : Even d
    · rw [ite_eq_left hd, coeff_sum_choose_smul_single (Fact.out : p.Prime).pos two_ne_zero]
      simp only [natCast_step, hd']
      split_ifs with ht
      · refine sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right fun h ↦ (hE j h).1 hd ht, smul_zero]
      · simp only [coeff_single, apply_ite (powerAddHom p M _), apply_ite (bocksteinAddHom p M),
          map_zero]
    · rw [ite_eq_right hd, map_zero]
      split_ifs with ht
      · rfl
      · refine (sum_eq_zero fun j _ ↦ ?_).symm
        rw [coeff_single_of_ne fun h ↦ hd ((hE j h).2 ht)]
        simp

private theorem coeff_singerHom_powerAddHom (s : ℕ) (t : ℤ) (v : SingerModule M) :
    coeff t (singerHom p 2 (powerAddHom p M) s v) = ∑ j ∈ range (s / p + 1),
      Ring.choose (t / (2 : ℕ) - (p - 1) * s : ℤ) (s - p * j) •
        powerAddHom p M j (coeff (t - 2 * (p - 1) * s + 2 * (p - 1) * j) v) := by
  rw [coeff_singerHom _ (Fact.out : p.Prime).pos two_ne_zero, natCast_step]

/-- The coefficients of `P^s v` at the monomials `y^r`. -/
theorem coeff_two_mul_reducedPower_smul (s : ℕ) (r : ℤ) (v : SingerModule M) :
    coeff (2 * r) ((reducedPower s : OddPrimeSteenrodAlgebra p) • v) =
      ∑ j ∈ range (s / p + 1), Ring.choose (r - (p - 1) * s) (s - p * j) •
        (reducedPower j : OddPrimeSteenrodAlgebra p) •
          coeff (2 * (r - (p - 1) * (s - j))) v := by
  have h : coeff (2 * r) (powerHom p s v) =
      coeff (2 * r) (singerHom p 2 (powerAddHom p M) s v) := by
    rcases s with - | s
    · simp [powerHom, coeff_singerHom_powerAddHom, powerAddHom_zero]
    · rw [powerHom, add_apply, map_add, coeff_powerBocksteinHom, ite_eq_left (by simp), add_zero]
  rw [reducedPower_smul_eq, h, coeff_singerHom_powerAddHom]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show (2 * r) / (2 : ℕ) = r by lia,
    show 2 * r - 2 * ((p : ℤ) - 1) * s + 2 * (p - 1) * j = 2 * (r - (p - 1) * (s - j)) by ring]
  simp [powerAddHom]

/-- The coefficients of `P^(s + 1) v` at the monomials `x y^r`. -/
theorem coeff_two_mul_add_one_reducedPower_succ_smul (s : ℕ) (r : ℤ) (v : SingerModule M) :
    coeff (2 * r + 1) ((reducedPower (s + 1) : OddPrimeSteenrodAlgebra p) • v) =
      ∑ j ∈ range ((s + 1) / p + 1), Ring.choose (r - (p - 1) * (s + 1)) (s + 1 - p * j) •
        (reducedPower j : OddPrimeSteenrodAlgebra p) •
          coeff (2 * (r - (p - 1) * (s + 1 - j)) + 1) v +
      ∑ j ∈ range (s / p + 1), Ring.choose (r - (p - 1) * (s + 1)) (s - p * j) •
        (bockstein : OddPrimeSteenrodAlgebra p) • (reducedPower j : OddPrimeSteenrodAlgebra p) •
          coeff (2 * (r + 1 - (p - 1) * (s + 1 - j))) v := by
  rw [reducedPower_smul_eq, powerHom, add_apply, map_add, coeff_singerHom_powerAddHom,
    coeff_powerBocksteinHom, ite_eq_right (by simp), show (2 * r + 1) / (2 : ℕ) = r by lia,
    Nat.cast_add_one]
  congr 1 <;> refine sum_congr rfl fun j _ ↦ ?_
  · rw [show 2 * r + 1 - 2 * ((p : ℤ) - 1) * (s + 1) + 2 * (p - 1) * j =
      2 * (r - (p - 1) * (s + 1 - j)) + 1 by ring]
    simp [powerAddHom]
  · rw [show 2 * r + 1 + 1 - 2 * ((p : ℤ) - 1) * (s + 1) + 2 * (p - 1) * j =
      2 * (r + 1 - (p - 1) * (s + 1 - j)) by ring]
    simp [powerAddHom, bocksteinAddHom]

end Action

variable [Fact p.Prime]

/-! ### Functoriality -/

/-- The linear map between Singer constructions induced by a linear map, `t_d ⊗ a ↦ t_d ⊗ f a`. -/
def map (f : M →ₗ[OddPrimeSteenrodAlgebra p] N) :
    SingerModule M →ₗ[OddPrimeSteenrodAlgebra p] SingerModule N :=
  linearMapOfOperations (mapAddHom f.toAddMonoidHom)
    (fun v ↦ ext_two_mul (by simp) (by simp))
    (fun s v ↦ ext_two_mul (by simp [coeff_two_mul_reducedPower_smul]) (by
      rcases s with - | s
      · simp
      · simp [coeff_two_mul_add_one_reducedPower_succ_smul]))

/-- The induced map is `mapAddHom` as a function. -/
theorem coe_map (f : M →ₗ[OddPrimeSteenrodAlgebra p] N) :
    ⇑(map f) = mapAddHom f.toAddMonoidHom :=
  funext fun v ↦ by rw [map, linearMapOfOperations_apply]

@[simp]
theorem coeff_map (f : M →ₗ[OddPrimeSteenrodAlgebra p] N) (r : ℤ) (v : SingerModule M) :
    coeff r (map f v) = f (coeff r v) := by
  rw [coe_map, coeff_mapAddHom, LinearMap.toAddMonoidHom_coe]

@[simp]
theorem map_single (f : M →ₗ[OddPrimeSteenrodAlgebra p] N) (r : ℤ) (a : M) :
    map f (single r a) = single r (f a) := by
  rw [coe_map, mapAddHom_single, LinearMap.toAddMonoidHom_coe]

@[simp]
theorem map_id : map (LinearMap.id : M →ₗ[OddPrimeSteenrodAlgebra p] M) = LinearMap.id :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction is compatible with composition. -/
theorem map_comp (g : N →ₗ[OddPrimeSteenrodAlgebra p] P) (f : M →ₗ[OddPrimeSteenrodAlgebra p] N) :
    map (g ∘ₗ f) = map g ∘ₗ map f :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction is additive on linear maps. -/
protected theorem map_add (f g : M →ₗ[OddPrimeSteenrodAlgebra p] N) : map (f + g) = map f + map g :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction preserves injective maps. -/
theorem map_injective {f : M →ₗ[OddPrimeSteenrodAlgebra p] N} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  rw [coe_map]
  exact mapAddHom_injective hf

/-- The Singer construction preserves surjective maps. -/
theorem map_surjective {f : M →ₗ[OddPrimeSteenrodAlgebra p] N} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  rw [coe_map]
  exact mapAddHom_surjective hf

/-- The Singer construction preserves exact sequences. -/
theorem map_exact {f : M →ₗ[OddPrimeSteenrodAlgebra p] N} {g : N →ₗ[OddPrimeSteenrodAlgebra p] P}
    (h : Function.Exact f g) : Function.Exact (map f) (map g) := by
  rw [coe_map, coe_map]
  exact mapAddHom_exact h

/-! ### Augmentation -/

variable (p) in
/-- The augmentation `ε : R₊(M) → M` of the Singer construction, a linear map. It is given by
`x y^((p - 1) n - 1) ⊗ a ↦ (-1)^n P^n a` and `y^((p - 1) n) ⊗ a ↦ -(-1)^n β P^n a` for `n ≥ 0`,
and it vanishes on all other terms `x y^r ⊗ a` and `y^r ⊗ a`. -/
def augmentation : SingerModule M →ₗ[OddPrimeSteenrodAlgebra p] M :=
  linearMapOfOperations ((Pi.evalAddMonoidHom _ (-1)).comp (toSeries p))
    (fun v ↦ by
      simp [bockstein_smul_eq, toSeries_bocksteinHom, seriesBockstein_apply, bocksteinAddHom])
    fun s v ↦ by
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, reducedPower_smul_eq,
        toSeries_powerHom]
      rw [cartanHom_apply_of_ediv_eq_neg_one _ (by decide) s
        (OddPrimeSteenrodAlgebra.nsmul_eq_zero p)]
      simp [powerAddHom]

private theorem augmentation_single (d : ℤ) (a : M) : augmentation p (single d a) =
    expansion (2 * (p - 1)) (powerAddHom p M) (single d a) (-1) -
      bocksteinAddHom p M (expansion (2 * (p - 1)) (powerAddHom p M) (single d a) 0) := by
  simp [augmentation, toSeries, shear_apply]

/-- The augmentation on the terms `x y^((p - 1) n - 1) ⊗ a`, where `x y^((p - 1) n - 1)` has degree
`2 (p - 1) n - 1`. -/
theorem augmentation_single_two_mul_sub_one (n : ℕ) (a : M) :
    augmentation p (single (2 * ((p - 1) * n) - 1) a) =
      (-1 : ℤ) ^ n • (reducedPower n : OddPrimeSteenrodAlgebra p) • a := by
  have h := expansion_single_apply_sub (powerAddHom p M) (step_ne_zero p)
    (2 * ((p - 1) * n) - 1) n a
  rw [show 2 * (((p : ℤ) - 1) * n) - 1 - (2 * (p - 1) : ℕ) * n = -1 by
    rw [natCast_step]; ring] at h
  rw [augmentation_single, h, expansion_single_of_parity (by simp), map_zero,
    sub_zero]
  simp [powerAddHom]

/-- The augmentation on the terms `y^((p - 1) n) ⊗ a`, where `y^((p - 1) n)` has degree
`2 (p - 1) n`. -/
theorem augmentation_single_two_mul (n : ℕ) (a : M) :
    augmentation p (single (2 * ((p - 1) * n)) a) =
      -((-1 : ℤ) ^ n • (bockstein : OddPrimeSteenrodAlgebra p) •
        (reducedPower n : OddPrimeSteenrodAlgebra p) • a) := by
  have h := expansion_single_apply_sub (powerAddHom p M) (step_ne_zero p) (2 * ((p - 1) * n)) n a
  rw [show 2 * (((p : ℤ) - 1) * n) - (2 * (p - 1) : ℕ) * n = 0 by rw [natCast_step]; ring] at h
  rw [augmentation_single, h, expansion_single_of_parity (by simp), zero_sub, map_zsmul]
  simp [powerAddHom, bocksteinAddHom]

/-- The augmentation vanishes on `t_d ⊗ a` unless `d` or `d + 1` is a nonnegative multiple of
`2 (p - 1)`. -/
theorem augmentation_single_eq_zero {d : ℤ} (h₀ : ∀ n : ℕ, d ≠ 2 * ((p - 1) * n))
    (h₁ : ∀ n : ℕ, d ≠ 2 * ((p - 1) * n) - 1) (a : M) : augmentation p (single d a) = 0 := by
  rw [augmentation_single, expansion_single_eq_zero _ fun n hn ↦ h₁ n ?_,
    expansion_single_eq_zero _ fun n hn ↦ h₀ n ?_, map_zero, sub_zero]
  · rw [natCast_step] at hn
    linear_combination -hn
  · rw [natCast_step] at hn
    linear_combination -hn

/-- The map `a ↦ x y⁻¹ ⊗ a` is a section of the augmentation. It is not linear in general. -/
@[simp]
theorem augmentation_single_neg_one (a : M) : augmentation p (single (-1) a) = a := by
  simpa using augmentation_single_two_mul_sub_one (p := p) 0 a

/-- The augmentation is surjective. -/
theorem augmentation_surjective : Function.Surjective (augmentation p (M := M)) := fun a ↦
  ⟨single (-1) a, augmentation_single_neg_one a⟩

/-- The augmentation is natural. -/
theorem augmentation_map (f : M →ₗ[OddPrimeSteenrodAlgebra p] N) (v : SingerModule M) :
    augmentation p (map f v) = f (augmentation p v) := by
  suffices h : augmentation p ∘ₗ map f = f ∘ₗ augmentation p from DFunLike.congr_fun h v
  refine linearMap_ext fun d a ↦ ?_
  simp only [LinearMap.comp_apply, map_single]
  by_cases h₁ : ∃ n : ℕ, d = 2 * ((p - 1) * n) - 1
  · obtain ⟨n, rfl⟩ := h₁
    simp only [augmentation_single_two_mul_sub_one, map_zsmul, map_smul]
  by_cases h₀ : ∃ n : ℕ, d = 2 * ((p - 1) * n)
  · obtain ⟨n, rfl⟩ := h₀
    simp only [augmentation_single_two_mul, map_neg, map_zsmul, map_smul]
  · push Not at h₀ h₁
    rw [augmentation_single_eq_zero h₀ h₁, augmentation_single_eq_zero h₀ h₁, map_zero]

/-- A surjective map `M → N` induces a surjective map between the kernels of the augmentations
`R₊(M) → M` and `R₊(N) → N`. -/
theorem exists_mem_ker_augmentation_map_eq {f : M →ₗ[OddPrimeSteenrodAlgebra p] N}
    (hf : Function.Surjective f) {v : SingerModule N} (hv : v ∈ LinearMap.ker (augmentation p)) :
    ∃ w ∈ LinearMap.ker (augmentation p (M := M)), map f w = v := by
  obtain ⟨u, rfl⟩ := map_surjective hf v
  rw [LinearMap.mem_ker, augmentation_map] at hv
  exact ⟨u - single (-1) (augmentation p u), by simp, by simp [hv]⟩

/-! ### Compatibility with gradings -/

section Grading

variable {ℳ : ℤ → AddSubgroup M} {d : ℤ}

/-- `β` raises degrees in the Singer construction by one, for every grading of `M`. -/
theorem bockstein_smul_mem_grading {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    (bockstein : OddPrimeSteenrodAlgebra p) • v ∈ grading ℳ (d + 1) := by
  rw [mem_grading_iff] at hv ⊢
  intro t
  obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' t
  · rw [coeff_two_mul_bockstein_smul]
    simpa [show d + 1 - 1 - 2 * r = d - 1 - (2 * r - 1) by ring] using neg_mem (hv (2 * r - 1))
  · simp

/-- If `β` raises degrees in `M` by one and `P^i` raises them by `2 (p - 1) i`, then `P^s` raises
degrees in the Singer construction by `2 (p - 1) s`. -/
theorem reducedPower_smul_mem_grading
    (hβ : ∀ e, ∀ a ∈ ℳ e, (bockstein : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 2 * ((p - 1) * i))) (s : ℕ)
    {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • v ∈ grading ℳ (d + 2 * ((p - 1) * s)) := by
  rw [mem_grading_iff] at hv ⊢
  intro t
  obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' t
  · rw [coeff_two_mul_reducedPower_smul]
    refine sum_mem fun j _ ↦ zsmul_mem ?_ _
    convert hP j _ _ (hv _) using 2
    ring
  · rcases s with - | s
    · simpa using hv (2 * r + 1)
    rw [coeff_two_mul_add_one_reducedPower_succ_smul]
    refine add_mem (sum_mem fun j _ ↦ zsmul_mem ?_ _) (sum_mem fun j _ ↦ zsmul_mem ?_ _)
    · convert hP j _ _ (hv _) using 2
      push_cast
      ring
    · convert hβ _ _ (hP j _ _ (hv _)) using 2
      push_cast
      ring

/-- If `β` raises degrees in `M` by one and `P^i` raises them by `2 (p - 1) i`, the augmentation
preserves degrees. -/
theorem augmentation_mem_of_mem_grading
    (hβ : ∀ e, ∀ a ∈ ℳ e, (bockstein : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 2 * ((p - 1) * i)))
    {v : SingerModule M} (hv : v ∈ grading ℳ d) : augmentation p v ∈ ℳ d := by
  rw [mem_grading_iff] at hv
  rw [← sum_single_coeff v, map_sum]
  refine sum_mem fun r _ ↦ ?_
  have hr := hv r
  by_cases h₁ : ∃ n : ℕ, r = 2 * ((p - 1) * n) - 1
  · obtain ⟨n, rfl⟩ := h₁
    rw [augmentation_single_two_mul_sub_one]
    refine zsmul_mem ?_ _
    convert hP n _ _ hr using 2
    ring
  by_cases h₀ : ∃ n : ℕ, r = 2 * ((p - 1) * n)
  · obtain ⟨n, rfl⟩ := h₀
    rw [augmentation_single_two_mul]
    refine neg_mem (zsmul_mem ?_ _)
    convert hβ _ _ (hP n _ _ hr) using 2
    ring
  · push Not at h₀ h₁
    rw [augmentation_single_eq_zero h₀ h₁]
    exact zero_mem _

/-- If `β` raises degrees in `M` by one and `P^i` raises them by `2 (p - 1) i`, the augmentation
maps the elements of degree `d` of the Singer construction onto those of `M`. -/
theorem map_augmentation_grading
    (hβ : ∀ e, ∀ a ∈ ℳ e, (bockstein : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 2 * ((p - 1) * i))) (d : ℤ) :
    (grading ℳ d).map (augmentation p (M := M)).toAddMonoidHom = ℳ d := by
  refine le_antisymm ?_ fun a ha ↦ ⟨single (-1) a, by simpa using ha, by simp⟩
  rintro _ ⟨v, hv, rfl⟩
  exact augmentation_mem_of_mem_grading hβ hP hv

/-- The map induced by a degree-preserving linear map preserves degrees. -/
theorem map_mem_grading {𝒩 : ℤ → AddSubgroup N} {f : M →ₗ[OddPrimeSteenrodAlgebra p] N}
    (hf : ∀ e, ∀ a ∈ ℳ e, f a ∈ 𝒩 e) {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    map f v ∈ grading 𝒩 d := by
  rw [coe_map]
  exact mapAddHom_mem_grading hf hv

end Grading

end OddPrime

end SingerModule

end TauCeti
