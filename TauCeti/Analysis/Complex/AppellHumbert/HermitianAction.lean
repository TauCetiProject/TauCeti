/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.Analysis.Complex.AppellHumbert.Translation.CharacterSum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Complex tori with a Hermitian action

Let `V` be a complex normed space and `L ⊆ V` an arbitrary subgroup; when `V` is finite-dimensional
and `L` is a full lattice, `V ⧸ L` is a complex torus with period lattice `L`. A **Hermitian
action** for `(V, L)` (`TauCeti.IsHermitianAction`) consists of a
ring `R`, not necessarily commutative, with an involution `star` (a `StarRing`), a ring homomorphism
`F : R → (V →L[ℂ] V)` to the continuous complex linear endomorphisms with `F (a) L ⊆ L`, a positive
definite Hermitian form `B : V →L[ℝ] V →L[ℂ] ℂ` (continuous, real linear in the first and complex
linear in the second variable) whose Riemann form is integral on `L`, such that `F (star a)` is the
adjoint of `F (a)` for `B`, and an element `β ∈ R` with `star β = 1 - β`.

The map `b = F (β)` then satisfies `E (b u, w) + E (u, b w) = E (u, w)` for the Riemann form
`E (u, v) = Im (B (v, u) - B (u, v)) / 2π` and maps `L` into itself, so `B` with the canonical
multiplier `χ (l) = exp (πi E (l, b l))` of `b` is an Appell–Humbert datum
(`TauCeti.IsHermitianAction.appellHumbertData`), whose theta functions are the entire functions
fixed by the normalised translations `N_l`, `l ∈ L`
(`TauCeti.IsHermitianAction.mem_thetaSpace_appellHumbertData_iff`). An entire function on which
each `N_l` acts by `ψ (l)`, for a unitary character `ψ` of `L`, is a theta function of the datum
twisted by `ψ` (`TauCeti.IsHermitianAction.mem_thetaSpace_add_ofAddChar`). For this datum:

* the Riemann form is positive (`TauCeti.IsHermitianAction.isPositive`) and `χ (l)² = 1` for
  `l ∈ L` (`TauCeti.IsHermitianAction.semichar_apply_sq_eq_one`), so the datum is of ample type
  (`TauCeti.IsHermitianAction.isAmpleType`); its positive multiples `n • B` are again forms of
  Hermitian actions (`TauCeti.IsHermitianAction.nsmul`), and when `R` is commutative so are its
  pull-backs `B (F c ·, F c ·)` along injective `F c` (`TauCeti.IsHermitianAction.pullbackForm`);
  `F (star a)` is the adjoint of `F (a)` for it (`TauCeti.IsHermitianAction.riemannForm_apply_map`);
* for `a ∈ R`, the preimage `a⁻¹ L = {y : F (a) y ∈ L}` contains `L`, and when `V` is
  finite-dimensional and `L` is a full lattice,
  `Nat.card (a⁻¹ L ⧸ L) = |det F (a)|² = det F (a) · conj (det F (a))`: this is
  `ZLattice.natCard_quotient_comap_eq_normSq_det L (fun l hl ↦ h.map_mem a hl)` together with
  `Complex.mul_conj`. It is the index of `L` in `a⁻¹ L` when `F (a)` is invertible
  (`ZLattice.finite_quotient_comap_of_injective` / `TauCeti.IsHermitianAction.finite_quotient`);
  otherwise the quotient is infinite and both sides are `0`;
* for `f` fixed by the `N_{F (a) l}`, `l ∈ L`, and a character `ξ` of `a⁻¹ L ⧸ L`, the
  character-weighted `finsum` `s = ∑ᶠ_{k ∈ a⁻¹ L ⧸ L} ξ (-k) N_{F (a) k} f` satisfies
  `N_{F (a) y} s = ξ (y) s` for `y ∈ a⁻¹ L`, so it is an eigenvector when it is nonzero
  (`TauCeti.IsHermitianAction.normalizedTranslate_finsum_eq_smul`). The summand does not depend
  on the representative `k`. With `ξ = 1`, the plain sum of the `N_{F (a) k} f` is fixed by every
  `N_{F (a) v}` with `F (a) v ∈ L`
  (`TauCeti.IsHermitianAction.normalizedTranslate_sum_normalizedTranslate_eq`);
* on theta functions, `∑_{k ∈ c⁻¹ L ⧸ L} N_{F c k} (N_w t)` is `∑_k exp (2πi E (w, F c k))` times
  `N_w t` (`TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_smul`); when `F c` is onto `L` and
  `F (star c) w ∈ L`, a nonzero such sum forces `w ∈ L^⊥`
  (`TauCeti.IsHermitianAction.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero`); hence, for `c`
  coprime to `star c` with `F (star c)` trivial on `L^⊥ ⧸ L`, the sum with `w = F c z` vanishes for
  `z ≠ 0` in `(star c)⁻¹ L ⧸ L` (`TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_zero`).

The `finsum` fact holds for any Appell–Humbert datum, any continuous complex linear `b` with the
adjoint-half law and `E (b l, m)` integral on `L`, and any additive `A`, in place of `F (β)` and
`F (a)`, with `ξ` a character of `A⁻¹ L ⧸ (A⁻¹ L ∩ L)`
(`TauCeti.AppellHumbertData.normalizedTranslate_map_eq_of_sub_mem`,
`TauCeti.AppellHumbertData.normalizedTranslate_finsum_eq_smul`); when `A L ⊆ L`, as for `F (a)`,
that quotient is `A⁻¹ L ⧸ L`. The `finsum` is the ordinary
weighted sum when `a⁻¹ L ⧸ L` is finite, which holds when `V` is finite-dimensional, `L` is
discrete and `F (a)` is invertible, and it is `0` when the quotient is infinite.

Finally, for subgroups `L`, `M` of `V`, a function `q` on `M ⧸ (M ∩ L)` with
`q (x) = exp (B (x, T x))` for a biadditive `B` and an additive `T` has `(∑ᶠ q)⁴ = (∑ᶠ conj q)⁴`
(`TauCeti.finsum_pow_four_eq_finsum_conj_pow_four_of_eq_exp_form`, which needs no Hermitian
action); the case of interest is `M = a⁻¹ L = {y : F (a) y ∈ L}` for some `a ∈ R` and
`T = F (r)` for some `r ∈ R`.

The Riemann form here is the one of `TauCeti.AppellHumbertData`,
`E = Im (B (v, u) - B (u, v)) / 2π`, and positivity means `E (i u, u) > 0`. With the opposite
convention `E_B (u, v) = Im (B (u, v) - B (v, u)) / 2π = -E (u, v)`, the canonical multiplier
`exp (πi E_B (b x, x))` is the same function `exp (πi E (x, b x))`, and positivity
`E_B (u, i u) > 0` is the same condition.

## Main declarations

* `TauCeti.IsHermitianAction`: a Hermitian action of a ring with involution for a subgroup `L` of
  `V` (on the complex torus `V ⧸ L` when `L` is a full lattice in finite dimension).
* `TauCeti.IsHermitianAction.appellHumbertData`: its Appell–Humbert datum `(B, χ_{F (β)})`.
* `TauCeti.IsHermitianAction.isPositive`, `TauCeti.IsHermitianAction.semichar_apply_sq_eq_one`,
  `TauCeti.IsHermitianAction.isAmpleType`, `TauCeti.IsHermitianAction.nsmul`,
  `TauCeti.IsHermitianAction.mem_thetaSpace_add_ofAddChar`,
  `TauCeti.IsHermitianAction.riemannForm_apply_map`.
* `TauCeti.IsHermitianAction.map_injective_of_map_star_surjective`: `F a` is injective when its
  adjoint `F (star a)` is surjective.
* `TauCeti.IsHermitianAction.pullbackForm`: for a commutative ring, the pull-back
  `B (F c ·, F c ·)` of the form along an injective `F c` is again a form of a Hermitian action.
* `TauCeti.IsHermitianAction.apply_map_star_apply_map_star`: when `a` commutes with `star a`,
  `B (F (star a) u, F (star a) v) = B (F a u, F a v)`. For a commutative ring,
  `TauCeti.IsHermitianAction.riemannForm_apply_map_star_apply_map_star` gives the same for the
  multiplier term `E (u, F β u)`.
* `TauCeti.IsHermitianAction.normalizedTranslate_finsum_eq_smul`: the character-weighted `finsum`
  of translates transforms by `ξ` (an eigenvector when nonzero), a case of
  `TauCeti.AppellHumbertData.normalizedTranslate_finsum_eq_smul`.

## References

* Hermitian actions and these statements appear in `Lib/Shimura/GoodReduction/GaussSums` of the
  folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New.ThetaTori.IsHermitianAction`, `New.ThetaTori.IsHermitianAction.isAppellHumbert`,
  `New.ThetaTori.IsHermitianAction.card_mulKernel`,
  `New.ThetaTori.IsHermitianAction.normShift_sum_eq_char_smul`,
  `New.ThetaTori.IsHermitianAction.sum_conj_pow_four_eq_sum_pow_four`).
  `TauCeti.IsHermitianAction.pullbackForm` is adapted from the private `isHermitianAction_pullForm`
  (file `src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`) at the same commit (Apache 2.0,
  Copyright 2026 Anthropic, PBC), with `c ≠ 0` in a domain finite over `ℤ` replaced by the
  injectivity of `F c`. `TauCeti.IsHermitianAction.normalizedTranslate_map_star_comp_symm` is
  adapted from `New.ThetaTori.IsHermitianAction.normShift_comp_inverse_eq` in the same file and
  commit, with an explicit equivalence `e : V ≃L[ℂ] V` representing `F (star c)`.
  `TauCeti.IsHermitianAction.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero` and
  `TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_zero` are adapted from
  `New.ThetaTori.IsHermitianAction.sum_normShift_eq_zero` in the same file and commit, with the
  inverse of `F c` replaced by the surjectivity of `F c` onto `L`.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapters 2 and 3 (factors of automorphy, canonical factors).
-/

public section

open Complex ComplexConjugate
open scoped Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

variable {R : Type*} [Ring R] [StarRing R]

variable (L) in
/-- A **Hermitian action** for a subgroup `L` of `V` (on the complex torus `V ⧸ L` when `V` is
finite-dimensional and `L` is a full lattice) of a ring `R` with involution `star`:
a ring homomorphism `F` from `R` to the continuous complex linear endomorphisms of `V` with
`F (a) L ⊆ L`, a positive definite Hermitian form `B : V →L[ℝ] V →L[ℂ] ℂ` (continuous, real linear
in the first and complex linear in the second variable) whose Riemann form
`E (l, m) = Im (B (m, l) - B (l, m)) / 2π` is integral on `L`, such that `F (star a)` is the
adjoint of `F (a)` for `B`, and an element `β` with `star β = 1 - β`. -/
structure IsHermitianAction (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ) (β : R) : Prop where
  /-- Each `F (a)` maps `L` into itself. -/
  map_mem (a : R) {l : V} (hl : l ∈ L) : F a l ∈ L
  /-- `B` is Hermitian. -/
  conj_apply (u v : V) : conj (B u v) = B v u
  /-- `B` is positive definite. -/
  re_apply_self_pos {u : V} (hu : u ≠ 0) : 0 < (B u u).re
  /-- The Riemann form `Im (B (m, l) - B (l, m)) / 2π` of `B` is integral on `L`. -/
  exists_riemannForm_eq_intCast {l m : V} (hl : l ∈ L) (hm : m ∈ L) :
    ∃ n : ℤ, (B m l - B l m).im / (2 * π) = n
  /-- `F (star a)` is the adjoint of `F (a)` for `B`. -/
  apply_map (a : R) (u v : V) : B (F a u) v = B u (F (star a) v)
  /-- `star β = 1 - β`. -/
  star_eq : star β = 1 - β

namespace IsHermitianAction

variable {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- A positive natural multiple of the form of a Hermitian action is again a form of a Hermitian
action, with the same `F` and `β`. -/
theorem nsmul {n : ℕ} (hn : n ≠ 0) : IsHermitianAction L F (n • B) β where
  map_mem := h.map_mem
  conj_apply u v := by simp [h.conj_apply]
  re_apply_self_pos hu := by
    simpa [nsmul_eq_mul] using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (h.re_apply_self_pos hu)
  exists_riemannForm_eq_intCast hl hm := by
    obtain ⟨k, hk⟩ := h.exists_riemannForm_eq_intCast hl hm
    refine ⟨n * k, ?_⟩
    simp only [_root_.smul_apply, nsmul_eq_mul, ← mul_sub, Int.cast_mul, Int.cast_natCast, ← hk]
    simp [mul_div_assoc]
  apply_map a u v := by simp [h.apply_map]
  star_eq := h.star_eq

/-- The real part of a Hermitian form is symmetric. -/
theorem re_apply_comm (u v : V) : (B u v).re = (B v u).re := by
  rw [← h.conj_apply u v, conj_re]

/-- The values `B (u, u)` of a Hermitian form are real. -/
theorem im_apply_self (u : V) : (B u u).im = 0 := by
  have h0 := congrArg Complex.im (h.conj_apply u u)
  simp only [conj_im] at h0
  linarith

open scoped ComplexOrder in
/-- `B (u, u)` is positive in the complex order for `u ≠ 0`. -/
theorem apply_self_pos {u : V} (hu : u ≠ 0) : (0 : ℂ) < B u u :=
  Complex.lt_def.mpr ⟨h.re_apply_self_pos hu, (h.im_apply_self u).symm⟩

/-- A Hermitian form is conjugate-linear in its first variable. -/
theorem apply_smul_left (c : ℂ) (u v : V) : B (c • u) v = conj c * B u v := by
  have h1 : conj (B (c • u) v) = conj (conj c * B u v) := by
    rw [h.conj_apply, map_smul, smul_eq_mul, map_mul, conj_conj, h.conj_apply]
  exact star_injective h1

/-- If `F (star a)` is surjective, then `F a` is injective: `F (star a)` is the adjoint of `F a` for
the positive definite form `B`. -/
theorem map_injective_of_map_star_surjective {a : R} (ha : Function.Surjective (F (star a))) :
    Function.Injective (F a) := by
  refine (injective_iff_map_eq_zero (F a)).mpr fun u hu ↦ ?_
  by_contra hne
  obtain ⟨v, hv⟩ := ha u
  have hB := h.apply_map a u v
  rw [hu, hv] at hB
  have hB0 : B u u = 0 := by simpa using hB.symm
  simpa [hB0] using h.re_apply_self_pos hne

/-- `B (F (β) u, w) = B (u, w) - B (u, F (β) w)`, as `F (star β) = 1 - F (β)`. -/
private theorem apply_map_beta (u w : V) : B (F β u) w = B u w - B u (F β w) := by
  rw [h.apply_map, h.star_eq]
  simp

/-- `F (β)` is an adjoint half for the Riemann form: `E (b u, w) + E (u, b w) = E (u, w)`. -/
private theorem riemann_adj (u w : V) :
    (B w (F β u) - B (F β u) w).im / (2 * π) + (B (F β w) u - B u (F β w)).im / (2 * π) =
      (B w u - B u w).im / (2 * π) := by
  rw [h.apply_map_beta u w, h.apply_map_beta w u]
  simp only [sub_im]
  ring

/-- The Riemann form takes integer values at `(F (β) l, m)` for `l, m ∈ L`. -/
private theorem riemann_int (l m : L) :
    ∃ k : ℤ, (B m (F β l) - B (F β l) m).im / (2 * π) = k :=
  h.exists_riemannForm_eq_intCast (h.map_mem β l.property) m.property

/-- The **Appell–Humbert datum of a Hermitian action**: the form `B` with the canonical multiplier
`χ (l) = exp (πi E (l, F (β) l))` of `F (β)`
(`TauCeti.AppellHumbertData.ofCanonicalSemichar`). -/
noncomputable def appellHumbertData : AppellHumbertData L :=
  AppellHumbertData.ofCanonicalSemichar B h.re_apply_comm (F β) h.riemann_adj h.riemann_int

/-- The form of the datum of a Hermitian action is `B`. -/
@[simp]
theorem form_appellHumbertData : h.appellHumbertData.form = B :=
  AppellHumbertData.form_ofCanonicalSemichar _ _ _ _ _

/-- The semicharacter of the datum of a Hermitian action is the canonical multiplier
`χ (l) = exp (πi E (l, F (β) l))` of `F (β)`. -/
theorem semichar_appellHumbertData_apply (l : L) :
    h.appellHumbertData.semichar l =
      Circle.exp (π * h.appellHumbertData.riemannForm l (F β l)) :=
  AppellHumbertData.semichar_ofCanonicalSemichar_eq_circleExp _ _ _ _ _ l

/-- The Riemann form of the datum of a Hermitian action is that of `B`. -/
@[simp]
theorem riemannForm_appellHumbertData_apply (u v : V) :
    h.appellHumbertData.riemannForm u v = (B v u - B u v).im / (2 * π) :=
  AppellHumbertData.riemannForm_ofCanonicalSemichar_apply _ _ _ _ _ u v

/-- `F (β)` is an adjoint half for the Riemann form of the datum:
`E (F (β) u, w) + E (u, F (β) w) = E (u, w)`. -/
theorem riemannForm_apply_beta_add_eq_self (u w : V) :
    h.appellHumbertData.riemannForm (F β u) w + h.appellHumbertData.riemannForm u (F β w) =
      h.appellHumbertData.riemannForm u w := by
  simpa only [riemannForm_appellHumbertData_apply] using h.riemann_adj u w

/-- `F (star a)` is the adjoint of `F (a)` for the Riemann form of the datum:
`E (F (a) u, v) = E (u, F (star a) v)`. -/
theorem riemannForm_apply_map (a : R) (u v : V) :
    h.appellHumbertData.riemannForm (F a u) v =
      h.appellHumbertData.riemannForm u (F (star a) v) := by
  simp only [riemannForm_appellHumbertData_apply]
  -- `B (v, F (a) u) = conj (B (F (a) u, v)) = conj (B (u, F (star a) v)) = B (F (star a) v, u)`.
  rw [← h.conj_apply (F a u) v, h.apply_map, h.conj_apply]

/-- When `a` commutes with `star a`, `F (star a)` and `F a` pull `B` back to the same form:
`B (F (star a) u, F (star a) v) = B (F a u, F a v)`. -/
theorem apply_map_star_apply_map_star {a : R} (ha : Commute a (star a)) (u v : V) :
    B (F (star a) u) (F (star a) v) = B (F a u) (F a v) := by
  rw [h.apply_map, h.apply_map, star_star]
  simp only [← mul_apply_eq_comp, ← map_mul, ha.eq]

/-- The theta functions of the datum of a Hermitian action are the entire functions fixed by the
normalised translations `N_l = χ (l)⁻¹ T_l`, `l ∈ L`. -/
theorem mem_thetaSpace_appellHumbertData_iff {f : V → ℂ} :
    f ∈ h.appellHumbertData.thetaSpace ↔ Differentiable ℂ f ∧
      ∀ l : L, h.appellHumbertData.normalizedTranslate (F β) l f = f :=
  AppellHumbertData.mem_thetaSpace_ofCanonicalSemichar_iff _ _ _ _ _

/-- **The Riemann form of a Hermitian action is positive**: `E (i u, u) = B (u, u) / π > 0` for
`u ≠ 0`. -/
theorem isPositive : h.appellHumbertData.IsPositive := by
  refine (AppellHumbertData.isPositive_iff _).mpr fun u hu ↦ ?_
  have hpos := h.re_apply_self_pos hu
  rw [riemannForm_appellHumbertData_apply, ← h.conj_apply u (I • u), (B u).map_smul, smul_eq_mul]
  simp only [sub_im, conj_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, sub_neg_eq_add]
  positivity

/-- The form of a Hermitian action has positive Riemann form. -/
theorem hasPositiveRiemannForm : B.HasPositiveRiemannForm := by
  simpa only [AppellHumbertData.isPositive_iff_hasPositiveRiemannForm, form_appellHumbertData]
    using h.isPositive

/-- **The canonical multiplier of a Hermitian action squares to one** on `L`:
`χ (l)² = exp (2πi E (l, F (β) l)) = 1`. -/
@[simp]
theorem semichar_apply_sq_eq_one (l : L) : h.appellHumbertData.semichar l ^ 2 = 1 :=
  AppellHumbertData.semichar_ofCanonicalSemichar_apply_sq_eq_one _ _ _ _ _ l

/-- Because `B` is Hermitian, the complex bilinear part of `h.appellHumbertData` vanishes. -/
@[simp]
theorem complexBilinearPart_appellHumbertData : h.appellHumbertData.complexBilinearPart = 0 := by
  ext u v
  simp [AppellHumbertData.complexBilinearPart_apply, h.apply_smul_left, conj_I, ← mul_assoc]

/-- Because `B` is Hermitian, the Hermitian part of `h.appellHumbertData` is `B`. -/
@[simp]
theorem hermitianPart_appellHumbertData : h.appellHumbertData.hermitianPart = B := by
  ext u v
  simp [AppellHumbertData.hermitianPart_apply]

/-- The difference `B (v, u) - B (u, v)` is `2πi` times the Riemann form of `h.appellHumbertData`.
-/
theorem apply_sub_apply_eq (u v : V) :
    B v u - B u v = 2 * π * I * (h.appellHumbertData.riemannForm u v : ℂ) := by
  simpa only [h.form_appellHumbertData] using h.appellHumbertData.form_sub_form u v

/-- The inverse of the canonical semicharacter on `l ∈ L` as an exponential of `B`:
`χ (l)⁻¹ = exp (B (l, F (β) l) - B (l, l) / 2)`. -/
theorem semichar_inv_eq_exp (l : L) :
    (h.appellHumbertData.semichar l : ℂ)⁻¹ = exp (B l (F β l) - B l l / 2) := by
  have h1 : (h.appellHumbertData.semichar l : ℂ) =
      exp (π * I * (h.appellHumbertData.riemannForm l (F β l) : ℂ)) := by
    rw [h.semichar_appellHumbertData_apply, Circle.coe_exp]
    congr 1; push_cast; ring
  rw [h1, ← exp_neg]
  congr 1
  linear_combination (1 / 2 : ℂ) * h.apply_sub_apply_eq (l : V) (F β l) -
    (1 / 2 : ℂ) * h.apply_map_beta l l

/-- Because the Riemann form of `B` is integral on `L`, shifting an exponent by
`B (x, y) - B (y, x)` for `x, y ∈ L` leaves `exp` unchanged. -/
theorem exp_eq_of_mem_lattice {x y : V} {s t : ℂ} (hx : x ∈ L) (hy : y ∈ L)
    (hst : s = t + B x y - B y x) : exp s = exp t := by
  obtain ⟨k, hk⟩ := h.exists_riemannForm_eq_intCast hx hy
  have hsub : B y x - B x y = 2 * π * I * (k : ℂ) := by
    rw [h.apply_sub_apply_eq, h.riemannForm_appellHumbertData_apply, hk]
    push_cast
    ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; linear_combination hst - hsub⟩

/-- For an injective multiplication `F c`, the quotient `c⁻¹ L ⧸ L` is finite. -/
theorem finite_quotient [Module.Finite ℤ L] {c : R} (hc : Function.Injective (F c)) :
    Finite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) :=
  ZLattice.finite_quotient_comap_of_injective ℂ L (fun _ hl ↦ h.map_mem c hl) hc

/-- An entire function `f` with `N_l f = ψ (l) f` for every `l ∈ L` and a unitary character `ψ` of
`L` is a theta function of the datum of the Hermitian action twisted by `ψ`. -/
theorem mem_thetaSpace_add_ofAddChar {ψ : AddChar L Circle} {f : V → ℂ}
    (hf : Differentiable ℂ f)
    (hψ : ∀ l : L, h.appellHumbertData.normalizedTranslate (F β) l f = (ψ l : ℂ) • f) :
    f ∈ (h.appellHumbertData + AppellHumbertData.ofAddChar ψ).thetaSpace :=
  h.appellHumbertData.mem_thetaSpace_add_ofAddChar_of_normalizedTranslate
    h.semichar_appellHumbertData_apply hf hψ

/-- **The datum of a Hermitian action is of ample type**: its Riemann form is positive and its
semicharacter squares to one. -/
theorem isAmpleType : h.appellHumbertData.IsAmpleType :=
  ⟨h.isPositive, isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, two_pos, funext fun l ↦ by rw [Pi.pow_apply, h.semichar_apply_sq_eq_one, Pi.one_apply]⟩⟩

/-- **The character-weighted sum of translates is an eigenvector when nonzero.** For a Hermitian
action, `a ∈ R` and `a⁻¹ L = {y : F (a) y ∈ L}`, let `f` be fixed by the normalised translations
`N_{F (a) l}`, `l ∈ L`, and `ξ` a character of `a⁻¹ L ⧸ L`. Then the character-weighted `finsum`
`s = ∑ᶠ_{z ∈ a⁻¹ L ⧸ L} ξ (-z) N_{F (a) k (z)} f`, for any choice `k (z) ∈ a⁻¹ L` of
representatives, satisfies `N_{F (a) y} s = ξ (y) s` for every `y ∈ a⁻¹ L`
(`TauCeti.AppellHumbertData.normalizedTranslate_finsum_eq_smul`). The `finsum` is the ordinary
weighted sum when `a⁻¹ L ⧸ L` is finite and `0` when it is infinite. -/
theorem normalizedTranslate_finsum_eq_smul {a : R} {f : V → ℂ}
    (hf : ∀ l ∈ L, h.appellHumbertData.normalizedTranslate (F β) (F a l) f = f)
    (ξ : AddChar (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))) ℂ)
    (k : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))
    (hk : ∀ z, Submodule.Quotient.mk (k z) = z) (y : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)) :
    h.appellHumbertData.normalizedTranslate (F β) (F a y)
        (∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F a (k z)) f) =
      ξ (Submodule.Quotient.mk y) •
        ∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F a (k z)) f :=
  -- `a⁻¹ L = ZLattice.comap ℂ L (F a)` is by definition the preimage of `L` under the underlying
  -- `ℤ`-linear map of `F a`.
  AppellHumbertData.normalizedTranslate_finsum_eq_smul (A := (F a : V →ₗ[ℂ] V).restrictScalars ℤ)
    h.riemannForm_apply_beta_add_eq_self
    (fun l m ↦ h.appellHumbertData.exists_riemannForm_eq_intCast ⟨F β l, h.map_mem β l.property⟩ m)
    (fun l hl _ ↦ hf l hl) ξ k hk y

/-- On `h.appellHumbertData.thetaSpace`, normalised translations by elements of `a + L`
(for `a ∈ L^⊥`) depend only on the coset of `a` modulo `L`. -/
theorem normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace {a y : V}
    (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L) (hy : y - a ∈ L)
    {s : V → ℂ} (hs : s ∈ h.appellHumbertData.thetaSpace) :
    h.appellHumbertData.normalizedTranslate (F β) y s =
      h.appellHumbertData.normalizedTranslate (F β) a s :=
  -- `F (β) a` is dual to `L`, as `E (F (β) a, l) = E (a, F (star β) l)` and `F (star β) L ⊆ L`
  h.appellHumbertData.normalizedTranslate_eq_of_sub_mem h.riemannForm_apply_beta_add_eq_self
    ((LinearMap.BilinForm.mem_dualSubmodule _).mpr fun l hl ↦ by
      rw [h.riemannForm_apply_map]
      exact ha _ (h.map_mem (star β) hl))
    hy ((h.mem_thetaSpace_appellHumbertData_iff.mp hs).2 ⟨y - a, hy⟩)

section TranslateSums

local notation "N" => h.appellHumbertData.normalizedTranslate (F β)

/-- If `s` is fixed by the `N_{F (a) l}`, `l ∈ L`, then the sum `∑ k : a⁻¹ L ⧸ L, N_{F (a) k} s`
is fixed by `N_{F (a) v}` for every `v` with `F (a) v ∈ L`. -/
theorem normalizedTranslate_sum_normalizedTranslate_eq {a : R}
    [Fintype (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)))]
    {s : V → ℂ} (hs : ∀ l ∈ L, N (F a l) s = s) {v : V} (hv : F a v ∈ L) :
    N (F a v) (∑ k : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)), N (F a k.out) s) =
      ∑ k : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)), N (F a k.out) s := by
  have hmem : v ∈ ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) := by
    rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage]
    simpa using hv
  have hfs := h.normalizedTranslate_finsum_eq_smul hs (1 : AddChar _ ℂ) Quotient.out
    Quotient.out_eq' ⟨v, hmem⟩
  -- With `ξ = 1`, each `ξ (-z) • _` simplifies by `one_apply` and `one_smul`.
  simpa only [one_apply, one_smul, finsum_eq_sum_of_fintype] using hfs

/-- On a theta function `t`, `N_u` with `u ∈ L` acts on `N_v t` by the phase
`exp (2πi E (v, u))`. -/
theorem normalizedTranslate_normalizedTranslate_of_mem_thetaSpace {t : V → ℂ}
    (ht : t ∈ h.appellHumbertData.thetaSpace) {u : V} (hu : u ∈ L) (v : V) :
    N u (N v t) = (Circle.exp (2 * π * h.appellHumbertData.riemannForm v u) : ℂ) • N v t := by
  rw [h.appellHumbertData.normalizedTranslate_normalizedTranslate_eq_smul_swap,
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨u, hu⟩]

/-- On `t ∈ h.appellHumbertData.thetaSpace`, summing `N_{F c k.out}` over `k ∈ c⁻¹ L ⧸ L`
applied to `N_w t` scales `N_w t` by the character sum `∑ k, exp (2πi E (w, F c k.out))`. -/
theorem sum_normalizedTranslate_eq_smul (c : R) (w : V)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))] :
    ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)), N (F c k.out) (N w t) =
      (∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        (Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c k.out)) : ℂ)) • N w t := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact h.normalizedTranslate_normalizedTranslate_of_mem_thetaSpace ht (u := F c k.out)
    k.out.property w

/-- If every `l ∈ L` is `F c v` for some `v`, `F (star c) w ∈ L`, and the sum
`∑ k : c⁻¹ L ⧸ L, N_{F c k.out} (N_w t) x` is nonzero for some `t ∈ h.appellHumbertData.thetaSpace`
and `x : V`, then `w` lies in the dual lattice `L^⊥`. -/
theorem mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero {c : R}
    (hsurj : ∀ l ∈ L, ∃ v, F c v = l) {w : V} (hkilled : F (star c) w ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    {x : V}
    (hne : ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      N (F c k.out) (N w t) x ≠ 0) :
    w ∈ h.appellHumbertData.riemannForm.dualSubmodule L := by
  have hfixed (l : V) (hl : l ∈ L) : N (F c l) (N w t) = N w t := by
    -- `E (w, F c l) = E (F (star c) w, l)` is an integer since both entries lie in `L`.
    have hph : Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c l)) = 1 := by
      rw [← star_star c, ← h.riemannForm_apply_map]
      exact h.appellHumbertData.circleExp_two_pi_mul_riemannForm_eq_one ⟨_, hkilled⟩ ⟨l, hl⟩
    rw [h.appellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one (F β) hph,
      (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c l, h.map_mem c hl⟩]
  have hsum_eq := h.sum_normalizedTranslate_eq_smul c w ht
  rw [← h.appellHumbertData.riemannChar_eq_one_iff]
  ext ⟨l, hl⟩
  obtain ⟨v, hv⟩ := hsurj l hl
  have hfs := h.normalizedTranslate_sum_normalizedTranslate_eq hfixed (hv ▸ hl)
  rw [hv, hsum_eq, map_smul,
    h.normalizedTranslate_normalizedTranslate_of_mem_thetaSpace ht hl] at hfs
  have hval := congrFun hfs x
  rw [← Finset.sum_apply, hsum_eq, Pi.smul_apply, smul_eq_mul] at hne
  simp only [Pi.smul_apply, smul_eq_mul] at hval
  have hcoe : (Circle.exp (2 * π * h.appellHumbertData.riemannForm w l) : ℂ) = 1 :=
    (mul_eq_right₀ hne).mp (by linear_combination hval)
  rw [AppellHumbertData.riemannChar_apply, one_apply]
  exact hcoe.trans Circle.coe_one.symm

end TranslateSums

end IsHermitianAction

/-! ### Pull-backs along the multiplications of a commutative ring -/

section CommRing

namespace IsHermitianAction

variable {S : Type*} [CommRing S] [StarRing S] {F : S →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ}
  {β : S}

/-- **The pull-back of a Hermitian action form along an injective multiplication.** If `F c` is
injective, the form `c^* B (u, w) = B (F c u, F c w)` is again a Hermitian form for the action `F`,
with the same `β`. -/
theorem pullbackForm (h : IsHermitianAction L F B β) {c : S} (hc : Function.Injective (F c)) :
    IsHermitianAction L F (B.pullbackForm (F c)) β where
  map_mem := h.map_mem
  conj_apply u v := by simp [h.conj_apply]
  re_apply_self_pos hu := by
    simpa using h.re_apply_self_pos fun h0 ↦ hu (hc (h0.trans (map_zero (F c)).symm))
  exists_riemannForm_eq_intCast hl hm := by
    simpa using h.exists_riemannForm_eq_intCast (h.map_mem c hl) (h.map_mem c hm)
  apply_map a u v := by
    simp only [ContinuousLinearMap.pullbackForm_apply, F.map_apply_map_comm c, h.apply_map]
  star_eq := h.star_eq

/-- For a commutative ring, `F (star c)` and `F c` give the same Riemann-form term
`E (u, F β u)` of the multiplier:
`E (F (star c) u, F β (F (star c) u)) = E (F c u, F β (F c u))`. -/
theorem riemannForm_apply_map_star_apply_map_star (h : IsHermitianAction L F B β) (c : S)
    (u : V) :
    h.appellHumbertData.riemannForm (F (star c) u) (F β (F (star c) u)) =
      h.appellHumbertData.riemannForm (F c u) (F β (F c u)) := by
  rw [F.map_apply_map_comm β (star c), F.map_apply_map_comm β c]
  simp [riemannForm_appellHumbertData_apply,
    h.apply_map_star_apply_map_star (Commute.all c (star c))]

/-- Translating `f ∘ F c ∘ e⁻¹` by `F (star c) w` (where `e` represents `F (star c)`) gives the
translate of `f` by `F c w`, composed with `F c ∘ e⁻¹`. -/
theorem normalizedTranslate_map_star_comp_symm (h : IsHermitianAction L F B β) {c : S}
    {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x) (w : V) (f : V → ℂ) :
    h.appellHumbertData.normalizedTranslate (F β) (F (star c) w) (f ∘ F c ∘ e.symm) =
      h.appellHumbertData.normalizedTranslate (F β) (F c w) f ∘ F c ∘ e.symm := by
  have he_symm (x : V) : e.symm (F (star c) x) = x := by rw [← he, e.symm_apply_apply]
  have hB := h.apply_map_star_apply_map_star (Commute.all c (star c))
  ext z
  have hadd : F c (e.symm (z + F (star c) w)) = F c (e.symm z) + F c w := by
    rw [map_add, he_symm, map_add]
  have hBz : B (F (star c) w) z = B (F c w) (F c (e.symm z)) := by
    conv_lhs => rw [← e.apply_symm_apply z, he]; exact hB w (e.symm z)
  simp only [AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul,
    AppellHumbertData.twistedTranslate_apply, form_appellHumbertData, Function.comp_apply,
    hadd, hBz, hB w w, h.riemannForm_apply_map_star_apply_map_star c w]

/-- **Vanishing of off-diagonal double sums**: when `c` and `star c` are coprime, every
`l ∈ L` is `F c v` for some `v`, `F (star c)` acts trivially on `L^⊥ ⧸ L`, and `z ≠ 0` lies in
`(star c)⁻¹ L ⧸ L`, the sum over `k ∈ c⁻¹ L ⧸ L` of `N_{F c k.out} (N_{F c z.out} t) x` vanishes
for every `t ∈ h.appellHumbertData.thetaSpace` and `x : V`. -/
theorem sum_normalizedTranslate_eq_zero (h : IsHermitianAction L F B β) {c : S}
    (hsurj : ∀ l ∈ L, ∃ v, F c v = l)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hc : IsCoprime c (star c)) {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    {z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))}
    (hz : z ≠ 0) (x : V) :
    ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      h.appellHumbertData.normalizedTranslate (F β) (F c k.out)
        (h.appellHumbertData.normalizedTranslate (F β) (F c z.out) t) x = 0 := by
  by_contra hne
  have hkilled : F (star c) (F c z.out) ∈ L := by
    rw [F.map_apply_map_comm (star c) c]; exact h.map_mem c z.out.property
  have hdual := h.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero hsurj hkilled ht hne
  have hcz : F c z.out ∈ L := (L.sub_mem_iff_right hkilled).mp (hstar_dual _ hdual)
  obtain ⟨a, b, hab⟩ := hc
  have hz_mem : (z.out : V) ∈ L := by
    have hcomb : F (a * c + b * star c) z.out ∈ L := by
      simp only [map_add, map_mul, add_apply, mul_apply_eq_comp]
      exact add_mem (h.map_mem a hcz) (h.map_mem b z.out.property)
    simpa only [hab, map_one, one_apply_eq_self] using hcomb
  exact hz (by
    rw [← Submodule.Quotient.mk_out z]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz_mem)

end IsHermitianAction

end CommRing

end TauCeti
