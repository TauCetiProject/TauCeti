/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Triangular
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.LinearAlgebra.ExtendByZero
public import TauCeti.LinearAlgebra.Pi.RestrictProj
public import TauCeti.RingTheory.PowerSeries.CompletedLinearCombination

/-!
# Acyclic matchings contract completed complexes

Let `g : σ → σ →₀ R[X]` be a column-finite matrix on a set `σ` of generators, which lowers a degree
`d : σ → ℕ` by one, and let `D` be its completion
(`TauCeti.completedLinearCombination`), acting on the completed chains `σ → R[[X]]`. Suppose that
some of the generators are matched in pairs of adjacent degrees, by an involution `m` of `σ` whose
fixed points are the *critical* generators. Algebraic discrete Morse theory cancels the matched
pairs: if the coefficients joining the partners are invertible and the matching is acyclic, then the
complex contracts onto a complex on the critical generators.

For completed chains the acyclicity has to be stated with care, because chains have infinitely many
components and the coefficients are power series. It is expressed here (`TauCeti.IsAcyclicMatching`)
by a ranking `ρ C n` of the coefficients of completed chains, the coefficient of `X ^ n` at the
generator `C`, with values in a well-founded order. Let `D₀` be matched with a generator of larger
degree. The coefficient of `X ^ n` at `D₀` in the boundary of a chain on the upper partners is a
unit times the coefficient of `X ^ n` at `m D₀`, plus a combination of coefficients of smaller rank.
So the *pivot*, the boundary from the upper to the lower partners, is a triangular endomorphism of a
product, and it is bijective (`AddMonoidHom.bijective_of_forall_lt_eq_zero`).

The contracting homotopy restricts a chain to the lower partners and applies the inverse of the
pivot. This is block Gaussian elimination, for which `LinearMap.blockEliminationContraction` is the
version for finitely supported chains.

## Main definitions

* `TauCeti.IsAcyclicMatching`: an acyclic matching of the generators of a completed complex.
* `TauCeti.IsAcyclicMatching.homotopy`: the contracting homotopy.
* `TauCeti.IsAcyclicMatching.contraction`: the contraction onto the critical generators.

## Main results

* `TauCeti.IsAcyclicMatching.homotopy_apply_eq_zero`: the homotopy raises the degree by at most one.
* `TauCeti.IsAcyclicMatching.contraction_incl_apply_eq_zero`: the inclusion of the critical
  generators does not raise the degree.

## References

* E. Sköldberg, *Morse theory from an algebraic viewpoint*, Trans. Amer. Math. Soc. 358 (2006),
  115--129.
* M. Jöllenbeck and V. Welker, *Minimal resolutions via algebraic discrete Morse theory*,
  Mem. Amer. Math. Soc. 197 (2009), no. 923.
-/

public section

open Polynomial

namespace TauCeti

variable {σ R W : Type*} [CommRing R] [Preorder W]

/-- **An acyclic matching** of the generators `σ` of the completed complex of a matrix
`g : σ → σ →₀ R[X]`, with degree `d : σ → ℕ`. The involution `m` sends each generator to its
partner, and fixes the critical generators; partners have adjacent degrees, and the constant
coefficient of the entry of `g` joining them is a unit.

Acyclicity is witnessed by a ranking `ρ C n` of the coefficients of `X ^ n` at the generators `C`.
Take a generator `D` of smaller degree than its partner, a generator `C` of larger degree than its
partner, and a nonzero coefficient of `X ^ i` in the entry of `g` from `C` to `D`, other than the
constant coefficient joining partners. Then `ρ (m C) (n - i) < ρ D n` for all `n ≥ i`. The ranking
is of use when its values lie in a well-founded order. -/
structure IsAcyclicMatching (g : σ → σ →₀ R[X]) (d : σ → ℕ) (m : σ → σ) (ρ : σ → ℕ → W) :
    Prop where
  /-- Every generator is the partner of its partner. -/
  involutive : Function.Involutive m
  /-- The matrix lowers the degree by one. -/
  degree_eq : ∀ ⦃C D⦄, g C D ≠ 0 → d C = d D + 1
  /-- Different partners have adjacent degrees. -/
  degree_partner : ∀ ⦃C⦄, m C ≠ C → d (m C) = d C + 1 ∨ d C = d (m C) + 1
  /-- The coefficient joining two partners has a unit as constant coefficient. -/
  isUnit_coeff : ∀ ⦃D⦄, d D < d (m D) → IsUnit ((g (m D) D).coeff 0)
  /-- Every other nonzero coefficient lowers the ranking. -/
  rank_lt : ∀ ⦃C D⦄ ⦃i n : ℕ⦄, d D < d (m D) → d (m C) < d C → i ≤ n → (g C D).coeff i ≠ 0 →
    (C = m D → i ≠ 0) → ρ (m C) (n - i) < ρ D n

namespace IsAcyclicMatching

variable {g : σ → σ →₀ R[X]} {d : σ → ℕ} {m : σ → σ} {ρ : σ → ℕ → W}

section Operators

variable (R d m)

/-- The restriction of a completed chain to the generators matched with one of larger degree. -/
private noncomputable def lowerPart : Module.End (PowerSeries R) (σ → PowerSeries R) :=
  restrictProj (PowerSeries R) fun C ↦ d C < d (m C)

/-- The shift of a completed chain along the matching, from the generators matched with one of
larger degree to their partners. -/
private noncomputable def raise : Module.End (PowerSeries R) (σ → PowerSeries R) :=
  restrictProj (PowerSeries R) (fun C ↦ d (m C) < d C) ∘ₗ LinearMap.funLeft _ _ m

/-- The shift of a completed chain along the matching, from the generators matched with one of
smaller degree to their partners. -/
private noncomputable def lower : Module.End (PowerSeries R) (σ → PowerSeries R) :=
  restrictProj (PowerSeries R) (fun C ↦ d C < d (m C)) ∘ₗ LinearMap.funLeft _ _ m

variable {R d m}

private theorem lowerPart_apply (c : σ → PowerSeries R) (C : σ) :
    lowerPart R d m c C = if d C < d (m C) then c C else 0 :=
  restrictProj_apply _ _

private theorem raise_apply (c : σ → PowerSeries R) (C : σ) :
    raise R d m c C = if d (m C) < d C then c (m C) else 0 :=
  restrictProj_apply _ _

private theorem lower_apply (c : σ → PowerSeries R) (C : σ) :
    lower R d m c C = if d C < d (m C) then c (m C) else 0 :=
  restrictProj_apply _ _

private theorem lowerPart_raise (c : σ → PowerSeries R) :
    lowerPart R d m (raise R d m c) = 0 := by
  ext1 C
  rw [lowerPart_apply, raise_apply]
  split_ifs <;> first | rfl | lia

private theorem lowerPart_lowerPart (c : σ → PowerSeries R) :
    lowerPart R d m (lowerPart R d m c) = lowerPart R d m c := by
  ext1 C
  simp only [lowerPart_apply]
  split_ifs <;> rfl

private theorem lowerPart_lower (c : σ → PowerSeries R) :
    lowerPart R d m (lower R d m c) = lower R d m c := by
  ext1 C
  simp only [lowerPart_apply, lower_apply]
  split_ifs <;> rfl

private theorem lowerPart_extendByZero (c : {C | m C = C} → PowerSeries R) :
    lowerPart R d m (Function.ExtendByZero.linearMap (PowerSeries R) _ (↑) c) = 0 := by
  classical
  ext1 C
  rw [lowerPart_apply, Function.ExtendByZero.linearMap_val_apply]
  split_ifs with h₁ h₂
  · have h₂ : m C = C := h₂
    simp [h₂] at h₁
  all_goals rfl

end Operators

variable (hg : ∀ D, {C | g C D ≠ 0}.Finite)

/-- The pivot of the matching, extended by the identity. -/
private noncomputable def pivot (d : σ → ℕ) (m : σ → σ) :
    Module.End (PowerSeries R) (σ → PowerSeries R) :=
  lowerPart R d m ∘ₗ completedLinearCombination g hg ∘ₗ raise R d m +
    (LinearMap.id - lowerPart R d m)

private theorem pivot_apply_of_lt {D : σ} (hD : d D < d (m D)) (c : σ → PowerSeries R) :
    pivot hg d m c D = completedLinearCombination g hg (raise R d m c) D := by
  simp [pivot, lowerPart_apply, hD]

private theorem pivot_apply_of_not_lt {D : σ} (hD : ¬d D < d (m D)) (c : σ → PowerSeries R) :
    pivot hg d m c D = c D := by
  simp [pivot, lowerPart_apply, hD]

private theorem lowerPart_pivot (c : σ → PowerSeries R) :
    lowerPart R d m (pivot hg d m c) =
      lowerPart R d m (completedLinearCombination g hg (raise R d m c)) := by
  ext1 D
  rw [lowerPart_apply, lowerPart_apply]
  split_ifs with hD
  · rw [pivot_apply_of_lt hg hD]
  · rfl

variable (h : IsAcyclicMatching g d m ρ)
include h

/-- A coefficient of the pivot, for a chain whose coefficients of smaller rank vanish. -/
private theorem coeff_pivot_apply {D : σ} (hD : d D < d (m D)) {n : ℕ} {c : σ → PowerSeries R}
    (hc : ∀ C n', ρ C n' < ρ D n → PowerSeries.coeff n' (c C) = 0) :
    PowerSeries.coeff n (pivot hg d m c D) =
      (g (m D) D).coeff 0 * PowerSeries.coeff n (c D) := by
  classical
  have hterm (C : σ) (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n) (hne : C = m D → p.1 ≠ 0) :
      PowerSeries.coeff p.1 (g C D : PowerSeries R) *
        PowerSeries.coeff p.2 (raise R d m c C) = 0 := by
    obtain ⟨i, j⟩ := p
    obtain rfl : i + j = n := Finset.mem_antidiagonal.1 hp
    rw [Polynomial.coeff_coe, raise_apply]
    split_ifs with hC
    · by_cases h₀ : (g C D).coeff i = 0
      · rw [h₀, zero_mul]
      · have hlt := h.rank_lt hD hC (Nat.le_add_right i j) h₀ hne
        rw [Nat.add_sub_cancel_left] at hlt
        rw [hc _ _ hlt, mul_zero]
    · rw [map_zero, mul_zero]
  rw [pivot_apply_of_lt hg hD, completedLinearCombination_apply_eq_sum hg _ D
    (s := insert (m D) (hg D).toFinset)
    fun C hC ↦ Finset.mem_insert_of_mem ((hg D).mem_toFinset.2 hC), map_sum,
    Finset.sum_eq_single_of_mem (m D) (Finset.mem_insert_self _ _) fun C _ hC ↦ by
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun p hp ↦ hterm C p hp fun h ↦ (hC h).elim,
    PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, n) (by simp) fun p hp hne ↦
      hterm _ p hp fun _ h₀ ↦ hne (Prod.ext h₀ (by simpa [h₀] using hp)),
    Polynomial.coeff_coe, raise_apply, h.involutive, ite_eq_left hD]

/-- The pivot of an acyclic matching is triangular for the ranking, so it is bijective. -/
private theorem bijective_pivot [WellFoundedLT W] : Function.Bijective (pivot hg d m) := by
  classical
  let e : (σ → PowerSeries R) ≃+ (σ × ℕ → R) :=
    { toFun c p := PowerSeries.coeff p.2 (c p.1)
      invFun b C := PowerSeries.mk fun n ↦ b (C, n)
      left_inv c := by ext; simp
      right_inv b := by ext; simp
      map_add' c c' := by ext; simp }
  let u (p : σ × ℕ) : Rˣ := if hp : d p.1 < d (m p.1) then (h.isUnit_coeff hp).unit else 1
  let F : (σ × ℕ → R) →+ (σ × ℕ → R) :=
    (e.toAddMonoidHom.comp (pivot hg d m).toAddMonoidHom).comp e.symm.toAddMonoidHom
  have hF : Function.Bijective F := by
    refine F.bijective_of_forall_lt_eq_zero (fun p ↦ ρ p.1 p.2) 
      (fun p ↦ DistribMulAction.toAddEquiv R (u p)) fun b p hb ↦ ?_
    have hFb : F b p = PowerSeries.coeff p.2 (pivot hg d m (e.symm b) p.1) := rfl
    rw [hFb, DistribMulAction.toAddEquiv_apply, Units.smul_def, smul_eq_mul]
    by_cases hp : d p.1 < d (m p.1)
    · rw [h.coeff_pivot_apply hg hp (c := e.symm b) fun C n' hC ↦ by
          simpa [e] using hb (C, n') hC]
      simp [u, hp, e]
    · rw [pivot_apply_of_not_lt hg hp]
      simp [u, hp, e]
  have : ⇑(pivot hg d m) = e.symm ∘ F ∘ e := by
    ext1 c
    simp [F]
  rw [this]
  exact e.symm.bijective.comp (hF.comp e.bijective)

section Contraction

variable [WellFoundedLT W]

/-- **The contracting homotopy of an acyclic matching**: restrict a completed chain to the
generators matched with one of larger degree, and take the unique chain on their partners whose
boundary has this restriction. -/
noncomputable def homotopy : Module.End (PowerSeries R) (σ → PowerSeries R) :=
  raise R d m ∘ₗ (LinearEquiv.ofBijective _ (h.bijective_pivot hg)).symm ∘ₗ lowerPart R d m

private theorem homotopy_apply (c : σ → PowerSeries R) : h.homotopy hg c =
    raise R d m ((LinearEquiv.ofBijective _ (h.bijective_pivot hg)).symm (lowerPart R d m c)) :=
  (rfl)

private theorem lowerPart_boundary_homotopy (c : σ → PowerSeries R) :
    lowerPart R d m (completedLinearCombination g hg (h.homotopy hg c)) = lowerPart R d m c := by
  rw [homotopy_apply, ← lowerPart_pivot]
  have := (LinearEquiv.ofBijective _ (h.bijective_pivot hg)).apply_symm_apply (lowerPart R d m c)
  rw [LinearEquiv.ofBijective_apply] at this
  rw [this, lowerPart_lowerPart]

private theorem homotopy_boundary_raise {c : σ → PowerSeries R} (hc : lowerPart R d m c = c) :
    h.homotopy hg (completedLinearCombination g hg (raise R d m c)) = raise R d m c := by
  have hpivot : pivot hg d m c =
      lowerPart R d m (completedLinearCombination g hg (raise R d m c)) := by
    rw [← lowerPart_pivot]
    ext1 D
    rw [lowerPart_apply]
    split_ifs with hD
    · rfl
    · rw [pivot_apply_of_not_lt hg hD, ← hc, lowerPart_apply, ite_eq_right hD]
  rw [homotopy_apply, ← hpivot]
  exact congrArg _ ((LinearEquiv.ofBijective _ (h.bijective_pivot hg)).symm_apply_apply c)

private theorem lowerPart_homotopy (c : σ → PowerSeries R) :
    lowerPart R d m (h.homotopy hg c) = 0 := lowerPart_raise _

private theorem homotopy_eq_zero {c : σ → PowerSeries R} (hc : lowerPart R d m c = 0) :
    h.homotopy hg c = 0 := by
  rw [homotopy_apply, hc, map_zero, map_zero]

omit [WellFoundedLT W] in
/-- A completed chain is the sum of its parts on the critical generators, on the generators matched
with one of larger degree and on those matched with one of smaller degree. -/
private theorem eq_critical_add (c : σ → PowerSeries R) :
    c - Function.ExtendByZero.linearMap (PowerSeries R) _ ((↑) : {C | m C = C} → σ)
        (LinearMap.funLeft (PowerSeries R) _ (↑) c) =
      lowerPart R d m c + raise R d m (lower R d m c) := by
  classical
  ext1 C
  have hm := h.involutive C
  have hC := h.degree_partner (C := C)
  rw [Pi.sub_apply, Pi.add_apply, lowerPart_apply, raise_apply, lower_apply, hm,
    Function.ExtendByZero.linearMap_val_apply]
  by_cases h₀ : m C = C
  · simp [h₀]
  · rcases hC h₀ with h₁ | h₁ <;> simp [h₀, h₁]

/-- The complement `1 - (D h + h D)` of the homotopy kills the chains on matched generators, before
and after. -/
private theorem complement_comp_complement :
    (LinearMap.id - (completedLinearCombination g hg ∘ₗ h.homotopy hg +
        h.homotopy hg ∘ₗ completedLinearCombination g hg)) ∘ₗ
      (LinearMap.id - Function.ExtendByZero.linearMap (PowerSeries R) _ ((↑) : {C | m C = C} → σ) ∘ₗ
        LinearMap.funLeft (PowerSeries R) _ (↑)) ∘ₗ
      (LinearMap.id - (completedLinearCombination g hg ∘ₗ h.homotopy hg +
        h.homotopy hg ∘ₗ completedLinearCombination g hg)) = 0 := by
  ext1 c
  set D := completedLinearCombination g hg
  simp only [LinearMap.comp_apply, LinearMap.sub_apply (LinearMap.id), LinearMap.id_apply]
  rw [h.eq_critical_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have h₁ : lowerPart R d m (c - (D (h.homotopy hg c) + h.homotopy hg (D c))) = 0 := by
    rw [map_sub, map_add, h.lowerPart_boundary_homotopy hg, h.lowerPart_homotopy hg, add_zero,
      sub_self]
  rw [h₁, zero_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    h.homotopy_eq_zero hg (lowerPart_raise _), h.homotopy_boundary_raise hg (lowerPart_lower _),
    map_zero, zero_add, sub_self, LinearMap.zero_apply]

/-- **An acyclic matching contracts the completed complex onto the critical generators.** If the
completed map `D` squares to zero, it contracts onto the compression of `D - D h D` to the chains on
the critical generators, where `h` is the homotopy of the matching. -/
noncomputable def contraction
    (hd : completedLinearCombination g hg ∘ₗ completedLinearCombination g hg = 0) :
    LinearSpecialContraction (completedLinearCombination g hg)
      (LinearMap.funLeft (PowerSeries R) (PowerSeries R) ((↑) : {C | m C = C} → σ) ∘ₗ
        (completedLinearCombination g hg - completedLinearCombination g hg ∘ₗ h.homotopy hg ∘ₗ
          completedLinearCombination g hg) ∘ₗ
        Function.ExtendByZero.linearMap (PowerSeries R) _ (↑)) :=
  .ofHomotopy _ (h.homotopy hg) _ _ hd
    (LinearMap.ext fun c ↦ h.homotopy_eq_zero hg (h.lowerPart_homotopy hg c))
    (LinearMap.ext fun c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h.homotopy_apply hg
        (completedLinearCombination g hg _), h.lowerPart_boundary_homotopy hg,
        ← h.homotopy_apply hg])
    (LinearMap.ext fun c ↦
      Function.ExtendByZero.funLeft_linearMap (PowerSeries R) Subtype.val_injective c)
    (LinearMap.ext fun c ↦ h.homotopy_eq_zero hg (lowerPart_extendByZero c))
    (LinearMap.ext fun c ↦ funext fun C ↦ by
      have hC : m C = C := C.property
      rw [LinearMap.comp_apply, LinearMap.funLeft_apply, homotopy_apply, raise_apply, hC]
      simp)
    (h.complement_comp_complement hg)

/-- The homotopy of the contraction is the homotopy of the matching. -/
@[simp]
theorem contraction_homotopy
    (hd : completedLinearCombination g hg ∘ₗ completedLinearCombination g hg = 0) :
    (h.contraction hg hd).homotopy = h.homotopy hg := by
  rw [contraction, LinearSpecialContraction.ofHomotopy_homotopy]

omit [WellFoundedLT W] in
/-- A component of the boundary of a completed chain vanishes if the chain vanishes in the degree
above. -/
theorem completedLinearCombination_apply_eq_zero {c : σ → PowerSeries R} {D : σ}
    (hc : ∀ C, d C = d D + 1 → c C = 0) : completedLinearCombination g hg c D = 0 := by
  rw [completedLinearCombination_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun C ↦ ?_
  by_cases hC : g C D = 0
  · rw [hC, Polynomial.coe_zero, zero_mul]
  · rw [hc C (h.degree_eq hC), mul_zero]

/-- **The homotopy of an acyclic matching raises the degree by at most one**: on a chain supported
in degrees less than `q` it is supported in degrees less than `q + 1`. -/
theorem homotopy_apply_eq_zero {c : σ → PowerSeries R} {q : ℕ} (hc : ∀ C, q ≤ d C → c C = 0) {C : σ}
    (hC : q + 1 ≤ d C) : h.homotopy hg c C = 0 := by
  classical
  set x := (LinearEquiv.ofBijective _ (h.bijective_pivot hg)).symm (lowerPart R d m c)
  have hpx : pivot hg d m x = lowerPart R d m c :=
    (LinearEquiv.ofBijective _ (h.bijective_pivot hg)).apply_symm_apply _
  -- The part of `x` in degrees at least `q` is killed by the pivot.
  have hx₀ : restrictProj (PowerSeries R) (fun C ↦ q ≤ d C) x = 0 := by
    refine (h.bijective_pivot hg).1 ?_
    rw [map_zero]
    ext1 D
    rw [Pi.zero_apply]
    by_cases hD : d D < d (m D)
    · rw [pivot_apply_of_lt hg hD]
      by_cases hq : q ≤ d D
      · have h₀ : pivot hg d m x D = 0 := by
          rw [hpx, lowerPart_apply, hc D hq, ite_self]
        rw [pivot_apply_of_lt hg hD] at h₀
        rw [← h₀, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub, ← map_sub]
        refine h.completedLinearCombination_apply_eq_zero hg fun C hC ↦ ?_
        rw [raise_apply]
        split_ifs with h₁
        · have h₂ := h.degree_partner (C := C) (by rintro h₂; simp [h₂] at h₁)
          rw [Pi.sub_apply, restrictProj_apply, ite_eq_left (by lia), sub_self]
        · rfl
      · refine h.completedLinearCombination_apply_eq_zero hg fun C hC ↦ ?_
        rw [raise_apply, restrictProj_apply]
        split_ifs <;> first | rfl | lia
    · rw [pivot_apply_of_not_lt hg hD, restrictProj_apply]
      split_ifs with hq
      · rw [← pivot_apply_of_not_lt hg hD x, hpx, lowerPart_apply, ite_eq_right hD]
      · rfl
  rw [homotopy_apply, raise_apply]
  split_ifs with h₁
  · have h₂ := h.degree_partner (C := C) (by rintro h₂; simp [h₂] at h₁)
    have h₃ := congrFun hx₀ (m C)
    rwa [restrictProj_apply, ite_eq_left (by lia)] at h₃
  · rfl

/-- If the critical generators have degree less than `q`, then the inclusion of the chains on the
critical generators takes values in the chains supported in degrees less than `q`. -/
theorem contraction_incl_apply_eq_zero
    (hd : completedLinearCombination g hg ∘ₗ completedLinearCombination g hg = 0) {q : ℕ}
    (hq : ∀ C, m C = C → d C < q) (c : {C | m C = C} → PowerSeries R) {C : σ} (hC : q ≤ d C) :
    (h.contraction hg hd).incl c C = 0 := by
  classical
  have h₀ (D : σ) (hD : q ≤ d D) :
      Function.ExtendByZero.linearMap (PowerSeries R) _ ((↑) : {C | m C = C} → σ) c D = 0 := by
    rw [Function.ExtendByZero.linearMap_val_apply, dite_eq_right]
    exact fun h₁ ↦ absurd (hq D h₁) hD.not_gt
  rw [contraction, LinearSpecialContraction.ofHomotopy_incl, LinearMap.comp_apply,
    LinearMap.sub_apply LinearMap.id, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, h.homotopy_eq_zero hg (lowerPart_extendByZero c), map_zero, zero_add,
    LinearMap.id_apply, Pi.sub_apply, h₀ C hC, zero_sub, neg_eq_zero]
  cases q with
  | zero =>
    rw [show Function.ExtendByZero.linearMap (PowerSeries R) _ (↑) c = 0 from
      funext fun D ↦ h₀ D (Nat.zero_le _), map_zero, map_zero, Pi.zero_apply]
  | succ q =>
    exact h.homotopy_apply_eq_zero hg
      (fun D hD ↦ h.completedLinearCombination_apply_eq_zero hg fun E hE ↦ h₀ E (by lia)) hC

end Contraction

end IsAcyclicMatching

end TauCeti
