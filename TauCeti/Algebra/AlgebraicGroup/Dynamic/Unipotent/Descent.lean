/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability

/-!
# Descent of points of a dynamic unipotent subgroup

Let `l` be a cocharacter of an affine group over a field `L`, and let `Γ` act on an `L`-algebra `A`
by `L`-algebra automorphisms. Conjugation by `l` grades the functions on the group by the integers.
Let `ϖ` be an element of `A` such that the `Γ`-invariant classes of `A` modulo powers of `ϖ` come
from `L`. We consider the points `u` of the dynamic unipotent subgroup `U(l)(A)` that take values in
`ϖⁿ A` on the functions of degree `n`, for all `n`. If `u⁻¹ σ(u)` is such a point for every
`σ ∈ Γ`, then so is `c⁻¹ u` for some rational point `c ∈ U(l)(L)`
(`TauCeti.Cocharacter.exists_mem_unipotent_forall_inv_mul_coeff_mem_span_pow`).

The reduction of `u` modulo `ϖ` is fixed by `Γ`, hence rational, and we may assume that it is
trivial. An induction on `n` then shows that `u` takes values in `ϖⁿ A` in degree `n`. Modulo `ϖⁿ`
these values are invariant, so they come from `L`. They are divisible by `ϖ`, so they vanish.

If `ϖ` becomes a unit in an algebra `B ⊇ A`, the points considered are those for which
`l(ϖ)⁻¹ u l(ϖ)` has values in `A` (`TauCeti.Cocharacter.inv_pointsHom_mul_mul_mem_range_iff`). This
is applied to Schubert cells in `TauCeti.Algebra.AlgebraicGroup.RelativePosition.GaloisFixed`.
-/

public section

open WithConv BialgHom

namespace TauCeti.Cocharacter

variable {L H A Γ : Type*} [Field L] [CommRing H] [HopfAlgebra L H] [CommRing A] [Algebra L A]
  {l : H →ₐc[L] LaurentPolynomial L} [Monoid Γ] [MulSemiringAction Γ A] [SMulCommClass Γ L A]

/-- Let `ϖ` be an element of an algebra `A` over a field `L`, and let `Γ` act on `A` by `L`-algebra
automorphisms so that invariant classes of `A` modulo `ϖ` come from `L`. If for `u ∈ U(l)(A)` the
points `u⁻¹ σ(u)` take values divisible by `ϖ` on the functions of positive degree for conjugation
by `l`, then `u` agrees modulo `ϖ` with a rational point of `U(l)`. -/
private theorem exists_mem_unipotent_mapValue_ofId_eq_mapValue_mkₐ {ϖ : A}
    (hinv : ∀ a : A, (∀ σ : Γ, σ • a - a ∈ Ideal.span {ϖ}) →
      ∃ c : L, a - algebraMap L A c ∈ Ideal.span {ϖ})
    {u : WithConv (H →ₐ[L] A)} (hu : u ∈ unipotent A l)
    (hσ : ∀ (σ : Γ) (h : H) (n : ℕ), n ≠ 0 →
      (u⁻¹ * AlgHom.mapValue (MulSemiringAction.toAlgHom L A σ) u).ofConv
        ((conjugationAlgHom l h).coeff n) ∈ Ideal.span {ϖ}) :
    ∃ c ∈ unipotent L l, AlgHom.mapValue (Algebra.ofId L (A ⧸ Ideal.span {ϖ})) c =
      AlgHom.mapValue (Ideal.Quotient.mkₐ L (Ideal.span {ϖ})) u := by
  obtain h | _ := subsingleton_or_nontrivial (A ⧸ Ideal.span {ϖ})
  · exact ⟨1, one_mem _, WithConv.ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩
  have hinj := (algebraMap L (A ⧸ Ideal.span {ϖ})).injective
  let π : A →ₐ[L] A ⧸ Ideal.span {ϖ} := Ideal.Quotient.mkₐ L _
  have hπ (a : A) : π a = 0 ↔ a ∈ Ideal.span {ϖ} := Ideal.Quotient.eq_zero_iff_mem
  -- The reduction of `u⁻¹ σ(u)` lies in `U(l)` and has no values in nonzero degrees.
  have hfix (σ : Γ) : AlgHom.mapValue π (AlgHom.mapValue (MulSemiringAction.toAlgHom L A σ) u) =
      AlgHom.mapValue π u := by
    have hU := unipotent_le_comap π (mul_mem (inv_mem hu)
      (unipotent_le_comap (MulSemiringAction.toAlgHom L A σ) hu))
    refine (inv_mul_eq_one.mp ?_).symm
    rw [← map_inv, ← map_mul]
    refine eq_one_of_mem_unipotent_of_mem_levi hU
      (mem_levi_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_)
    rw [coeff_conjugate]
    obtain hn | hn := hn.lt_or_gt
    · exact ofConv_coeff_conjugationAlgHom_eq_zero_of_mem_parabolic (unipotent_le_parabolic hU) h hn
    · lift n to ℕ using hn.le
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hπ]
      exact hσ σ h n (by omega)
  obtain ⟨c, hc⟩ : AlgHom.mapValue π u ∈
      (AlgHom.mapValue (H := H) (Algebra.ofId L (A ⧸ Ideal.span {ϖ}))).range := by
    refine (AlgHom.mem_mrange_mapValue_iff hinj).mpr fun h ↦ ?_
    obtain ⟨a, ha⟩ := hinv (u.ofConv h) fun σ ↦ by
      rw [← hπ, map_sub, sub_eq_zero]
      simpa using congrArg (fun g ↦ g.ofConv h) (hfix σ)
    rw [← hπ, map_sub, sub_eq_zero, AlgHom.commutes] at ha
    exact ⟨a, by simpa using ha.symm⟩
  exact ⟨c, (mapValue_mem_unipotent_iff (φ := Algebra.ofId L (A ⧸ Ideal.span {ϖ})) hinj).mp
    (hc ▸ unipotent_le_comap π hu), hc⟩

/-- **Descent of unipotent points.** Let `ϖ` be an element of an algebra `A` over a field `L`, and
let `Γ` act on `A` by `L`-algebra automorphisms so that invariant classes of `A` modulo powers of
`ϖ` come from `L`. Suppose that for `u ∈ U(l)(A)` each of the points `u⁻¹ σ(u)` takes values
divisible by `ϖⁿ` on the functions of degree `n` for conjugation by `l`. Then there is a rational
point `c ∈ U(l)(L)` such that `c⁻¹ u` has the same property. -/
theorem exists_mem_unipotent_forall_inv_mul_coeff_mem_span_pow {ϖ : A}
    (hinv : ∀ (n : ℕ) (a : A), (∀ σ : Γ, σ • a - a ∈ Ideal.span {ϖ ^ n}) →
      ∃ c : L, a - algebraMap L A c ∈ Ideal.span {ϖ ^ n})
    {u : WithConv (H →ₐ[L] A)} (hu : u ∈ unipotent A l)
    (hσ : ∀ (σ : Γ) (h : H) (n : ℕ),
      (u⁻¹ * AlgHom.mapValue (MulSemiringAction.toAlgHom L A σ) u).ofConv
        ((conjugationAlgHom l h).coeff n) ∈ Ideal.span {ϖ ^ n}) :
    ∃ c ∈ unipotent L l, ∀ (h : H) (n : ℕ),
      ((AlgHom.mapValue (Algebra.ofId L A) c)⁻¹ * u).ofConv ((conjugationAlgHom l h).coeff n) ∈
        Ideal.span {ϖ ^ n} := by
  have hle {n : ℕ} (hn : n ≠ 0) : Ideal.span {ϖ ^ n} ≤ Ideal.span {ϖ} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self ϖ hn)
  obtain ⟨c, hcU, hc⟩ := exists_mem_unipotent_mapValue_ofId_eq_mapValue_mkₐ (Γ := Γ)
    (by simpa using hinv 1) hu fun σ h n hn ↦ hle hn (hσ σ h n)
  refine ⟨c, hcU, fun h n ↦ ?_⟩
  -- If `ϖ` is a unit, there is nothing to show.
  obtain h' | _ := subsingleton_or_nontrivial (A ⧸ Ideal.span {ϖ})
  · rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top] at h'
    simp [Ideal.span_singleton_eq_top.mpr (h'.pow n)]
  let π : A →ₐ[L] A ⧸ Ideal.span {ϖ} := Ideal.Quotient.mkₐ L _
  have hπ (a : A) : π a = 0 ↔ a ∈ Ideal.span {ϖ} := Ideal.Quotient.eq_zero_iff_mem
  let σ' (σ : Γ) := AlgHom.mapValue (H := H) (MulSemiringAction.toAlgHom L A σ)
  have hw (σ : Γ) : u⁻¹ * σ' σ u ∈ unipotent A l := mul_mem (inv_mem hu) (unipotent_le_comap _ hu)
  set v := (AlgHom.mapValue (Algebra.ofId L A) c)⁻¹ * u with hv
  have hvU : v ∈ unipotent A l := mul_mem (inv_mem (unipotent_le_comap _ hcU)) hu
  have hv1 : AlgHom.mapValue π v = 1 := by
    rw [hv, map_mul, map_inv, AlgHom.mapValue_mapValue_ofId, hc, inv_mul_cancel]
  have hσv (σ : Γ) : v * (u⁻¹ * σ' σ u) = σ' σ v := by
    simp only [hv, σ', map_mul, map_inv, AlgHom.mapValue_mapValue_ofId]
    group
  -- The point `v = c⁻¹ u` is trivial modulo `ϖ`. Argue by induction on the degree.
  induction n using Nat.strong_induction_on generalizing h with | _ n ih
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨a, ha⟩ := hinv n (v.ofConv ((conjugationAlgHom l h).coeff n)) fun σ ↦ by
    have hvw := ofConv_mul_coeff_conjugationAlgHom_sub_mem (unipotent_le_parabolic hvU) (hw σ)
      (I := Ideal.span {ϖ ^ n}) (n := n) (fun i j hij hj a b ↦ by
        rw [← hij, pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (ih i (by omega) a) (hσ σ b j)) h
    rw [hσv] at hvw
    simpa [σ'] using hvw
  have hvϖ : v.ofConv ((conjugationAlgHom l h).coeff n) ∈ Ideal.span {ϖ} := by
    have h1 := mem_levi_iff_forall_coeff_conjugate_eq_zero.mp (one_mem
      (levi (A ⧸ Ideal.span {ϖ}) l)) h n (Nat.cast_ne_zero.mpr hn)
    rw [← hv1, coeff_conjugate] at h1
    simpa [hπ] using h1
  have ha0 : a = 0 := by
    have haϖ : algebraMap L A a ∈ Ideal.span {ϖ} := by simpa using sub_mem hvϖ (hle hn ha)
    rwa [← hπ, AlgHom.commutes, map_eq_zero] at haϖ
  simpa [ha0] using ha

end TauCeti.Cocharacter
