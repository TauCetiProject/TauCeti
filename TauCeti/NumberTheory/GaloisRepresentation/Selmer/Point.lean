/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.UniformVanishing
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.System
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Selmer lengths at the points of a polynomial family of Galois twists

Let `F` be a number field with absolute Galois group `G_F = Gal(F^alg / F)`, `ρ : G_F → Mₙ(O)` and
`h_j : G_F → ℤ/q` for `j ∈ σ`, all trivial modulo `a` on an open normal subgroup `U` and on the
inertia above the places outside a finite set `S`, and constant along the cosets of `U`. One set
`𝓜` of polynomials over `O` computes, at every point `x` over every discrete valuation ring `O'`,
the length of the Selmer module of the twist `g ↦ ψ_x(g) ρ(g)`, `ψ_x(g) = ∏_j (1 + x_j)^(h_j(g))`,
for any vanishing set containing that inertia: it is the least valuation of `P(x)`, `P ∈ 𝓜`
(`TauCeti.exists_isLeast_length_cocycleSelmerModule_polynomialTwist_of_finite`).

This is main's `TauCeti.isLeast_length_cocycleSelmerModule_polynomialTwist`, which asks the
cocycles to vanish on an open normal subgroup `N`, together with uniform vanishing
(`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero`): one `N`
works for all `O'`, `e` and `x`, so the Selmer module is unchanged when `N` is added to the
vanishing set. A polynomial of `𝓜` attaining the length at one point then bounds the length at
every other point; the Selmer bounds for anticyclotomic twists use this along a line of points.

## Main results

* `TauCeti.map_smul_eq_self_of_dvd_sub_one`: a matrix congruent to `1` modulo `a` acts trivially
  on `(O'/(e a))ⁿ`.
* `TauCeti.exists_isLeast_length_cocycleSelmerModule_polynomialTwist_of_finite`: the Selmer
  lengths of all specialised twists from one set of polynomials.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/OneSystem.lean`:
`New.Selmer.pointTwist_smul_eq_self`, `New.Selmer.exists_matrix_selmerAtPoint_equiv` and
`New.Selmer.exists_isLeast_length_selmerAtPoint`. There the Selmer module at a point is a separate
definition `selmerAtPoint`, and the matrix is built here by main's `cocycleSelmerMatrix`.
-/
@[expose] public section

open IsDedekindDomain NumberField Module IsDiscreteValuationRing
open scoped Matrix.Module

namespace TauCeti

universe u w w'

variable {F : Type u} [Field F] [NumberField F]

/-- A matrix congruent to the identity modulo `a` acts trivially on `(O'/(e a))ⁿ`. -/
theorem map_smul_eq_self_of_dvd_sub_one {O O' : Type*} [CommRing O] [CommRing O'] {n : Type*}
    [Fintype n] [DecidableEq n] {a : O} {M : Matrix n n O}
    (hM : ∀ p s, a ∣ M p s - (1 : Matrix n n O) p s) (e : O →+* O')
    (v : n → O' ⧸ Ideal.span {e a}) : M.map e • v = v := by
  have hzero : (M - 1).map e • v = 0 := by
    ext p
    rw [Matrix.Module.smul_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    obtain ⟨c, hc⟩ := hM p s
    rw [Matrix.map_apply, Matrix.sub_apply, hc]
    simp [mul_comm (e a), mul_smul, Module.isTorsionBy_quotient_span_singleton (e a) (x := v s)]
  have hM' : M.map e = (M - 1).map e + 1 := by
    ext p s
    by_cases hps : p = s <;> simp [hps]
  rw [hM', add_smul, hzero, zero_add, one_smul]

/-- **Selmer lengths of all twists of a Galois representation from one set of polynomials.** Let
`S` be a finite set of finite places of `F`, `U` an open normal subgroup of `G_F`, `m ≠ 0` with
`a ∣ m`, `ρ : G_F → Mₙ(O)` with `ρ 1 = 1` and `h_j : G_F → ℤ/q` constant along the cosets of `U`,
with `h_j = 0` and `ρ ≡ 1 mod a` on `U` and on the inertia above the places outside `S`. Let `X`
contain that inertia. There is a set `𝓜` of polynomials over `O` such that for every homomorphism
`e : O → O'` to a discrete valuation ring with `e a ≠ 0` and every `x ∈ O'^σ`, the length of the
Selmer module of the cocycles `G_F → (O'/(e a))ⁿ` for `g ↦ ψ_x(g) e(ρ(g))` vanishing on `X` and
obeying `e(L)` is the least valuation of `P(x)`, `P ∈ 𝓜`. -/
theorem exists_isLeast_length_cocycleSelmerModule_polynomialTwist_of_finite
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) {O : Type*} [CommRing O] {a : O}
    (m : ℕ) [NeZero m] (hm : a ∣ (m : O)) {n : Type w'} [Fintype n] [DecidableEq n]
    {σ : Type*} [Fintype σ] {q : ℕ} {ρ : Gal(AlgebraicClosure F/F) → Matrix n n O}
    {h : σ → Gal(AlgebraicClosure F/F) → ZMod q} (hρ1 : ρ 1 = 1)
    (hhU : ∀ j g, ∀ u ∈ U, h j (g * u) = h j g) (hhU0 : ∀ j, ∀ u ∈ U, h j u = 0)
    (hρU : ∀ g, ∀ u ∈ U, ∀ p s, a ∣ ρ (g * u) p s - ρ g p s)
    (hhI : ∀ j, ∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, h j g = 0)
    (hρI : ∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, ∀ p s,
      a ∣ ρ g p s - (1 : Matrix n n O) p s)
    {X : Set Gal(AlgebraicClosure F/F)} (hX : GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ ⊆ X)
    (L : Set (Gal(AlgebraicClosure F/F) →₀ Matrix n n O)) :
    ∃ 𝓜 : Set (MvPolynomial σ O),
      ∀ (O' : Type w) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (e : O →+* O')
        (x : σ → O'), e a ≠ 0 →
        IsLeast ((fun P ↦ addVal O' (MvPolynomial.eval₂Hom e x P)) '' 𝓜)
          (length O' (cocycleSelmerModule O' (n → O' ⧸ Ideal.span {e a})
            (fun g ↦ (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e) X
            (Finsupp.mapRange e.mapMatrix (map_zero _) '' L))) := by
  classical
  obtain ⟨N, hNU, hN⟩ :=
    RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero.{u, max w' w} S hS U m
  have : N.toSubgroup.FiniteIndex := N.toOpenSubgroup.finiteIndex_toSubgroup
  have : Finite (Gal(AlgebraicClosure F/F) ⧸ N.toSubgroup) :=
    Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Gal(AlgebraicClosure F/F) ⧸ N.toSubgroup) := Fintype.ofFinite _
  have hh : ∀ j g, ∀ u ∈ N.toSubgroup, h j (g * u) = h j g := fun j g u hu ↦ hhU j g u (hNU hu)
  have hρ : ∀ g, ∀ u ∈ N.toSubgroup, ∀ p s, a ∣ ρ (g * u) p s - ρ g p s :=
    fun g u hu ↦ hρU g u (hNU hu)
  refine ⟨(cocycleSelmerMatrix N.toSubgroup (polynomialTwistMatrix ρ h) X
    (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L)).rowLatticeMinors
    (MvPolynomial.C a), fun O' _ _ _ e x ha ↦ ?_⟩
  have key := isLeast_length_cocycleSelmerModule_polynomialTwist (X := X) (L := L) N.isOpen hh hρ
    e x ha
  -- the Selmer modules for `X` and `X ∪ N` agree: the cocycles vanish on `N` uniformly
  let ρ' : Gal(AlgebraicClosure F/F) → Matrix n n O' :=
    fun g ↦ (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e
  have hψ (g : Gal(AlgebraicClosure F/F)) (hg : ∀ j, h j g = 0) (hg' : ∀ p s,
      a ∣ ρ g p s - (1 : Matrix n n O) p s) (v : n → O' ⧸ Ideal.span {e a}) : ρ' g • v = v := by
    simp only [ρ', hg, ZMod.val_zero, pow_zero, Finset.prod_const_one, one_smul]
    exact map_smul_eq_self_of_dvd_sub_one hg' e v
  have hρU1 (u) (hu : u ∈ U) (p s : n) : a ∣ ρ u p s - (1 : Matrix n n O) p s := by
    simpa [hρ1] using hρU 1 u hu p s
  have hρ'1 : ρ' 1 = 1 := by simp [ρ', hhU0 _ 1 (one_mem _), hρ1]
  have htors (b : n → O' ⧸ Ideal.span {e a}) : m • b = 0 := by
    obtain ⟨c, hc⟩ := hm
    ext p
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b p)
    rw [Pi.smul_apply, ← hy, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
      Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨e c * y, by rw [← map_natCast e, hc, map_mul, mul_assoc]⟩
  have heq : cocycleSelmerModule O' (n → O' ⧸ Ideal.span {e a}) ρ' X
      (Finsupp.mapRange e.mapMatrix (map_zero _) '' L) =
      cocycleSelmerModule O' (n → O' ⧸ Ideal.span {e a}) ρ'
        (X ∪ (N.toSubgroup : Set Gal(AlgebraicClosure F/F)))
        (Finsupp.mapRange e.mapMatrix (map_zero _) '' L) := by
    refine le_antisymm (fun z hz ↦ ?_)
      (cocycleSelmerModule_anti Set.subset_union_left subset_rfl)
    obtain ⟨hlc, hcoc, hzX, hL⟩ := mem_cocycleSelmerModule_iff.1 hz
    refine mem_cocycleSelmerModule_iff.2 ⟨hlc, hcoc, fun g hg ↦ hg.elim (hzX g) fun hgN ↦ ?_, hL⟩
    exact hN (Matrix n n O') (n → O' ⧸ Ideal.span {e a}) htors ρ' hρ'1
      (fun u hu ↦ hψ u (fun j ↦ hhU0 j u hu) (hρU1 u hu))
      (fun g hg ↦ hψ g (fun j ↦ hhI j g hg) (hρI g hg)) z hlc hcoc
      (fun g hg ↦ hzX g (hX hg)) g hgN
  rw [heq]
  exact key

end TauCeti
