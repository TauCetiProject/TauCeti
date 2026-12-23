/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.UniformVanishing
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.System
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Module
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Selmer lengths at the points of a polynomial family of Galois twists

Let `F` be a number field with absolute Galois group `G_F = Gal(F^alg / F)`, `S` a finite set of
finite places of `F`, `U` an open normal subgroup of `G_F`, `Λ` a commutative ring and
`ρ : G_F → Mₙ(Λ)` a map that is constant modulo `a` along the cosets of `U` and `≡ 1 mod a` on the
inertia above the places outside `S`, where `a` divides some `m ≠ 0`. Fix a vanishing set `X`
containing that inertia and a set `L` of relations. One set `𝓜 ⊆ Λ`, depending on `X` and `L`,
computes for every homomorphism `ev : Λ → O` to a discrete valuation ring with `ev a ≠ 0` the
length of the Selmer module of the cocycles `G_F → (O/(ev a))ⁿ` for `ev ∘ ρ` vanishing on `X` and
obeying `ev(L)`: it is the least valuation of `ev(P)`, `P ∈ 𝓜`
(`TauCeti.exists_isLeast_length_cocycleSelmerModule_of_finite`).

For a polynomial family of twists, `Λ = O[X_j : j ∈ σ]` and `ρ` is replaced by
`g ↦ ψ_X(g) ρ(g)`, `ψ_X(g) = ∏_j (1 + X_j)^(h_j(g))`, for `ρ : G_F → Mₙ(O)` and
`h_j : G_F → ℤ/q`. Here the `h_j` are constant along the cosets of `U` and `ρ` is constant modulo
`a` along them, and `h_j = 0` and `ρ ≡ 1 mod a` on the inertia above the places outside `S`. One set
`𝓜` of polynomials then gives, for every `e : O → O'` to a discrete valuation ring with
`e a ≠ 0` and every point `x ∈ O'^σ`, the length of the Selmer module of the cocycles
`G_F → (O'/(e a))ⁿ` for `g ↦ ψ_x(g) e(ρ(g))` vanishing on `X` and obeying `e(L)` as the least
valuation of `P(x)`, `P ∈ 𝓜`
(`TauCeti.exists_isLeast_length_cocycleSelmerModule_polynomialTwist_of_finite`).

This combines `TauCeti.isLeast_length_cocycleSelmerModule`, which asks the cocycles to vanish on an
open normal subgroup `N`, with uniform vanishing
(`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero`): one `N` works
for all `O` and `ev`, so the Selmer module is unchanged when `N` is added to the vanishing set. A
member of `𝓜` attaining the length at one point then bounds the length at every other point; the
Selmer bounds for anticyclotomic twists use this along a line of points.

## Main results

* `TauCeti.exists_isLeast_length_cocycleSelmerModule_of_finite`: the Selmer lengths of all
  specialisations of `ρ` from one set `𝓜 ⊆ Λ`.
* `TauCeti.exists_isLeast_length_cocycleSelmerModule_polynomialTwist_of_finite`: the Selmer
  lengths of all specialised twists from one set of polynomials.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/OneSystem.lean`:
`New.Selmer.pointTwist_smul_eq_self`, `New.Selmer.exists_matrix_selmerAtPoint_equiv` and
`New.Selmer.exists_isLeast_length_selmerAtPoint`. There the Selmer module at a point is a separate
definition `selmerAtPoint`; here the matrix is `TauCeti.cocycleSelmerMatrix`.
-/
@[expose] public section

open IsDedekindDomain NumberField Module IsDiscreteValuationRing
open scoped Matrix.Module

namespace TauCeti

universe u w w'

variable {F : Type u} [Field F] [NumberField F]

/-- **Selmer lengths of all specialisations of a Galois representation from one set.** Let `S` be a
finite set of finite places of `F`, `U` an open normal subgroup of `G_F`, `m ≠ 0` with `a ∣ m`, and
`ρ : G_F → Mₙ(Λ)` constant modulo `a` along the cosets of `U` and `≡ 1 mod a` on the inertia above
the places outside `S`. Let `X` contain that inertia and let `L` be a set of relations. There is a
set `𝓜 ⊆ Λ` such that for every homomorphism `ev : Λ → O` to a discrete valuation ring with
`ev a ≠ 0`, the length of the Selmer module of the cocycles `G_F → (O/(ev a))ⁿ` for `ev ∘ ρ`
vanishing on `X` and obeying `ev(L)` is the least valuation of `ev(P)`, `P ∈ 𝓜`. -/
theorem exists_isLeast_length_cocycleSelmerModule_of_finite
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) {Λ : Type*} [CommRing Λ] {a : Λ}
    (m : ℕ) [NeZero m] (hm : a ∣ (m : Λ)) {n : Type w'} [Fintype n] [DecidableEq n]
    {ρ : Gal(AlgebraicClosure F/F) → Matrix n n Λ}
    (hρU : ∀ g, ∀ u ∈ U, ∀ p s, a ∣ ρ (g * u) p s - ρ g p s)
    (hρI : ∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, ∀ p s,
      a ∣ ρ g p s - (1 : Matrix n n Λ) p s)
    {X : Set Gal(AlgebraicClosure F/F)} (hX : GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ ⊆ X)
    (L : Set (Gal(AlgebraicClosure F/F) →₀ Matrix n n Λ)) :
    ∃ 𝓜 : Set Λ,
      ∀ (O : Type w) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ev : Λ →+* O),
        ev a ≠ 0 →
        IsLeast ((fun P ↦ addVal O (ev P)) '' 𝓜)
          (length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a})
            (fun g ↦ ev.mapMatrix (ρ g)) X (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L))) := by
  classical
  obtain ⟨N, hNU, hN⟩ :=
    RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero.{u, max w' w} S hS U m
  have : N.toSubgroup.FiniteIndex := N.toOpenSubgroup.finiteIndex_toSubgroup
  have : Finite (Gal(AlgebraicClosure F/F) ⧸ N.toSubgroup) :=
    Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Gal(AlgebraicClosure F/F) ⧸ N.toSubgroup) := Fintype.ofFinite _
  refine ⟨(cocycleSelmerMatrix N.toSubgroup ρ X L).rowLatticeMinors a, fun O _ _ _ ev ha ↦ ?_⟩
  have key := isLeast_length_cocycleSelmerModule (X := X) (L := L) N.isOpen
    (fun g u hu ↦ hρU g u (hNU hu)) ev ha
  -- `ρ ≡ 1 mod a` on `U`, as `1` lies in the inertia above the places outside the finite set `S`
  have h1 : 1 ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ :=
    GaloisRep.one_mem_inertiaAbove F hS.infinite_compl.nonempty
  have hρU1 (u) (hu : u ∈ U) (p s : n) : a ∣ ρ u p s - (1 : Matrix n n Λ) p s := by
    have h := dvd_add (hρU 1 u hu p s) (hρI 1 h1 p s)
    rwa [sub_add_sub_cancel, one_mul] at h
  have hψ (g : Gal(AlgebraicClosure F/F)) (hg : ∀ p s, a ∣ ρ g p s - (1 : Matrix n n Λ) p s)
      (v : n → O ⧸ Ideal.span {ev a}) : ev.mapMatrix (ρ g) • v = v :=
    Matrix.map_smul_eq_self_of_dvd_sub_one hg ev v
  have htors (b : n → O ⧸ Ideal.span {ev a}) : m • b = 0 := by
    obtain ⟨c, hc⟩ := hm
    ext p
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b p)
    rw [Pi.smul_apply, ← hy, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
      Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨ev c * y, by rw [← map_natCast ev, hc, map_mul, mul_assoc]⟩
  -- the Selmer modules for `X` and `X ∪ N` agree: the cocycles vanish on `N` uniformly
  have heq : cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a}) (fun g ↦ ev.mapMatrix (ρ g)) X
      (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L) =
      cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a}) (fun g ↦ ev.mapMatrix (ρ g))
        (X ∪ (N.toSubgroup : Set Gal(AlgebraicClosure F/F)))
        (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L) := by
    refine le_antisymm (fun z hz ↦ ?_)
      (cocycleSelmerModule_anti Set.subset_union_left subset_rfl)
    obtain ⟨hlc, hcoc, hzX, hL⟩ := mem_cocycleSelmerModule_iff.1 hz
    refine mem_cocycleSelmerModule_iff.2 ⟨hlc, hcoc, fun g hg ↦ hg.elim (hzX g) fun hgN ↦ ?_, hL⟩
    exact hN (Matrix n n O) (n → O ⧸ Ideal.span {ev a}) htors (fun g ↦ ev.mapMatrix (ρ g))
      (fun u hu ↦ hψ u (hρU1 u hu)) (fun g hg ↦ hψ g (hρI g hg)) z hlc hcoc
      (fun g hg ↦ hzX g (hX hg)) g hgN
  rw [heq]
  exact key

/-- **Selmer lengths of all twists of a Galois representation from one set of polynomials.** Let
`S` be a finite set of finite places of `F`, `U` an open normal subgroup of `G_F`, `m ≠ 0` with
`a ∣ m`, `h_j : G_F → ℤ/q` constant along the cosets of `U` and `ρ : G_F → Mₙ(O)` constant modulo
`a` along them, with `h_j = 0` and `ρ ≡ 1 mod a` on the inertia above the places outside `S`. Let
`X` contain that inertia. There is a set `𝓜` of polynomials over `O` such that for every
homomorphism `e : O → O'` to a discrete valuation ring with `e a ≠ 0` and every `x ∈ O'^σ`, the
length of the Selmer module of the cocycles `G_F → (O'/(e a))ⁿ` for `g ↦ ψ_x(g) e(ρ(g))` vanishing
on `X` and obeying `e(L)` is the least valuation of `P(x)`, `P ∈ 𝓜`. -/
theorem exists_isLeast_length_cocycleSelmerModule_polynomialTwist_of_finite
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) {O : Type*} [CommRing O] {a : O}
    (m : ℕ) [NeZero m] (hm : a ∣ (m : O)) {n : Type w'} [Fintype n] [DecidableEq n]
    {σ : Type*} [Fintype σ] {q : ℕ} {ρ : Gal(AlgebraicClosure F/F) → Matrix n n O}
    {h : σ → Gal(AlgebraicClosure F/F) → ZMod q}
    (hhU : ∀ j g, ∀ u ∈ U, h j (g * u) = h j g)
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
  -- the polynomial twist is `≡ 1 mod a` on the inertia above the places outside `S`
  have hI (g) (hg : g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ) (p s : n) :
      MvPolynomial.C a ∣ polynomialTwistMatrix ρ h g p s -
        (1 : Matrix n n (MvPolynomial σ O)) p s := by
    have h1 : (1 : Matrix n n (MvPolynomial σ O)) p s =
        MvPolynomial.C ((1 : Matrix n n O) p s) := by
      simp [Matrix.one_apply, apply_ite MvPolynomial.C]
    rw [polynomialTwistMatrix_apply, polynomialTwist_eq_one fun j ↦ hhI j g hg, one_mul, h1,
      ← map_sub]
    exact map_dvd _ (hρI g hg p s)
  obtain ⟨𝓜, h𝓜⟩ := exists_isLeast_length_cocycleSelmerModule_of_finite.{u, w, w'} hS U m
    (by simpa using map_dvd MvPolynomial.C hm)
    (fun g u hu ↦ C_dvd_polynomialTwistMatrix_mul_sub (N := U.toSubgroup) hhU hρU g hu) hI hX
    (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L)
  refine ⟨𝓜, fun O' _ _ _ e x ha ↦ ?_⟩
  have hL : Finsupp.mapRange (MvPolynomial.eval₂Hom e x).mapMatrix (map_zero _) ''
      (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L) =
        Finsupp.mapRange e.mapMatrix (map_zero _) '' L := by
    rw [Set.image_image]
    exact Set.image_congr fun R _ ↦ Finsupp.ext fun g ↦ Matrix.ext fun p s ↦ by simp
  have hρ' : (fun g ↦ (MvPolynomial.eval₂Hom e x).mapMatrix (polynomialTwistMatrix ρ h g)) =
      fun g ↦ (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e :=
    funext fun g ↦ mapMatrix_eval₂Hom_polynomialTwistMatrix e x ρ h g
  have := h𝓜 O' (MvPolynomial.eval₂Hom e x) (by simpa using ha)
  rwa [MvPolynomial.eval₂Hom_C, hρ', hL] at this

end TauCeti
