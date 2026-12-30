/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Twist
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.Matrix.Lattice.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.NumberTheory.GaloisRepresentation.FromU1.Conjugation
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Generator

/-!
# Tame inertia relations

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`τ : E ≃+* E` a ring automorphism lifted to `c` on `E^alg`, `ℓ` a prime, and
`O : TauCeti.PadicAlgCl.CoeffRing ℓ` a coefficient ring in `PadicAlgCl ℓ`.

Given representations `u x : G_E →* Matrix n n (PadicAlgCl ℓ)` with lattices `u' x` over `O`, a
finite set `Q` of finite places of `E` equipped with a tame generator family `σ` off `ℓ`, a
character `ψ : G_E →* PadicAlgCl ℓ` invariant under `g ↦ (c g c⁻¹)⁻¹` with `‖ψ (σ k)‖ ≤ 1` and
total normalized `ℓ`-adic valuation of `ψ (σ k) - 1` at most `ram`, a finite set `M` of finite
places of `E` not dividing `ℓ`, and a nonzero natural number `N`, suppose that:
* on the inertia above `Q ∪ τ Q`, `(u x g - ψ g • 1) * (u x g - 1) = 0`;
* on the inertia above `M ∪ τ M`, `u x g ^ N = 1`.

Then there exist a finite tame generator family `(q, δ)` off `ℓ` with `Set.range q = Q ∪ M` (so
the doubled generators `δ` and `(c δ c⁻¹)⁻¹` cover `Q ∪ M` and their `τ`-images) and polynomials
`o k ∈ O[X]` (`k` running over the doubled generators) such that `o k * (X - 1)` kills `u' x` at
every doubled generator and the normalized length of `∑ k, addVal O ((o k).eval 1)` is at most
`2 • ram + 2 * #M * v_ℓ(N)` (`TauCeti.GaloisRep.exists_tame_relations`, and
`TauCeti.GaloisRep.IsAuxTwist.exists_tame_relations` specialized to complex conjugation on a CM
field for an auxiliary twist).

When bounding Selmer groups and trace relations for families of Galois representations, the
annihilating polynomials `o k * (X - 1)` cut out the local tame inertia constraints at `Q ∪ M` and
their conjugates, and the upper bound on `∑ v_ℓ((o k).eval 1)` controls the `ℓ`-adic denominator
(torsion loss) contributed by ramification at these places.

## Main results

* `TauCeti.GaloisRep.exists_tame_relations`: tame polynomial relations at `Q` and `M` with bounded
  total valuation at `1`, under `g ↦ (c g c⁻¹)⁻¹` invariance of `ψ`.
* `TauCeti.GaloisRep.IsAuxTwist.exists_tame_relations`: the specialization to an auxiliary twist
  and complex conjugation on a CM field.

## Implementation notes

In the proof, the witnessing polynomials (not exposed by the existential statements) are
`C ⟨ψ (σ j), _⟩ - X` at places of `Q` where `ψ (σ j) ∈ O.val` (and `1` where `ψ (σ j) ∉ O.val`,
in which case every `u x` is trivial at the corresponding doubled generators), and
`∑ i ∈ Finset.range N, X ^ i` at places of `M`.

## Provenance

Adapted from `New.Selmer.exists_tame_relations`
(`src/New/Congruences/FirstOrder/TraceRelations.lean`) of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here
`exists_tame_relations` is stated for any number field and ring automorphism `τ`, any finite set
`M` of places not dividing `ℓ` on whose inertia above `M ∪ τ M` (respectively `M ∪ conj M` in the
CM specialization) `u x g ^ N = 1`, and normalized valuations in `WithTop ℝ` via
`PadicAlgCl.CoeffRing.normLength` and `AddValuation.ofNorm`.
-/

public section

open IsDedekindDomain IsDiscreteValuationRing Matrix NumberField NumberField.IsCMField Polynomial

namespace TauCeti.GaloisRep

section TameRelations

variable {E : Type} [Field E] {ℓ : ℕ} [Fact ℓ.Prime]

/-- If a matrix `A` over `PadicAlgCl ℓ` has trace in a coefficient ring `O`, satisfies
`(A - a • 1) * (A - 1) = 0` for `a : PadicAlgCl ℓ` with `‖a‖ ≤ 1`, and `a ∉ O.val`, then `A = 1`. -/
private theorem eq_one_of_quad_of_notMem_coeffRing {O : PadicAlgCl.CoeffRing ℓ}
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n (PadicAlgCl ℓ)}
    {a : PadicAlgCl ℓ} (ha_norm : ‖a‖ ≤ 1) (ha_notMem : a ∉ O.val)
    (htr : A.trace ∈ O.val) (hquad : (A - a • 1) * (A - 1) = 0) : A = 1 := by
  classical
  have ha_ne : a ≠ 1 := fun h ↦ ha_notMem (h ▸ O.val.one_mem)
  by_cases ha_root : A.charpoly.IsRoot a
  · exfalso
    have hroots : ∀ r ∈ A.charpoly.roots, r = a ∨ r = 1 := fun r hr ↦ by
      have hdet : (r • (1 : Matrix n n (PadicAlgCl ℓ)) - A).det = 0 := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] using
          Matrix.mem_spectrum_iff_isRoot_charpoly.2
            ((Polynomial.mem_roots A.charpoly_monic.ne_zero).1 hr)
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      have hAv : A *ᵥ v = r • v :=
        (sub_eq_zero.1 (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv)).symm
      have h1 : (A - 1) *ᵥ v = (r - 1) • v := by simp [sub_mulVec, hAv, one_mulVec, sub_smul]
      have h2 : (A - a • 1) *ᵥ ((A - 1) *ᵥ v) = 0 := by rw [mulVec_mulVec, hquad, zero_mulVec]
      rw [h1, sub_mulVec, mulVec_smul, hAv, smul_mulVec, one_mulVec, smul_smul, smul_smul,
        mul_comm (r - 1), ← sub_smul, ← sub_mul] at h2
      exact (mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)).imp sub_eq_zero.1 sub_eq_zero.1
    have hsum : ∀ s : Multiset (PadicAlgCl ℓ), (∀ r ∈ s, r = a ∨ r = 1) →
        s.sum = (s.count a : PadicAlgCl ℓ) * a + (s.count 1 : PadicAlgCl ℓ) := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        intro hs
        have ih' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
        rcases hs r (Multiset.mem_cons_self r s) with rfl | rfl
        · simp [Multiset.count_cons_of_ne ha_ne.symm, ih']; ring
        · simp [Multiset.count_cons_of_ne ha_ne, ih']; ring
    have htr_eq : A.trace = (A.charpoly.roots.count a : PadicAlgCl ℓ) * a +
        (A.charpoly.roots.count 1 : PadicAlgCl ℓ) := by
      rw [Matrix.trace_eq_sum_roots_charpoly, hsum _ hroots]
    have hcnt : (A.charpoly.roots.count a : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 <|
      (Multiset.count_pos.2 <| (Polynomial.mem_roots A.charpoly_monic.ne_zero).2 ha_root).ne'
    obtain ⟨K, rfl⟩ := PadicAlgCl.CoeffRing.ofField_surjective O
    have haK : a ∈ K.toIntermediateField := by
      rw [show a = (A.trace - (A.charpoly.roots.count 1 : PadicAlgCl ℓ)) /
          (A.charpoly.roots.count a : PadicAlgCl ℓ) by
        rw [htr_eq, add_sub_cancel_right, mul_div_cancel_left₀ _ hcnt]]
      exact div_mem (sub_mem (PadicAlgCl.CoeffRing.mem_ofField_iff.1 htr).2 (natCast_mem _ _))
        (natCast_mem _ _)
    exact ha_notMem (PadicAlgCl.CoeffRing.mem_ofField_iff.2 ⟨ha_norm, haK⟩)
  · have hunit : IsUnit (A - a • (1 : Matrix n n (PadicAlgCl ℓ))) := by
      have h : IsUnit (a • (1 : Matrix n n (PadicAlgCl ℓ)) - A) := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using
          mt Matrix.mem_spectrum_iff_isRoot_charpoly.1 ha_root
      simpa [neg_sub] using h.neg
    exact sub_eq_zero.1 ((hunit.mul_right_eq_zero).1 hquad)

open Classical in
/-- Auxiliary valuation sum for `exists_tame_relations`: summing
`O.normLength (addVal O ((o k).eval 1))` over `(Q ⊕ M) × Bool`, where
`o (.inl j, b) = C ⟨ψ (σ j), _⟩ - X` if `ψ (σ j) ∈ O.val` and `1` otherwise, and
`o (.inr j, b) = ∑ i < N, X ^ i`. -/
private theorem normLength_sum_addVal_tame_relations
    {O : PadicAlgCl.CoeffRing ℓ}
    {Q M : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ}
    {σ : Q → Field.absoluteGaloisGroup E}
    (hψ_norm : ∀ j : Q, ‖ψ (σ j)‖ ≤ 1)
    {ram : WithTop ℝ}
    (h_ram : ∑ k : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ k) - 1) ≤ ram)
    {N : ℕ} (hN : N ≠ 0) :
    let o : (Q ⊕ M) × Bool → O.val[X] := fun k ↦
      k.1.elim
        (fun j ↦ if h : ψ (σ j) ∈ O.val then C ⟨ψ (σ j), h⟩ - X else 1)
        (fun _ ↦ ∑ i ∈ Finset.range N, X ^ i)
    O.normLength (∑ k : (Q ⊕ M) × Bool, addVal O.val ((o k).eval 1)) ≤
      2 • ram + (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
  intro o
  have hQ (j : Q) (b : Bool) :
      O.normLength (addVal O.val ((o (Sum.inl j, b)).eval 1)) ≤
        AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ j) - 1) := by
    rw [O.normLength_addVal]
    by_cases h : ψ (σ j) ∈ O.val
    · simp [o, h]
    · have hnorm : ‖ψ (σ j) - 1‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hψ_norm j) (by simp))
      simpa [o, h] using
        (AddValuation.ofNorm_le_ofNorm_iff (b := (ℓ : ℝ)) TauCeti.one_lt_natCast_p
          (x := (1 : PadicAlgCl ℓ)) (y := ψ (σ j) - 1)).2 (by simpa using hnorm)
  have hM (j : M) (b : Bool) :
      O.normLength (addVal O.val ((o (Sum.inr j, b)).eval 1)) =
        ((multiplicity ℓ N : ℝ) : WithTop ℝ) := by
    have heval : (o (Sum.inr j, b)).eval 1 = (N : O.val) := by
      simp [o]
    rw [heval, O.normLength_addVal_natCast hN]
  calc
    O.normLength (∑ k : (Q ⊕ M) × Bool, addVal O.val ((o k).eval 1))
        = ∑ k : (Q ⊕ M) × Bool, O.normLength (addVal O.val ((o k).eval 1)) := map_sum _ _ _
    _ ≤ 2 • (∑ j : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ j) - 1)) +
          (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_bool, hM,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, two_nsmul]
      rw [add_add_add_comm]
      refine add_le_add (add_le_add (Finset.sum_le_sum fun j _ ↦ hQ j true)
        (Finset.sum_le_sum fun j _ ↦ hQ j false)) (le_of_eq ?_)
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
      congr 1
      simp only [nsmul_eq_mul]
      push_cast
      ring
    _ ≤ 2 • ram + (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
      rw [two_nsmul, two_nsmul]
      exact add_le_add (add_le_add h_ram h_ram) le_rfl

variable [NumberField E]

/-- **Tame relations at twist places and finite-order inertia places.** Let `E` be a number field,
`τ` a ring automorphism of `E` lifted to `c` on `AlgebraicClosure E`, `O` a coefficient ring in
`PadicAlgCl ℓ`, `Q` and `M` finite sets of finite places of `E` not dividing `ℓ`, `σ` a tame
generator family at `Q`, `ψ` a character invariant under `g ↦ (c g c⁻¹)⁻¹` with `‖ψ (σ k)‖ ≤ 1`
and total normalized `ℓ`-adic valuation of `ψ (σ k) - 1` at most `ram`, and `N ≠ 0`.

Suppose `u x` are matrix representations over `PadicAlgCl ℓ` with lattices `u' x` over `O`,
satisfying `(u x g - ψ g • 1) * (u x g - 1) = 0` on inertia above `Q ∪ τ Q` and `u x g ^ N = 1`
on inertia above `M ∪ τ M`. Then there is a finite tame generator family `(q, δ)` off `ℓ` with
`Set.range q = Q ∪ M` and polynomials `o k ∈ O[X]` (`k` running over the generators and their
conjugated inverses) such that `o k * (X - 1)` kills every `u' x` at the doubled generators and
`O.normLength (∑ k, addVal O ((o k).eval 1)) ≤ 2 • ram + 2 * #M * v_ℓ(N)`. -/
theorem exists_tame_relations {O : PadicAlgCl.CoeffRing ℓ}
    {τ : E ≃+* E} {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {Q M : Finset (HeightOneSpectrum (𝓞 E))}
    (hM_notMem : ∀ v ∈ M, (ℓ : 𝓞 E) ∉ v.asIdeal)
    {ψ : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ}
    (hψ_conj : ∀ g : Field.absoluteGaloisGroup E, ψ (τ.algAutCongr c hc g)⁻¹ = ψ g)
    {σ : Q → Field.absoluteGaloisGroup E}
    (hσ : IsTameGeneratorFamily ℓ 0 Subtype.val σ 1)
    (hψ_norm : ∀ j : Q, ‖ψ (σ j)‖ ≤ 1)
    {ram : WithTop ℝ}
    (h_ram : ∑ k : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ k) - 1) ≤ ram)
    {N : ℕ} (hN : N ≠ 0)
    {Y n : Type*} [Fintype n] [DecidableEq n]
    {u : Y → Field.absoluteGaloisGroup E →* Matrix n n (PadicAlgCl ℓ)}
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove E (AlgebraicClosure E)
      ((Q : Set _) ∪
        HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' (Q : Set _)),
      (u x g - ψ g • 1) * (u x g - 1) = 0)
    (h_pow : ∀ x : Y, ∀ g ∈ inertiaAbove E (AlgebraicClosure E)
      ((M : Set _) ∪
        HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' (M : Set _)),
      u x g ^ N = 1)
    {u' : Y → Field.absoluteGaloisGroup E →* Matrix n n O.val}
    (hu' : ∀ x : Y, (u' x).IsLatticeIn (u x)) :
    ∃ (W : Type) (_ : Fintype W) (q : W → HeightOneSpectrum (𝓞 E))
      (δ : W → Field.absoluteGaloisGroup E) (o : W × Bool → O.val[X]),
      IsTameGeneratorFamily ℓ 0 q δ 1 ∧
      Set.range q = (Q : Set _) ∪ (M : Set _) ∧
      (∀ (k : W × Bool) (x : Y),
        Polynomial.aeval
          (u' x (if k.2 then δ k.1 else (τ.algAutCongr c hc (δ k.1))⁻¹))
          (o k * (Polynomial.X - 1)) = 0) ∧
      O.normLength (∑ k : W × Bool, addVal O.val ((o k).eval 1)) ≤
        2 • ram + (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
  classical
  have hexM (v : M) : ∃ (A : ValuationSubring (AlgebraicClosure E))
      (γ : Field.absoluteGaloisGroup E),
      A.IsCenteredAt v.val.asIdeal ∧ A.IsTameGeneratorAt v.val γ := by
    obtain ⟨A, hA⟩ := v.val.exists_liesOver (Ω := AlgebraicClosure E)
    obtain ⟨γ, hγ⟩ := hA.exists_isTameGeneratorAt
    exact ⟨A, γ, hA, hγ⟩
  choose AM δM hAM hδM using hexM
  let q : Q ⊕ M → HeightOneSpectrum (𝓞 E) := Sum.elim Subtype.val Subtype.val
  let δ : Q ⊕ M → Field.absoluteGaloisGroup E := Sum.elim σ δM
  have hlen := normLength_sum_addVal_tame_relations (O := O) (M := M) hψ_norm h_ram hN
  extract_lets o at hlen
  have hq : IsTameGeneratorFamily ℓ 0 q δ 1 :=
    ⟨Sum.rec hσ.natCast_notMem fun v ↦ hM_notMem v.val v.property, fun _ ↦ by simp,
      Sum.rec hσ.exists_isTameGeneratorAt fun v ↦ ⟨AM v, hAM v, hδM v⟩⟩
  have hmem {T : Set (HeightOneSpectrum (𝓞 E))} {γ : Field.absoluteGaloisGroup E}
      (hγ : γ ∈ inertiaAbove E (AlgebraicClosure E) T) (b : Bool) :
      (if b then γ else (τ.algAutCongr c hc γ)⁻¹) ∈ inertiaAbove E (AlgebraicClosure E)
        (T ∪ HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' T) := by
    cases b
    · exact inertiaAbove_mono Set.subset_union_right <| inv_mem_inertiaAbove <|
        mem_inertiaAbove_of_semiconj hc (Set.mapsTo_image _ _) (τ.semiconj_algAutCongr c hc γ) hγ
    · exact inertiaAbove_mono Set.subset_union_left hγ
  refine ⟨Q ⊕ M, inferInstance, q, δ, o, hq, by ext v; simp [q], fun k x ↦ ?_, hlen⟩
  obtain ⟨F, hF, -, -, hFinj⟩ := (hu' x).exists_algHom
  apply hFinj inferInstance
  rw [map_zero, ← Polynomial.aeval_algHom_apply F]
  obtain ⟨j | j, b⟩ := k
  · obtain ⟨A, hA, hγ⟩ := hσ.exists_isTameGeneratorAt j
    set g : Field.absoluteGaloisGroup E := if b then σ j else (τ.algAutCongr c hc (σ j))⁻¹
    have hg := hmem (map_inertiaSubgroup_subset_inertiaAbove j.property hA hγ.mem_inertia) b
    have hψg : ψ g = ψ (σ j) := by cases b <;> simp [g, hψ_conj]
    by_cases h : ψ (σ j) ∈ O.val
    · have hprod : (ψ (σ j) • (1 : Matrix n n (PadicAlgCl ℓ)) - u x g) * (u x g - 1) = 0 := by
        rw [← hψg, ← neg_sub, neg_mul, h_quad x g hg, neg_zero]
      simpa [o, δ, g, h, hF, Algebra.algebraMap_eq_smul_one, Subalgebra.smul_def] using hprod
    · have hu1 : u x g = 1 := eq_one_of_quad_of_notMem_coeffRing (hψ_norm j) h
        (by rw [(hu' x).trace_eq g]; exact ((u' x g).trace).property) (hψg ▸ h_quad x g hg)
      simp [o, δ, g, hF, hu1, h]
  · set g : Field.absoluteGaloisGroup E := if b then δM j else (τ.algAutCongr c hc (δM j))⁻¹
    have hg :=
      hmem (map_inertiaSubgroup_subset_inertiaAbove j.property (hAM j) (hδM j).mem_inertia) b
    simpa [o, δ, g, hF, geom_sum_mul, sub_eq_zero] using h_pow x g hg

/-- **Tame relations for an auxiliary twist and finite-order inertia places.** Let `E` be a CM
number field, `c` a ring automorphism of `AlgebraicClosure E` restricting to complex conjugation
on `E`, `O` a coefficient ring in `PadicAlgCl ℓ`, `(S, Q, ψ, ram)` an auxiliary twist
(`TauCeti.GaloisRep.IsAuxTwist`), `M` a finite set of finite places of `E` not dividing `ℓ`, and
`N ≠ 0`.

Suppose `u x` are matrix representations over `PadicAlgCl ℓ` with lattices `u' x` over `O`,
satisfying `(u x g - ψ g • 1) * (u x g - 1) = 0` on inertia above `Q ∪ conj Q` and `u x g ^ N = 1`
on inertia above `M ∪ conj M`. Then there is a finite tame generator family `(q, δ)` off `ℓ` with
`Set.range q = Q ∪ M` and polynomials `o k ∈ O[X]` (`k` running over the generators and their
conjugate inverses) such that `o k * (X - 1)` kills every `u' x` at the doubled generators and
`O.normLength (∑ k, addVal O ((o k).eval 1)) ≤ 2 • ram + 2 * #M * v_ℓ(N)`. -/
theorem IsAuxTwist.exists_tame_relations [IsCMField E] {O : PadicAlgCl.CoeffRing ℓ}
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    {S : Set (HeightOneSpectrum (𝓞 E))} {Q M : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ} {ram : WithTop ℝ}
    (h_twist : IsAuxTwist ℓ S Q ψ ram)
    (hM_notMem : ∀ v ∈ M, (ℓ : 𝓞 E) ∉ v.asIdeal)
    {N : ℕ} (hN : N ≠ 0)
    {Y n : Type*} [Fintype n] [DecidableEq n]
    {u : Y → Field.absoluteGaloisGroup E →* Matrix n n (PadicAlgCl ℓ)}
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove E (AlgebraicClosure E)
      ((Q : Set _) ∪ HeightOneSpectrum.conjPlace '' (Q : Set _)),
      (u x g - ψ g • 1) * (u x g - 1) = 0)
    (h_pow : ∀ x : Y, ∀ g ∈ inertiaAbove E (AlgebraicClosure E)
      ((M : Set _) ∪ HeightOneSpectrum.conjPlace '' (M : Set _)),
      u x g ^ N = 1)
    {u' : Y → Field.absoluteGaloisGroup E →* Matrix n n O.val}
    (hu' : ∀ x : Y, (u' x).IsLatticeIn (u x)) :
    ∃ (W : Type) (_ : Fintype W) (q : W → HeightOneSpectrum (𝓞 E))
      (δ : W → Field.absoluteGaloisGroup E) (o : W × Bool → O.val[X]),
      IsTameGeneratorFamily ℓ 0 q δ 1 ∧
      Set.range q = (Q : Set _) ∪ (M : Set _) ∧
      (∀ (k : W × Bool) (x : Y),
        Polynomial.aeval
          (u' x (if k.2 then δ k.1 else
            ((complexConj E).toRingEquiv.algAutCongr c hc (δ k.1))⁻¹))
          (o k * (Polynomial.X - 1)) = 0) ∧
      O.normLength (∑ k : W × Bool, addVal O.val ((o k).eval 1)) ≤
        2 • ram + (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
  obtain ⟨_, hσ, h_ram⟩ := h_twist.exists_tameGeneratorFamily
  exact TauCeti.GaloisRep.exists_tame_relations (τ := (complexConj E).toRingEquiv) hc hM_notMem
    (h_twist.isFromU1.apply_algAutCongr_inv hc) hσ
    (fun j ↦ (ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group
      ⟨ψ, h_twist.isFromU1.isLocallyConstant.continuous⟩ _).le)
    h_ram hN
    (by simpa only [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] using h_quad)
    (by simpa only [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] using h_pow)
    hu'

end TameRelations

end TauCeti.GaloisRep
