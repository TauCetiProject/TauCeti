/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Twist
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.Matrix.Lattice.Basic

import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.NumberTheory.GaloisRepresentation.FromU1.Conjugation
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Generator

/-!
# Tame inertia relations

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`τ : E ≃+* E` a ring automorphism lifted to `c` on `E^alg`, `ℓ` a prime, and
`O : TauCeti.PadicAlgCl.CoeffRing ℓ` a coefficient ring in `PadicAlgCl ℓ`.

Given representations `u x : G_E →* Matrix n n (PadicAlgCl ℓ)` with lattices `u' x` over `O`, a
finite set `Q` of finite places of `E` equipped with a tame generator family `σ` off `ℓ`, local
scalars `α : Q → PadicAlgCl ℓ` with `‖α j‖ ≤ 1` and total normalized `ℓ`-adic valuation of
`α j - 1` at most `ram`, a finite set `M` of finite places of `E` not dividing `ℓ`, and a nonzero
natural number `N`, suppose that:
* at each `j ∈ Q`, for both doubled generators `g ∈ {σ j, (c (σ j) c⁻¹)⁻¹}`,
  `(u x g - α j • 1) * (u x g - 1) = 0`;
* on the inertia above `M ∪ τ M`, `u x g ^ N = 1`.

Then there exist a finite tame generator family `(q, δ)` off `ℓ` with `Set.range q = Q ∪ M` (so
the doubled generators `δ` and `(c δ c⁻¹)⁻¹` cover `Q ∪ M` and their `τ`-images) and polynomials
`o k ∈ O[X]` (`k` running over the doubled generators) such that `o k * (X - 1)` kills `u' x` at
every doubled generator and the normalized length of `∑ k, addVal O ((o k).eval 1)` is at most
`2 • ram + 2 * #M * v_ℓ(N)` (`TauCeti.GaloisRep.exists_tame_relations`, and
`TauCeti.GaloisRep.IsAuxTwist.exists_tame_relations` specialized to complex conjugation on a CM
field for an auxiliary twist with `α j = ψ (σ j)`).

When bounding Selmer groups and trace relations for families of Galois representations, the
annihilating polynomials `o k * (X - 1)` cut out the local tame inertia constraints at `Q ∪ M` and
their conjugates, and the upper bound on `∑ v_ℓ((o k).eval 1)` controls the `ℓ`-adic denominator
(torsion loss) contributed by ramification at these places.

## Main results

* `TauCeti.GaloisRep.exists_tame_relations`: tame polynomial relations at `Q` and `M` with bounded
  total valuation at `1`, given local scalars `α : Q → PadicAlgCl ℓ` at the doubled generators of
  `Q`.
* `TauCeti.GaloisRep.IsAuxTwist.exists_tame_relations`: the specialization to an auxiliary twist
  and complex conjugation on a CM field.

## Implementation notes

In the proof, the witnessing polynomials (not exposed by the existential statements) are
`C ⟨α j, _⟩ - X` at places of `Q` where `α j ∈ O.val` (and `1` where `α j ∉ O.val`, in which case
every `u x` is trivial at the corresponding doubled generators), and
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

open Classical in
/-- Auxiliary valuation sum for `exists_tame_relations`: summing
`O.normLength (addVal O ((o k).eval 1))` over `(Q ⊕ M) × Bool`, where
`o (.inl j, b) = C ⟨α j, _⟩ - X` if `α j ∈ O.val` and `1` otherwise, and
`o (.inr j, b) = ∑ i < N, X ^ i`. -/
private theorem normLength_sum_addVal_tame_relations
    {O : PadicAlgCl.CoeffRing ℓ}
    {Q M : Finset (HeightOneSpectrum (𝓞 E))}
    {α : Q → PadicAlgCl ℓ}
    (hα_norm : ∀ j : Q, ‖α j‖ ≤ 1)
    {ram : WithTop ℝ}
    (h_ram : ∑ k : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (α k - 1) ≤ ram)
    {N : ℕ} (hN : N ≠ 0) :
    let o : (Q ⊕ M) × Bool → O.val[X] := fun k ↦
      k.1.elim
        (fun j ↦ if h : α j ∈ O.val then C ⟨α j, h⟩ - X else 1)
        (fun _ ↦ ∑ i ∈ Finset.range N, X ^ i)
    O.normLength (∑ k : (Q ⊕ M) × Bool, addVal O.val ((o k).eval 1)) ≤
      2 • ram + (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
  intro o
  have hQ (j : Q) (b : Bool) :
      O.normLength (addVal O.val ((o (Sum.inl j, b)).eval 1)) ≤
        AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (α j - 1) := by
    rw [O.normLength_addVal]
    by_cases h : α j ∈ O.val
    · simp [o, h]
    · have hnorm : ‖α j - 1‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hα_norm j) (by simp))
      simpa [o, h] using
        (AddValuation.ofNorm_le_ofNorm_iff (b := (ℓ : ℝ)) TauCeti.one_lt_natCast_p
          (x := (1 : PadicAlgCl ℓ)) (y := α j - 1)).2 (by simpa using hnorm)
  have hM (j : M) (b : Bool) :
      O.normLength (addVal O.val ((o (Sum.inr j, b)).eval 1)) =
        ((multiplicity ℓ N : ℝ) : WithTop ℝ) := by
    have heval : (o (Sum.inr j, b)).eval 1 = (N : O.val) := by
      simp [o]
    rw [heval, O.normLength_addVal_natCast hN]
  calc
    O.normLength (∑ k : (Q ⊕ M) × Bool, addVal O.val ((o k).eval 1))
        = ∑ k : (Q ⊕ M) × Bool, O.normLength (addVal O.val ((o k).eval 1)) := map_sum _ _ _
    _ ≤ 2 • (∑ j : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (α j - 1)) +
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

private theorem mem_inertiaAbove_doubled {τ : E ≃+* E}
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {T : Set (HeightOneSpectrum (𝓞 E))} {γ : Field.absoluteGaloisGroup E}
    (hγ : γ ∈ inertiaAbove E (AlgebraicClosure E) T) (b : Bool) :
    (if b then γ else (τ.algAutCongr c hc γ)⁻¹) ∈ inertiaAbove E (AlgebraicClosure E)
      (T ∪ HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' T) := by
  cases b
  · exact inertiaAbove_mono Set.subset_union_right <| inv_mem_inertiaAbove <|
      mem_inertiaAbove_of_semiconj hc (Set.mapsTo_image _ _) (τ.semiconj_algAutCongr c hc γ) hγ
  · exact inertiaAbove_mono Set.subset_union_left hγ

variable [NumberField E]

/-- **Tame relations at twist places and finite-order inertia places.** Let `E` be a number field,
`τ` a ring automorphism of `E` lifted to `c` on `AlgebraicClosure E`, `O` a coefficient ring in
`PadicAlgCl ℓ`, `Q` and `M` finite sets of finite places of `E` not dividing `ℓ`, `σ` a tame
generator family at `Q`, `α : Q → PadicAlgCl ℓ` local scalars with `‖α j‖ ≤ 1` and total
normalized `ℓ`-adic valuation of `α j - 1` at most `ram`, and `N ≠ 0`.

Suppose `u x` are matrix representations over `PadicAlgCl ℓ` with lattices `u' x` over `O`,
satisfying `(u x g - α j • 1) * (u x g - 1) = 0` at both doubled generators
`g ∈ {σ j, (c (σ j) c⁻¹)⁻¹}` for each `j ∈ Q`, and `u x g ^ N = 1` on inertia above `M ∪ τ M`.
Then there is a finite tame generator family `(q, δ)` off `ℓ` with `Set.range q = Q ∪ M` and
polynomials `o k ∈ O[X]` (`k` running over the generators and their conjugated inverses) such that
`o k * (X - 1)` kills every `u' x` at the doubled generators and
`O.normLength (∑ k, addVal O ((o k).eval 1)) ≤ 2 • ram + 2 * #M * v_ℓ(N)`. -/
theorem exists_tame_relations {O : PadicAlgCl.CoeffRing ℓ}
    {τ : E ≃+* E} {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {Q M : Finset (HeightOneSpectrum (𝓞 E))}
    (hM_notMem : ∀ v ∈ M, (ℓ : 𝓞 E) ∉ v.asIdeal)
    {σ : Q → Field.absoluteGaloisGroup E}
    (hσ : IsTameGeneratorFamily ℓ 0 Subtype.val σ 1)
    {α : Q → PadicAlgCl ℓ}
    (hα_norm : ∀ j : Q, ‖α j‖ ≤ 1)
    {ram : WithTop ℝ}
    (h_ram : ∑ k : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (α k - 1) ≤ ram)
    {N : ℕ} (hN : N ≠ 0)
    {Y n : Type*} [Fintype n] [DecidableEq n]
    {u : Y → Field.absoluteGaloisGroup E →* Matrix n n (PadicAlgCl ℓ)}
    (h_quad : ∀ (x : Y) (j : Q) (b : Bool),
      (u x (if b then σ j else (τ.algAutCongr c hc (σ j))⁻¹) - α j • 1) *
        (u x (if b then σ j else (τ.algAutCongr c hc (σ j))⁻¹) - 1) = 0)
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
  have hlen := normLength_sum_addVal_tame_relations (O := O) (M := M) hα_norm h_ram hN
  extract_lets o at hlen
  have hq : IsTameGeneratorFamily ℓ 0 q δ 1 :=
    ⟨Sum.rec hσ.natCast_notMem fun v ↦ hM_notMem v.val v.property, fun _ ↦ by simp,
      Sum.rec hσ.exists_isTameGeneratorAt fun v ↦ ⟨AM v, hAM v, hδM v⟩⟩
  refine ⟨Q ⊕ M, inferInstance, q, δ, o, hq, by ext v; simp [q], fun k x ↦ ?_, hlen⟩
  obtain ⟨F, hF, -, -, hFinj⟩ := (hu' x).exists_algHom
  apply hFinj inferInstance
  rw [map_zero, ← Polynomial.aeval_algHom_apply F]
  obtain ⟨j | j, b⟩ := k
  · set g : Field.absoluteGaloisGroup E := if b then σ j else (τ.algAutCongr c hc (σ j))⁻¹
    by_cases h : α j ∈ O.val
    · have hprod : (α j • (1 : Matrix n n (PadicAlgCl ℓ)) - u x g) * (u x g - 1) = 0 := by
        rw [← neg_sub, neg_mul, h_quad x j b, neg_zero]
      simpa [o, δ, g, h, hF, Algebra.algebraMap_eq_smul_one, Subalgebra.smul_def] using hprod
    · have hu1 : u x g = 1 := by
        obtain ⟨K, hK⟩ := PadicAlgCl.CoeffRing.ofField_surjective O
        have htr : (u x g).trace ∈ O.val := by
          rw [(hu' x).trace_eq g]; exact ((u' x g).trace).property
        rw [← hK] at h htr
        have := Matrix.eq_smul_one_of_sub_smul_one_mul_sub_smul_one_eq_zero
          K.toIntermediateField.toSubfield
          (fun hmem ↦ h (PadicAlgCl.CoeffRing.mem_ofField_iff.2 ⟨hα_norm j, hmem⟩))
          K.toIntermediateField.toSubfield.one_mem
          (PadicAlgCl.CoeffRing.mem_ofField_iff.1 htr).2
          (by simpa [one_smul] using h_quad x j b)
        simpa [one_smul] using this
      simp [o, δ, g, hF, hu1, h]
  · set g : Field.absoluteGaloisGroup E := if b then δM j else (τ.algAutCongr c hc (δM j))⁻¹
    have hg := mem_inertiaAbove_doubled hc
      (map_inertiaSubgroup_subset_inertiaAbove j.property (hAM j) (hδM j).mem_inertia) b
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
  obtain ⟨σ, hσ, h_ram⟩ := h_twist.exists_tameGeneratorFamily
  refine TauCeti.GaloisRep.exists_tame_relations (τ := (complexConj E).toRingEquiv) hc hM_notMem
    hσ (α := fun j ↦ ψ (σ j))
    (fun j ↦ (ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group
      ⟨ψ, h_twist.isFromU1.isLocallyConstant.continuous⟩ _).le)
    h_ram hN (fun x j b ↦ ?_)
    (by simpa only [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] using h_pow)
    hu'
  obtain ⟨A, hA, hγ⟩ := hσ.exists_isTameGeneratorAt j
  have hg := mem_inertiaAbove_doubled (τ := (complexConj E).toRingEquiv) hc
    (map_inertiaSubgroup_subset_inertiaAbove j.property hA hγ.mem_inertia) b
  rw [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] at hg
  have hψg : ψ (if b then σ j else ((complexConj E).toRingEquiv.algAutCongr c hc (σ j))⁻¹) =
      ψ (σ j) := by
    cases b <;> simp [h_twist.isFromU1.apply_algAutCongr_inv hc]
  simpa only [hψg] using h_quad x _ hg

end TameRelations

end TauCeti.GaloisRep
