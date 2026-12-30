/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Twist
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.Matrix.Lattice.Basic

import TauCeti.NumberTheory.GaloisRepresentation.FromU1.Conjugation
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Generator

/-!
# Tame inertia relations

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`τ : E ≃+* E` a ring automorphism lifted to `c` on `E^alg`, `ℓ` a prime, and
`O : TauCeti.PadicAlgCl.CoeffRing ℓ` a coefficient ring in `PadicAlgCl ℓ`.

Given representations `u x : G_E →* Matrix n n (PadicAlgCl ℓ)` with lattices `u' x` over `O` and
a character `ψ : G_E →* PadicAlgCl ℓ` invariant under `g ↦ (c g c⁻¹)⁻¹` with model `ψ'` over `O`
such that:
* on the inertia above `Q ∪ τ Q`, `(u x g - ψ g • 1) * (u x g - 1) = 0`;
* on the inertia above `M ∪ τ M` for a finite set `M` of places not dividing `ℓ`,
  `u x g ^ N = 1` for a positive integer `N`,

there is a finite tame generator family `(q, δ)` off `ℓ` with `q` covering exactly `Q ∪ M` (the
doubled generators additionally covering their `τ`-images) together with polynomials `o k ∈ O[X]`
(`k` running over `δ` and `(c δ c⁻¹)⁻¹`) such that `o k * (X - 1)` kills `u' x` at every doubled
generator and the normalized length of `∑ k, addVal O ((o k).eval 1)` is at most
`2 • ram + 2 * #M * v_ℓ(N)` (`TauCeti.GaloisRep.exists_tame_relations`, and
`TauCeti.GaloisRep.IsAuxTwist.exists_tame_relations` specialized to complex conjugation on a CM
field for an auxiliary twist). At the places of `Q` the polynomial is `C (ψ' g) - X`, whose value
at `1` has the same valuation on both copies by invariance of `ψ`; at the places of `M` the
polynomial is `∑ i ∈ range N, X ^ i`, whose value at `1` is `N`.

## Main results

* `TauCeti.GaloisRep.exists_tame_relations`: tame polynomial relations at `Q` and `M` with bounded
  total valuation at `1`, under `g ↦ (c g c⁻¹)⁻¹` invariance of `ψ`.
* `TauCeti.GaloisRep.IsAuxTwist.exists_tame_relations`: the specialization to an auxiliary twist
  and complex conjugation on a CM field.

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

/-- Auxiliary valuation sum for `exists_tame_relations`: summing
`O.normLength (addVal O ((o k).eval 1))` over `(Q ⊕ M) × Bool`, where
`o (.inl j, b) = C (ψ' g) - X` and `o (.inr j, b) = ∑ i < N, X ^ i`. -/
private theorem normLength_sum_addVal_tame_relations
    {O : PadicAlgCl.CoeffRing ℓ}
    {τ : E ≃+* E} {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {Q M : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ}
    (hψ_conj : ∀ g : Field.absoluteGaloisGroup E, ψ (τ.algAutCongr c hc g)⁻¹ = ψ g)
    {ψ' : Field.absoluteGaloisGroup E →* O.val}
    (hψ' : ∀ g : Field.absoluteGaloisGroup E, (ψ' g : PadicAlgCl ℓ) = ψ g)
    {σ : Q → Field.absoluteGaloisGroup E} {δM : M → Field.absoluteGaloisGroup E}
    {ram : WithTop ℝ}
    (h_ram : ∑ k : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ k) - 1) ≤ ram)
    {N : ℕ} (hN : N ≠ 0) :
    let δ : Q ⊕ M → Field.absoluteGaloisGroup E := Sum.elim σ δM
    let o : (Q ⊕ M) × Bool → O.val[X] := fun k ↦
      k.1.elim
        (fun _ ↦ C (ψ' (if k.2 then δ k.1 else (τ.algAutCongr c hc (δ k.1))⁻¹)) - X)
        (fun _ ↦ ∑ i ∈ Finset.range N, X ^ i)
    O.normLength (∑ k : (Q ⊕ M) × Bool, addVal O.val ((o k).eval 1)) ≤
      2 • ram + (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
  intro δ o
  have hQ (j : Q) (b : Bool) :
      O.normLength (addVal O.val ((o (Sum.inl j, b)).eval 1)) =
        AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ j) - 1) := by
    rw [O.normLength_addVal]
    cases b <;> simp [o, δ, hψ', hψ_conj]
  have hM (j : M) (b : Bool) :
      O.normLength (addVal O.val ((o (Sum.inr j, b)).eval 1)) =
        ((multiplicity ℓ N : ℝ) : WithTop ℝ) := by
    have heval : (o (Sum.inr j, b)).eval 1 = (N : O.val) := by
      simp [o]
    rw [heval, O.normLength_addVal_natCast hN]
  have hsum :
      O.normLength (∑ k : (Q ⊕ M) × Bool, addVal O.val ((o k).eval 1)) =
        2 • (∑ j : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ j) - 1)) +
          (((2 * M.card * multiplicity ℓ N : ℕ) : ℝ) : WithTop ℝ) := by
    rw [map_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, hQ, hM, Finset.sum_add_distrib, Fintype.sum_bool,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, two_nsmul]
    rw [add_add_add_comm]
    congr 1
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, two_nsmul, two_nsmul]
  exact add_le_add (add_le_add h_ram h_ram) le_rfl

variable [NumberField E]

/-- **Tame relations at twist places and finite-order inertia places.** Let `E` be a number field,
`τ` a ring automorphism of `E` lifted to `c` on `AlgebraicClosure E`, `O` a coefficient ring in
`PadicAlgCl ℓ`, `Q` and `M` finite sets of finite places of `E` not dividing `ℓ`, `σ` a tame
generator family at `Q`, `ψ` a character invariant under `g ↦ (c g c⁻¹)⁻¹` with model `ψ'` over
`O` and total normalized `ℓ`-adic valuation of `ψ (σ k) - 1` at most `ram`, and `N ≠ 0`.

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
    (hu' : ∀ x : Y, (u' x).IsLatticeIn (u x))
    {ψ' : Field.absoluteGaloisGroup E →* O.val}
    (hψ' : ∀ g : Field.absoluteGaloisGroup E, (ψ' g : PadicAlgCl ℓ) = ψ g) :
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
  have hexM (v : M) : ∃ (A : ValuationSubring (AlgebraicClosure E))
      (γ : Field.absoluteGaloisGroup E),
      A.IsCenteredAt v.val.asIdeal ∧ A.IsTameGeneratorAt v.val γ := by
    obtain ⟨A, hA⟩ := v.val.exists_liesOver (Ω := AlgebraicClosure E)
    obtain ⟨γ, hγ⟩ := hA.exists_isTameGeneratorAt
    exact ⟨A, γ, hA, hγ⟩
  choose AM δM hAM hδM using hexM
  let q : Q ⊕ M → HeightOneSpectrum (𝓞 E) := Sum.elim Subtype.val Subtype.val
  have hlen := normLength_sum_addVal_tame_relations (δM := δM) hc hψ_conj hψ' h_ram hN
  extract_lets δ o at hlen
  have hq : IsTameGeneratorFamily ℓ 0 q δ 1 := by
    refine ⟨?_, fun _ ↦ by simp, ?_⟩
    · rintro (v | v)
      · exact hσ.natCast_notMem v
      · exact hM_notMem v.val v.property
    · rintro (v | v)
      · exact hσ.exists_isTameGeneratorAt v
      · exact ⟨AM v, hAM v, hδM v⟩
  refine ⟨Q ⊕ M, inferInstance, q, δ, o, hq, ?_, fun k x ↦ ?_, hlen⟩
  · ext v
    simp [q]
  · obtain ⟨F, hF, -, -, hFinj⟩ := (hu' x).exists_algHom
    apply hFinj inferInstance
    rw [map_zero, ← Polynomial.aeval_algHom_apply F]
    obtain ⟨j | j, b⟩ := k
    · obtain ⟨A, hA, hγ⟩ := hσ.exists_isTameGeneratorAt j
      set g : Field.absoluteGaloisGroup E :=
        if b then σ j else (τ.algAutCongr c hc (σ j))⁻¹
      have hg : g ∈ inertiaAbove E (AlgebraicClosure E)
          ((Q : Set _) ∪
            HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' (Q : Set _)) :=
        mem_inertiaAbove_of_isTameGeneratorAt hc hA hγ (Or.inl j.property)
          (Or.inr ⟨j.val, j.property, rfl⟩) b
      have hprod : (ψ g • (1 : Matrix n n (PadicAlgCl ℓ)) - u x g) * (u x g - 1) = 0 := by
        rw [← neg_sub, neg_mul, h_quad x g hg, neg_zero]
      simpa [o, δ, g, hF, Algebra.algebraMap_eq_smul_one, Subalgebra.smul_def, hψ'] using hprod
    · set g : Field.absoluteGaloisGroup E :=
        if b then δM j else (τ.algAutCongr c hc (δM j))⁻¹
      have hg : g ∈ inertiaAbove E (AlgebraicClosure E)
          ((M : Set _) ∪
            HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' (M : Set _)) :=
        mem_inertiaAbove_of_isTameGeneratorAt hc (hAM j) (hδM j) (Or.inl j.property)
          (Or.inr ⟨j.val, j.property, rfl⟩) b
      have hpow : u x g ^ N = 1 := h_pow x g hg
      simpa [o, δ, g, hF, geom_sum_mul, sub_eq_zero] using hpow

/-- **Tame relations for an auxiliary twist and finite-order inertia places.** Specializes
`TauCeti.GaloisRep.exists_tame_relations` to an auxiliary twist `IsAuxTwist ℓ S Q ψ ram` and
complex conjugation on a CM field, using `IsFromU1.apply_algAutCongr_inv` for the
conjugate-inverse invariance of `ψ`. -/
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
    (hu' : ∀ x : Y, (u' x).IsLatticeIn (u x))
    {ψ' : Field.absoluteGaloisGroup E →* O.val}
    (hψ' : ∀ g : Field.absoluteGaloisGroup E, (ψ' g : PadicAlgCl ℓ) = ψ g) :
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
    (h_twist.isFromU1.apply_algAutCongr_inv hc) hσ h_ram hN
    (by simpa only [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] using h_quad)
    (by simpa only [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] using h_pow)
    hu' hψ'

end TameRelations

end TauCeti.GaloisRep
