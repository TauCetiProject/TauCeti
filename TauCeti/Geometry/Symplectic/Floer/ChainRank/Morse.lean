/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedMatrix
public import TauCeti.Geometry.Symplectic.Floer.ChainRank.Monotone

/-!
# The auxiliary Morse comparison complex of the PSS comparisons

The chain-rank bound and the cyclic and completed PSS comparisons of the modules
`TauCeti.Geometry.Symplectic.Floer.ChainRank` and
`TauCeti.Geometry.Symplectic.Floer.ChainRank.Monotone` compare the Floer counts with a Morse
complex given abstractly, by a matrix `M` on finitely many critical points with cochain degrees `e`.
This file supplies that complex from an auxiliary
Morse–Smale pair, chosen independently of the Hamiltonian: a Morse function `f` on a closed
manifold of dimension `2n` with a Morse–Smale adapted pseudo-gradient `X` and orientations `𝔬` of
the unstable manifolds.

The auxiliary Morse comparison complex is the integral Morse complex `MC_*(f, X; R)` shifted by `n`,
`M_i = MC_{i+n}`, with the integral Morse differential: a critical point `p` of Morse index `j` has
the Floer degree `j - n`, the degree `μ = ind - n` of the constant orbit at `p` of a `C²`-small
multiple of `f`
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub`). In the
cochain degrees `n - μ` of the PSS comparisons, `p` therefore sits in degree `2n - ind p`, and the
matrix is the signed Morse matrix `TauCeti.IsAdaptedPseudoGradient.signedMorseMatrix`. The
results below hold for any degree `d - ind p`, so `d = 2n` gives the comparison complex. The
complex of the signed Morse matrix in these degrees is the integral Morse complex
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.gradedMatrixHomologyIsoSignedMorseHomology`), so the
statements of the comparisons, read on this complex, are about integral Morse homology:

* **The chain-rank bounds.** If the class-indexed counts of Floer cylinders, of PSS maps and of
  their homotopies satisfy the index conditions and the identities of their moduli spaces against
  the signed Morse matrix over a field `𝕜`, the number of orbits is at least the total dimension
  of the Morse homology `∑ⱼ dim HMⱼ(f; 𝕜)`, on a spherically `c₁`-zero target
  (`TauCeti.Floer.sum_finrank_homology_signedMorseComplex_le_card_of_chern_eq_zero`) and on a
  target with `ker c₁ ≤ ker ω`, such as a positively monotone one
  (`TauCeti.Floer.sum_finrank_homology_signedMorseComplex_le_card_of_ker_le`).
* **The cyclic PSS isomorphism.** On a target with `ker c₁ ≤ ker ω` and for `n'` dividing every
  degree `2 c₁(γ)`, the cyclic Floer homology in residue `r` modulo `n'` is
  `HF^cyc_r ≅ ⨁_{d - j ≡ r} HMⱼ(f; R)` over any commutative ring `R`
  (`TauCeti.Floer.homologyCyclicFloerComplexIsoSignedMorseHomology`).
* **The completed PSS isomorphism.** In the same setting the completed Floer homology is
  `HF_r ≅ ⨁_{d - j ≡ r} HMⱼ(f; Λ_R)`, the Morse homology with coefficients in the Floer Novikov
  ring (`TauCeti.Floer.homologyNovikovFloerComplexIsoSignedMorseHomology`).

The counts and their identities remain hypotheses, as in the abstract comparisons; no moduli space
is constructed here. The identification of Morse homology with the singular homology of the
manifold is a separate comparison.

## Main definitions

* `TauCeti.Floer.homologyCyclicFloerComplexIsoSignedMorseHomology`: the cyclic PSS isomorphism with
  integral Morse homology.
* `TauCeti.Floer.homologyNovikovFloerComplexIsoSignedMorseHomology`: the completed PSS isomorphism
  with integral Morse homology over the Floer Novikov ring.

## Main results

* `TauCeti.Floer.sum_finrank_homology_signedMorseComplex_le_card_of_chern_eq_zero`,
  `TauCeti.Floer.sum_finrank_homology_signedMorseComplex_le_card_of_ker_le`: the number of orbits
  is at least the total dimension of the Morse homology.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Floer

open CategoryTheory Limits NovikovSeries PeriodGroup IsAdaptedPseudoGradient

universe u v

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {ι₁ : Type v} [Fintype ι₁] [DecidableEq ι₁] {e₁ : ι₁ → ℤ} (d : ℤ)

/-- The degrees `d - j` of the Morse homology in the degrees `j ≤ dim M` are the degrees of
`[d - dim M, d]`. -/
private def degreeEquiv (N : ℕ) {A : Type*} [DecidableEq A] (π : ℤ → A) (r : A) :
    ({a ∈ Finset.Icc (d - N) d | π a = r} : Finset ℤ) ≃
      ({j ∈ Finset.range (N + 1) | π (d - j) = r} : Finset ℕ) where
  toFun a := ⟨(d - a).toNat, by
    obtain ⟨ha, hr⟩ := Finset.mem_filter.1 a.property
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.1 ha
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    rwa [show d - ((d - a).toNat : ℤ) = a by omega]⟩
  invFun j := ⟨d - j, by
    obtain ⟨hj, hr⟩ := Finset.mem_filter.1 j.property
    have := Finset.mem_range.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hr⟩⟩
  left_inv a := by
    obtain ⟨-, ha₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 a.property).1
    exact Subtype.ext (by dsimp only; omega)
  right_inv j := Subtype.ext (by dsimp only; omega)

section Field

variable {𝕜 : Type*} [Field 𝕜] {D : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)}
  {Φ : Matrix (criticalPoints 𝓘(ℝ, E) f) ι₁ (NovikovSeries 𝕜 G ωG)}
  {Ψ : Matrix ι₁ (criticalPoints 𝓘(ℝ, E) f) (NovikovSeries 𝕜 G ωG)}
  {K : Matrix (criticalPoints 𝓘(ℝ, E) f) (criticalPoints 𝓘(ℝ, E) f) (NovikovSeries 𝕜 G ωG)}
  {K' : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)}

include hq h hf in
/-- **The chain-rank bound with Morse homology on a spherically `c₁`-zero target.** Let the
class-indexed counts `D` of Floer cylinders on finitely many orbits, with reference caps of cochain
degrees `e₁`, `Φ` and `Ψ` of PSS maps to and from the critical points of a Morse–Smale pair, placed
in the cochain degrees `d - ind`, and `K` and `K'` of the homotopies between their composites and
the identities satisfy the index conditions and the identities of their moduli spaces, with the
signed Morse matrix as the Morse differential. Then there are at least as many orbits as the total
dimension of the integral Morse homology over the field `𝕜`. -/
theorem sum_finrank_homology_signedMorseComplex_le_card_of_chern_eq_zero (hc : ∀ s, c s = 0)
    (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
    (hΦ : ∀ p k, ∀ A ∈ (Φ p k).support,
      e₁ k + degree ω c (q A) = d - manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hΨ : ∀ i p, ∀ A ∈ (Ψ i p).support,
      d - manifoldMorseIndex 𝓘(ℝ, E) f p + degree ω c (q A) = e₁ i)
    (hK : ∀ p p', ∀ A ∈ (K p p').support, d - manifoldMorseIndex 𝓘(ℝ, E) f p' + 1 +
      degree ω c (q A) = d - manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
    (hDD : D * D = 0) (hΦD : hX.signedMorseMatrix 𝔬 _ * Φ = Φ * D)
    (hΨD : D * Ψ = Ψ * hX.signedMorseMatrix 𝔬 _)
    (hΦΨ : Φ * Ψ - 1 = hX.signedMorseMatrix 𝔬 _ * K + K * hX.signedMorseMatrix 𝔬 _)
    (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D) :
    ∑ j ∈ Finset.range (Module.finrank ℝ E + 1),
        Module.finrank 𝕜 ((h.signedMorseComplex 𝔬 hf 𝕜).homology j) ≤ Fintype.card ι₁ := by
  rw [← h.sum_finrank_homology_gradedMatrixComplex_signedMorseMatrix 𝔬 hf d]
  rw [← map_signedMorseMatrix (algebraMap 𝕜 (NovikovSeries 𝕜 G ωG))] at hΦD hΨD hΦΨ
  exact sum_finrank_homology_le_card_of_chern_eq_zero q hq (signedMorseMatrix_degree d)
    (h.signedMorseMatrix_mul_self 𝔬 hf 𝕜) hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ _

include hq h hf in
/-- **The chain-rank bound with Morse homology on a positively monotone target.** On a target with
`ker c₁ ≤ ker ω`, if the class-indexed counts `D`, `Φ`, `Ψ`, `K` and `K'` satisfy the index
conditions and the identities of their moduli spaces against the signed Morse matrix, with the
critical points in the cochain degrees `d - ind`, then there are at least as many orbits as the
total dimension of the integral Morse homology over the field `𝕜`: the nondegenerate Arnold bound,
through the finite Laurent model. -/
theorem sum_finrank_homology_signedMorseComplex_le_card_of_ker_le (hker : c.ker ≤ ω.ker)
    (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
    (hΦ : ∀ p k, ∀ A ∈ (Φ p k).support,
      e₁ k + degree ω c (q A) = d - manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hΨ : ∀ i p, ∀ A ∈ (Ψ i p).support,
      d - manifoldMorseIndex 𝓘(ℝ, E) f p + degree ω c (q A) = e₁ i)
    (hK : ∀ p p', ∀ A ∈ (K p p').support, d - manifoldMorseIndex 𝓘(ℝ, E) f p' + 1 +
      degree ω c (q A) = d - manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
    (hDD : D * D = 0) (hΦD : hX.signedMorseMatrix 𝔬 _ * Φ = Φ * D)
    (hΨD : D * Ψ = Ψ * hX.signedMorseMatrix 𝔬 _)
    (hΦΨ : Φ * Ψ - 1 = hX.signedMorseMatrix 𝔬 _ * K + K * hX.signedMorseMatrix 𝔬 _)
    (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D) :
    ∑ j ∈ Finset.range (Module.finrank ℝ E + 1),
        Module.finrank 𝕜 ((h.signedMorseComplex 𝔬 hf 𝕜).homology j) ≤ Fintype.card ι₁ := by
  rw [← h.sum_finrank_homology_gradedMatrixComplex_signedMorseMatrix 𝔬 hf d]
  rw [← map_signedMorseMatrix (algebraMap 𝕜 (NovikovSeries 𝕜 G ωG))] at hΦD hΨD hΦΨ
  exact sum_finrank_homology_le_card_of_ker_le q hq (signedMorseMatrix_degree d)
    (h.signedMorseMatrix_mul_self 𝔬 hf 𝕜) hker hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ _ _
    (fun p ↦ by have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := p); omega)
    (fun p ↦ by omega)

end Field

section CommRing

variable {R : Type u} [CommRing R] {n : ℕ} (hn : ∀ γ, (n : ℤ) ∣ degree ω c γ)
  (hker : c.ker ≤ ω.ker) {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  {Φ : Matrix (criticalPoints 𝓘(ℝ, E) f) ι₁ (NovikovSeries R G ωG)}
  {Ψ : Matrix ι₁ (criticalPoints 𝓘(ℝ, E) f) (NovikovSeries R G ωG)}
  {K : Matrix (criticalPoints 𝓘(ℝ, E) f) (criticalPoints 𝓘(ℝ, E) f) (NovikovSeries R G ωG)}
  {K' : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
  (hΦ : ∀ p k, ∀ A ∈ (Φ p k).support,
    e₁ k + degree ω c (q A) = d - manifoldMorseIndex 𝓘(ℝ, E) f p)
  (hΨ : ∀ i p, ∀ A ∈ (Ψ i p).support,
    d - manifoldMorseIndex 𝓘(ℝ, E) f p + degree ω c (q A) = e₁ i)
  (hK : ∀ p p', ∀ A ∈ (K p p').support, d - manifoldMorseIndex 𝓘(ℝ, E) f p' + 1 +
    degree ω c (q A) = d - manifoldMorseIndex 𝓘(ℝ, E) f p)
  (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
  (hDD : D * D = 0) (hΦD : hX.signedMorseMatrix 𝔬 _ * Φ = Φ * D)
  (hΨD : D * Ψ = Ψ * hX.signedMorseMatrix 𝔬 _)
  (hΦΨ : Φ * Ψ - 1 = hX.signedMorseMatrix 𝔬 _ * K + K * hX.signedMorseMatrix 𝔬 _)
  (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M]
  [T2Space M] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- The degrees `d - ind` of the critical points lie in `[d - dim M, d]`. -/
private theorem degree_mem_Icc (p : criticalPoints 𝓘(ℝ, E) f) :
    d - Module.finrank ℝ E ≤ d - manifoldMorseIndex 𝓘(ℝ, E) f p ∧
      d - (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≤ d := by
  have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := (p : M))
  omega

include h hf hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ in
/-- **The cyclic PSS isomorphism with Morse homology.** On a target with `ker c₁ ≤ ker ω`, let the
class-indexed counts `D`, `Φ`, `Ψ`, `K` and `K'` satisfy the index conditions and the identities of
their moduli spaces against the signed Morse matrix of a Morse–Smale pair, with the critical points
in the cochain degrees `d - ind`. Then for every `n` dividing all degrees `2 c₁(γ)`, such as
`n = 2 N_C`, the cyclic Floer homology in residue `r` modulo `n` is the direct sum of the integral
Morse homology with coefficients in `R` in the degrees `j` with `d - j ≡ r`:
`HF^cyc_r ≅ ⨁_{d - j ≡ r} HMⱼ(f; R)`. -/
def homologyCyclicFloerComplexIsoSignedMorseHomology (r : ZMod n) :
    (cyclicFloerComplex q hq hn hker hD hDD).homology r ≅
      ⨁ fun j : ({j ∈ Finset.range (Module.finrank ℝ E + 1) |
          ((d - j : ℤ) : ZMod n) = r} : Finset ℕ) ↦
        (h.signedMorseComplex 𝔬 hf R).homology j := by
  rw [← map_signedMorseMatrix (algebraMap R (NovikovSeries R G ωG))] at hΦD hΨD hΦΨ
  exact homologyCyclicFloerComplexIso q hq hn hker (signedMorseMatrix_degree d)
      (h.signedMorseMatrix_mul_self 𝔬 hf R) hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ
      (d - Module.finrank ℝ E) d (fun p ↦ (degree_mem_Icc d p).1)
      (fun p ↦ (degree_mem_Icc d p).2) r ≪≫
    (biproduct.whiskerEquiv (degreeEquiv d _ _ r).symm fun j ↦
      h.gradedMatrixHomologyIsoSignedMorseHomology 𝔬 hf d j).symm

variable {F₁ : (Σ _ : ι₁, PeriodGroup ω c) → ℝ}
  (hF₁ : ∀ i γ (p : PeriodGroup ω c), F₁ ⟨i, γ +ᵥ p⟩ = F₁ ⟨i, p⟩ - (-area ω c) γ)

/-- The signed Morse matrix over `R`, read in the Floer Novikov ring, is the signed Morse matrix
over the Floer Novikov ring, so the two have the same complex. -/
private def gradedMatrixComplexMapSignedMorseMatrixIso :
    gradedMatrixComplex (fun p : criticalPoints 𝓘(ℝ, E) f ↦ d - manifoldMorseIndex 𝓘(ℝ, E) f p)
        ((hX.signedMorseMatrix 𝔬 R).map (algebraMap R (NovikovRing R ω c)))
        (gradedMatrix_degree_map (signedMorseMatrix_degree d) (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero (h.signedMorseMatrix_mul_self 𝔬 hf R) _) ≅
      gradedMatrixComplex (fun p : criticalPoints 𝓘(ℝ, E) f ↦ d - manifoldMorseIndex 𝓘(ℝ, E) f p)
        (hX.signedMorseMatrix 𝔬 (NovikovRing R ω c)) (signedMorseMatrix_degree d)
        (h.signedMorseMatrix_mul_self 𝔬 hf _) :=
  eqToIso (by congr 1; simp [map_signedMorseMatrix])

include h hf hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ in
/-- **The completed PSS isomorphism with Morse homology.** Under the hypotheses of
`TauCeti.Floer.homologyCyclicFloerComplexIsoSignedMorseHomology`, the completed Floer homology in
residue `r` modulo `n` is the direct sum of the integral Morse homology with coefficients in the
Floer Novikov ring `Λ_R` in the degrees `j` with `d - j ≡ r`: `HF_r ≅ ⨁_{d - j ≡ r} HMⱼ(f; Λ_R)`.
No base change of homology from `R` to `Λ_R` is asserted. -/
def homologyNovikovFloerComplexIsoSignedMorseHomology (r : ZMod n) :
    (novikovFloerComplex q hq hn hker hD hDD hF₁).homology r ≅
      ⨁ fun j : ({j ∈ Finset.range (Module.finrank ℝ E + 1) |
          ((d - j : ℤ) : ZMod n) = r} : Finset ℕ) ↦
        (h.signedMorseComplex 𝔬 hf (NovikovRing R ω c)).homology j := by
  rw [← map_signedMorseMatrix (algebraMap R (NovikovSeries R G ωG))] at hΦD hΨD hΦΨ
  exact homologyNovikovFloerComplexIso q hq hn hker (signedMorseMatrix_degree d)
      (h.signedMorseMatrix_mul_self 𝔬 hf R) hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ hF₁
      (d - Module.finrank ℝ E) d (fun p ↦ (degree_mem_Icc d p).1)
      (fun p ↦ (degree_mem_Icc d p).2) r ≪≫
    (biproduct.whiskerEquiv (degreeEquiv d _ _ r).symm fun j ↦
      HomologicalComplex.homologyMapIso (gradedMatrixComplexMapSignedMorseMatrixIso h 𝔬 hf d) _ ≪≫
        h.gradedMatrixHomologyIsoSignedMorseHomology 𝔬 hf d j).symm

end CommRing

end TauCeti.Floer
