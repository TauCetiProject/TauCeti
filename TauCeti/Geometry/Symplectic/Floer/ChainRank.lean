/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CoefficientComparison
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.RingTheory.NovikovSeries.ChainRank

/-!
# The chain-rank bound for Floer counts on a spherically `c₁`-zero target

Let `(X, ω)` be a closed symplectic manifold whose first Chern class vanishes on spherical classes,
with period group `Γ = PeriodGroup ω c` and Floer Novikov ring `Λ = NovikovRing 𝕜 ω c` over a
field `𝕜`. Recapping a generator by `γ ∈ Γ` shifts its grading by `2 c₁(γ) = 0`, so every orbit
has a well-defined integer degree (`TauCeti.Floer.vadd_eq_of_chern_eq_zero`), and the area is
injective on `Γ` (`TauCeti.Floer.PeriodGroup.area_injective_of_chern_eq_zero`), so that `Λ` is a
field (`TauCeti.Floer.NovikovRing.isField_iff`).

Fix finitely many nondegenerate contractible one-periodic orbits `ι₁` of a Hamiltonian, with
reference caps of cochain degrees `e₁ i = n - μ(rᵢ)`, and a Morse complex over `𝕜` on finitely
many critical points `ι`, with matrix `M` and cochain degrees `e`. As in
`TauCeti.Geometry.Symplectic.Floer.Cap.Map`, every count is recorded class by class as a
generating series in a class group `G` mapping to `Γ` by an area-preserving homomorphism `q`:

* `D`, the counts of rigid Floer cylinders between the orbits;
* `Φ` and `Ψ`, the counts of the Piunikhin–Salamon–Schwarz half-cylinders from critical points to
  orbits and back;
* `K` and `K'`, the counts of the rigid members of the families joining `Ψ ∘ Φ` and `Φ ∘ Ψ` to the
  identities.

Each count carries the index condition of its rigid moduli spaces relative to the reference caps,
`e₀(k) + 2 c₁(q A) = e₁(i) + ε` for every class `A` with a nonzero count from `i` to `k` and the
cochain degree `ε` of the map, and the ends of the one-dimensional moduli spaces give the matrix
identities `D D = 0`, `M Φ = Φ D`, `D Ψ = Ψ M`, `Φ Ψ - 1 = M K + K M` and `Ψ Φ - 1 = D K' + K' D`,
with the Morse matrix read as constant series. Matrices act on rows, as in
`TauCeti.gradedMatrixComplex`, so the product `Φ Ψ` is the composite `Ψ ∘ Φ`. The coefficient
comparison `q^A ↦ e^(-q A)` (`TauCeti.Floer.coefficientComparison`) is a ring homomorphism, so it
carries the counts to matrices over `Λ` obeying the same identities, and on a spherically
`c₁`-zero target the index conditions say that these matrices respect the degrees of the orbits.
So the counts give a chain homotopy equivalence over `Λ` between the complex of the Floer matrix
and the base change `M ⊗_𝕜 Λ` of the Morse complex
(`TauCeti.Floer.pssHomotopyEquivOfChernEqZero`, over any commutative coefficient ring), the
completed PSS equivalence of this coefficient regime. No specialization `Λ → 𝕜` is used: there
is none sending every monomial to `1` as soon as some class has nonzero area.

Since `Λ` is a field, the chain-rank inequality over a Novikov field
(`TauCeti.NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv`) then bounds the number of
orbits below by the total dimension of the Morse homology over `𝕜`
(`TauCeti.Floer.sum_finrank_homology_le_card_of_chern_eq_zero`):

`#{contractible one-periodic orbits} ≥ ∑ⱼ dim_𝕜 Hʲ(M; 𝕜)`,

the nondegenerate Arnold bound of a spherically `c₁`-zero target once the Morse homology is
identified with the homology of `X`. The monotone regime, where `Λ` is not a field but the counts
are finite Laurent kernels, is treated by
`TauCeti.NovikovModule.sum_finrank_homology_le_card_of_laurentEquiv`.

The index conditions and count identities are the hypotheses that the compactified moduli spaces
are to supply; no moduli space, orientation or count is constructed here.

## Main definitions

* `TauCeti.Floer.pssHomotopyEquivOfChernEqZero`: the chain homotopy equivalence over the Floer
  Novikov ring given by homotopy inverse class-indexed PSS counts on a spherically `c₁`-zero
  target.

## Main results

* `TauCeti.Floer.sum_finrank_homology_le_card_of_chern_eq_zero`: the number of orbits is at least
  the total dimension of the Morse homology.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229.
-/

public section

noncomputable section

namespace TauCeti.Floer

open NovikovSeries PeriodGroup

universe v

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)

section CommRing

variable {R : Type*} [CommRing R]

/-- **Degrees of counts on a spherically `c₁`-zero target.** If every class `A` with a nonzero
coefficient in a series of counts satisfies the index condition `y + 2 c₁(q A) = x`, and the Floer
image of the series under the coefficient comparison is nonzero, then `y = x`: the first Chern
number of every period class vanishes. -/
theorem eq_of_coefficientComparison_ne_zero_of_chern_eq_zero (hc : ∀ s, c s = 0)
    {a : NovikovSeries R G ωG} {x y : ℤ} (ha : ∀ A ∈ a.support, y + degree ω c (q A) = x)
    (h : coefficientComparison q hq a ≠ 0) : y = x := by
  obtain ⟨A, hA⟩ : a.support.Nonempty := Set.ne_empty_iff_nonempty.1 fun h' ↦
    h (by rw [support_eq_empty.1 h', map_zero])
  simpa [chern_eq_zero hc] using ha A hA

/-- The Floer image of a matrix of constant series is the same matrix of constant series. -/
theorem map_algebraMap_coefficientComparison {ι : Type*} (M : Matrix ι ι R) :
    (M.map (algebraMap R (NovikovSeries R G ωG))).map (coefficientComparison q hq) =
      M.map (algebraMap R (NovikovRing R ω c)) := by
  ext i k
  simp

/-- The Floer images of two matrices of series intertwined by a matrix of constant series on the
right are intertwined by the same matrix of constant series over the Floer Novikov ring. -/
theorem map_coefficientComparison_mul_eq_mul_algebraMap {ι₁ ι : Type*} [Fintype ι₁]
    [Fintype ι] {M : Matrix ι ι R} {X : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
    {Y : Matrix ι₁ ι (NovikovSeries R G ωG)} (h : X * Y = Y * M.map (algebraMap R _)) :
    X.map (coefficientComparison q hq) * Y.map (coefficientComparison q hq) =
      Y.map (coefficientComparison q hq) * M.map (algebraMap R (NovikovRing R ω c)) := by
  rw [← map_algebraMap_coefficientComparison q hq, ← Matrix.map_mul, ← Matrix.map_mul, h]

/-- The Floer images of two matrices of series intertwined by a matrix of constant series on the
left are intertwined by the same matrix of constant series over the Floer Novikov ring. -/
theorem algebraMap_mul_map_coefficientComparison_eq {ι₁ ι : Type*} [Fintype ι₁]
    [Fintype ι] {M : Matrix ι ι R} {X : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
    {Y : Matrix ι ι₁ (NovikovSeries R G ωG)} (h : M.map (algebraMap R _) * Y = Y * X) :
    M.map (algebraMap R (NovikovRing R ω c)) * Y.map (coefficientComparison q hq) =
      Y.map (coefficientComparison q hq) * X.map (coefficientComparison q hq) := by
  rw [← map_algebraMap_coefficientComparison q hq, ← Matrix.map_mul, ← Matrix.map_mul, h]

/-- The Floer images of matrices of series satisfying a homotopy identity `X Y - 1 = Z W + W Z`
satisfy the same identity over the Floer Novikov ring. -/
theorem map_coefficientComparison_mul_sub_one {ι₁ ι : Type*} [Fintype ι₁] [Fintype ι]
    [DecidableEq ι₁] {X : Matrix ι₁ ι (NovikovSeries R G ωG)}
    {Y : Matrix ι ι₁ (NovikovSeries R G ωG)} {Z W : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
    (h : X * Y - 1 = Z * W + W * Z) :
    X.map (coefficientComparison q hq) * Y.map (coefficientComparison q hq) - 1 =
      Z.map (coefficientComparison q hq) * W.map (coefficientComparison q hq) +
        W.map (coefficientComparison q hq) * Z.map (coefficientComparison q hq) := by
  have h' := congrArg (coefficientComparison q hq).mapMatrix h
  simpa only [_root_.map_sub, _root_.map_one, _root_.map_add, RingHom.mapMatrix_apply,
    Matrix.map_mul] using h'

/-- The Floer images of matrices of series satisfying a homotopy identity
`X Y - 1 = M W + W M` with a matrix `M` of constant series satisfy the same identity over the Floer
Novikov ring, with the same matrix of constant series. -/
theorem map_coefficientComparison_mul_sub_one_algebraMap {ι₁ ι : Type*} [Fintype ι₁]
    [Fintype ι] [DecidableEq ι₁] {M : Matrix ι₁ ι₁ R} {X : Matrix ι₁ ι (NovikovSeries R G ωG)}
    {Y : Matrix ι ι₁ (NovikovSeries R G ωG)} {W : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
    (h : X * Y - 1 = M.map (algebraMap R _) * W + W * M.map (algebraMap R _)) :
    X.map (coefficientComparison q hq) * Y.map (coefficientComparison q hq) - 1 =
      M.map (algebraMap R (NovikovRing R ω c)) * W.map (coefficientComparison q hq) +
        W.map (coefficientComparison q hq) * M.map (algebraMap R (NovikovRing R ω c)) := by
  rw [← map_algebraMap_coefficientComparison q hq]
  exact map_coefficientComparison_mul_sub_one q hq h

variable {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁] [DecidableEq ι]
  {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι R} (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1)
  (hMM : M * M = 0) {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  {Φ : Matrix ι ι₁ (NovikovSeries R G ωG)} {Ψ : Matrix ι₁ ι (NovikovSeries R G ωG)}
  {K : Matrix ι ι (NovikovSeries R G ωG)} {K' : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  (hc : ∀ s, c s = 0)
  (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
  (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
  (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
  (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
  (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
  (hDD : D * D = 0) (hΦD : M.map (algebraMap R _) * Φ = Φ * D)
  (hΨD : D * Ψ = Ψ * M.map (algebraMap R _))
  (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap R _) * K + K * M.map (algebraMap R _))
  (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D)

/-- **The completed PSS equivalence on a spherically `c₁`-zero target.** Class-indexed counts of
Floer cylinders `D`, of PSS maps `Φ` and `Ψ` between the orbits and the critical points of a Morse
complex `M` over a commutative ring `R`, and of homotopies `K` from `Ψ ∘ Φ` to the identity of the
critical points and `K'` from `Φ ∘ Ψ` to the identity of the orbits, satisfying the index conditions
relative to the reference caps and the identities given by the ends of one-dimensional moduli
spaces, give through the coefficient comparison `q^A ↦ e^(-q A)` a chain homotopy equivalence over
the Floer Novikov ring from the complex of the Floer matrix to the base change of the Morse
complex. On a spherically `c₁`-zero target the degrees of the orbits are well defined, so both are
complexes of graded matrices. -/
def pssHomotopyEquivOfChernEqZero :
    HomotopyEquiv
      (gradedMatrixComplex e₁ (D.map (coefficientComparison q hq))
        (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hD i k) h)
        (gradedMatrix_map_mul_map_eq_zero hDD _))
      (gradedMatrixComplex e (M.map (algebraMap R (NovikovRing R ω c)))
        (gradedMatrix_degree_map hM (map_zero _)) (gradedMatrix_map_mul_map_eq_zero hMM _)) :=
  gradedMatrixComplexHomotopyEquiv (Ψ.map (coefficientComparison q hq))
    (Φ.map (coefficientComparison q hq))
    (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hΨ i k) h)
    (map_coefficientComparison_mul_eq_mul_algebraMap q hq hΨD)
    (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hΦ i k) h)
    (algebraMap_mul_map_coefficientComparison_eq q hq hΦD)
    (K'.map (coefficientComparison q hq))
    (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hK' i k) h)
    (map_coefficientComparison_mul_sub_one q hq hΨΦ)
    (K.map (coefficientComparison q hq))
    (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hK i k) h)
    (map_coefficientComparison_mul_sub_one_algebraMap q hq hΦΨ)

/-- The forward map of `TauCeti.Floer.pssHomotopyEquivOfChernEqZero` is the chain map of the
Floer image of the counts `Ψ`, from the orbits to the critical points. -/
@[simp]
theorem pssHomotopyEquivOfChernEqZero_hom :
    (pssHomotopyEquivOfChernEqZero q hq hM hMM hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ).hom =
      gradedMatrixComplexHom (Ψ.map (coefficientComparison q hq))
        (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hΨ i k) h)
        (map_coefficientComparison_mul_eq_mul_algebraMap q hq hΨD) := by
  rw [pssHomotopyEquivOfChernEqZero, gradedMatrixComplexHomotopyEquiv_hom]

/-- The inverse map of `TauCeti.Floer.pssHomotopyEquivOfChernEqZero` is the chain map of the
Floer image of the counts `Φ`, from the critical points to the orbits. -/
@[simp]
theorem pssHomotopyEquivOfChernEqZero_inv :
    (pssHomotopyEquivOfChernEqZero q hq hM hMM hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ).inv =
      gradedMatrixComplexHom (Φ.map (coefficientComparison q hq))
        (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hΦ i k) h)
        (algebraMap_mul_map_coefficientComparison_eq q hq hΦD) := by
  rw [pssHomotopyEquivOfChernEqZero, gradedMatrixComplexHomotopyEquiv_inv]

end CommRing

section Field

variable {𝕜 : Type*} [Field 𝕜] {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁]
  [DecidableEq ι] {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι 𝕜}
  (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1) (hMM : M * M = 0)
  {D : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)} {Φ : Matrix ι ι₁ (NovikovSeries 𝕜 G ωG)}
  {Ψ : Matrix ι₁ ι (NovikovSeries 𝕜 G ωG)} {K : Matrix ι ι (NovikovSeries 𝕜 G ωG)}
  {K' : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)}

include hq in
/-- **The chain-rank bound on a spherically `c₁`-zero target.** If the class-indexed counts of
Floer cylinders on finitely many orbits, of PSS maps to and from a Morse complex `M` over a field
`𝕜` and of the homotopies between their composites and the identities satisfy the index conditions
and the identities of their moduli spaces, then there are at least as many orbits as the total
dimension of the Morse homology over `𝕜`, summed over any finite set of degrees. -/
theorem sum_finrank_homology_le_card_of_chern_eq_zero (hc : ∀ s, c s = 0)
    (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
    (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
    (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
    (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
    (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
    (hDD : D * D = 0) (hΦD : M.map (algebraMap 𝕜 _) * Φ = Φ * D)
    (hΨD : D * Ψ = Ψ * M.map (algebraMap 𝕜 _))
    (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap 𝕜 _) * K + K * M.map (algebraMap 𝕜 _))
    (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D) (T : Finset ℤ) :
    ∑ a ∈ T, Module.finrank 𝕜 ((gradedMatrixComplex e M hM hMM).homology a) ≤ Fintype.card ι₁ :=
  NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv
    (fun _ _ h ↦ area_injective_of_chern_eq_zero hc (neg_injective h))
    (pssHomotopyEquivOfChernEqZero q hq hM hMM hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ) T

end Field

end TauCeti.Floer
