/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
public import TauCeti.RingTheory.WittVector.TypeLocus
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The relative position of Witt vector lattices in families

Let `p` be a prime, `A` a commutative ring and `ι` a finite type. For two finite projective
`W(A)`-lattices `Λ` and `Λ'` in `W(A)[1/p]^ι` and `μ : ι → ℤ`, this file defines the pointwise
conditions that `Λ'` is in relative position `μ`
(`TauCeti.AffineGrassmannian.HasWittRelativePosition`), respectively at most `μ`
(`TauCeti.AffineGrassmannian.HasWittRelativePositionLE`), with respect to `Λ`: they ask this of the
base changes of `Λ` and `Λ'` along `W(φ)` for every ring map `φ` from `A` to a perfect field of
characteristic `p`. Over a perfect field they are the relative positions
`TauCeti.ProjectiveLattice.HasRelativePosition` and
`TauCeti.ProjectiveLattice.HasRelativePositionLE` of the two lattices themselves.

The main results are that the bounded condition is closed and that the exact condition is open in
it. For lattices `Λ`, `Λ'` over `A` there is an ideal `I` of `A` such that a map `f : A → A'` to a
reduced ring with `p = 0` carries `(Λ, Λ')` into relative position at most `μ` exactly when it
kills `I`, and an ideal `J` such that, among those, the ones in relative position `μ` are those
for which `J` generates the unit ideal of `A'`. For the first, rescale `Λ'` by a power of `p` so
that it lies in `Λ` with a natural bound; then the type of `Λ_K ⧸ Λ'_K` at a perfect field `K` is
cut out by Fitting ideals as in `TauCeti.wittTypeLeIdeal`, together with a lower bound on the
length of `Λ'_K ⧸ p ^ N Λ_K`. For the second, relative position `μ` is relative position at most
`μ` and not at most any of the finitely many `ν` strictly majorized by `μ`, and `J` is the product
of the ideals of those `ν`.

## Main definitions

* `TauCeti.AffineGrassmannian.HasWittRelativePositionLE μ Λ Λ'`: relative position at most `μ` at
  every perfect field point.
* `TauCeti.AffineGrassmannian.HasWittRelativePosition μ Λ Λ'`: relative position `μ` at every
  perfect field point.

## Main results

* `TauCeti.AffineGrassmannian.exists_ideal_hasWittRelativePositionLE_iff`: the bounded relative
  position is a closed condition.
* `TauCeti.AffineGrassmannian.exists_ideal_hasWittRelativePosition_iff`: the exact relative
  position is open in the bounded one.
* `TauCeti.AffineGrassmannian.exists_isLocallyClosed_hasRelativePosition_iff`: the points of
  `Spec A` at which two lattices are in relative position `μ` form a locally closed set.
* `TauCeti.AffineGrassmannian.HasWittRelativePosition.hasWittRelativePosition_iff_exists_perm`,
  `TauCeti.AffineGrassmannian.HasWittRelativePosition.hasWittRelativePositionLE_iff_majorizes`: over
  a nonzero ring with `p = 0`, the relative position is unique up to permutation, and it determines
  the bounds which hold.
* `TauCeti.AffineGrassmannian.hasWittRelativePosition_zero_iff` and
  `TauCeti.AffineGrassmannian.hasWittRelativePosition_const_iff`: over a perfect ring with `p = 0`,
  relative position zero is equality, and relative position `(m, …, m)` is the equation
  `Λ' = p ^ m Λ`. So is relative position at most `(m, …, m)`
  (`TauCeti.AffineGrassmannian.hasWittRelativePositionLE_const_iff`). This equation can be tested at
  the perfect field points (`TauCeti.AffineGrassmannian.eq_scalar_smul_iff_forall_perfectField`).
* `TauCeti.AffineGrassmannian.hasWittRelativePositionLE_iff_of_forall_eq_or_eq`: for `μ` with
  entries `m` and `m + 1`, relative position at most `μ` is relative position `μ`.
* `TauCeti.AffineGrassmannian.hasWittRelativePositionLE_standard_natCast_iff`,
  `TauCeti.AffineGrassmannian.hasWittRelativePosition_standard_natCast_iff`: relative to the
  standard lattice, a natural bound is a bound on the type of the quotient, and a natural relative
  position is its type.
* `TauCeti.AffineGrassmannian.hasWittRelativePositionLE_standard_diagonal_iff`,
  `TauCeti.AffineGrassmannian.hasWittRelativePosition_standard_diagonal_iff`: the standard lattice
  and `diag(p^ν) W(A)^ι` over a nonzero ring with `p = 0`.
* `TauCeti.AffineGrassmannian.HasWittRelativePositionLE.trans`,
  `TauCeti.AffineGrassmannian.hasWittRelativePositionLE_of_chain`: bounds which are ordered the same
  way add along a chain of lattices.
* `TauCeti.AffineGrassmannian.hasWittRelativePositionLE_awayNatCastBaseChange_frobenius_pow_iff`,
  `TauCeti.AffineGrassmannian.hasWittRelativePosition_awayNatCastBaseChange_frobenius_pow_iff`:
  base change of both lattices along a power of the Witt vector Frobenius does not change their
  relative position.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.1 and Lemma 1.22.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open IsLocalRing Matrix Module
open scoped TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Ideal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
  {Λ Λ' Λ'' : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
    (ι → Localization.Away (p : WittVector p A))}

/-- **Fitting ideal equations for the type of a quotient.** Let `p ^ m Λ ⊆ Λ' ⊆ Λ` be
`W(A)`-lattices and `ψ` a ring map from `A` to a perfect field `K` of characteristic `p`, and
suppose the quotient of the base changes is `Λ_K ⧸ Λ'_K ≅ ∏ₗ W(K) ⧸ pᵛˡ`. Then `ψ` kills the
ideals of `TauCeti.wittTypeLeIdeal` cutting out `∑ᵢ min k μᵢ ≤ ∑ₗ min k νₗ` for `Λ ⧸ Λ'` and a
lower bound `m #ι - ∑ᵢ μᵢ` on the length of `Λ' ⧸ p ^ m Λ` exactly when the totals of `μ` and `ν`
agree and these inequalities hold. -/
theorem wittTypeLeIdeal_relQuotient_sup_le_ker_iff {μ : ι → ℕ} {m : ℕ} (h' : Λ' ≤ Λ)
    (h'' : Λ'' ≤ Λ')
    (hm : Λ'' = GeneralLinearGroup.scalar ι
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A))
        (p : 𝕎 A)).unit ^ (m : ℤ)) • Λ)
    (ψ : A →+* K) {κ : Type*} [Fintype κ] {ν : κ → ℕ}
    (f : RelQuotient (Λ.awayNatCastBaseChange (WittVector.map ψ))
      (Λ'.awayNatCastBaseChange (WittVector.map ψ)) ≃ₗ[𝕎 K]
        ∀ l, 𝕎 K ⧸ maximalIdeal (𝕎 K) ^ ν l) :
    wittTypeLeIdeal p A (RelQuotient Λ Λ') μ ⊔ wittTypeLeIdeal p A (RelQuotient Λ' Λ'')
        (fun _ : Unit ↦ Fintype.card ι * m - ∑ i, μ i) ≤ RingHom.ker ψ ↔
      ∑ i, μ i = ∑ l, ν l ∧ ∀ k, ∑ i, min k (μ i) ≤ ∑ l, min k (ν l) := by
  let := (WittVector.map (p := p) ψ).toAlgebra
  have huK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) h'
  have hmK := awayNatCastBaseChange_mono (WittVector.map ψ) h''
  have e₁ := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) h'
  have e₂ := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) h''
  -- The length of `Λ'_K ⧸ p ^ m Λ_K`.
  have hfin := isFiniteLength_relQuotient (Submonoid.powers (p : 𝕎 K))
    (Λ'.awayNatCastBaseChange (WittVector.map ψ)) (Λ''.awayNatCastBaseChange (WittVector.map ψ))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (length_ne_top_iff.mpr hfin)
  -- The lengths of `Λ_K ⧸ Λ'_K` and `Λ'_K ⧸ p ^ m Λ_K` add up to that of `Λ_K ⧸ p ^ m Λ_K`.
  have hsum : Fintype.card ι * m = n + ∑ l, ν l := by
    have h := length_relQuotient_eq_add hmK hΛK
    have hpos : HasRelativePosition huK (fun _ : ι ↦ (m : ℤ))
        (Λ.awayNatCastBaseChange (WittVector.map ψ))
        (Λ''.awayNatCastBaseChange (WittVector.map ψ)) := by
      rw [hm, awayNatCastBaseChange_scalar_smul _ _ _ huK]
      simpa using (hasRelativePosition_scalar_smul_iff (m : ℤ)).mpr
        (hasRelativePosition_zero_iff (hξ := huK) (Submonoid.powers (p : 𝕎 K)) |>.mpr
          (rfl : _ = Λ.awayNatCastBaseChange (WittVector.map ψ)))
    obtain ⟨e⟩ := HasRelativePosition.nonempty_relQuotient_equiv hpos
    rw [(e.trans ((WittVector.irreducible p).piQuotientSpanPowEquiv _)).length_eq,
      f.length_eq, ← hn, IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal,
      IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal] at h
    rw [← Nat.cast_add, Nat.cast_inj] at h
    simpa using h
  rw [sup_le_iff, wittTypeLeIdeal_le_ker_iff ψ rfl (e₁.trans f),
    wittTypeLeIdeal_unit_le_ker_iff ψ rfl, e₂.length_eq, ← hn, Nat.cast_le]
  -- The inequalities for `μ` and `ν` give `∑ᵢ μᵢ ≤ ∑ₗ νₗ`; the second ideal is the reverse bound.
  constructor
  · rintro ⟨hle, hlen⟩
    have := Finset.sum_le_sum_of_forall_sum_min_le hle
    exact ⟨by omega, hle⟩
  · rintro ⟨hsum_eq, hle⟩
    exact ⟨hle, by omega⟩

end Ideal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type u} [CommRing A]

/-- **Bounded relative position at perfect fields is a closed condition.** For two `W(A)`-lattices
`Λ` and `Λ'` there is an ideal `I` of `A` such that, for every ring map `ψ` from `A` to a perfect
field `K` of characteristic `p`, the base changes of `Λ` and `Λ'` along `W(ψ)` are in relative
position at most `μ` exactly when `ψ` kills `I`. -/
private theorem exists_ideal_hasRelativePositionLE_iff (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    ∃ I : Ideal A, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (ψ : A →+* K),
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
        (Λ.awayNatCastBaseChange (WittVector.map ψ))
        (Λ'.awayNatCastBaseChange (WittVector.map ψ)) ↔ I ≤ RingHom.ker ψ := by
  have huA := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)
  -- Replace `Λ'` by a multiple `p ^ m Λ' ⊆ Λ`, with `m` so large that `μ + m` is nonnegative.
  obtain ⟨m, hm, ν, hν⟩ : ∃ m : ℕ, GeneralLinearGroup.scalar ι (huA.unit ^ (m : ℤ)) • Λ' ≤ Λ ∧
      ∃ ν : ι → ℕ, ∀ i, μ i + m = ν i := by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 A)) Λ' Λ
    refine ⟨m + ∑ i, (μ i).natAbs, (scalar_smul_le_iff _ huA).mpr fun v hv ↦ ?_,
      fun i ↦ (μ i + (m + ∑ i, (μ i).natAbs : ℕ)).toNat, fun i ↦ ?_⟩
    · rw [add_comm, pow_add, mul_smul]
      exact SMulMemClass.smul_mem _ (hm v hv)
    · have := Finset.single_le_sum (f := fun i ↦ (μ i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      exact (Int.toNat_of_nonneg (by omega)).symm
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 A)) Λ
    (GeneralLinearGroup.scalar ι (huA.unit ^ (m : ℤ)) • Λ')
  refine ⟨wittTypeLeIdeal p A
      (RelQuotient Λ (GeneralLinearGroup.scalar ι (huA.unit ^ (m : ℤ)) • Λ')) ν ⊔
    wittTypeLeIdeal p A (RelQuotient (GeneralLinearGroup.scalar ι (huA.unit ^ (m : ℤ)) • Λ')
      (GeneralLinearGroup.scalar ι (huA.unit ^ (N : ℤ)) • Λ))
        (fun _ : Unit ↦ Fintype.card ι * N - ∑ i, ν i), fun K _ _ _ ψ ↦ ?_⟩
  have huK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) hm
  obtain ⟨κ, -, ⟨f⟩⟩ := IsDiscreteValuationRing.exists_monotone_linearEquiv_pi_quotient_pow
    (isFiniteLength_relQuotient (Submonoid.powers (p : 𝕎 K))
      (Λ.awayNatCastBaseChange (WittVector.map ψ)) ((GeneralLinearGroup.scalar ι
        (huA.unit ^ (m : ℤ)) • Λ').awayNatCastBaseChange (WittVector.map ψ))) le_rfl
  refine Iff.trans ?_ (wittTypeLeIdeal_relQuotient_sup_le_ker_iff (μ := ν) hm
    ((scalar_smul_le_iff N huA).mpr hN) rfl ψ f).symm
  rw [← hasRelativePositionLE_natCast_iff_sum_min_le (hξ := huK) (WittVector.irreducible p) hΛK f,
    awayNatCastBaseChange_scalar_smul _ _ _ huK, ← hasRelativePositionLE_scalar_smul_iff (m : ℤ)]
  simp only [hν]

/-- **Bounded relative position in families.** The lattice `Λ'` is in relative position at most `μ`
with respect to `Λ` when this holds for their base changes along `W(φ)` for every ring map `φ`
from `A` to a perfect field of characteristic `p`. -/
def HasWittRelativePositionLE (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) : Prop :=
  ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
    HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
      (Λ.awayNatCastBaseChange (WittVector.map φ)) (Λ'.awayNatCastBaseChange (WittVector.map φ))

/-- **Relative position in families.** The lattice `Λ'` is in relative position `μ` with respect
to `Λ` when this holds for their base changes along `W(φ)` for every ring map `φ` from `A` to a
perfect field of characteristic `p`. -/
def HasWittRelativePosition (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) : Prop :=
  ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
    HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
      (Λ.awayNatCastBaseChange (WittVector.map φ)) (Λ'.awayNatCastBaseChange (WittVector.map φ))

variable {μ μ' : ι → ℤ}
  {Λ Λ' Λ'' : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
    (ι → Localization.Away (p : WittVector p A))}

/-- Unfolds `TauCeti.AffineGrassmannian.HasWittRelativePositionLE`. -/
theorem hasWittRelativePositionLE_iff : HasWittRelativePositionLE μ Λ Λ' ↔
    ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
        (Λ.awayNatCastBaseChange (WittVector.map φ))
        (Λ'.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- Unfolds `TauCeti.AffineGrassmannian.HasWittRelativePosition`. -/
theorem hasWittRelativePosition_iff : HasWittRelativePosition μ Λ Λ' ↔
    ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
        (Λ.awayNatCastBaseChange (WittVector.map φ))
        (Λ'.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- Relative position `μ` is in particular relative position at most `μ`. -/
theorem HasWittRelativePosition.hasWittRelativePositionLE (h : HasWittRelativePosition μ Λ Λ') :
    HasWittRelativePositionLE μ Λ Λ' :=
  fun _ _ _ _ φ ↦ (h φ).hasRelativePositionLE

/-- The bounded relative position is monotone in the bound for majorization. -/
theorem HasWittRelativePositionLE.mono (h : HasWittRelativePositionLE μ Λ Λ')
    (hμ : Majorizes μ μ') : HasWittRelativePositionLE μ' Λ Λ' :=
  fun _ _ _ _ φ ↦ (h φ).mono hμ

/-- **Triangle inequality for relative positions.** The bounds on the relative positions of `Λ`,
`Λ'` and of `Λ'`, `Λ''` add up to a bound for `Λ`, `Λ''` when they are ordered the same way. -/
theorem HasWittRelativePositionLE.trans (h : HasWittRelativePositionLE μ Λ Λ')
    (h' : HasWittRelativePositionLE μ' Λ' Λ'') (hμ : Monovary μ μ') :
    HasWittRelativePositionLE (μ + μ') Λ Λ'' :=
  fun _ _ _ _ φ ↦ (h φ).trans (h' φ) (WittVector.irreducible p) hμ

/-- If the `j`-th step of a chain of lattices has relative position at most `μ j`, and the bounds
are ordered the same way, then the end points are in relative position at most `∑ j, μ j`. -/
theorem hasWittRelativePositionLE_of_chain {m : ℕ} {μ : Fin m → ι → ℤ}
    {Λ : Fin (m + 1) → ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))}
    (h : ∀ j, HasWittRelativePositionLE (μ j) (Λ j.castSucc) (Λ j.succ))
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    HasWittRelativePositionLE (∑ j, μ j) (Λ 0) (Λ (Fin.last m)) :=
  fun _ _ _ _ φ ↦ hasRelativePositionLE_of_chain
    (Λ := fun j ↦ (Λ j).awayNatCastBaseChange (WittVector.map φ)) (fun j ↦ h j φ)
    (WittVector.irreducible p) hμ

/-- The bound on the relative position is only defined up to permutation. -/
@[simp]
theorem hasWittRelativePositionLE_comp_perm_iff (σ : Equiv.Perm ι) :
    HasWittRelativePositionLE (μ ∘ σ) Λ Λ' ↔ HasWittRelativePositionLE μ Λ Λ' := by
  simp only [hasWittRelativePositionLE_iff, hasRelativePositionLE_comp_perm_iff]

/-- The relative position is only defined up to permutation. -/
@[simp]
theorem hasWittRelativePosition_comp_perm_iff (σ : Equiv.Perm ι) :
    HasWittRelativePosition (μ ∘ σ) Λ Λ' ↔ HasWittRelativePosition μ Λ Λ' := by
  simp only [hasWittRelativePosition_iff, hasRelativePosition_comp_perm_iff]

/-- Translating both lattices by `g ∈ GL_ι(W(A)[1/p])` does not change whether their relative
position is at most `μ`. -/
@[simp]
theorem hasWittRelativePositionLE_smul_iff (g : GL ι (Localization.Away (p : 𝕎 A))) :
    HasWittRelativePositionLE μ (g • Λ) (g • Λ') ↔ HasWittRelativePositionLE μ Λ Λ' := by
  simp only [hasWittRelativePositionLE_iff, awayNatCastBaseChange_GL_smul,
    hasRelativePositionLE_smul_iff]

/-- Translating both lattices by `g ∈ GL_ι(W(A)[1/p])` does not change their relative position. -/
@[simp]
theorem hasWittRelativePosition_smul_iff (g : GL ι (Localization.Away (p : 𝕎 A))) :
    HasWittRelativePosition μ (g • Λ) (g • Λ') ↔ HasWittRelativePosition μ Λ Λ' := by
  simp only [hasWittRelativePosition_iff, awayNatCastBaseChange_GL_smul,
    hasRelativePosition_smul_iff]

/-- Exchanging the two lattices negates the bound on the relative position. -/
theorem hasWittRelativePositionLE_comm :
    HasWittRelativePositionLE (-μ) Λ' Λ ↔ HasWittRelativePositionLE μ Λ Λ' := by
  simp only [hasWittRelativePositionLE_iff, hasRelativePositionLE_comm]

/-- Exchanging the two lattices negates the relative position. -/
theorem hasWittRelativePosition_comm :
    HasWittRelativePosition (-μ) Λ' Λ ↔ HasWittRelativePosition μ Λ Λ' := by
  simp only [hasWittRelativePosition_iff, hasRelativePosition_comm]

/-- Rescaling the second lattice by `p ^ m` adds `m` to every entry of the bound. -/
theorem hasWittRelativePositionLE_scalar_smul_iff (m : ℤ) :
    HasWittRelativePositionLE (fun i ↦ μ i + m) Λ
      (GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)).unit ^ m) • Λ') ↔
      HasWittRelativePositionLE μ Λ Λ' := by
  simp only [hasWittRelativePositionLE_iff]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [awayNatCastBaseChange_scalar_smul _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)),
    hasRelativePositionLE_scalar_smul_iff]

/-- Rescaling the second lattice by `p ^ m` adds `m` to every exponent of the relative position. -/
theorem hasWittRelativePosition_scalar_smul_iff (m : ℤ) :
    HasWittRelativePosition (fun i ↦ μ i + m) Λ
      (GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)).unit ^ m) • Λ') ↔
      HasWittRelativePosition μ Λ Λ' := by
  simp only [hasWittRelativePosition_iff]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [awayNatCastBaseChange_scalar_smul _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)),
    hasRelativePosition_scalar_smul_iff]

/-- Over the zero ring, which has no maps to fields, every pair of lattices is in every relative
position. -/
theorem hasWittRelativePosition_of_subsingleton [Subsingleton A] (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) : HasWittRelativePosition μ Λ Λ' :=
  fun _ _ _ _ φ ↦ (not_nontrivial A φ.domain_nontrivial).elim

/-- In rank at most one, relative position at most `μ` is relative position `μ`. -/
theorem hasWittRelativePositionLE_iff_of_subsingleton [Subsingleton ι] :
    HasWittRelativePositionLE μ Λ Λ' ↔ HasWittRelativePosition μ Λ Λ' := by
  simp only [hasWittRelativePositionLE_iff, hasWittRelativePosition_iff,
    hasRelativePositionLE_iff_of_subsingleton]

/-- Over a perfect ring with `p = 0`, two lattices are in relative position zero exactly when they
are equal. -/
theorem hasWittRelativePosition_zero_iff [PerfectRing A p] (hA : (p : A) = 0) :
    HasWittRelativePosition 0 Λ Λ' ↔ Λ = Λ' := by
  refine ⟨fun h ↦ (eq_iff_forall_perfectField hA).2 fun _ _ _ _ φ ↦ (h φ).eq, ?_⟩
  rintro rfl K _ _ _ φ
  exact (hasRelativePosition_zero_iff (Submonoid.powers (p : 𝕎 K))).mpr rfl

/-- Over a perfect ring with `p = 0`, two lattices are in relative position at most zero exactly
when they are equal. -/
theorem hasWittRelativePositionLE_zero_iff [PerfectRing A p] (hA : (p : A) = 0) :
    HasWittRelativePositionLE 0 Λ Λ' ↔ Λ = Λ' := by
  simp only [← hasWittRelativePosition_zero_iff hA, hasWittRelativePositionLE_iff,
    hasWittRelativePosition_iff, hasRelativePositionLE_zero_iff_hasRelativePosition_zero]

/-- Over a perfect ring with `p = 0`, two lattices `Λ` and `Λ'` are in relative position `(m, …, m)`
exactly when `Λ' = p ^ m Λ`. -/
theorem hasWittRelativePosition_const_iff [PerfectRing A p] (hA : (p : A) = 0) (m : ℤ) :
    HasWittRelativePosition (fun _ ↦ m) Λ Λ' ↔
      Λ' = GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)).unit ^ m) • Λ := by
  obtain ⟨Λ', rfl⟩ := MulAction.surjective (GeneralLinearGroup.scalar ι
    ((IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)).unit ^ m)) Λ'
  rw [smul_left_cancel_iff, eq_comm, ← hasWittRelativePosition_zero_iff hA,
    ← hasWittRelativePosition_scalar_smul_iff (μ := 0) m]
  simp

/-- Over a perfect ring with `p = 0`, the equation `Λ' = p ^ m Λ` can be tested at the perfect field
points. -/
theorem eq_scalar_smul_iff_forall_perfectField [PerfectRing A p] (hA : (p : A) = 0) (m : ℤ) :
    Λ' = GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)).unit ^ m) • Λ ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
        Λ'.awayNatCastBaseChange (WittVector.map φ) =
          GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit ^ m) •
              Λ.awayNatCastBaseChange (WittVector.map φ) := by
  rw [eq_iff_forall_perfectField hA]
  refine forall₅_congr fun K _ _ _ φ ↦ ?_
  rw [awayNatCastBaseChange_scalar_smul _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]

/-- If the entries of `μ` are all `m` or `m + 1`, relative position at most `μ` is relative position
`μ`. -/
theorem hasWittRelativePositionLE_iff_of_forall_eq_or_eq {m : ℤ}
    (hμ : ∀ i, μ i = m ∨ μ i = m + 1) :
    HasWittRelativePositionLE μ Λ Λ' ↔ HasWittRelativePosition μ Λ Λ' := by
  simp only [hasWittRelativePositionLE_iff, hasWittRelativePosition_iff,
    hasRelativePositionLE_iff_of_forall_eq_or_eq hμ]

/-- Over a perfect ring with `p = 0`, two lattices `Λ` and `Λ'` are in relative position at most
`(m, …, m)` exactly when `Λ' = p ^ m Λ`. -/
theorem hasWittRelativePositionLE_const_iff [PerfectRing A p] (hA : (p : A) = 0) (m : ℤ) :
    HasWittRelativePositionLE (fun _ ↦ m) Λ Λ' ↔
      Λ' = GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 A)) (p : 𝕎 A)).unit ^ m) • Λ :=
  (hasWittRelativePositionLE_iff_of_forall_eq_or_eq fun _ ↦ .inl rfl).trans
    (hasWittRelativePosition_const_iff hA m)

section Uniqueness

variable [Nontrivial A] {a b : ι → ℤ}

/-- Over a nonzero ring with `p = 0`, if `Λ` and `Λ'` are in relative position `a`, they are in
relative position at most `b` exactly when `a` is majorized by `b`. -/
theorem HasWittRelativePosition.hasWittRelativePositionLE_iff_majorizes
    (ha : HasWittRelativePosition a Λ Λ') (hA : (p : A) = 0) :
    HasWittRelativePositionLE b Λ Λ' ↔ Majorizes a b := by
  refine ⟨fun h ↦ ?_, ha.hasWittRelativePositionLE.mono⟩
  obtain ⟨K, _, _, _, ⟨φ⟩⟩ := exists_ringHom_perfectField hA
  exact ((ha φ).hasRelativePositionLE_iff_majorizes (WittVector.irreducible p).not_isUnit).mp (h φ)

/-- **Uniqueness of the relative position in families.** Over a nonzero ring with `p = 0`, the
relative position of two lattices is unique up to permutation. -/
theorem HasWittRelativePosition.exists_perm (ha : HasWittRelativePosition a Λ Λ')
    (hb : HasWittRelativePosition b Λ Λ') (hA : (p : A) = 0) : ∃ σ : Equiv.Perm ι, a = b ∘ σ :=
  majorizes_both_iff_exists_perm.mp
    ⟨(ha.hasWittRelativePositionLE_iff_majorizes hA).mp hb.hasWittRelativePositionLE,
      (hb.hasWittRelativePositionLE_iff_majorizes hA).mp ha.hasWittRelativePositionLE⟩

/-- Over a nonzero ring with `p = 0`, the relative positions of `Λ` and `Λ'` are the permutations of
any one of them. -/
theorem HasWittRelativePosition.hasWittRelativePosition_iff_exists_perm
    (ha : HasWittRelativePosition a Λ Λ') (hA : (p : A) = 0) :
    HasWittRelativePosition b Λ Λ' ↔ ∃ σ : Equiv.Perm ι, a = b ∘ σ := by
  refine ⟨fun hb ↦ ha.exists_perm hb hA, ?_⟩
  rintro ⟨σ, rfl⟩
  exact (hasWittRelativePosition_comp_perm_iff σ).mp ha

end Uniqueness

section Diagonal

variable [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
  {ν : ι → ℤ}

/-- The standard lattice and `Λ` are in relative position at most a natural `μ` exactly when `Λ`
has quotient type at most `μ` at every map to a perfect field. -/
theorem hasWittRelativePositionLE_standard_natCast_iff {μ : ι → ℕ} :
    HasWittRelativePositionLE (fun i ↦ (μ i : ℤ))
        (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ := by
  simp only [hasWittRelativePositionLE_iff, awayNatCastBaseChange_standard]
  exact forall₄_congr fun _ _ _ _ ↦ forall_congr' fun _ ↦
    hasRelativePositionLE_standard_natCast_iff (WittVector.irreducible p)

/-- The standard lattice and `Λ` are in a natural relative position `μ` exactly when `Λ` has
quotient type `μ` at every map to a perfect field. -/
theorem hasWittRelativePosition_standard_natCast_iff {μ : ι → ℕ} :
    HasWittRelativePosition (fun i ↦ (μ i : ℤ))
        (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientType μ := by
  simp only [hasWittRelativePosition_iff, awayNatCastBaseChange_standard]
  exact forall₄_congr fun _ _ _ _ ↦ forall_congr' fun _ ↦
    hasRelativePosition_standard_natCast_iff (WittVector.irreducible p)

/-- The standard lattice and `diag(p^ν) W(A)^ι` are in relative position `ν`. -/
theorem hasWittRelativePosition_standard_diagonal (ν : ι → ℤ) :
    HasWittRelativePosition ν (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
      (diagonal ν (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))) :=
  fun _ _ _ _ φ ↦
    (hasRelativePosition_standard_diagonal _ ν).awayNatCastBaseChange (WittVector.map φ) _

variable [Nontrivial A]

/-- Over a nonzero ring with `p = 0`, the standard lattice and `diag(p^ν) W(A)^ι` are in relative
position at most `μ` exactly when `ν` is majorized by `μ`. -/
theorem hasWittRelativePositionLE_standard_diagonal_iff (hA : (p : A) = 0) :
    HasWittRelativePositionLE μ (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
      (diagonal ν (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))) ↔ Majorizes ν μ :=
  (hasWittRelativePosition_standard_diagonal ν).hasWittRelativePositionLE_iff_majorizes hA

/-- Over a nonzero ring with `p = 0`, the standard lattice and `diag(p^ν) W(A)^ι` are in relative
position `μ` exactly when `ν` is a permutation of `μ`. -/
theorem hasWittRelativePosition_standard_diagonal_iff (hA : (p : A) = 0) :
    HasWittRelativePosition μ (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
      (diagonal ν (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))) ↔
        ∃ σ : Equiv.Perm ι, ν = μ ∘ σ :=
  (hasWittRelativePosition_standard_diagonal ν).hasWittRelativePosition_iff_exists_perm hA

end Diagonal

section BaseChange

variable {A' : Type u} [CommRing A']
  [FaithfulSMul (WittVector p A') (Localization.Away (p : WittVector p A'))]

/-- Base change along a ring map `f : A → A'` preserves the bounded relative position. -/
theorem HasWittRelativePositionLE.awayNatCastBaseChange (h : HasWittRelativePositionLE μ Λ Λ')
    (f : A →+* A') : HasWittRelativePositionLE μ (Λ.awayNatCastBaseChange (WittVector.map f))
      (Λ'.awayNatCastBaseChange (WittVector.map f)) := fun K _ _ _ φ ↦ by
  simpa only [← awayNatCastBaseChange_comp, ← WittVector.map_comp] using h (φ.comp f)

/-- Base change along a ring map `f : A → A'` preserves the relative position. -/
theorem HasWittRelativePosition.awayNatCastBaseChange (h : HasWittRelativePosition μ Λ Λ')
    (f : A →+* A') : HasWittRelativePosition μ (Λ.awayNatCastBaseChange (WittVector.map f))
      (Λ'.awayNatCastBaseChange (WittVector.map f)) := fun K _ _ _ φ ↦ by
  simpa only [← awayNatCastBaseChange_comp, ← WittVector.map_comp] using h (φ.comp f)

end BaseChange

section Frobenius

variable [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]

/-- Base change along a power `φ ^ r` of the Witt vector Frobenius neither creates nor destroys a
bound on the relative position: perfect fields have bijective Frobenius. -/
@[simp]
theorem hasWittRelativePositionLE_awayNatCastBaseChange_frobenius_pow_iff (r : ℕ) :
    HasWittRelativePositionLE μ
        (Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r))
        (Λ'.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r)) ↔
      HasWittRelativePositionLE μ Λ Λ' := by
  rw [hasWittRelativePositionLE_iff, hasWittRelativePositionLE_iff]
  refine forall₄_congr fun K _ _ _ ↦
    .trans ?_ (iterateFrobenius_comp_surjective A K p r).forall.symm
  -- `W(φ_K ^ r ∘ ψ) = W(ψ) ∘ φ ^ r`, for the Frobenius `φ_K` of `K` and every `ψ : A → K`.
  simp only [← awayNatCastBaseChange_comp, WittVector.map_comp, WittVector.map_comp_frobenius_pow,
    ← WittVector.frobenius_pow_eq_map_iterateFrobenius]

/-- Base change along a power `φ ^ r` of the Witt vector Frobenius does not change the relative
position. -/
@[simp]
theorem hasWittRelativePosition_awayNatCastBaseChange_frobenius_pow_iff (r : ℕ) :
    HasWittRelativePosition μ
        (Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r))
        (Λ'.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r)) ↔
      HasWittRelativePosition μ Λ Λ' := by
  rw [hasWittRelativePosition_iff, hasWittRelativePosition_iff]
  refine forall₄_congr fun K _ _ _ ↦
    .trans ?_ (iterateFrobenius_comp_surjective A K p r).forall.symm
  -- `W(φ_K ^ r ∘ ψ) = W(ψ) ∘ φ ^ r`, for the Frobenius `φ_K` of `K` and every `ψ : A → K`.
  simp only [← awayNatCastBaseChange_comp, WittVector.map_comp, WittVector.map_comp_frobenius_pow,
    ← WittVector.frobenius_pow_eq_map_iterateFrobenius]

end Frobenius

section Field

variable {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
  {Λ Λ' : ProjectiveLattice (WittVector p K) (Localization.Away (p : WittVector p K))
    (ι → Localization.Away (p : WittVector p K))}

/-- Over a perfect field `K`, the bounded relative position in families is the bounded relative
position of the two lattices over the discrete valuation ring `W(K)`. -/
theorem hasWittRelativePositionLE_iff_hasRelativePositionLE :
    HasWittRelativePositionLE μ Λ Λ' ↔
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ Λ Λ' :=
  ⟨fun h ↦ by simpa only [WittVector.map_id, awayNatCastBaseChange_id] using h (RingHom.id K),
    fun h _ _ _ _ φ ↦ h.awayNatCastBaseChange _ _⟩

/-- Over a perfect field `K`, the relative position in families is the relative position of the
two lattices over the discrete valuation ring `W(K)`. -/
theorem hasWittRelativePosition_iff_hasRelativePosition :
    HasWittRelativePosition μ Λ Λ' ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ Λ Λ' :=
  ⟨fun h ↦ by simpa only [WittVector.map_id, awayNatCastBaseChange_id] using h (RingHom.id K),
    fun h _ _ _ _ φ ↦ h.awayNatCastBaseChange _ _⟩

end Field

/-- **The bounded relative position is closed.** For `W(A)`-lattices `Λ` and `Λ'` there is an ideal
`I` of `A` such that a ring map `f` from `A` to a reduced ring with `p = 0` carries `(Λ, Λ')` into
relative position at most `μ` exactly when `f` kills `I`. -/
theorem exists_ideal_hasWittRelativePositionLE_iff (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    ∃ I : Ideal A, ∀ {A' : Type u} [CommRing A'] [IsReduced A'] (_ : (p : A') = 0)
      (f : A →+* A'), HasWittRelativePositionLE μ (Λ.awayNatCastBaseChange (WittVector.map f))
        (Λ'.awayNatCastBaseChange (WittVector.map f)) ↔ I ≤ RingHom.ker f := by
  obtain ⟨I, hI⟩ := exists_ideal_hasRelativePositionLE_iff μ Λ Λ'
  refine ⟨I, fun {A'} _ _ hA' f ↦ ?_⟩
  simp only [hasWittRelativePositionLE_iff, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
  rw [RingHom.le_ker_iff_forall_perfectField hA' f]
  exact forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ hI (φ.comp f)

/-- **The exact relative position is open in the bounded one.** For `W(A)`-lattices `Λ` and `Λ'`
there is an ideal `J` of `A` such that a ring map `f` from `A` to a reduced ring with `p = 0`
carries `(Λ, Λ')` into relative position `μ` exactly when it carries them into relative position
at most `μ` and `J` generates the unit ideal of the target. -/
theorem exists_ideal_hasWittRelativePosition_iff (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    ∃ J : Ideal A, ∀ {A' : Type u} [CommRing A'] [IsReduced A'] (_ : (p : A') = 0)
      (f : A →+* A'), HasWittRelativePosition μ (Λ.awayNatCastBaseChange (WittVector.map f))
        (Λ'.awayNatCastBaseChange (WittVector.map f)) ↔
      HasWittRelativePositionLE μ (Λ.awayNatCastBaseChange (WittVector.map f))
        (Λ'.awayNatCastBaseChange (WittVector.map f)) ∧ J.map f = ⊤ := by
  -- `J` is the product of the ideals of the finitely many smaller bounds.
  choose I hI using fun ν : ι → ℤ ↦ exists_ideal_hasRelativePositionLE_iff ν Λ Λ'
  have hfin : {ν : ι → ℤ | Majorizes ν μ ∧ ¬ Majorizes μ ν}.Finite :=
    (finite_setOf_majorizes μ).subset fun ν hν ↦ hν.1
  refine ⟨∏ ν ∈ hfin.toFinset, I ν, fun {A'} _ _ hA' f ↦ ?_⟩
  simp only [hasWittRelativePositionLE_iff, hasWittRelativePosition_iff,
    ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
  have key ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (ψ : A →+* K) :
      ¬ ∏ ν ∈ hfin.toFinset, I ν ≤ RingHom.ker ψ ↔ ∀ ν, Majorizes ν μ → ¬ Majorizes μ ν →
        ¬ HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) ν
          (Λ.awayNatCastBaseChange (WittVector.map ψ))
          (Λ'.awayNatCastBaseChange (WittVector.map ψ)) := by
    rw [(RingHom.ker_isPrime ψ).prod_le]
    simp [hI]
  -- At a perfect field, relative position `μ` means at most `μ` and outside the locus of `J`.
  have hexact ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A' →+* K) :
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
          (Λ.awayNatCastBaseChange (WittVector.map (φ.comp f)))
          (Λ'.awayNatCastBaseChange (WittVector.map (φ.comp f))) ↔
        HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
          (Λ.awayNatCastBaseChange (WittVector.map (φ.comp f)))
          (Λ'.awayNatCastBaseChange (WittVector.map (φ.comp f))) ∧
        ¬ (∏ ν ∈ hfin.toFinset, I ν).map f ≤ RingHom.ker φ := by
    rw [hasRelativePosition_iff_forall_not_hasRelativePositionLE
      (WittVector.irreducible p).not_isUnit, ← key,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  rw [Ideal.eq_top_iff_forall_perfectField hA']
  exact ⟨fun h ↦ ⟨fun K _ _ _ φ ↦ ((hexact φ).mp (h φ)).1, fun K _ _ _ φ ↦
    ((hexact φ).mp (h φ)).2⟩, fun h K _ _ _ φ ↦ (hexact φ).mpr ⟨h.1 φ, h.2 φ⟩⟩

/-- **The relative position is locally closed on the spectrum.** For `W(A)`-lattices `Λ` and `Λ'`
the points of `Spec A` at which they are in relative position `μ` form a locally closed set. -/
theorem exists_isLocallyClosed_hasRelativePosition_iff (μ : ι → ℤ)
    (Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    ∃ Z : Set (PrimeSpectrum A), IsLocallyClosed Z ∧
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
        PrimeSpectrum.comap φ ⊥ ∈ Z ↔
          HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ
            (Λ.awayNatCastBaseChange (WittVector.map φ))
            (Λ'.awayNatCastBaseChange (WittVector.map φ)) := by
  obtain ⟨I, hI⟩ := exists_ideal_hasWittRelativePositionLE_iff μ Λ Λ'
  obtain ⟨J, hJ⟩ := exists_ideal_hasWittRelativePosition_iff μ Λ Λ'
  refine ⟨PrimeSpectrum.zeroLocus I ∩ (PrimeSpectrum.zeroLocus J)ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed, fun K _ _ _ φ ↦ ?_⟩
  rw [← hasWittRelativePosition_iff_hasRelativePosition, hJ (CharP.cast_eq_zero K p),
    hI (CharP.cast_eq_zero K p), Set.mem_inter_iff, Set.mem_compl_iff,
    PrimeSpectrum.comap_bot_mem_zeroLocus_iff, PrimeSpectrum.comap_bot_mem_zeroLocus_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h hle ↦ top_ne_bot (h.symm.trans ?_)⟩
  · exact (Ideal.eq_bot_or_top _).resolve_left fun hbot ↦
      h ((Ideal.map_eq_bot_iff_le_ker φ).mp hbot)
  · exact (Ideal.map_eq_bot_iff_le_ker φ).mpr hle

end TauCeti.AffineGrassmannian
