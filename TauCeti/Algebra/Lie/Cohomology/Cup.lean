/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Cohomology.Map
public import TauCeti.LinearAlgebra.Alternating.PairedWedge
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# The graded Leibniz rule for the cup product of Chevalley–Eilenberg cochains

Let `L` be a Lie algebra over a commutative ring `R` and `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃` a pairing of
`L`-modules on which `L` acts by derivations, `⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆`. The cup
product of a `k`-cochain `φ` with coefficients in `M₁` and an `l`-cochain `ψ` with coefficients in
`M₂` is their paired wedge `AlternatingMap.pairedWedge μ φ ψ`, a `(k + l)`-cochain with
coefficients in `M₃`. For `μ` the multiplication of `R` acting trivially, this is the product of
the Chevalley–Eilenberg cochain algebra; for `μ` an invariant pairing of representations, it is
the pairing of cochains that induces the cup product in cohomology.

The main result is the graded Leibniz rule (`TauCeti.LieModule.Cohomology.d_pairedWedge`):
`d (φ ∧ ψ) = d φ ∧ ψ + (-1) ^ k • φ ∧ d ψ`,
the first term reindexed from `k + 1 + l` to `k + l + 1` arguments. Consequently the cup product of
two cocycles is a cocycle (`TauCeti.LieModule.Cohomology.d_pairedWedge_eq_zero`), and the cup
product of a coboundary with a cocycle, in either order, is a coboundary
(`TauCeti.LieModule.Cohomology.d_pairedWedge_of_d_right_eq_zero`,
`TauCeti.LieModule.Cohomology.d_pairedWedge_of_d_left_eq_zero`), so that the cup product of
cochains descends to cohomology. Pulling back along a Lie algebra morphism and pushing forward along
coefficient maps compatible with the pairings is multiplicative
(`TauCeti.LieModule.Cohomology.cochainMap_pairedWedge`).

The proof is by induction on the two degrees, comparing interior products: an alternating map in at
least one argument is determined by its interior products (`AlternatingMap.curryLeft_injective`),
the interior product of `d ω` is given by Cartan's formula
(`TauCeti.LieModule.Cohomology.curryLeft_d_succ`), the interior product is an antiderivation of the
paired wedge (`AlternatingMap.curryLeft_pairedWedge`), and the Lie derivative is a derivation of
it (`AlternatingMap.lie_pairedWedge`).

## References

* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
* D. B. Fuks, *Cohomology of Infinite-Dimensional Lie Algebras*, Consultants Bureau, 1986,
  Chapter 1.
-/

public section

open AlternatingMap

namespace TauCeti.LieModule.Cohomology

variable {R L M₁ M₂ M₃ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
  [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]

/-- The interior product of a sum of the shape of the right-hand side of the graded Leibniz rule,
a reindexed alternating map plus an integer multiple of another. -/
private theorem curryLeft_domDomCongr_finCongr_add_zsmul {E N : Type*} [AddCommMonoid E]
    [Module R E] [AddCommGroup N] [Module R N] {n m : ℕ} (h : n + 1 = m + 1)
    (f : E [⋀^Fin (n + 1)]→ₗ[R] N) (a : ℤ) (g : E [⋀^Fin (m + 1)]→ₗ[R] N) (x : E) :
    (f.domDomCongr (finCongr h) + a • g).curryLeft x =
      (f.curryLeft x).domDomCongr (finCongr (Nat.succ_injective h)) + a • g.curryLeft x := by
  rw [curryLeft_add, LinearMap.add_apply, curryLeft_domDomCongr_finCongr, curryLeft_smul',
    LinearMap.smul_apply]

/-- **The graded Leibniz rule** for the cup product of Chevalley–Eilenberg cochains along a pairing
`μ` on which `L` acts by derivations: `d (φ ∧ ψ) = d φ ∧ ψ + (-1) ^ k • φ ∧ d ψ`, the first term
reindexed from `k + 1 + l` to `k + l + 1` arguments. -/
theorem d_pairedWedge (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆) {k l : ℕ}
    (φ : L [⋀^Fin k]→ₗ[R] M₁) (ψ : L [⋀^Fin l]→ₗ[R] M₂) :
    d R L M₃ (k + l) (pairedWedge μ φ ψ) =
      (pairedWedge μ (d R L M₁ k φ) ψ).domDomCongr (finCongr (Nat.succ_add k l)) +
        (-1 : ℤ) ^ k • pairedWedge μ φ (d R L M₂ l ψ) := by
  -- Both sides are compared through their interior products `ι_x`, by induction on `k` and then
  -- on `l`: Cartan's formula `ι_x d = L_x - d ι_x` turns `ι_x d (φ ∧ ψ)` into a Lie derivative and
  -- the differential of a paired wedge of lower total degree. In each case the degree in Cartan's
  -- formula is given explicitly, as the total degree is a successor only up to reduction; for the
  -- same reason the rewrites are applied in order (`simp only` cannot match the degrees).
  induction k generalizing l with
  | zero =>
    induction l with
    | zero =>
      refine curryLeft_injective (LinearMap.ext fun x ↦ (curryLeft_d_zero _ x).trans ?_)
      rw [lie_pairedWedge μ x (hμ x), curryLeft_domDomCongr_finCongr_add_zsmul,
        curryLeft_pairedWedge_fin_zero_right, pow_zero, one_smul,
        curryLeft_pairedWedge_fin_zero_left, curryLeft_d_zero, curryLeft_d_zero, finCongr_refl,
        domDomCongr_refl]
    | succ l ihl =>
      refine curryLeft_injective (LinearMap.ext fun x ↦
        (curryLeft_d_succ (n := 0 + l) _ x).trans ?_)
      rw [curryLeft_pairedWedge_fin_zero_left, ihl, curryLeft_domDomCongr_finCongr_add_zsmul,
        curryLeft_pairedWedge, curryLeft_pairedWedge_fin_zero_left, curryLeft_d_zero,
        curryLeft_d_succ, lie_pairedWedge μ x (hμ x)]
      simp only [domDomCongr_add, domDomCongr_finCongr_domDomCongr_finCongr, finCongr_refl,
        domDomCongr_refl, domDomCongr_neg, map_sub, pow_zero, one_smul, zero_add, pow_one,
        neg_smul]
      abel
  | succ k ih =>
    induction l with
    | zero =>
      refine curryLeft_injective (LinearMap.ext fun x ↦
        (curryLeft_d_succ (n := k + 0) _ x).trans ?_)
      rw [curryLeft_pairedWedge_fin_zero_right, ih, curryLeft_domDomCongr_finCongr_add_zsmul,
        curryLeft_pairedWedge, curryLeft_pairedWedge_fin_zero_right, curryLeft_d_zero,
        curryLeft_d_succ, lie_pairedWedge μ x (hμ x)]
      simp only [domDomCongr_sub, map_sub, LinearMap.sub_apply, smul_add, smul_smul, ← pow_add,
        finCongr_refl, domDomCongr_refl]
      rw [Even.neg_one_pow ⟨k + 1, rfl⟩, one_smul, pow_succ, mul_neg_one, neg_smul]
      abel
    | succ l ihl =>
      refine curryLeft_injective (LinearMap.ext fun x ↦
        (curryLeft_d_succ (n := k + 1 + l) _ x).trans ?_)
      rw [curryLeft_pairedWedge, map_add, map_zsmul, d_domDomCongr_finCongr, ih, ihl,
        curryLeft_domDomCongr_finCongr_add_zsmul, curryLeft_pairedWedge, curryLeft_pairedWedge,
        curryLeft_d_succ, curryLeft_d_succ, lie_pairedWedge μ x (hμ x)]
      simp only [domDomCongr_add, domDomCongr_smul, domDomCongr_finCongr_domDomCongr_finCongr,
        domDomCongr_sub, map_sub, LinearMap.sub_apply, smul_add, smul_sub, smul_smul, ← pow_add,
        finCongr_refl, domDomCongr_refl]
      rw [Even.neg_one_pow ⟨k + 1, rfl⟩]
      simp only [one_smul, pow_succ, mul_neg_one, neg_smul]
      abel

/-- The cup product of two cocycles is a cocycle. -/
theorem d_pairedWedge_eq_zero (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆) {k l : ℕ}
    {φ : L [⋀^Fin k]→ₗ[R] M₁} {ψ : L [⋀^Fin l]→ₗ[R] M₂} (hφ : d R L M₁ k φ = 0)
    (hψ : d R L M₂ l ψ = 0) :
    d R L M₃ (k + l) (pairedWedge μ φ ψ) = 0 := by
  simp [d_pairedWedge μ hμ, hφ, hψ]

/-- If `ψ` is a cocycle, the coboundary of `α ∧ ψ` is the cup product `d α ∧ ψ`, reindexed from
`k + 1 + l` to `k + l + 1` arguments. -/
theorem d_pairedWedge_of_d_right_eq_zero (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆) {k l : ℕ}
    (α : L [⋀^Fin k]→ₗ[R] M₁) {ψ : L [⋀^Fin l]→ₗ[R] M₂} (hψ : d R L M₂ l ψ = 0) :
    d R L M₃ (k + l) (pairedWedge μ α ψ) =
      (pairedWedge μ (d R L M₁ k α) ψ).domDomCongr (finCongr (Nat.succ_add k l)) := by
  simp [d_pairedWedge μ hμ, hψ]

/-- If `φ` is a cocycle of degree `k`, the coboundary of `φ ∧ β` is `(-1) ^ k` times the cup
product `φ ∧ d β`. -/
theorem d_pairedWedge_of_d_left_eq_zero (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆) {k l : ℕ}
    {φ : L [⋀^Fin k]→ₗ[R] M₁} (hφ : d R L M₁ k φ = 0) (β : L [⋀^Fin l]→ₗ[R] M₂) :
    d R L M₃ (k + l) (pairedWedge μ φ β) = (-1 : ℤ) ^ k • pairedWedge μ φ (d R L M₂ l β) := by
  simp [d_pairedWedge μ hμ, hφ]

omit [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] in
/-- **Naturality of the cup product of cochains**: pulling back along a Lie algebra morphism `φ`
and pushing forward along coefficient maps `e₁`, `e₂`, `e₃` that carry the pairing `μ` to the
pairing `ν` sends the cup product along `μ` to the cup product along `ν`. -/
theorem cochainMap_pairedWedge {L' N₁ N₂ N₃ : Type*} [LieRing L'] [LieAlgebra R L']
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃]
    [Module R N₃] (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (ν : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (e₁ : M₁ →ₗ[R] N₁)
    (e₂ : M₂ →ₗ[R] N₂) (e₃ : M₃ →ₗ[R] N₃) (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ m n, ν (e₁ m) (e₂ n) = e₃ (μ m n)) {k l : ℕ} (α : L [⋀^Fin k]→ₗ[R] M₁)
    (β : L [⋀^Fin l]→ₗ[R] M₂) :
    cochainMap e₃ φ (k + l) (pairedWedge μ α β) =
      pairedWedge ν (cochainMap e₁ φ k α) (cochainMap e₂ φ l β) := by
  have hμν : μ.compr₂ e₃ = ν.compl₁₂ e₁ e₂ := LinearMap.ext₂ fun m n ↦ (he m n).symm
  rw [cochainMap_eq_compAlternatingMap, cochainMap_eq_compAlternatingMap,
    cochainMap_eq_compAlternatingMap, pairedWedge_compLinearMap,
    LinearMap.compAlternatingMap_pairedWedge, hμν, pairedWedge_compAlternatingMap]

end TauCeti.LieModule.Cohomology
