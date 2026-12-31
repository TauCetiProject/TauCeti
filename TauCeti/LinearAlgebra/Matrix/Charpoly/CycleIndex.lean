/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.QCalculus.Series
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Card
import TauCeti.RingTheory.Polynomial.Monic.EulerProduct
import TauCeti.RingTheory.Polynomial.Monic.Multiplicative
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The cycle index of the matrix algebra at size weights

Let `F` be a field with `q` elements. For a monic irreducible polynomial `f` over `F` put
`u_f = q ^ (-deg f)`, write `v_f(p)` for the multiplicity of `f` in `p`, and let
`(u; u)_k = ∏_{i=1}^{k} (1 - uⁱ)`.

By `Polynomial.Monic.natCard_charpoly_div_natCard_GL`, the number of matrices with a given
characteristic polynomial `p` of degree `n`, divided by `|GLₙ|`, is
`∏_f u_f ^ v_f(p) / (u_f; u_f)_{v_f(p)}`. Since this is a product of local factors, its generating
function is an Euler product:
`∑_n |GLₙ|⁻¹ (∑_M ∏_f t_f ^ v_f(χ_M)) xⁿ = ∏_f U_{u_f}(u_f t_f x ^ deg f)`,
where `M` runs over the `n × n` matrices, `χ_M` is the characteristic polynomial, the `t_f` are
arbitrary elements of a commutative `ℚ`-algebra, and `U_u(y) = ∑_k yᵏ / (u; u)_k`.
In terms of the primary decomposition of `F ^ n` under `M`, given by a partition `λ_f` for each `f`,
the multiplicity `v_f(χ_M)` is `|λ_f|`. So the left side is the cycle index of the matrix algebra
with the indeterminate of the pair `(f, λ)` set to `t_f ^ |λ|`, and the identity is Stanley's
Corollary 1.10.10.

## Main results

* `TauCeti.Polynomial.MonicIrreducible.coeff_rescale_qPochhammerInvSeries`: the coefficients of the
  factor of the product at `f`.
* `TauCeti.hasProd_mk_finsum_finprod_pow_multiplicity_charpoly`: the cycle index at the weights
  `t_f ^ |λ|`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Corollary 1.10.10.
* A form of Corollary 1.10.10 over `ℝ`, with each factor written as an infinite product, is
  `hasProd_matrixCycleIndicatorHat` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). It is deduced there from the cycle
  index in all indeterminates and the centralizer counts. The proof here does not use either.
-/

public section

open Finset Module Polynomial

namespace TauCeti

open _root_.TauCeti.Polynomial (MonicIrreducible)

variable {F : Type*} [Field F] [Finite F]

section CycleIndex

open PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A] (t : MonicIrreducible F → A)

omit [Finite F] in
/-- The coefficients of the factor of the product at `f`: with `u = q ^ (-deg f)` and
`U_u(y) = ∑_k yᵏ / (u; u)_k`, the coefficient of `xᵏ` in `U_u(u a x)` is
`a ^ k * (uᵏ / (u; u)ₖ)`, for every weight `a`. -/
theorem Polynomial.MonicIrreducible.coeff_rescale_qPochhammerInvSeries (f : MonicIrreducible F)
    (a : A) (k : ℕ) :
    coeff k (rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * a)
        (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)))) =
      a ^ k * algebraMap ℚ A (((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ k /
        qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
          k) := by
  have hu (n : ℕ) : IsUnit (1 - ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ (n + 1)) := by
    simpa only [← pow_mul] using isUnit_one_sub_inv_natCard_pow F
      (mul_ne_zero f.property.2.natDegree_pos.ne' n.succ_ne_zero)
  rw [coeff_rescale, ← map_qPochhammerInvSeries (algebraMap ℚ A) hu, PowerSeries.coeff_map,
    coeff_qPochhammerInvSeries]
  simp only [Ring.inverse_eq_inv', div_eq_mul_inv, map_mul, map_pow, mul_pow]
  ring

/-- The product over `f` of the coefficients of `x ^ v_f(p)` in the factors is the contribution of
the matrices with characteristic polynomial `p` to the cycle index. -/
private theorem finprod_coeff_rescale_qPochhammerInvSeries {p : F[X]} (hp : p.Monic) :
    ∏ᶠ f : MonicIrreducible F, coeff (multiplicity f.val p)
        (rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
          (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)))) =
      (∏ᶠ f : MonicIrreducible F, t f ^ multiplicity f.val p) * algebraMap ℚ A
        (Nat.card {M : Matrix (Fin p.natDegree) (Fin p.natDegree) F // M.charpoly = p} /
          Nat.card (GL (Fin p.natDegree) F)) := by
  let c (f : MonicIrreducible F) (k : ℕ) : ℚ := ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ k /
    qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) k
  have hc (f : MonicIrreducible F) : c f 0 = 1 := by simp [c]
  have ht := Polynomial.hasFiniteMulSupport_multiplicity (c := fun f k ↦ t f ^ k) (by simp) p
  have hcA := Polynomial.hasFiniteMulSupport_multiplicity (c := fun f k ↦ algebraMap ℚ A (c f k))
    (by simp [hc]) p
  simp_rw [MonicIrreducible.coeff_rescale_qPochhammerInvSeries]
  rw [finprod_mul_distrib ht hcA,
    ← map_finprod _ (Polynomial.hasFiniteMulSupport_multiplicity hc p),
    hp.natCard_charpoly_div_natCard_GL]

variable [TopologicalSpace A]

open scoped PowerSeries.WithPiTopology in
/-- **The cycle index of the matrix algebra at the weights `t_f ^ v_f(χ_M)`** (EC1,
Corollary 1.10.10). Let `F` be a field with `q` elements, let `A` be a commutative `ℚ`-algebra, and
let `t_f ∈ A` for every monic irreducible polynomial `f` over `F`. Weight an `n × n` matrix `M` by
`∏_f t_f ^ v_f(χ_M)`, where `v_f(χ_M)` is the multiplicity of `f` in the characteristic polynomial.
Then, with `u_f = q ^ (-deg f)`,

`∑_n |GLₙ|⁻¹ (∑_M ∏_f t_f ^ v_f(χ_M)) xⁿ = ∏_f U_{u_f}(u_f t_f x ^ deg f)`,

where `U_u(y) = ∑_k yᵏ / (u; u)_k` is `TauCeti.qPochhammerInvSeries`. The product converges
coefficientwise for every topology on `A`.

`Module.End.hasProd_cycleIndex_pow` states the same product with the orbit-type `cycleIndex` of the
spaces `Fⁿ` at the weights `t_f ^ |μ|`; this theorem is phrased with characteristic-polynomial
multiplicities. -/
theorem hasProd_mk_finsum_finprod_pow_multiplicity_charpoly :
    HasProd (fun f : MonicIrreducible F ↦
        expand f.val.natDegree f.property.2.natDegree_pos.ne'
          (rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
            (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)))))
      (mk fun n ↦ (Nat.card (GL (Fin n) F) : ℚ)⁻¹ • ∑ᶠ M : Matrix (Fin n) (Fin n) F,
        ∏ᶠ f : MonicIrreducible F, t f ^ multiplicity f.val M.charpoly) := by
  classical
  convert Polynomial.hasProd_expand_monicIrreducible
    (G := fun f : MonicIrreducible F ↦
      rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
        (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree))))
    (fun f ↦ by simp [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]) using 2
  funext n
  let := Fintype.ofFinite (Matrix (Fin n) (Fin n) F)
  have hmem (M : Matrix (Fin n) (Fin n) F) : M.charpoly ∈ Polynomial.monicsOfDegree F n :=
    Polynomial.mem_monicsOfDegree.mpr ⟨M.charpoly_monic, by simp [M.charpoly_natDegree_eq_dim]⟩
  rw [finsum_eq_sum_of_fintype,
    ← sum_fiberwise_of_maps_to' (g := Matrix.charpoly) (fun M _ ↦ hmem M)
      fun p ↦ ∏ᶠ f : MonicIrreducible F, t f ^ multiplicity f.val p, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hpm, rfl⟩ := Polynomial.mem_monicsOfDegree.mp hp
  rw [finprod_coeff_rescale_qPochhammerInvSeries t hpm, sum_const, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, Algebra.smul_def]
  simp only [div_eq_mul_inv, map_mul, map_natCast]
  ring

end CycleIndex

end TauCeti
