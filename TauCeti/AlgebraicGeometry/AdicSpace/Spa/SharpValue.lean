/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Approximation
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# A sharp with prescribed values on the adic spectrum

## Main result

* `Subring.exists_valuation_untilt_eq_of_mem_spa` gives one sharp with the same value as
  an element of `A` that is a unit in the ambient ring, at every point of `spa A`. Here `A`
  is an open integral perfectoid subring of a nonzero commutative ring with separately
  continuous multiplication, and the prime `p` is topologically nilpotent in the ambient ring.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Lemma 2.3.1 and its proof.
* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.20.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_valuation_untilt_eq_of_pow_le`.
-/

public section

namespace Subring

open TauCeti TauCeti.Perfectoid TauCeti.Perfectoid.IsIntegralPerfectoid
open TauCeti.ValuationSpectrum

/-- Let `A` be an open integral perfectoid subring of a nonzero commutative ring `R`
with separately continuous multiplication. If the prime `p` is topologically nilpotent in `R`
and `t ∈ A` is a unit in `R`, then one `z ∈ PreTilt A p` satisfies `v(z♯) = v(t)` for every
point `v` of `spa A`. -/
theorem exists_valuation_untilt_eq_of_mem_spa {R : Type*} [CommRing R] [Nontrivial R]
    [TopologicalSpace R] [SeparatelyContinuousMul R] {p : ℕ} [Fact p.Prime]
    (A : Subring R) [IsIntegralPerfectoid p A] (hA : IsOpen (A : Set R))
    (hp : IsTopologicallyNilpotent (p : R))
    (t : A) (ht : IsUnit (t : R)) :
    letI : Fact (¬IsUnit (p : A)) := ⟨not_isUnit_natCast⟩
    ∃ z : PreTilt A p, ∀ v ∈ spa A, v.valuation (z.untilt : R) = v.valuation (t : R) := by
  let : Fact (¬IsUnit (p : A)) := ⟨not_isUnit_natCast⟩
  -- The exponent and the sharp are chosen before the point. Keep the two checks for the
  -- restricted valuation here, since they use the same point and its bound on all of A.
  have hpA : IsTopologicallyNilpotent ((p : A) : R) := by
    rw [Subring.coe_natCast]
    exact hp
  obtain ⟨N, q, hq⟩ := A.exists_dvd_pow_of_isTopologicallyNilpotent hA ht hpA
  obtain ⟨z, hz⟩ := exists_valuation_untilt_eq_of_pow_le (p := p) t N
  refine ⟨z, fun v hv ↦ ?_⟩
  let w := v.valuation.comap A.subtype
  have hle (x : A) : w x ≤ 1 := by
    simp only [w, Valuation.comap_apply, Subring.coe_subtype]
    exact valuation_le_one_of_mem_spa hv x.property
  have hcont : v.valuation.IsContinuous :=
    (ValuationSpectrum.isContinuous_def v).mp ((mem_spa_iff A v).mp hv).1
  have hsmall (b : A) (hb : w b ≠ 0) : ∃ n : ℕ, ∀ c : A, w ((p : A) ^ n * c) < w b := by
    simp only [w, Valuation.comap_apply, Subring.coe_subtype] at hb
    obtain ⟨n, hn⟩ :=
      (hcont.cofinalValue_of_isTopologicallyNilpotent hpA).exists_pow_lt (b := (b : R)) hb
    refine ⟨n, fun c ↦ ?_⟩
    rw [map_mul, map_pow]
    apply (mul_le_of_le_one_right' (hle c)).trans_lt
    simpa only [w, Valuation.comap_apply, Subring.coe_subtype] using hn
  have hpow : w p ^ N ≤ w t := by
    rw [← map_pow, hq, map_mul]
    exact mul_le_of_le_one_right' (hle q)
  have heq := hz _ w hsmall hle hpow
  simp only [w, Valuation.comap_apply, Subring.coe_subtype] at heq
  exact heq

end Subring
