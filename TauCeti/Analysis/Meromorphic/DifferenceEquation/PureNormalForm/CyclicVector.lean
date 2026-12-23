/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.CyclicVector
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.Analysis.Meromorphic.Ramification.Valuation

/-!
# Cyclicity of pure rational-slope normal forms

For a reduced slope `a/r` the first `r` Frobenius iterates of any nonzero vector
of `E(r, a, c)` have distinct orders modulo `r` in the ramified coordinate.
They are linearly independent even over an incomplete base field. Over a complete
field they form a basis, so the module is simple. The dilation may have finite order.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), Proposition 1.3 and Corollaries 1.5–1.7.
-/

public section

open CategoryTheory TauCeti.FrobeniusModuleCat

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
local notation "K" => meromorphicGerms 𝕜 0

section Cyclic

variable (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
local notation "E" => pureNormalForm q r p hp a c
local notation "e" => pureNormalFormCarrierEquiv q r p hp a c

private theorem ramOrd_step (x : (E).carrier) :
    Ramified.addVal 𝕜 r (e ((E).frobenius x)) = a + Ramified.addVal 𝕜 r (e x) := by
  rw [pureNormalFormCarrierEquiv_frobenius q r p hp a c, ramifiedRankOne_frobenius,
    Ramified.addVal_apply]
  have hc : order (algebraMap 𝕜 K (c : 𝕜)) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, order_smul_of_ne_zero c.ne_zero, order_one]
  simp [hc, map_zpow₀, order_mul, order_coordinate_zpow, order_rescale]

/-- For coprime `(a, r)`, the first `r` Frobenius iterates of every nonzero vector
of `E(r, a, c)` are linearly independent over the germ field, without completeness. -/
theorem linearIndependent_iterate_frobenius_pureNormalForm
    (hcop : Nat.Coprime a.natAbs r.val) (x : (E).carrier) (hx : x ≠ 0) :
    LinearIndependent K (fun i : Fin r => (E).frobenius^[i.val] x) := by
  refine (Ramified.addVal 𝕜 r).linearIndependent_iterate_of_coprime (e).toLinearMap
    (E).frobenius r.val a hcop ?_ (ramOrd_step q r p hp a c) x
    ((Ramified.addVal 𝕜 r).ne_top_iff.mpr (by simpa))
  intro t ht
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (show order t ≠ ⊤ by simp [order_eq_top_iff, ht])
  refine ⟨s, ?_⟩
  rw [Ramified.addVal_eq_addVal_toLaurentLevel, Ramified.toLaurentLevel_algebraMap,
    LaurentSeries.Level.addVal_algebraMap, orderTop_laurentSeries,
    ← hs, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- Over a complete field every nonzero vector generates a Frobenius basis of a
reduced pure normal form. -/
theorem isCyclicVector_pureNormalForm [CompleteSpace 𝕜] (hcop : Nat.Coprime a.natAbs r.val)
    (x : (E).carrier) (hx : x ≠ 0) : IsCyclicVector K (E).frobenius.toAddMonoidHom r.val x := by
  have hr := finrank_pureNormalForm q r p hp a c
  rw [← hr]
  apply IsCyclicVector.of_linearIndependent_iterate
  rw [hr]
  exact linearIndependent_iterate_frobenius_pureNormalForm q r p hp a c hcop x hx

end Cyclic

/-- Over a complete field the pure normal form with coprime `(a, r)` is simple, even
for finite-order dilation and without enough roots of unity. -/
theorem simple_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    [CompleteSpace 𝕜] {a : ℤ} (hcop : Nat.Coprime a.natAbs (r : ℕ)) (c : 𝕜ˣ) :
    Simple (pureNormalForm q r p hp a c) :=
  simple_of_forall_isCyclicVector _ (not_isZero_pureNormalForm q r p hp a c)
    (fun x hx ↦ ⟨_, isCyclicVector_pureNormalForm q r p hp a c hcop x hx⟩)

end TauCeti.meromorphicGerms
