/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Amalgam
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PushoutI.Lyndon

/-!
# The Lyndon sequence of the principal congruence subgroup of `SL₂(ℤ[1/p])`

Let `p` be a prime not dividing `N`, and let `Γ_N(ℤ[1/p])` be the kernel of
`SL₂(ℤ[1/p]) → SL₂(ℤ/N)` (`TauCeti.GammaOver`). It is the amalgamated product of two copies of
`Γ(N)` over `Γ(N) ∩ Γ₀(p)` (`TauCeti.gammaAwayAmalgamEquiv`). Hence every representation `M` of
`Γ_N(ℤ[1/p])` over a commutative ring has a long exact sequence
$$⋯ → Hⁿ(Γ_N(ℤ[1/p]), M) → Hⁿ(Γ(N), M) × Hⁿ(Γ(N), M) → Hⁿ(Γ(N) ∩ Γ₀(p), M) →
  Hⁿ⁺¹(Γ_N(ℤ[1/p]), M) → ⋯.$$

The first map is `Rep.amalgamRes` for the two embeddings `TauCeti.gammaAwayVertexHom` of `Γ(N)`, the
inclusion and `g ↦ A⁻¹ g A` for `A = diag(p, 1)`. The second is `Rep.amalgamDiff` for the two
embeddings `TauCeti.gammaAwayEdgeHom` of `Γ(N) ∩ Γ₀(p)`, the inclusion and `g ↦ A g A⁻¹`: it sends
`(x, y)` to the difference of the two degeneracy pullbacks of `x` and `y`. The third is the
connecting map `Rep.amalgamδ` of the amalgam. In degree zero the sequence starts with the inclusion
of invariants, which is injective by `Rep.amalgamRes_zero_injective`. The three maps are natural in
`M` by `Rep.amalgamRes_naturality`, `Rep.amalgamDiff_naturality` and `Rep.amalgamδ_naturality`.

## Main results

* `Rep.exact_amalgamRes_amalgamDiff_gammaAway`, `Rep.exact_amalgamDiff_amalgamδ_gammaAway` and
  `Rep.exact_amalgamδ_amalgamRes_gammaAway`: exactness of the sequence.
* `Rep.exists_map_gammaAwayVertexHom_eq_iff`: two classes on `Γ(N)` come from one class on
  `Γ_N(ℤ[1/p])` exactly when their degeneracy pullbacks to `Γ(N) ∩ Γ₀(p)` agree.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §1.4 and §2.8.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), Lemma 9.6.
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, §4.4.
-/

public section

noncomputable section

open CategoryTheory CongruenceSubgroup groupCohomology _root_.Rep

namespace TauCeti

-- `R`, `k` and `M` are in `Type`: the groups `Γ(N)` are, and Mathlib's `groupCohomology.map` takes
-- both groups, the coefficient ring and the representations in one universe.
variable {N p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℤ R]
  [IsLocalization.Away (p : ℤ) R] (hpN : p.Coprime N) {k : Type} [CommRing k]
  (M : Rep.{0} k (GammaOver N R)) (n : ℕ)

/-- **The Lyndon sequence of `Γ_N(ℤ[1/p])` is exact at the two copies of `Γ(N)`.** -/
theorem _root_.Rep.exact_amalgamRes_amalgamDiff_gammaAway :
    Function.Exact (M.amalgamRes n (gammaAwayVertexHom N p R))
      (M.amalgamDiff n (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN)) :=
  M.exact_amalgamRes_amalgamDiff n (gammaAwayEdgeHom_injective hpN)
    (lift_gammaAwayVertexHom_bijective hpN)

/-- **The Lyndon sequence of `Γ_N(ℤ[1/p])` is exact at `Hⁿ(Γ(N) ∩ Γ₀(p), M)`.** -/
theorem _root_.Rep.exact_amalgamDiff_amalgamδ_gammaAway :
    Function.Exact
      (M.amalgamDiff n (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN))
      (M.amalgamδ n (gammaAwayEdgeHom_injective hpN) (lift_gammaAwayVertexHom_bijective hpN)) :=
  M.exact_amalgamDiff_amalgamδ n (gammaAwayEdgeHom_injective hpN)
    (lift_gammaAwayVertexHom_bijective hpN)

/-- **The Lyndon sequence of `Γ_N(ℤ[1/p])` is exact at `Hⁿ⁺¹(Γ_N(ℤ[1/p]), M)`.** -/
theorem _root_.Rep.exact_amalgamδ_amalgamRes_gammaAway :
    Function.Exact
      (M.amalgamδ n (gammaAwayEdgeHom_injective hpN) (lift_gammaAwayVertexHom_bijective hpN))
      (M.amalgamRes (n + 1) (gammaAwayVertexHom N p R)) :=
  M.exact_amalgamδ_amalgamRes n (gammaAwayEdgeHom_injective hpN)
    (lift_gammaAwayVertexHom_bijective hpN)

/-- **Descent of an agreeing pair of classes.** Classes `x` and `y` in `Hⁿ(Γ(N), M)`, for the two
actions of `Γ(N)` on `M` through its embeddings `g ↦ g` and `g ↦ A⁻¹ g A` in `Γ_N(ℤ[1/p])`, are the
restrictions of one class in `Hⁿ(Γ_N(ℤ[1/p]), M)` exactly when their pullbacks to `Γ(N) ∩ Γ₀(p)`
along the inclusion and along `g ↦ A g A⁻¹` agree. Here `A = diag(p, 1)`. -/
theorem _root_.Rep.exists_map_gammaAwayVertexHom_eq_iff
    (x : groupCohomology (res (gammaAwayVertexHom N p R false) M) n)
    (y : groupCohomology (res (gammaAwayVertexHom N p R true) M) n) :
    (∃ z : groupCohomology M n, map (gammaAwayVertexHom N p R false) (𝟙 _) n z = x ∧
        map (gammaAwayVertexHom N p R true) (𝟙 _) n z = y) ↔
      map (gammaAwayEdgeHom hpN false) (𝟙 _) n x =
        map (gammaAwayEdgeHom hpN true) (Rep.isIntertwiningMap_res_res M
          (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN)).toRes n y :=
  M.exists_map_amalgam_eq_iff n (gammaAwayEdgeHom_injective hpN)
    (lift_gammaAwayVertexHom_bijective hpN) x y

end TauCeti
