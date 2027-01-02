/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.CapelliInvariant.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.HighestWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Line
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.CentralCharacter

/-!
# The Gelfand–Tsetlin lines are joint eigenlines of the Gelfand–Tsetlin and Capelli generators

The rational Weyl module `V_λ` of `GL n ℂ` is a module over `U(𝔤𝔩ₙ)` through the differential of
its action. The **Gelfand–Tsetlin generators** `TauCeti.gelfandTsetlinGenerator` are the images in
`U(𝔤𝔩ₙ)` of the Gelfand invariants `Cᵣ = trace (𝔼 ^ r)` of the upper-left corners
`𝔤𝔩₁ ⊂ 𝔤𝔩₂ ⊂ ⋯ ⊂ 𝔤𝔩ₙ`. This file proves that they are simultaneously diagonal on the
Gelfand–Tsetlin decomposition of `V_λ` (`TauCeti.isInternal_gtLine`), with eigenvalues explicit
in the pattern: on the line `TauCeti.gtLine λ P` of a pattern `P`, the generator of degree `r` at
level `k` acts by the scalar `TauCeti.gelfandEigenvalue` of the row `(P 0 k, …, P (k - 1) k)` of
`P` of length `k`.

The **Capelli generators** `TauCeti.capelliGenerator` are the images of the Capelli invariants of
the same corners: for `r ≤ k` the one of level `k` and degree `r` is the coefficient of
`u ^ (k - r)` in the column-ordered determinant of `𝔤𝔩ₖ`, and for `r > k` it is zero. They are
diagonal on the same lines, and the generator of degree `r` at level `k` acts on the line of `P` by
the elementary symmetric polynomial `e_r(P 0 k, P 1 k - 1, …, P (k - 1) k - (k - 1))` of the shifted
row (`TauCeti.capelliEigenvalue`).

The argument applies to every element `z` of `U(𝔤𝔩ₖ)`, `k ≤ n`, which acts by a scalar `c` on the
rational Weyl module of `GL k ℂ` whose highest weight is the row of `P` of length `k`: its image
in `U(𝔤𝔩ₙ)` acts by `c` on the line of `P`. The proof is by induction on `n`. At the top level
`k = n` the row of `P` is `λ`, and there is nothing to prove. Below the top level, the image of `z`
in `U(𝔤𝔩ₙ)` comes from `U(𝔤𝔩ₙ₋₁)` along the corner embedding, and differentiation commutes with
restriction along the block inclusion
(`TauCeti.IsRationalRep.lift_differential_comp_glBlockSucc`). The line of `P` is the image of the
line of its truncation under an intertwiner `V_μ → V_λ`, which intertwines the enveloping-algebra
actions (`TauCeti.IsRationalRep.map_lift_differential_apply`), so the eigenvalue is inherited from
the truncation.

For the Gelfand invariants the scalar on the rational Weyl module of highest weight `μ` is
`gelfandEigenvalue μ r` (`TauCeti.lift_differential_rationalWeylRep_gelfandInvariant_apply`), and
for the Capelli invariants it is `capelliEigenvalue μ r`
(`TauCeti.lift_differential_rationalWeylRep_capelliInvariant_apply`).

Together with `TauCeti.GTPattern.eq_of_forall_gelfandEigenvalue_eq`, which says that these
eigenvalues determine the pattern, this identifies the Gelfand–Tsetlin decomposition as the joint
eigenspace decomposition of the Gelfand–Tsetlin generators.

## Main results

* `TauCeti.lift_differential_map_glEmbedding_apply_of_mem_gtLine`: an element of `U(𝔤𝔩ₖ)` which acts
  by a scalar on the rational Weyl module whose highest weight is the row of `P` of length `k` acts
  by the same scalar on the Gelfand–Tsetlin line of `P`.
* `TauCeti.lift_differential_gelfandTsetlinGenerator_apply_of_mem_gtLine`: on the
  Gelfand–Tsetlin line of a pattern `P`, the generator of degree `r` at level `k` acts by the
  scalar `gelfandEigenvalue` of the row of `P` of length `k`.
* `TauCeti.lift_differential_capelliGenerator_apply_of_mem_gtLine`: on the same line, the Capelli
  generator of degree `r` at level `k` acts by the scalar `capelliEigenvalue` of that row.

## References

* I. M. Gelfand and M. L. Tsetlin, *Finite-dimensional representations of the group of unimodular
  matrices*, Doklady Akad. Nauk SSSR **71** (1950), 825–828.
* A. Molev, *Gelfand-Tsetlin bases for classical Lie algebras*, in Handbook of Algebra, Vol. 4
  (2006), 109–170, §2, in particular (2.21)–(2.22) and Theorem 2.3 for the Capelli generators.
* A. Molev, *Yangians and Classical Lie Algebras* (2007), Chapter 7.
-/

public section

open Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- The top level `k = n` of `TauCeti.lift_differential_map_glEmbedding_apply_of_mem_gtLine`, where
the row of `P` is `λ`. -/
private theorem lift_differential_map_glEmbedding_castLEEmb_refl_apply {n : ℕ}
    (l : DominantWeight n) (P : {P : GTPattern n // P.topWeight = l})
    {m : DominantWeight n} (hm : ∀ i : Fin n, (m : Fin n → ℤ) i = P.val i n)
    {z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} {c : ℂ}
    (hc : ∀ w : (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule,
      UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n m).differential z w =
        c • w)
    (v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (UniversalEnvelopingAlgebra.map ℂ (glEmbedding ℂ (Fin.castLEEmb (le_refl n))) z) v =
      c • v := by
  obtain ⟨P, rfl⟩ := P
  obtain rfl : m = P.topWeight := Subtype.ext <| funext fun i ↦ by
    rw [hm, GTPattern.topWeight_coe, GTPattern.topRow_apply]
  rw [UniversalEnvelopingAlgebra.map_glEmbedding_castLEEmb_refl]
  exact hc v

/-- **Scalars of the corners on the Gelfand–Tsetlin lines.** Let `P` be a pattern with top weight
`λ`, let `k ≤ n`, and let `μ` be the row `(P 0 k, …, P (k - 1) k)`. If an element `z` of `U(𝔤𝔩ₖ)`
acts by the scalar `c` on the rational Weyl module `V_μ` of `GL k ℂ`, then the image of `z` in
`U(𝔤𝔩ₙ)` along the upper-left corner acts by `c` on the Gelfand–Tsetlin line of `P` in `V_λ`. -/
theorem lift_differential_map_glEmbedding_apply_of_mem_gtLine {n : ℕ}
    (l : DominantWeight n) (P : {P : GTPattern n // P.topWeight = l}) {k : ℕ} (hk : k ≤ n)
    {m : DominantWeight k} (hm : ∀ i : Fin k, (m : Fin k → ℤ) i = P.val i k)
    {z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin k) (Fin k) ℂ)} {c : ℂ}
    (hc : ∀ w : (weylModuleOfShape ℂ k m.detShiftShape).toSubmodule,
      UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep k m).differential z w =
        c • w)
    {v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule} (hv : v ∈ gtLine l P) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (UniversalEnvelopingAlgebra.map ℂ (glEmbedding ℂ (Fin.castLEEmb hk)) z) v = c • v := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hk
    exact lift_differential_map_glEmbedding_castLEEmb_refl_apply l P hm hc v
  | succ d ih =>
    rcases hk.lt_or_eq with hk' | rfl
    · have hkd : k ≤ d := Nat.lt_succ_iff.mp hk'
      -- The line of `P` is the image of the line of its truncation under an intertwiner `f`.
      obtain ⟨f, hf0⟩ := exists_intertwiningMap_ne_zero_of_mem_interlacingWeights
        (P.property ▸ P.val.topWeight_truncate_mem_interlacingWeights)
      rw [gtLine_succ l P f hf0] at hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      -- `z` acts on the restriction to `GL d ℂ` through `U(𝔤𝔩_d)`. Fix the additive group of the
      -- submodule carrier first, as its endomorphisms form a ring only over an additive group.
      let _ : AddCommGroup (weylModuleOfShape ℂ (d + 1) l.detShiftShape).toSubmodule :=
        inferInstance
      rw [← map_glEmbedding_castSuccEmb_castLEEmb hkd,
        ← (isRationalRep_rationalWeylRep (d + 1) l).lift_differential_comp_glBlockSucc,
        ← IsRationalRep.map_lift_differential_apply (isRationalRep_rationalWeylRep d _)
          (isRationalRep_rationalWeylRep_comp_glBlockSucc d l)
          ⟨fun g x ↦ LinearMap.congr_fun (f.isIntertwining' g) x⟩,
        ih _ _ hkd (fun i ↦ ?_) hw, map_smul]
      simp only [hm, GTPattern.truncate_apply, hkd, ite_true]
    · exact lift_differential_map_glEmbedding_castLEEmb_refl_apply l P hm hc v

/-- **The Gelfand–Tsetlin lines are joint eigenlines of the Gelfand–Tsetlin generators.** On the
Gelfand–Tsetlin line of a pattern `P` with top weight `λ`, inside the rational Weyl module `V_λ`
of `GL n ℂ`, the Gelfand–Tsetlin generator of degree `r` at level `k ≤ n` acts through the
differential by the scalar `gelfandEigenvalue` of the row `(P 0 k, …, P (k - 1) k)` of `P`. -/
theorem lift_differential_gelfandTsetlinGenerator_apply_of_mem_gtLine {n : ℕ}
    (l : DominantWeight n) (P : {P : GTPattern n // P.topWeight = l}) {k : ℕ} (hk : k ≤ n) (r : ℕ)
    {v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule} (hv : v ∈ gtLine l P) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (gelfandTsetlinGenerator ℂ hk r) v =
      gelfandEigenvalue (fun i : Fin k ↦ (P.val i k : ℂ)) r • v := by
  rw [gelfandTsetlinGenerator_def]
  exact lift_differential_map_glEmbedding_apply_of_mem_gtLine l P hk
    (m := ⟨fun i ↦ P.val i k, fun _ b hab ↦ P.val.entry_anti hab b.isLt⟩) (fun _ ↦ rfl)
    (lift_differential_rationalWeylRep_gelfandInvariant_apply _ r) hv

/-- **The Gelfand–Tsetlin lines are joint eigenlines of the Capelli generators.** On the
Gelfand–Tsetlin line of a pattern `P` with top weight `λ`, inside the rational Weyl module `V_λ` of
`GL n ℂ`, the Capelli generator of degree `r` at level `k ≤ n` acts through the differential by
`e_r(P 0 k, P 1 k - 1, …, P (k - 1) k - (k - 1))`. -/
theorem lift_differential_capelliGenerator_apply_of_mem_gtLine {n : ℕ}
    (l : DominantWeight n) (P : {P : GTPattern n // P.topWeight = l}) {k : ℕ} (hk : k ≤ n) (r : ℕ)
    {v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule} (hv : v ∈ gtLine l P) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (capelliGenerator ℂ hk r) v =
      capelliEigenvalue (fun i : Fin k ↦ (P.val i k : ℂ)) r • v := by
  rw [capelliGenerator_def]
  exact lift_differential_map_glEmbedding_apply_of_mem_gtLine l P hk
    (m := ⟨fun i ↦ P.val i k, fun _ b hab ↦ P.val.entry_anti hab b.isLt⟩) (fun _ ↦ rfl)
    (lift_differential_rationalWeylRep_capelliInvariant_apply _ r) hv

end TauCeti
