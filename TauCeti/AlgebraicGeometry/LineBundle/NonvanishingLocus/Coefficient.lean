/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Local

/-!
# Proportional functions of sections of a line bundle near a point

Two functions of sections of a line bundle near a point `x`, with values in a field, are
proportional if both are multiplied by the value of `r` at `x` when a section is multiplied by a
regular function `r`, and the second does not vanish on some section that does not vanish at `x`.
Indeed near `x` every section is a regular multiple of that section.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eq_div_mul_of_forall_smul_map_eq`: two functions of sections
  near a point that are compatible with multiplication by regular functions are proportional.
-/

public section

open CategoryTheory IsLocalRing Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- **Proportional functions of sections near a point.** Let `x` be a point of `X` with values in a
field `K`, let `s i` be sections of a line bundle over opens `U i`, and let `s j` not vanish at `x`.
Let `P` and `Q` be functions of the index with values in `K` such that, whenever `s i = r • s j`
near `x`, the values of `P` and `Q` at `i` are `r(x)` times their values at `j`. If `Q j ≠ 0`, then
`P` is the multiple `(P j / Q j) * Q` of `Q` at every `i` such that `s i` is defined at `x`. -/
theorem eq_div_mul_of_forall_smul_map_eq {K : Type u} [Field K] {x : Spec (.of K) ⟶ X} {ι : Type*}
    {U : ι → X.Opens} (s : ∀ i, Γ(M, U i)) {j : ι}
    (hj : x (closedPoint K) ∈ M.nonvanishingLocus (s j)) {P Q : ι → K}
    (hP : ∀ {i : ι} {W : X.Opens} (a : W ⟶ U i) (b : W ⟶ U j) {r : Γ(X, W)},
      r • M.presheaf.map b.op (s j) = M.presheaf.map a.op (s i) → x (closedPoint K) ∈ W →
        P i = x.sectionValue r * P j)
    (hQ : ∀ {i : ι} {W : X.Opens} (a : W ⟶ U i) (b : W ⟶ U j) {r : Γ(X, W)},
      r • M.presheaf.map b.op (s j) = M.presheaf.map a.op (s i) → x (closedPoint K) ∈ W →
        Q i = x.sectionValue r * Q j)
    (hQj : Q j ≠ 0) {i : ι} (hi : x (closedPoint K) ∈ U i) :
    P i = P j / Q j * Q i := by
  let a : U i ⊓ M.nonvanishingLocus (s j) ⟶ U i := homOfLE inf_le_left
  let b : U i ⊓ M.nonvanishingLocus (s j) ⟶ U j :=
    homOfLE (inf_le_right.trans (nonvanishingLocus_le (s j)))
  obtain ⟨r, hr⟩ := exists_smul_map_eq_of_le_nonvanishingLocus inf_le_right b
    (M.presheaf.map a.op (s i))
  rw [hP a b hr ⟨hi, hj⟩, hQ a b hr ⟨hi, hj⟩, mul_left_comm, div_mul_cancel₀ _ hQj]

end AlgebraicGeometry.Scheme.Modules
