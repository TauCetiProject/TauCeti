/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue

/-!
# Coefficients of sections over a nonvanishing locus

A section `s` of a line bundle is a frame over its nonvanishing locus. Hence over every open
contained in that locus each section is a regular multiple of the restriction of `s`. This is the
form of `AlgebraicGeometry.Scheme.Modules.surjective_smul_of_le_nonvanishingLocus` for a section
that is defined on a larger open.

It follows that two functions of sections near a point `x`, with values in a field, are proportional
if both are multiplied by the value of `r` at `x` when a section is multiplied by a regular function
`r`, and the second does not vanish on some section that does not vanish at `x`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus`: every section is a
  regular multiple of the restriction of `s`.
* `AlgebraicGeometry.Scheme.Modules.eq_div_mul_of_forall_smul_map_eq`: two functions of sections
  near a point that are compatible with multiplication by regular functions are proportional.
* `AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus`,
  `AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus_and_mem`: around every point, one
  or two line bundles have sections that do not vanish there.
-/

public section

open CategoryTheory IsLocalRing Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- Over an open `W` contained in the nonvanishing locus of `s`, every section is a regular multiple
of the restriction of `s`. -/
theorem exists_smul_map_eq_of_le_nonvanishingLocus {U W : X.Opens} {s : Γ(M, U)}
    (h : W ≤ M.nonvanishingLocus s) (i : W ⟶ U) (t : Γ(M, W)) :
    ∃ r : Γ(X, W), r • M.presheaf.map i.op s = t :=
  surjective_smul_of_le_nonvanishingLocus (by rw [nonvanishingLocus_map]; exact le_inf le_rfl h) t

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

variable (M) in
/-- Every point has a neighbourhood over which a line bundle has a section that does not vanish at
the point. -/
theorem exists_mem_nonvanishingLocus (x : X) :
    ∃ (O : X.Opens) (σ : Γ(M, O)), x ∈ M.nonvanishingLocus σ := by
  obtain ⟨O, t, hO⟩ := exists_mem_trivialization M x
  exact ⟨O, trivializationGenerator M t, by rwa [nonvanishingLocus_trivializationGenerator]⟩

variable (M) in
/-- Every point has a neighbourhood over which each of two line bundles has a section that does not
vanish at the point. -/
theorem exists_mem_nonvanishingLocus_and_mem (N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (x : X) :
    ∃ (O : X.Opens) (σ : Γ(M, O)) (τ : Γ(N, O)),
      x ∈ M.nonvanishingLocus σ ∧ x ∈ N.nonvanishingLocus τ := by
  obtain ⟨O₁, σ, hσ⟩ := exists_mem_nonvanishingLocus M x
  obtain ⟨O₂, τ, hτ⟩ := exists_mem_nonvanishingLocus N x
  have hO : x ∈ O₁ ⊓ O₂ := ⟨nonvanishingLocus_le σ hσ, nonvanishingLocus_le τ hτ⟩
  refine ⟨O₁ ⊓ O₂, M.presheaf.map (homOfLE inf_le_left).op σ,
    N.presheaf.map (homOfLE inf_le_right).op τ, ?_, ?_⟩
  · rw [nonvanishingLocus_map]
    exact ⟨hO, hσ⟩
  · rw [nonvanishingLocus_map]
    exact ⟨hO, hτ⟩

end AlgebraicGeometry.Scheme.Modules
