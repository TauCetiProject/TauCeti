/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal
import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.PGroup

/-!
# Relative `K₁` of a nilpotent ideal is `p`-primary torsion

Let `R` be an associative unital ring in which `p` is nilpotent, and let `I` be a nilpotent
two-sided ideal of `R`. A matrix `1 + x` with `x ∈ Mₙ(I)` has `p`-power order, so the stable
congruence subgroup `GL_∞(R, I)` is a `p`-group, and with it its quotient `K₁(R, I)`. Hence
`K₁(R) → K₁(R ⧸ I)` is surjective with `p`-primary torsion kernel; in particular it becomes an
isomorphism after inverting `p`.

For `p ≠ 0` the group `GL_∞(R, I)` is moreover locally finite, as the directed union of the locally
finite groups `GLₙ(R, I)`. This is what controls its homology, and the central extensions of it
that occur for the Steinberg group.

## Main results

* `TauCeti.StableGeneralLinearGroup.isPGroup_congruenceSubgroup` and
  `TauCeti.StableGeneralLinearGroup.isLocallyFinite_congruenceSubgroup`: the group `GL_∞(R, I)` is a
  `p`-group, and is locally finite if `p ≠ 0`.
* `TauCeti.idealAlgebraicK1.isPGroup`: the relative group `K₁(R, I)` is a `p`-group.
* `TauCeti.AlgebraicK1.isPGroup_ker_map`: for a surjective ring homomorphism `R → S` with nilpotent
  kernel, the kernel of `K₁(R) → K₁(S)` is a `p`-group.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III.
* C. A. Weibel, *Mayer–Vietoris sequences and module structures on `NK_*`*, Algebraic K-theory,
  Evanston 1980, Lecture Notes in Mathematics 854, Springer, 1981, 466–493.
-/

public section

open TwoSidedIdeal

namespace TauCeti

variable {R S : Type*} [Ring R] [Ring S] {I : TwoSidedIdeal R} {p : ℕ}

namespace StableGeneralLinearGroup

/-- If `p` is nilpotent in `R` and the two-sided ideal `I` is nilpotent, then the stable congruence
subgroup `GL_∞(R, I)` is a `p`-group. -/
theorem isPGroup_congruenceSubgroup (hI : IsNilpotent I.asIdeal) (hp : IsNilpotent (p : R)) :
    IsPGroup p (congruenceSubgroup I) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, u, hu, rfl⟩ := mem_congruenceSubgroup_iff_exists.1 hx
  obtain ⟨k, hk⟩ := isPGroup_congruenceSubgroupGL (n := Fin n) hI hp ⟨u, hu⟩
  exact ⟨k, Subtype.ext (by simpa using congrArg (fun v ↦ of R n v.val) hk)⟩

/-- If some nonzero natural number `p` is nilpotent in `R` and the two-sided ideal `I` is
nilpotent, then the stable congruence subgroup `GL_∞(R, I)` is locally finite. -/
theorem isLocallyFinite_congruenceSubgroup (hI : IsNilpotent I.asIdeal) (hp₀ : p ≠ 0)
    (hp : IsNilpotent (p : R)) : Group.IsLocallyFinite (congruenceSubgroup I) := by
  rw [congruenceSubgroup_eq_iSup]
  refine .iSup_of_directed (Monotone.directed_le fun m n h ↦ ?_) fun n ↦
    have := isLocallyFinite_congruenceSubgroupGL (n := Fin n) hI hp₀ hp
    inferInstance
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨stabilizeGL R h u, (stabilizeGL_mem_congruenceSubgroupGL_iff h).2 hu, of_stabilizeGL h u⟩

end StableGeneralLinearGroup

/-- **Relative `K₁` of a nilpotent ideal is `p`-primary torsion** when `p` is nilpotent in `R`. -/
theorem idealAlgebraicK1.isPGroup (hI : IsNilpotent I.asIdeal) (hp : IsNilpotent (p : R)) :
    IsPGroup p (idealAlgebraicK1 I) :=
  (StableGeneralLinearGroup.isPGroup_congruenceSubgroup hI hp).of_surjective _ mk_surjective

/-- Let `f : R →+* S` be a surjective ring homomorphism with nilpotent kernel, and let `p` be
nilpotent in `R`. Then the kernel of `K₁(R) → K₁(S)` is a `p`-group. The map itself is surjective
(`TauCeti.AlgebraicK1.map_surjective`). -/
theorem AlgebraicK1.isPGroup_ker_map {f : R →+* S} (hf : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) (hp : IsNilpotent (p : R)) :
    IsPGroup p (AlgebraicK1.map f).ker := by
  rw [(idealAlgebraicK1.mulExact_toAlgebraicK1_map hf).monoidHom_ker_eq]
  exact (idealAlgebraicK1.isPGroup (by rwa [asIdeal_ker]) hp).of_surjective _
    (MonoidHom.rangeRestrict_surjective _)

end TauCeti
