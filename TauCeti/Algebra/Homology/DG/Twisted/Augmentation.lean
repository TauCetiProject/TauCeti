/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Twisted.TwoGenerators
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The twisted homology of a cocycle with coefficients in an augmented DG algebra

Let `m` be a twisting cocycle over a DG algebra `(𝒜, d)` with an augmentation `ε`, on a finite set
of generators `P` graded by `ind`, and take as coefficients the algebra itself, acted on by right
multiplication. For a generator `q`, the augmentation `ε(u q)` of the coefficient of `q` in a vector
`u : P → A` vanishes unless `u q` has degree `0`, that is unless `u` has total degree `-ind q`.

So if every cycle `u` of the twisted complex with `ε(u q) = 0` is a boundary, the twisted homology
vanishes in every degree `n` with `n + ind q ≠ 0`
(`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_augmentation`). This is the
form in which the resolution criteria of Brown's cell modules
(`TauCeti.exists_twistedDifferential_eq_of_cycleCellCocycle`) reach a twisted complex, with `𝒜` the
chains `C_*(Ω_b B; R)` on the Moore loops at `b`: the DG local system of the path fibration
`P_b B → B`, whose total space is contractible.

When `q` has minimal index and every entry `m x q` has augmentation zero, as it has whenever it
has nonzero degree, the remaining degree is computed as well. The coefficient of `q` in `D f` is
`d(f q) + Σ_x ± f x · m x q`, so `ε(u q)` vanishes on boundaries
(`TauCeti.TwistingCocycle.augmentation_twistedDifferential_apply_eq_zero`), and the unit `1 ⊗ q`
is a cycle on which it is `1`
(`TauCeti.TwistingCocycle.twistedDifferential_single_one_of_forall_le`), since no entry of the
cocycle starts at `q`. Hence the twisted homology in degree `-ind q` is `R`, through the class of a
cycle `u` going to `ε(u q)`
(`TauCeti.TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation`): the twisted complex
has the homology of a point. On two generators `p` and `q` with `ind q < ind p` the two element
statements take the forms
`TauCeti.TwistingCocycle.augmentation_twistedDifferential_apply_of_forall_eq_or_eq` and
`TauCeti.TwistingCocycle.twistedDifferential_single_one_of_forall_eq_or_eq`.

The Barraud–Cornea cocycle of a Morse function with two critical points, such as the height
function of a sphere, over the loop chains is the example: the DG Morse homology of a sphere with
coefficients in the chains on its loops is that of a point, the homology of the total space of the
path fibration.

An augmentation is multiplicative, so it turns the matrix product of two continuation cocycles
into the product of the matrices of their augmentations
(`TauCeti.ContinuationCocycle.augmentation_comp_ν`). In particular a continuation cocycle whose
augmentation is the Kronecker matrix, such as the one of a change of collapse map of a
Barraud–Cornea cocycle, leaves the augmentations of the entries of a continuation cocycle it is
composed with unchanged
(`TauCeti.ContinuationCocycle.augmentation_comp_ν_of_augmentation_ν_eq_one`). These are the
degree-zero counts that decide whether a continuation cocycle between Brown models lifts a based
map.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation`: for a generator `q`
  of minimal index, the twisted homology with coefficients in the algebra is `R` in degree
  `-ind q`, through the augmentation of the coefficient of `q`.

## Main results

* `TauCeti.TwistingCocycle.augmentation_twistedDifferential_apply_eq_zero`: the augmentation kills
  the coefficient of `q` of a twisted boundary.
* `TauCeti.TwistingCocycle.twistedDifferential_single_one_of_forall_le`: `1 ⊗ q` is a twisted
  cycle when `q` has minimal index.
* `TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_augmentation`: if the cycles
  with `ε(u q) = 0` are boundaries, the twisted homology vanishes outside degree `-ind q`.
* `TauCeti.TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation_homologyπ`: the
  equivalence sends the class of a cycle `u` to `ε(u q)`.
* `TauCeti.ContinuationCocycle.augmentation_comp_ν`: the augmentation of a composite of
  continuation cocycles is the matrix product of the augmentations of its factors.
* `TauCeti.ContinuationCocycle.augmentation_comp_ν_of_augmentation_ν_eq_one`: composing with a
  continuation cocycle of Kronecker augmentation does not change augmentations.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration theorem).
-/

public noncomputable section

open CategoryTheory Limits MulOpposite

namespace TauCeti

namespace TwistingCocycle

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} (e : DGAlgAugmentation h)
  {P : Type*} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)

/-- The twisted complex of `m` with coefficients in the algebra. -/
local notation "𝒦" => m.twistedCochainComplex d (IsDGAlgebra.isDGRightModule h)

/-- The identification of the terms of `𝒦` with vectors `P → A`. -/
local notation "𝒦e" => twistedCochainComplexXEquiv m.mem_graded m.twisting
  (IsDGAlgebra.isDGRightModule h)

/-- The twisted differential of `m` with coefficients in the algebra. -/
local notation "D" => twistedDifferential m.m 𝒜 d

/-! ### Vanishing outside one degree -/

/-- If every cycle `u` with `ε(u q) = 0` is a twisted boundary, then so is every degree-`n` cycle
of `𝒦` whose coefficient of `q` has augmentation zero. -/
private theorem mem_range_twistedCochainComplex_d_of_augmentation_eq_zero {q : P}
    (hres : ∀ u : P → A, D u = 0 → e (u q) = 0 → ∃ v, D v = u)
    {n : ℤ} (x : (𝒦).X n) (hx : ((𝒦).d n (n + 1)).hom x = 0)
    (hε : e ((𝒦e n x : P → A) q) = 0) :
    x ∈ LinearMap.range ((𝒦).d (n - 1) n).hom := by
  obtain ⟨v, hv⟩ :=
    hres _ ((twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting _ rfl x).1 hx) hε
  exact mem_range_twistedCochainComplex_d_of_twistedDifferential_eq m.mem_graded m.twisting _
    (by ring) x hv

/-- **The twisted homology with coefficients in an augmented DG algebra vanishes outside one
degree.** If every cycle `u` of the twisted complex of `m` with coefficients in `A` whose
coefficient of `q` has augmentation zero is a boundary, then the twisted homology vanishes in every
degree `n` with `n + ind q ≠ 0`: in such a degree the coefficient of `q` has nonzero degree, so its
augmentation is zero. -/
theorem isZero_twistedCochainComplex_homology_of_augmentation {q : P}
    (hres : ∀ u : P → A, D u = 0 → e (u q) = 0 → ∃ v, D v = u)
    {n : ℤ} (hn : n + ind q ≠ 0) : IsZero ((𝒦).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (𝒦).exactAt_iff_range_eq_ker (i := n - 1) (k := n + 1) (by simp) (by simp)]
  exact le_antisymm ((𝒦).range_d_le_ker_d _ _ _) fun x hx ↦
    mem_range_twistedCochainComplex_d_of_augmentation_eq_zero e m hres x hx
      (e.map_eq_zero_of_mem_ne_zero
        (mem_twistedTotalGrading_iff.1 (SetLike.coe_mem (𝒦e n x)) q) hn)

/-- The augmentation of the coefficient of `q` of a degree-`n` cycle of `𝒦`. -/
private def kerAugmentation (q : P) (n : ℤ) : LinearMap.ker ((𝒦).d n (n + 1)).hom →ₗ[R] R :=
  e.toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ LinearMap.proj q ∘ₗ
    (twistedTotalGrading 𝒜 ind n).subtype ∘ₗ
      (𝒦e n).toLinearMap ∘ₗ (LinearMap.ker ((𝒦).d n (n + 1)).hom).subtype

private theorem kerAugmentation_apply (q : P) (n : ℤ) (z : LinearMap.ker ((𝒦).d n (n + 1)).hom) :
    kerAugmentation e m q n z = e ((𝒦e n z : P → A) q) :=
  (rfl)

/-! ### A generator of minimal index -/

/-- **The augmentation kills the coefficient of `q` of a twisted boundary**, for coefficients in
the algebra itself, as soon as it kills every entry `m x q`: that coefficient of `D f` is
`d (f q) + Σ_x (-1)^{|f x|} f x · m x q`, and an augmentation kills differentials and is
multiplicative. -/
theorem augmentation_twistedDifferential_apply_eq_zero {q : P} (he : ∀ x, e (m.m x q) = 0)
    (f : P → A) : e (D f q) = 0 := by
  rw [twistedDifferential_apply, map_add, e.map_d, zero_add, map_sum]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [op_smul_eq_mul, map_mul, he, mul_zero]

variable (h) in
include h in
/-- **The generator `q` with coefficient `1` is a twisted cycle** when `q` has minimal index, for
coefficients in the algebra itself: no entry of the cocycle starts at `q`, and `d 1 = 0`. -/
theorem twistedDifferential_single_one_of_forall_le [DecidableEq P] {q : P}
    (hq : ∀ z, ind q ≤ ind z) : D (Pi.single q 1) = 0 := by
  funext z
  rw [twistedDifferential_apply, Fintype.sum_eq_single q fun x hx ↦ by
    rw [Pi.single_eq_of_ne hx, map_zero, smul_zero]]
  rw [m.one_sided q z (hq z), MulOpposite.op_zero, zero_smul, add_zero, Pi.zero_apply]
  rcases eq_or_ne z q with rfl | hz
  · rw [Pi.single_eq_same, h.map_one_eq_zero]
  · rw [Pi.single_eq_of_ne hz, map_zero]

variable {q : P} {n : ℤ}

/-- Every element of `R` is the augmentation of the coefficient of `q` of a degree-`n` cycle: the
multiples of `1 ⊗ q`. -/
private theorem kerAugmentation_surjective (hq : ∀ z, ind q ≤ ind z) (hn : n + ind q = 0) :
    Function.Surjective (kerAugmentation e m q n) := by
  classical
  obtain rfl : n = -ind q := eq_neg_of_add_eq_zero_left hn
  have hz : (𝒦e _).symm ⟨_, single_one_mem_twistedTotalGrading (ℳ := 𝒜) q⟩ ∈
      LinearMap.ker ((𝒦).d (-ind q) (-ind q + 1)).hom :=
    LinearMap.mem_ker.2 ((twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting _ rfl _).2 (by
      rw [LinearEquiv.apply_symm_apply]
      exact m.twistedDifferential_single_one_of_forall_le h hq))
  refine fun r ↦ ⟨r • ⟨_, hz⟩, ?_⟩
  rw [map_smul, kerAugmentation_apply, LinearEquiv.apply_symm_apply]
  simp

/-- The degree-`n` cycles whose coefficient of `q` has augmentation zero are the boundaries. -/
private theorem kerAugmentation_eq_zero_iff (he : ∀ x, e (m.m x q) = 0)
    (hres : ∀ u : P → A, D u = 0 → e (u q) = 0 → ∃ v, D v = u)
    (z : LinearMap.ker ((𝒦).d n (n + 1)).hom) :
    kerAugmentation e m q n z = 0 ↔ (z : (𝒦).X n) ∈ LinearMap.range ((𝒦).d (n - 1) n).hom := by
  rw [kerAugmentation_apply]
  refine ⟨mem_range_twistedCochainComplex_d_of_augmentation_eq_zero e m hres _
    (LinearMap.mem_ker.1 z.property), ?_⟩
  rintro ⟨y, hy⟩
  rw [← hy, twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ (by ring),
    augmentation_twistedDifferential_apply_eq_zero e m he]

/-- **The twisted homology with coefficients in an augmented DG algebra is `R` in degree
`-ind q`.** Let `m` be a twisting cocycle over a DG algebra `A` with augmentation `ε`, and `q` a
generator of minimal index such that every entry `m x q` has augmentation zero, and such that every
cycle `u` of its twisted complex with coefficients in `A` whose coefficient of `q` has augmentation
zero is a boundary. Then the twisted homology in degree `n = -ind q` is `R`, through the
augmentation of the coefficient of `q`
(`TauCeti.TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation_homologyπ`); it vanishes
in the other degrees by
`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_augmentation`. -/
def twistedCochainComplexHomologyEquivOfAugmentation (hq : ∀ z, ind q ≤ ind z)
    (he : ∀ x, e (m.m x q) = 0) (hres : ∀ u : P → A, D u = 0 → e (u q) = 0 → ∃ v, D v = u)
    (hn : n + ind q = 0) : (𝒦).homology n ≃ₗ[R] R :=
  (𝒦).homologyLinearEquivOfSurjective (m := n + 1) (by simp) (p := n - 1) (by simp)
    (kerAugmentation e m q n) (kerAugmentation_surjective e m hq hn)
    (kerAugmentation_eq_zero_iff e m he hres)

/-- The equivalence `TauCeti.TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation`
sends the class of a cycle `z` to the augmentation of the coefficient of `q` of its vector. -/
@[simp]
theorem twistedCochainComplexHomologyEquivOfAugmentation_homologyπ (hq : ∀ z, ind q ≤ ind z)
    (he : ∀ x, e (m.m x q) = 0) (hres : ∀ u : P → A, D u = 0 → e (u q) = 0 → ∃ v, D v = u)
    (hn : n + ind q = 0) (z : (𝒦).cycles n) :
    twistedCochainComplexHomologyEquivOfAugmentation e m hq he hres hn ((𝒦).homologyπ n z) =
      e ((𝒦e n ((𝒦).iCycles n z) : P → A) q) := by
  rw [← (𝒦).moduleCatKerHomologyClass_moduleCatCyclesToKer (m := n + 1) (by simp),
    twistedCochainComplexHomologyEquivOfAugmentation,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    kerAugmentation_apply, HomologicalComplex.coe_moduleCatCyclesToKer]

/-! ### Two generators -/

section TwoGenerators

variable {p : P} (hP : ∀ z, z = p ∨ z = q)
include hP

/-- **The augmentation of the lower coefficient vanishes on boundaries.** For a twisting cocycle on
two generators `p` and `q` over an augmented DG algebra whose entry `m p q` has augmentation zero,
the coefficient of `q` in every twisted boundary `D f` has augmentation zero. -/
theorem augmentation_twistedDifferential_apply_of_forall_eq_or_eq (hε : e (m.m p q) = 0)
    (f : P → A) : e (D f q) = 0 := by
  rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP _ f, op_smul_eq_mul, map_add,
    map_mul, e.map_d, hε, mul_zero, add_zero]

variable (h) in
include h in
/-- **The unit at the lower generator is a cycle.** For a twisting cocycle on two generators `p`
and `q` over a DG algebra with `ind q < ind p`, the vector `1 ⊗ q` is a cycle of the twisted
complex with coefficients in the algebra: no entry of the cocycle starts at `q`, and `d 1 = 0`. -/
theorem twistedDifferential_single_one_of_forall_eq_or_eq [DecidableEq P] (hind : ind q < ind p) :
    D (Pi.single q 1) = 0 := by
  have hpq : p ≠ q := ne_of_apply_ne ind hind.ne'
  funext y
  rcases hP y with rfl | rfl
  · rw [m.twistedDifferential_apply_left_of_forall_eq_or_eq hP _ hind, Pi.single_eq_of_ne hpq,
      map_zero, Pi.zero_apply]
  · rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP, Pi.single_eq_same,
      Pi.single_eq_of_ne hpq, map_zero, smul_zero, add_zero, h.map_one_eq_zero, Pi.zero_apply]

end TwoGenerators

end TwistingCocycle

/-! ### The augmentation of a composite of continuation cocycles -/

namespace ContinuationCocycle

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d) (e : DGAlgAugmentation h)
  {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S] {ind : P → ℤ} {indQ : Q → ℤ}
  {indS : S → ℤ} {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS}

/-- **The augmentation of a composite of continuation cocycles** is the matrix product of the
augmentations of its factors, since an augmentation is multiplicative. -/
theorem augmentation_comp_ν (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS)
    (x : P) (y : S) : e ((ν₁.comp h ν₂).ν x y) = ∑ z, e (ν₁.ν x z) * e (ν₂.ν z y) := by
  simp only [comp_ν, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul]

/-- **A continuation cocycle with Kronecker augmentation does not change augmentations.** If the
augmentations of the entries of `ν₁` in the row of `x` are those of the Kronecker matrix, then
composing `ν₁` with `ν₂` on the left leaves the augmentations of the entries of `ν₂` in that row
unchanged. -/
theorem augmentation_comp_ν_of_augmentation_ν_eq_one [DecidableEq P] {indP' : P → ℤ}
    {mP' : TwistingCocycle 𝒜 d P indP'} {ν₁ : ContinuationCocycle mP mP'} {x : P}
    (hν₁ : ∀ z, e (ν₁.ν x z) = (1 : Matrix P P R) x z) (ν₂ : ContinuationCocycle mP' mS)
    (y : S) : e ((ν₁.comp h ν₂).ν x y) = e (ν₂.ν x y) := by
  simp only [augmentation_comp_ν, hν₁, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end ContinuationCocycle

end TauCeti
