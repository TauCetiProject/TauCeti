/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The twisted complex with coefficients in an augmented algebra

Let `m` be a twisting cocycle on a finite set `P` of generators over a DG algebra `A` with an
augmentation `e : A → R`, and take as coefficients `A` itself, acted on by right multiplication.
Let `q` be a generator of minimal index on which the augmented cocycle vanishes: `e (m x q) = 0`
for every `x`, as for entries of nonzero degree. This is the situation of a Morse function with a
unique minimum `q`, with coefficients in the chains on the based loops: the twisted complex is then
the free module of the cocycle, and the fibration theorem predicts that it computes the homology
of the contractible total space of the path fibration.

* The augmentation kills the coefficient of `q` of every twisted boundary
  (`TauCeti.TwistingCocycle.augmentation_twistedDifferential_apply_eq_zero`): that coefficient of
  `D f` is `d (f q) + Σ_x (-1)^{|f x|} f x · m x q`.
* `1 ⊗ q` is a twisted cycle of augmentation `1`
  (`TauCeti.TwistingCocycle.twistedDifferential_single_one_of_forall_le`), since no entry of the
  cocycle starts at `q`.

So as soon as every twisted cycle whose coefficient of `q` has augmentation zero is a twisted
boundary, as when the free module of the cocycle resolves `R`, the twisted complex has the
homology of a point: `R` in degree `-ind q`, through the augmentation of the coefficient of `q`
(`TauCeti.TwistingCocycle.twistedCochainComplexAugmentationHomologyEquiv`), and zero in every
other degree
(`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_augmentation_eq_zero`).

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexAugmentationHomologyEquiv`: the homology in degree
  `-ind q` of the twisted complex with coefficients in `A` is `R`, through the augmentation of the
  coefficient of `q`.

## Main results

* `TauCeti.TwistingCocycle.augmentation_twistedDifferential_apply_eq_zero`: the augmentation kills
  the coefficient of `q` of a twisted boundary.
* `TauCeti.TwistingCocycle.twistedDifferential_single_one_of_forall_le`: `1 ⊗ q` is a twisted
  cycle when `q` has minimal index.
* `TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_augmentation_eq_zero`: the
  twisted homology vanishes outside degree `-ind q` when the cycles of augmentation zero bound.
* `TauCeti.TwistingCocycle.twistedCochainComplexAugmentationHomologyEquiv_homologyπ`: the
  equivalence sends the class of a cycle to the augmentation of its coefficient of `q`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

open CategoryTheory Limits MulOpposite

namespace TauCeti

namespace TwistingCocycle

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} (e : DGAlgAugmentation h)
  {P : Type*} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind) {q : P}

/-- **The augmentation kills the coefficient of `q` of a twisted boundary**, for coefficients in
the algebra itself, as soon as it kills every entry `m x q`: that coefficient of `D f` is
`d (f q) + Σ_x (-1)^{|f x|} f x · m x q`, and an augmentation kills differentials and is
multiplicative. -/
theorem augmentation_twistedDifferential_apply_eq_zero (he : ∀ x, e (m.m x q) = 0) (f : P → A) :
    e (twistedDifferential m.m 𝒜 d f q) = 0 := by
  rw [twistedDifferential_apply, map_add, e.map_d, zero_add, map_sum]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [op_smul_eq_mul, map_mul, he, mul_zero]

/-- **The generator `q` with coefficient `1` is a twisted cycle** when `q` has minimal index, for
coefficients in the algebra itself: no entry of the cocycle starts at `q`, and `d 1 = 0`. -/
theorem twistedDifferential_single_one_of_forall_le [DecidableEq P] (h : IsDGAlgebra 𝒜 d)
    (hq : ∀ z, ind q ≤ ind z) : twistedDifferential m.m 𝒜 d (Pi.single q 1) = 0 := by
  funext z
  rw [twistedDifferential_apply, Fintype.sum_eq_single q fun x hx ↦ by
    rw [Pi.single_eq_of_ne hx, map_zero, smul_zero]]
  rw [m.one_sided q z (hq z), MulOpposite.op_zero, zero_smul, add_zero, Pi.zero_apply]
  rcases eq_or_ne z q with rfl | hz
  · rw [Pi.single_eq_same, h.map_one_eq_zero]
  · rw [Pi.single_eq_of_ne hz, map_zero]

omit [Fintype P] in
/-- The generator `q` with coefficient `1` has total degree `-ind q`. -/
private theorem single_one_mem_twistedTotalGrading [DecidableEq P] {n : ℤ} (hn : n + ind q = 0) :
    (Pi.single q 1 : P → A) ∈ twistedTotalGrading 𝒜 ind n := by
  refine mem_twistedTotalGrading_iff.2 fun x ↦ ?_
  rcases eq_or_ne x q with rfl | hx
  · rw [Pi.single_eq_same, hn]
    exact SetLike.one_mem_graded 𝒜
  · rw [Pi.single_eq_of_ne hx]
    exact zero_mem _

/-- The twisted complex of `m` with coefficients in the algebra itself. -/
local notation "𝒦" => m.twistedCochainComplex d h.isDGRightModule

/-- The identification of the terms of `𝒦` with functions `P → A`. -/
local notation "𝒦e" => twistedCochainComplexXEquiv m.mem_graded m.twisting h.isDGRightModule

/-- **The twisted complex with coefficients in the algebra has no homology outside degree
`-ind q`**, as soon as every twisted cycle whose coefficient of `q` has augmentation zero is a
twisted boundary: in any other degree that coefficient of a cycle is homogeneous of nonzero
degree, so the augmentation kills it. -/
theorem isZero_twistedCochainComplex_homology_of_augmentation_eq_zero
    (hres : ∀ u : P → A, twistedDifferential m.m 𝒜 d u = 0 → e (u q) = 0 →
      ∃ v, twistedDifferential m.m 𝒜 d v = u)
    {n : ℤ} (hn : n + ind q ≠ 0) :
    IsZero ((𝒦).homology n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (𝒦).exactAt_iff_range_eq_ker (i := k) (k := k + 1 + 1) (by simp) (by simp)]
  refine le_antisymm ((𝒦).range_d_le_ker_d _ _ _) fun x hx ↦ ?_
  have hx' := (twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting h.isDGRightModule rfl
    x).1 (LinearMap.mem_ker.1 hx)
  obtain ⟨v, hv⟩ := hres _ hx'
    (e.map_eq_zero_of_mem_ne_zero (mem_twistedTotalGrading_iff.1 (SetLike.coe_mem (𝒦e _ x)) q) hn)
  exact mem_range_twistedCochainComplex_d_of_twistedDifferential_eq m.mem_graded m.twisting
    h.isDGRightModule rfl x hv

/-- The augmentation of the coefficient of `q` of a cycle of degree `n` of `𝒦`. -/
private noncomputable def kerAugmentation (q : P) (n : ℤ) :
    LinearMap.ker ((𝒦).d n (n + 1)).hom →ₗ[R] R :=
  e.toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ LinearMap.proj q ∘ₗ
    (twistedTotalGrading 𝒜 ind n).subtype ∘ₗ (𝒦e n).toLinearMap ∘ₗ
      (LinearMap.ker ((𝒦).d n (n + 1)).hom).subtype

private theorem kerAugmentation_apply (q : P) (n : ℤ)
    (z : LinearMap.ker ((𝒦).d n (n + 1)).hom) :
    kerAugmentation e m q n z = e ((𝒦e n z : P → A) q) :=
  (rfl)

/-- Every scalar is the augmentation of a multiple of `1 ⊗ q`, a cycle of degree `-ind q`. -/
private theorem kerAugmentation_surjective (hq : ∀ z, ind q ≤ ind z) {n : ℤ}
    (hn : n + ind q = 0) : Function.Surjective (kerAugmentation e m q n) := by
  classical
  have hz : (𝒦e n).symm ⟨_, single_one_mem_twistedTotalGrading hn⟩ ∈
      LinearMap.ker ((𝒦).d n (n + 1)).hom :=
    LinearMap.mem_ker.2 ((twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting
      h.isDGRightModule rfl _).2 (by
        rw [LinearEquiv.apply_symm_apply]
        exact m.twistedDifferential_single_one_of_forall_le h hq))
  refine fun r ↦ ⟨r • ⟨_, hz⟩, ?_⟩
  rw [map_smul, kerAugmentation_apply, LinearEquiv.apply_symm_apply]
  simp

/-- The cycles of `𝒦` whose coefficient of `q` has augmentation zero are the boundaries. -/
private theorem kerAugmentation_eq_zero_iff (he : ∀ x, e (m.m x q) = 0)
    (hres : ∀ u : P → A, twistedDifferential m.m 𝒜 d u = 0 → e (u q) = 0 →
      ∃ v, twistedDifferential m.m 𝒜 d v = u)
    {n : ℤ} (z : LinearMap.ker ((𝒦).d n (n + 1)).hom) :
    kerAugmentation e m q n z = 0 ↔ (z : (𝒦).X n) ∈ LinearMap.range ((𝒦).d (n - 1) n).hom := by
  rw [kerAugmentation_apply]
  constructor
  · intro hε
    obtain ⟨v, hv⟩ := hres _ ((twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting
      h.isDGRightModule rfl (z : (𝒦).X n)).1 (LinearMap.mem_ker.1 z.property)) hε
    exact mem_range_twistedCochainComplex_d_of_twistedDifferential_eq m.mem_graded m.twisting
      h.isDGRightModule (sub_add_cancel n 1) (z : (𝒦).X n) hv
  · rintro ⟨y, hy⟩
    rw [← hy, twistedCochainComplexXEquiv_d_of_add_one_eq m.mem_graded m.twisting
      h.isDGRightModule (sub_add_cancel n 1)]
    exact m.augmentation_twistedDifferential_apply_eq_zero e he _

/-- **The twisted complex with coefficients in the algebra computes the ground ring in degree
`-ind q`**, for a generator `q` of minimal index on which the augmented cocycle vanishes, as soon
as every twisted cycle whose coefficient of `q` has augmentation zero is a twisted boundary. The
equivalence sends the class of a cycle to the augmentation of its coefficient of `q`
(`TauCeti.TwistingCocycle.twistedCochainComplexAugmentationHomologyEquiv_homologyπ`). -/
noncomputable def twistedCochainComplexAugmentationHomologyEquiv (hq : ∀ z, ind q ≤ ind z)
    (he : ∀ x, e (m.m x q) = 0)
    (hres : ∀ u : P → A, twistedDifferential m.m 𝒜 d u = 0 → e (u q) = 0 →
      ∃ v, twistedDifferential m.m 𝒜 d v = u)
    {n : ℤ} (hn : n + ind q = 0) :
    (𝒦).homology n ≃ₗ[R] R :=
  (𝒦).homologyLinearEquivOfSurjective (m := n + 1) (by simp) (p := n - 1) (by simp)
    (kerAugmentation e m q n) (kerAugmentation_surjective e m hq hn)
    (kerAugmentation_eq_zero_iff e m he hres)

/-- The equivalence `TauCeti.TwistingCocycle.twistedCochainComplexAugmentationHomologyEquiv`
sends the class of a cycle `z` to the augmentation of the coefficient of `q` in its function. -/
@[simp]
theorem twistedCochainComplexAugmentationHomologyEquiv_homologyπ (hq : ∀ z, ind q ≤ ind z)
    (he : ∀ x, e (m.m x q) = 0)
    (hres : ∀ u : P → A, twistedDifferential m.m 𝒜 d u = 0 → e (u q) = 0 →
      ∃ v, twistedDifferential m.m 𝒜 d v = u)
    {n : ℤ} (hn : n + ind q = 0) (z : (𝒦).cycles n) :
    m.twistedCochainComplexAugmentationHomologyEquiv e hq he hres hn ((𝒦).homologyπ n z) =
      e ((𝒦e n ((𝒦).iCycles n z) : P → A) q) := by
  rw [← (𝒦).moduleCatKerHomologyClass_moduleCatCyclesToKer (m := n + 1) (by simp),
    twistedCochainComplexAugmentationHomologyEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    kerAugmentation_apply, HomologicalComplex.coe_moduleCatCyclesToKer]

end TwistingCocycle

end TauCeti
