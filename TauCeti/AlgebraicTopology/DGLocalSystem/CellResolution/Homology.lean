/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The twisted homology of a cocycle on two generators with coefficients in the loop chains

Let `m` be a twisting cocycle over the chains `C_*(Ω_b B; R)` on the Moore loops at `b`, on a
finite set of generators `P` graded by `ind`, and take as coefficients the loop chains themselves,
acted on by right multiplication: the DG local system of the path fibration `P_b B → B`, whose
total space is contractible. For a generator `q`, the augmentation `ε(u q)` of the coefficient of
`q` in a vector `u : P → C_*(Ω_b B; R)` vanishes unless `u q` has degree `0`, that is unless `u`
has total degree `-ind q`.

So if every cycle `u` of the twisted complex with `ε(u q) = 0` is a boundary, the twisted homology
vanishes in every degree `n` with `n + ind q ≠ 0`
(`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_loopChain_homology`). This is the form in
which the resolution criteria of Brown's cell modules
(`TauCeti.exists_twistedDifferential_eq_of_cycleCellCocycle`) reach a twisted complex.

On two generators `p` and `q` with `ind q < ind p` the remaining degree is computed as well. The
coefficient of `q` in `D f` is `d(f q) ± f p · m p q`
(`TauCeti.TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq`), so when the entry
`m p q` has augmentation zero, as it has whenever it is a chain of positive dimension, `ε(u q)`
vanishes on boundaries
(`TauCeti.TwistingCocycle.loopChainAugmentation_twistedDifferential_apply_of_forall_eq_or_eq`),
and the unit `1 ⊗ q` is a cycle on which it is `1`
(`TauCeti.TwistingCocycle.twistedDifferential_single_one_of_forall_eq_or_eq`). Hence the twisted
homology in degree `-ind q` is `R`, through the class of a cycle `u` going to `ε(u q)`
(`TauCeti.TwistingCocycle.twistedCochainComplexLoopChainHomologyEquiv`): the twisted complex has
the homology of a point, the homology of the total space of the path fibration.

The Barraud–Cornea cocycle of a Morse function with two critical points, such as the height
function of a sphere, is the example: the DG Morse homology of a sphere with coefficients in the
chains on its loops is that of a point.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexLoopChainHomologyEquiv`: on two generators, the
  twisted homology with coefficients in the loop chains is `R` in degree `-ind q`, through the
  augmentation of the coefficient of `q`.

## Main results

* `TauCeti.TwistingCocycle.isZero_twistedCochainComplex_loopChain_homology`: if the cycles with
  `ε(u q) = 0` are boundaries, the twisted homology vanishes outside degree `-ind q`.
* `TauCeti.TwistingCocycle.twistedCochainComplexLoopChainHomologyEquiv_homologyπ`: the equivalence
  sends the class of a cycle `u` to `ε(u q)`.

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

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R] {P : Type*}
  [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R)
    (cubicalChainDifferential (MooreLoopSpace B b) R) P ind)

/-- The twisted complex of `m` with coefficients in the loop chains. -/
local notation "𝒦" => m.twistedCochainComplex (cubicalChainDifferential (MooreLoopSpace B b) R)
  (IsDGAlgebra.isDGRightModule (loopChain_isDGAlgebra B b R))

/-- The identification of the terms of `𝒦` with vectors `P → C_*(Ω_b B; R)`. -/
local notation "𝒦e" => twistedCochainComplexXEquiv m.mem_graded m.twisting
  (IsDGAlgebra.isDGRightModule (loopChain_isDGAlgebra B b R))

/-- The twisted differential of `m` with coefficients in the loop chains. -/
local notation "D" => twistedDifferential m.m (cubicalChainGrading (MooreLoopSpace B b) R)
  (cubicalChainDifferential (MooreLoopSpace B b) R)

/-! ### Vanishing outside one degree -/

/-- If every cycle `u` with `ε(u q) = 0` is a twisted boundary, then so is every degree-`n` cycle
of `𝒦` whose coefficient of `q` has augmentation zero. -/
private theorem mem_range_twistedCochainComplex_d_of_loopChainAugmentation_eq_zero {q : P}
    (hres : ∀ u : P → loopChainAlgebra B b R, D u = 0 →
      loopChainAugmentation B b R (u q) = 0 → ∃ v, D v = u)
    {n : ℤ} (x : (𝒦).X n) (hx : ((𝒦).d n (n + 1)).hom x = 0)
    (hε : loopChainAugmentation B b R ((𝒦e n x : P → loopChainAlgebra B b R) q) = 0) :
    x ∈ LinearMap.range ((𝒦).d (n - 1) n).hom := by
  obtain ⟨v, hv⟩ :=
    hres _ ((twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting _ rfl x).1 hx) hε
  exact mem_range_twistedCochainComplex_d_of_twistedDifferential_eq m.mem_graded m.twisting _
    (by ring) x hv

/-- **The twisted homology with coefficients in the loop chains vanishes outside one degree.** If
every cycle `u` of the twisted complex of `m` with coefficients in `C_*(Ω_b B; R)` whose coefficient
of `q` has augmentation zero is a boundary, then the twisted homology vanishes in every degree `n`
with `n + ind q ≠ 0`: in such a degree the coefficient of `q` has nonzero degree, so its
augmentation is zero. -/
theorem isZero_twistedCochainComplex_loopChain_homology {q : P}
    (hres : ∀ u : P → loopChainAlgebra B b R, D u = 0 →
      loopChainAugmentation B b R (u q) = 0 → ∃ v, D v = u)
    {n : ℤ} (hn : n + ind q ≠ 0) : IsZero ((𝒦).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (𝒦).exactAt_iff_range_eq_ker (i := n - 1) (k := n + 1) (by simp) (by simp)]
  exact le_antisymm ((𝒦).range_d_le_ker_d _ _ _) fun x hx ↦
    m.mem_range_twistedCochainComplex_d_of_loopChainAugmentation_eq_zero hres x hx
      ((loopChainAugmentation B b R).map_eq_zero_of_mem_ne_zero
        (mem_twistedTotalGrading_iff.1 (SetLike.coe_mem (𝒦e n x)) q) hn)

/-- The augmentation of the coefficient of `q` of a degree-`n` cycle of `𝒦`. -/
private def kerAugmentation (q : P) (n : ℤ) : LinearMap.ker ((𝒦).d n (n + 1)).hom →ₗ[R] R :=
  (loopChainAugmentation B b R).toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ LinearMap.proj q ∘ₗ
    (twistedTotalGrading (cubicalChainGrading (MooreLoopSpace B b) R) ind n).subtype ∘ₗ
      (𝒦e n).toLinearMap ∘ₗ (LinearMap.ker ((𝒦).d n (n + 1)).hom).subtype

private theorem kerAugmentation_apply (q : P) (n : ℤ) (z : LinearMap.ker ((𝒦).d n (n + 1)).hom) :
    kerAugmentation m q n z =
      loopChainAugmentation B b R ((𝒦e n z : P → loopChainAlgebra B b R) q) :=
  (rfl)

/-! ### Two generators -/

variable {p q : P} (hP : ∀ z, z = p ∨ z = q)
include hP

/-- **The augmentation of the lower coefficient vanishes on boundaries.** For a twisting cocycle on
two generators `p` and `q` over the loop chains whose entry `m p q` has augmentation zero, the
coefficient of `q` in every twisted boundary `D f` has augmentation zero. -/
theorem loopChainAugmentation_twistedDifferential_apply_of_forall_eq_or_eq
    (hε : loopChainAugmentation B b R (m.m p q) = 0) (f : P → loopChainAlgebra B b R) :
    loopChainAugmentation B b R (D f q) = 0 := by
  rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP _ f, op_smul_eq_mul, map_add,
    map_mul, (loopChainAugmentation B b R).map_d, hε, mul_zero, add_zero]

/-- **The unit at the lower generator is a cycle.** For a twisting cocycle on two generators `p`
and `q` over the loop chains with `ind q < ind p`, the vector `1 ⊗ q` is a cycle of the twisted
complex with coefficients in the loop chains: no entry of the cocycle starts at `q`, and `d 1 = 0`.
-/
theorem twistedDifferential_single_one_of_forall_eq_or_eq [DecidableEq P] (hind : ind q < ind p) :
    D (Pi.single q 1) = 0 := by
  have hpq : p ≠ q := ne_of_apply_ne ind hind.ne'
  funext y
  rcases hP y with rfl | rfl
  · rw [m.twistedDifferential_apply_left_of_forall_eq_or_eq hP _ hind, Pi.single_eq_of_ne hpq,
      map_zero, Pi.zero_apply]
  · rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP, Pi.single_eq_same,
      Pi.single_eq_of_ne hpq, map_zero, smul_zero, add_zero,
      (loopChain_isDGAlgebra B b R).map_one_eq_zero, Pi.zero_apply]

variable {n : ℤ}

/-- Every element of `R` is the augmentation of the coefficient of `q` of a degree-`n` cycle: the
multiples of `1 ⊗ q`. -/
private theorem kerAugmentation_surjective (hind : ind q < ind p) (hn : n + ind q = 0) :
    Function.Surjective (kerAugmentation m q n) := by
  classical
  have hmem : (Pi.single q 1 : P → loopChainAlgebra B b R) ∈
      twistedTotalGrading (cubicalChainGrading (MooreLoopSpace B b) R) ind n := by
    refine mem_twistedTotalGrading_iff.2 fun z ↦ ?_
    rcases eq_or_ne z q with rfl | hz
    · rw [Pi.single_eq_same, hn]
      exact SetLike.one_mem_graded _
    · rw [Pi.single_eq_of_ne hz]
      exact zero_mem _
  have hz : (𝒦e n).symm ⟨_, hmem⟩ ∈ LinearMap.ker ((𝒦).d n (n + 1)).hom :=
    LinearMap.mem_ker.2 ((twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting _ rfl _).2 (by
      rw [LinearEquiv.apply_symm_apply]
      exact m.twistedDifferential_single_one_of_forall_eq_or_eq hP hind))
  refine fun r ↦ ⟨r • ⟨_, hz⟩, ?_⟩
  rw [map_smul, kerAugmentation_apply, LinearEquiv.apply_symm_apply]
  simp

/-- The degree-`n` cycles whose coefficient of `q` has augmentation zero are the boundaries. -/
private theorem kerAugmentation_eq_zero_iff (hε : loopChainAugmentation B b R (m.m p q) = 0)
    (hres : ∀ u : P → loopChainAlgebra B b R, D u = 0 →
      loopChainAugmentation B b R (u q) = 0 → ∃ v, D v = u)
    (z : LinearMap.ker ((𝒦).d n (n + 1)).hom) :
    kerAugmentation m q n z = 0 ↔ (z : (𝒦).X n) ∈ LinearMap.range ((𝒦).d (n - 1) n).hom := by
  rw [kerAugmentation_apply]
  refine ⟨m.mem_range_twistedCochainComplex_d_of_loopChainAugmentation_eq_zero hres _
    (LinearMap.mem_ker.1 z.property), ?_⟩
  rintro ⟨y, hy⟩
  rw [← hy, twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ (by ring),
    m.loopChainAugmentation_twistedDifferential_apply_of_forall_eq_or_eq hP hε]

/-- **The twisted homology with coefficients in the loop chains is `R` in degree `-ind q`.** Let
`m` be a twisting cocycle over the loop chains `C_*(Ω_b B; R)` on two generators `p` and `q` with
`ind q < ind p`, whose entry `m p q` has augmentation zero, and such that every cycle `u` of its
twisted complex with coefficients in the loop chains whose coefficient of `q` has augmentation zero
is a boundary. Then the twisted homology in degree `n = -ind q` is `R`, through the augmentation
of the coefficient of `q`
(`TauCeti.TwistingCocycle.twistedCochainComplexLoopChainHomologyEquiv_homologyπ`); it vanishes in
the other degrees by `TauCeti.TwistingCocycle.isZero_twistedCochainComplex_loopChain_homology`. -/
def twistedCochainComplexLoopChainHomologyEquiv (hind : ind q < ind p)
    (hε : loopChainAugmentation B b R (m.m p q) = 0)
    (hres : ∀ u : P → loopChainAlgebra B b R, D u = 0 →
      loopChainAugmentation B b R (u q) = 0 → ∃ v, D v = u)
    (hn : n + ind q = 0) : (𝒦).homology n ≃ₗ[R] R :=
  (𝒦).homologyLinearEquivOfSurjective (m := n + 1) (by simp) (p := n - 1) (by simp)
    (kerAugmentation m q n) (kerAugmentation_surjective m hP hind hn)
    (kerAugmentation_eq_zero_iff m hP hε hres)

/-- The equivalence `TauCeti.TwistingCocycle.twistedCochainComplexLoopChainHomologyEquiv` sends
the class of a cycle `z` to the augmentation of the coefficient of `q` of its vector. -/
@[simp]
theorem twistedCochainComplexLoopChainHomologyEquiv_homologyπ (hind : ind q < ind p)
    (hε : loopChainAugmentation B b R (m.m p q) = 0)
    (hres : ∀ u : P → loopChainAlgebra B b R, D u = 0 →
      loopChainAugmentation B b R (u q) = 0 → ∃ v, D v = u)
    (hn : n + ind q = 0) (z : (𝒦).cycles n) :
    m.twistedCochainComplexLoopChainHomologyEquiv hP hind hε hres hn ((𝒦).homologyπ n z) =
      loopChainAugmentation B b R ((𝒦e n ((𝒦).iCycles n z) : P → loopChainAlgebra B b R) q) := by
  rw [← (𝒦).moduleCatKerHomologyClass_moduleCatCyclesToKer (m := n + 1) (by simp),
    twistedCochainComplexLoopChainHomologyEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    kerAugmentation_apply, HomologicalComplex.coe_moduleCatCyclesToKer]

end TwistingCocycle

end TauCeti
