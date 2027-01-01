/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Degree
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Colength
public import TauCeti.NumberTheory.HeckeStacks.ADLV.DeterminantShift
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.Frobenius.Inverted
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.Topology.LocallyClosed

/-!
# The stratification of the superbasic spherical locus by extended semi-modules

Let `p` be a prime, `m` a natural number and `h ≥ 1`, and let `b = b_m` be the superbasic element of
`GL_h` of slope `m / h` over the Witt vectors, `b e_i = e_{i+m}` where `e_{i+h} = p e_i`
(`TauCeti.ADLV.wittSuperbasicElement`). Let `σ` be a power of the Witt vector Frobenius and
`μ : Fin h → ℕ`. Over a perfect field `K` of characteristic `p`, a lattice `M` in the affine
Deligne–Lusztig variety `X_μ(b)` which has degree `d`, that is, which lies in the determinant
component `d`, is labelled by the set `A(M)` of its leading indices and by Viehmann's function
`φ_M`, both translated by `d`. This is an extended semi-module for `μ`
(`TauCeti.ExtendedSemiModule`), and it is determined by its function `φ`.

This file shows that the labels stratify `X_μ(b)`. For a family `Λ` of lattices over a perfect ring
`A` with `p = 0`, or over any reduced one, the points of `Spec A` at which `Λ` has degree `d` and
label `E` form a set `TauCeti.ADLV.superbasicStratumSet r d E Λ`.

* This set is locally closed, and membership of a point can be tested on any perfect field over it.
* If `Λ` lies in `X_μ(b)`, the sets for the different `E` are disjoint and cover the open and closed
  set of points at which `Λ` has degree `d`.

For `m` coprime to `h`, which is the case in which `b` is superbasic, there are only finitely many
`E` (`TauCeti.finite_extendedSemiModule`), so this is a finite stratification of every determinant
component. The other statements hold for all `m`.

Correspondingly the stratum `TauCeti.ADLV.superbasicStratum r d E k` is a subfunctor of `X_μ(b)` on
perfect `k`-algebras, and the base change of `Λ` along `S → T` lies in it exactly when `Spec T`
maps into the locally closed set above. The superbasic element `b_n`, which lies in the
`σ`-centralizer of `b`, carries the stratum of `E` in degree `d` onto that in degree `d + n`.

The sets are locally closed for the following reason. For `n ≥ 0` and `c ∈ ℤ` let `F_c` be the
lattice of the vectors of leading index at least `c`. The colength in `F_c` of
`F_c ∩ bσ(M) ∩ p ^ n M` is the number of integers `a ≥ c` with `φ_M(a - m) < n`
(`Valuation.Integers.length_quotient_eq_encard_superbasicPhi_lt`), and these numbers determine
`φ_M`. On the other hand the colength of an intersection of lattices is semicontinuous
(`TauCeti.AffineGrassmannian.exists_ideal_length_quotient_iInf_le_iff`), and finitely many of these
numbers determine the label
(`TauCeti.ExtendedSemiModule.exists_finite_forall_encard_eq_imp_eq`).

## Main definitions

* `TauCeti.ADLV.wittSuperbasicElement p h m A`: the superbasic element `b_m` in
  `GL_h(W(A)[1/p])`.
* `TauCeti.ADLV.HasSuperbasicLabel r d E M`: the lattice `M` over a perfect field lies in `X_μ(b)`,
  has degree `d` and has label `E`.
* `TauCeti.ADLV.superbasicStratumSet r d E Λ`: the set of points at which a family has label `E`.
* `TauCeti.ADLV.superbasicStratum r d E k`: the stratum, as a subfunctor of the lattice functor.

## Main results

* `TauCeti.ADLV.existsUnique_hasSuperbasicLabel`: every point of `X_μ(b)` over a perfect field has
  exactly one label.
* `TauCeti.ADLV.superbasicFrobenius_mem_of_hasRelativePosition`: such a point is stable under `bσ`.
* `TauCeti.ADLV.HasSuperbasicLabel.A_eq`: the semi-module of the label is `A(M) - d`.
* `TauCeti.ADLV.hasHodgeType_iff_hasRelativePosition` and
  `TauCeti.ADLV.hasSuperbasicLabel_zero_iff`: membership in `X_μ(b)`, and the labels in degree `0`,
  in terms of the Hodge type, the leading indices and the function `φ_M` of the lattice over the
  integer subring of `W(K)[1/p]`.
* `TauCeti.ADLV.isLocallyClosed_superbasicStratumSet`: the strata are locally closed.
* `TauCeti.ADLV.pairwise_disjoint_superbasicStratumSet` and
  `TauCeti.ADLV.iUnion_superbasicStratumSet`: they partition each determinant component.
* `TauCeti.ADLV.superbasicStratumSet_awayNatCastBaseChange`: the strata of a base change along
  `f : A → A'` are the preimages under `Spec A' → Spec A`.
* `TauCeti.ADLV.map_mem_superbasicStratum_iff`: the stratum is represented, on perfect algebras over
  `S`, by the locally closed set.
* `TauCeti.ADLV.mem_superbasicStratum_field_iff`: the points of the stratum over a perfect field are
  the lattices with label `E` in degree `d`.
* `TauCeti.ADLV.superbasicStratumSet_wittSuperbasicElement_smul` and
  `TauCeti.ADLV.wittSuperbasicElement_smul_mem_superbasicStratum_iff`: the shift by `b_n`.
* `TauCeti.ADLV.exists_mem_superbasicStratum_degree`: every point of `X_μ(b)` over a perfect field
  lies in a stratum in its own degree.
* `TauCeti.ADLV.sum_eq_of_mem_wittBoundedSphericalLocus_wittSuperbasicElement`: a point of
  `X_{≤ν}(b)` over a perfect field forces `∑ i, ν i = m`.
* `TauCeti.ADLV.wittSphericalLocus_wittSuperbasicElement_add_mul` and
  `TauCeti.ADLV.wittBoundedSphericalLocus_wittSuperbasicElement_add_mul`: the central shift, which
  adds `n h` to `m` and `n` to every entry of `ν`, changes neither `X_ν(b)` nor `X_{≤ν}(b)`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §§2–4.
* [Zhu17] X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), 403–492, §3.1.
-/

public section

open CategoryTheory Matrix
open scoped Pointwise

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ### The superbasic element over the Witt vectors -/

variable (p) in
/-- The superbasic element `b_m` of slope `m / h` in `GL_h(W(A)[1/p])`: `b_m e_i = e_{i+m}`, where
`e_{i+h} = p e_i`. -/
noncomputable def wittSuperbasicElement (h m : ℕ) [NeZero h] (A : Type*) [CommRing A] :
    GL (Fin h) (Localization.Away (p : 𝕎 A)) :=
  superbasicElement m (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A)).unit

variable {h m r : ℕ} [NeZero h] {μ : Fin h → ℕ} {d : ℤ} {E : ExtendedSemiModule m h μ}

/-- Unfolds `TauCeti.ADLV.wittSuperbasicElement`. -/
theorem wittSuperbasicElement_def (A : Type*) [CommRing A] : wittSuperbasicElement p h m A =
    superbasicElement m (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A)).unit :=
  (rfl)

/-- Adding `n h` to `m` multiplies the superbasic element by the scalar `p ^ n`:
`b_{m + n h} = p ^ n b_m`. -/
theorem wittSuperbasicElement_add_mul (A : Type*) [CommRing A] (n : ℕ) :
    wittSuperbasicElement p h (m + n * h) A = GeneralLinearGroup.scalar (Fin h)
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A))
        (p : 𝕎 A)).unit ^ (n : ℤ)) * wittSuperbasicElement p h m A := by
  rw [wittSuperbasicElement_def, wittSuperbasicElement_def, add_comm, superbasicElement_add,
    superbasicElement_mul_eq_scalar, zpow_natCast]

/-- Ring maps `W(A) → W(B)` carry the superbasic element over `A` to that over `B`. -/
@[simp]
theorem map_wittSuperbasicElement {A B : Type*} [CommRing A] [CommRing B] (f : 𝕎 A →+* 𝕎 B) :
    GeneralLinearGroup.map (Localization.awayNatCastMap p f) (wittSuperbasicElement p h m A) =
      wittSuperbasicElement p h m B := by
  rw [wittSuperbasicElement, map_superbasicElement, Localization.unitsMap_awayNatCastMap_unit _ _ _
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 B)), wittSuperbasicElement]

/-- The superbasic element is compatible with base change along `k → S`. -/
@[simp]
theorem wittMapGL_wittSuperbasicElement (k S : Type*) [CommRing k] [CommRing S] [Algebra k S] :
    wittMapGL S (wittSuperbasicElement p h m k) = wittSuperbasicElement p h m S := by
  ext i j
  rw [wittMapGL_apply, ← GeneralLinearGroup.map_apply, map_wittSuperbasicElement]

/-- The Frobenius fixes the superbasic element. -/
@[simp]
theorem wittFrobeniusGL_wittSuperbasicElement (A : Type*) [CommRing A] :
    wittFrobeniusGL p (Fin h) r A (wittSuperbasicElement p h m A) =
      wittSuperbasicElement p h m A := by
  ext i j
  rw [wittFrobeniusGL_apply, ← GeneralLinearGroup.map_apply, map_wittSuperbasicElement]

/-- The Frobenius twist by the superbasic element commutes with base change. -/
theorem awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement {A B : Type*} [CommRing A]
    [CommRing B] [FaithfulSMul (𝕎 A) (Localization.Away (p : 𝕎 A))]
    [FaithfulSMul (𝕎 B) (Localization.Away (p : 𝕎 B))] (f : A →+* B)
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (Fin h → Localization.Away (p : 𝕎 A))) :
    (wittFrobeniusTwist r (wittSuperbasicElement p h m A) Λ).awayNatCastBaseChange
        (WittVector.map f) =
      wittFrobeniusTwist r (wittSuperbasicElement p h m B)
        (Λ.awayNatCastBaseChange (WittVector.map f)) := by
  rw [awayNatCastBaseChange_wittFrobeniusTwist, map_wittSuperbasicElement]

/-! ### Labels of lattices over a perfect field -/

section Point

variable {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
  {M : ProjectiveLattice (WittVector p K) (Localization.Away (p : WittVector p K))
    (Fin h → Localization.Away (p : WittVector p K))}

variable (r d E M) in
/-- **The label of a lattice over a perfect field** ([Vie06, §§2–4]). The lattice `M` over `W(K)`
lies in the affine Deligne–Lusztig variety `X_μ(b)` of the superbasic element `b`, it has degree
`d`, and `a ↦ φ_M(a + d)` is the function of the extended semi-module `E` for `μ`. The semi-module
of `E` is then `A(M) - d` (`TauCeti.ADLV.HasSuperbasicLabel.A_eq`). -/
structure HasSuperbasicLabel : Prop where
  /-- The lattices `M` and `bσ(M)` are in relative position `μ`. -/
  hasRelativePosition : HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
    (fun i ↦ (μ i : ℤ)) M (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M)
  /-- The lattice `M` lies in the determinant component `d`. -/
  degree_eq : M.degree = d
  /-- The function of `E` is Viehmann's function `φ_M`, translated by `d`. -/
  φ_eq : E.φ = fun a ↦ M.toSubmodule.superbasicPhi (WittVector.awayAddVal p K)
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) (p : 𝕎 K) m (a + d)

/-- The lattice `bσ(M)` consists of the vectors `bσ(x)` for `x ∈ M`. -/
theorem coe_wittFrobeniusTwist_wittSuperbasicElement :
    (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M : Set (Fin h → _)) =
      superbasicFrobenius m
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
        (algebraMap (𝕎 K) _ (p : 𝕎 K)) '' M := by
  have hb (y : Fin h → Localization.Away (p : 𝕎 K)) := superbasicElement_mulVec m
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit y
  have hsurj : Function.Surjective ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r) := by
    rw [RingHom.coe_pow]
    exact (WittVector.frobenius_bijective p K).surjective.iterate r
  ext x
  rw [wittFrobeniusTwist_def, coe_GL_smul, wittSuperbasicElement]
  simp only [Set.mem_image, SetLike.mem_coe,
    mem_awayNatCastBaseChange_iff_of_surjective _ hsurj]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (hb y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, hb y⟩

/-- A lattice `M` in `X_μ(b)` is stable under `bσ`, because the entries of `μ` are nonnegative. -/
theorem superbasicFrobenius_mem_of_hasRelativePosition (hM : HasRelativePosition
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) (fun i ↦ (μ i : ℤ)) M
      (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M))
    {x : Fin h → Localization.Away (p : 𝕎 K)} (hx : x ∈ M) :
    superbasicFrobenius m (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
      (algebraMap (𝕎 K) _ (p : 𝕎 K)) x ∈ M := by
  refine hM.hasRelativePositionLE.ge (fun i ↦ Int.natCast_nonneg _) (SetLike.mem_coe.mp ?_)
  rw [coe_wittFrobeniusTwist_wittSuperbasicElement]
  exact Set.mem_image_of_mem _ hx

/-- A lattice with a label is stable under `bσ`. -/
theorem HasSuperbasicLabel.superbasicFrobenius_mem (hM : HasSuperbasicLabel r d E M)
    {x : Fin h → Localization.Away (p : 𝕎 K)} (hx : x ∈ M) :
    superbasicFrobenius m (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
      (algebraMap (𝕎 K) _ (p : 𝕎 K)) x ∈ M :=
  superbasicFrobenius_mem_of_hasRelativePosition hM.hasRelativePosition hx

/-- For a lattice `M` in `X_μ(b)` the function `φ_M`, translated by the degree of `M`, belongs to
exactly one extended semi-module for `μ`. -/
private theorem existsUnique_φ_eq (hM : HasRelativePosition
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) (fun i ↦ (μ i : ℤ)) M
      (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M)) :
    ∃! E : ExtendedSemiModule m h μ, E.φ = fun a ↦
      M.toSubmodule.superbasicPhi (WittVector.awayAddVal p K)
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) (p : 𝕎 K) m
          (a + M.degree) := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) M
  rw [hasRelativePosition_wittFrobeniusTwist_smul_standard_iff, wittFrobeniusGL_def,
    wittSuperbasicElement_def] at hM
  simp only [zpow_natCast] at hM
  exact (existsUnique_extendedSemiModule_superbasicPhi
    WittVector.integers_awayAddVal (WittVector.awayAddVal_awayNatCastMap _)
    (WittVector.surjective_awayNatCastMap_frobenius_pow r) (by simp) _ (by simp)
    (valuation_det_eq_degree WittVector.integers_awayAddVal (ϖ := (p : 𝕎 K)) (by simp) g) hM).2

/-- **Every point of the superbasic locus has exactly one label.** A lattice `M` in `X_μ(b)` over a
perfect field has a unique extended semi-module for `μ` as its label in its degree. -/
theorem existsUnique_hasSuperbasicLabel (hM : HasRelativePosition
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) (fun i ↦ (μ i : ℤ)) M
      (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M)) :
    ∃! E : ExtendedSemiModule m h μ, HasSuperbasicLabel r M.degree E M :=
  let ⟨E, hE, huniq⟩ := existsUnique_φ_eq hM
  ⟨E, ⟨hM, rfl, hE⟩, fun E' hE' ↦ huniq E' hE'.φ_eq⟩

/-- A lattice has at most one label. -/
theorem HasSuperbasicLabel.eq {E' : ExtendedSemiModule m h μ} (hE : HasSuperbasicLabel r d E M)
    (hE' : HasSuperbasicLabel r d E' M) : E = E' :=
  ExtendedSemiModule.ext (hE.φ_eq.trans hE'.φ_eq.symm)

/-- The semi-module of the label of `M` is the set of leading indices of `M`, translated by the
degree. -/
theorem HasSuperbasicLabel.A_eq (hM : HasSuperbasicLabel r d E M) :
    E.A = -d +ᵥ leadingIndices (WittVector.awayAddVal p K)
      (M : Set (Fin h → Localization.Away (p : 𝕎 K))) := by
  ext a
  rw [← E.φ_ne_bot_iff, hM.φ_eq, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
    add_comm d, ne_eq, Submodule.superbasicPhi_eq_bot_iff (by simp)
      (WittVector.awayAddVal_awayNatCastMap _)
      (M.fg.bddBelow_leadingIndices_of_integers WittVector.integers_awayAddVal)
      (fun _ ↦ hM.superbasicFrobenius_mem), not_not, coe_toSubmodule]

/-- The set of leading indices of a lattice with a label is a normalized semi-module exactly when
the label is in degree `0`. -/
theorem HasSuperbasicLabel.isNormalizedSemiModule_leadingIndices_iff
    (hM : HasSuperbasicLabel r d E M) :
    IsNormalizedSemiModule m h (leadingIndices (WittVector.awayAddVal p K)
      (M : Set (Fin h → Localization.Away (p : 𝕎 K)))) ↔ d = 0 := by
  have hA : leadingIndices (WittVector.awayAddVal p K)
      (M : Set (Fin h → Localization.Away (p : 𝕎 K))) = d +ᵥ E.A := by simp [hM.A_eq]
  obtain ⟨c, hc⟩ := E.exists_Ici_subset
  rw [hA]
  refine ⟨fun hd ↦ (E.isNormalizedSemiModule.toIsSemiModule.existsUnique_isNormalizedSemiModule_vadd
    E.h_pos hc).unique hd ?_, ?_⟩
  · simpa using E.isNormalizedSemiModule
  · rintro rfl
    simpa using E.isNormalizedSemiModule

section HodgeType

variable {N : Submodule (AddValuation.toValuation (WittVector.awayAddVal p K)).integer
  (Fin h → Localization.Away (p : WittVector p K))}

/-- **Hodge types and relative positions.** A lattice over `W(K)` lies in `X_μ(b)` exactly when it
has Hodge type `μ` for `bσ`, as a lattice `N` over the integer subring of `W(K)[1/p]`. -/
theorem hasHodgeType_iff_hasRelativePosition
    (hN : (N : Set (Fin h → Localization.Away (p : 𝕎 K))) = M) :
    HasHodgeType (WittVector.awayAddVal p K) (superbasicFrobenius m
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
        (p : Localization.Away (p : 𝕎 K))) (p : Localization.Away (p : 𝕎 K)) μ N ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) (fun i ↦ (μ i : ℤ)) M
        (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M) := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) M
  obtain rfl : GeneralLinearGroup.coefficientLattice g = N := SetLike.coe_injective <|
    (GeneralLinearGroup.coe_smul_standard_eq_coefficientLattice_integer
      WittVector.integers_awayAddVal g).symm.trans hN.symm
  have hp : ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K))
      (p : 𝕎 K)).unit : Localization.Away (p : 𝕎 K)) = (p : Localization.Away (p : 𝕎 K)) := by
    simp
  rw [hasRelativePosition_wittFrobeniusTwist_smul_standard_iff, wittFrobeniusGL_def,
    wittSuperbasicElement_def]
  simp only [zpow_natCast]
  rw [← hp, ← mulVecSemilinear_superbasicElement,
    hasHodgeType_coefficientLattice_iff (WittVector.awayAddVal_awayNatCastMap _)
      (WittVector.surjective_awayNatCastMap_frobenius_pow r),
    WittVector.integers_awayAddVal.range_map_algebraMap_integer]

/-- **Labels in degree zero.** A lattice has label `E` in degree `0` exactly when, as a lattice `N`
over the integer subring of `W(K)[1/p]`, it has Hodge type `μ` for `bσ`, set of leading indices
`E.A` and Viehmann function `E.φ`. -/
theorem hasSuperbasicLabel_zero_iff
    (hN : (N : Set (Fin h → Localization.Away (p : 𝕎 K))) = M) :
    HasSuperbasicLabel r 0 E M ↔
      HasHodgeType (WittVector.awayAddVal p K) (superbasicFrobenius m
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
        (p : Localization.Away (p : 𝕎 K))) (p : Localization.Away (p : 𝕎 K)) μ N ∧
      leadingIndices (WittVector.awayAddVal p K)
        (N : Set (Fin h → Localization.Away (p : 𝕎 K))) = E.A ∧
      letI := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
      frobeniusDivisibility (WittVector.awayAddVal p K) m
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
        (p : Localization.Away (p : 𝕎 K)) N = E.φ := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  have hφ (hM : HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
      (fun i ↦ (μ i : ℤ)) M (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M)) :
      M.toSubmodule.superbasicPhi (WittVector.awayAddVal p K)
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) (p : 𝕎 K) m =
      frobeniusDivisibility (WittVector.awayAddVal p K) m
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
        (p : Localization.Away (p : 𝕎 K)) N := by
    rw [Submodule.superbasicPhi_eq_frobeniusDivisibility (by simp)
      (WittVector.awayAddVal_awayNatCastMap _)
      (M.fg.bddBelow_leadingIndices_of_integers WittVector.integers_awayAddVal)
      (fun _ ↦ superbasicFrobenius_mem_of_hasRelativePosition hM)
      ((coe_toSubmodule M).trans hN.symm),
      map_natCast]
  rw [hasHodgeType_iff_hasRelativePosition hN, hN]
  refine ⟨fun hM ↦ ⟨hM.hasRelativePosition, ?_, ?_⟩, fun ⟨hM, hA, hE⟩ ↦ ?_⟩
  · simpa using hM.A_eq.symm
  · simpa [← hφ hM.hasRelativePosition] using hM.φ_eq.symm
  -- The set of leading indices of `M` is normalized, and so `M` has degree `0`.
  obtain ⟨E', hE', -⟩ := existsUnique_hasSuperbasicLabel hM
  exact ⟨hM, hE'.isNormalizedSemiModule_leadingIndices_iff.mp (hA ▸ E.isNormalizedSemiModule),
    by simp [hφ hM, hE]⟩

end HodgeType

/-- **The label counts colengths.** Let `F` be the lattice of the vectors of leading index at least
`c`. If `M` has label `E` in degree `d`, the colength in `F` of `F ∩ bσ(M) ∩ p ^ n M` is the number
of integers `a ≥ c` with `φ(a - (m + d)) < n`, for `φ` the function of `E`. -/
theorem HasSuperbasicLabel.length_quotient_eq_encard (hM : HasSuperbasicLabel r d E M)
    (c : ℤ) (n : ℕ) :
    letI F : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin h → _) :=
      diagonal (fun i : Fin h ↦ -((i - c) / h)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
    Module.length (𝕎 K) (F.toSubmodule ⧸
      (⨅ i : Bool, (cond i (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M)
        (GeneralLinearGroup.scalar (Fin h) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit ^ (n : ℤ)) • M)).toSubmodule).comap
            F.toSubmodule.subtype) =
      ({a | E.φ (a - (m + d)) < (n : WithBot ℕ)} ∩ Set.Ici c).encard := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  have hφ (a : ℤ) : E.φ (a - (m + d)) = M.toSubmodule.superbasicPhi (WittVector.awayAddVal p K)
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) (p : 𝕎 K) m
        (a - m) := by
    simp only [hM.φ_eq]
    congr 1
    ring
  simp only [hφ]
  refine WittVector.integers_awayAddVal.length_quotient_eq_encard_superbasicPhi_lt
    (by simp) (WittVector.awayAddVal_awayNatCastMap _)
    (M.fg.bddBelow_leadingIndices_of_integers WittVector.integers_awayAddVal) n
    (fun x ↦ mem_diagonal_iff_le_leadingIndex WittVector.integers_awayAddVal (by simp) _ c) ?_
  rw [iInf_bool_eq, Submodule.coe_inf, Bool.cond_true, Bool.cond_false, coe_toSubmodule,
    coe_wittFrobeniusTwist_wittSuperbasicElement, toSubmodule_scalar_smul, coe_toSubmodule]

/-- **The shift preserves labels.** Translation by the superbasic element `b_n` raises the degree by
`n` and does not change the label. -/
@[simp]
theorem hasSuperbasicLabel_wittSuperbasicElement_smul_iff (n : ℕ) :
    HasSuperbasicLabel r (d + n) E (wittSuperbasicElement p h n K • M) ↔
      HasSuperbasicLabel r d E M := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  have htwist : wittFrobeniusTwist r (wittSuperbasicElement p h m K)
      (wittSuperbasicElement p h n K • M) = wittSuperbasicElement p h n K •
        wittFrobeniusTwist r (wittSuperbasicElement p h m K) M := by
    rw [wittFrobeniusTwist_smul, wittFrobeniusGL_wittSuperbasicElement, wittFrobeniusTwist_def,
      ← mul_smul, wittSuperbasicElement_def, wittSuperbasicElement_def, superbasicElement_mul_comm]
  have hone : WittVector.awayAddVal p K (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit = 1 := by simp
  have hdegree : (wittSuperbasicElement p h n K • M).degree = M.degree + n := by
    have hdet := valuation_det_eq_degree WittVector.integers_awayAddVal
      (ϖ := (p : 𝕎 K)) (by simp) (wittSuperbasicElement p h n K)
    rw [wittSuperbasicElement_def, valuation_det_superbasicElement, hone, nsmul_one,
      ← WithTop.coe_natCast, WithTop.coe_inj, ← wittSuperbasicElement_def] at hdet
    rw [degree_GL_smul (Submonoid.powers (p : 𝕎 K)), ← hdet, add_comm]
  have hφ (a : ℤ) := Submodule.superbasicPhi_add_of_coe_eq_image (m := m) (n := n)
    (M := M.toSubmodule) (M' := (wittSuperbasicElement p h n K • M).toSubmodule)
    (v := WittVector.awayAddVal p K) (ϖ := (p : 𝕎 K))
    (σ := Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) (by simp)
    (by simp) (by
      rw [toSubmodule_GL_smul, Submodule.map_coe, LinearMap.coe_restrictScalars,
        wittSuperbasicElement_def, mulVecLin_superbasicElement, IsUnit.unit_spec]) (a + d)
  simp only [add_assoc] at hφ
  refine ⟨fun hM ↦ ⟨?_, ?_, ?_⟩, fun hM ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [htwist, hasRelativePosition_smul_iff] using hM.hasRelativePosition
  · exact add_right_cancel (hdegree.symm.trans hM.degree_eq)
  · exact hM.φ_eq.trans (funext hφ)
  · simpa only [htwist, hasRelativePosition_smul_iff] using hM.hasRelativePosition
  · rw [hdegree, hM.degree_eq]
  · exact hM.φ_eq.trans (funext hφ).symm

end Point

/-! ### The strata of a family -/

variable (r d E) in
/-- **The stratum of a family of lattices.** For a lattice `Λ` over `W(A)`, the set of points of
`Spec A` at which `Λ` has label `E` in degree `d`: those over which some perfect field `K` has this
property for the base change of `Λ` to `W(K)`. For `A` reduced with `p = 0` every perfect field over
the point can be used
(`TauCeti.ADLV.comap_bot_mem_superbasicStratumSet_iff`). -/
def superbasicStratumSet {A : Type u} [CommRing A]
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (Fin h → Localization.Away (p : 𝕎 A))) : Set (PrimeSpectrum A) :=
  {x | ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (φ : A →+* K),
    PrimeSpectrum.comap φ ⊥ = x ∧
      HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ))}

/-- A point of `Spec A` lies in the stratum exactly when some perfect field over it has the
label. -/
theorem mem_superbasicStratumSet_iff {A : Type u} [CommRing A]
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (Fin h → Localization.Away (p : 𝕎 A))} {x : PrimeSpectrum A} :
    x ∈ superbasicStratumSet r d E Λ ↔
      ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (φ : A →+* K),
        PrimeSpectrum.comap φ ⊥ = x ∧
          HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- **The shift preserves the strata.** Translation of a family by the superbasic element `b_n`
moves the stratum of `E` in degree `d` to degree `d + n`. -/
@[simp]
theorem superbasicStratumSet_wittSuperbasicElement_smul {A : Type u} [CommRing A] (n : ℕ)
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (Fin h → Localization.Away (p : 𝕎 A))) :
    superbasicStratumSet r (d + n) E (wittSuperbasicElement p h n A • Λ) =
      superbasicStratumSet r d E Λ := by
  ext x
  simp only [mem_superbasicStratumSet_iff, awayNatCastBaseChange_GL_smul, map_wittSuperbasicElement,
    hasSuperbasicLabel_wittSuperbasicElement_smul_iff]

section Family

variable {A : (isReducedFpAlgebra.{u} p).FullSubcategory}

/-- For a lattice with a label, the condition that the label takes values less than `n` at `k`
integers in a given half-line is locally closed. -/
private theorem exists_isLocallyClosed_encard_eq_iff (r : ℕ) (Λ : (wittLatticeFunctor p h).obj A)
    (c : ℤ) (n k : ℕ) :
    ∃ W : Set (PrimeSpectrum A.obj), IsLocallyClosed W ∧
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K) (d : ℤ)
        (E : ExtendedSemiModule m h μ),
        HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ)) →
          (PrimeSpectrum.comap φ ⊥ ∈ W ↔
            ({a | E.φ (a - (m + d)) < (n : WithBot ℕ)} ∩ Set.Ici c).encard = k) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A.obj))
    (p : 𝕎 A.obj)
  obtain ⟨W, hW, hWl⟩ := exists_isLocallyClosed_length_quotient_iInf_eq_iff (A := A)
    (diagonal (fun i : Fin h ↦ -((i - c) / h)) hu)
    (fun i : Bool ↦ cond i (wittFrobeniusTwist r (wittSuperbasicElement p h m A.obj) Λ)
      (GeneralLinearGroup.scalar (Fin h) (hu.unit ^ (n : ℤ)) • Λ)) k
  refine ⟨W, hW, fun K _ _ _ φ d E hE ↦ ?_⟩
  have huK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hfam (i : Bool) : ((cond i (wittFrobeniusTwist r (wittSuperbasicElement p h m A.obj) Λ)
      (GeneralLinearGroup.scalar (Fin h) (hu.unit ^ (n : ℤ)) • Λ)).awayNatCastBaseChange
        (WittVector.map φ)) = cond i (wittFrobeniusTwist r (wittSuperbasicElement p h m K)
          (Λ.awayNatCastBaseChange (WittVector.map φ)))
            (GeneralLinearGroup.scalar (Fin h) (huK.unit ^ (n : ℤ)) •
              Λ.awayNatCastBaseChange (WittVector.map φ)) := by
    cases i
    · exact awayNatCastBaseChange_scalar_smul _ _ hu huK Λ
    · exact awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement φ Λ
  rw [hWl, ← hE.length_quotient_eq_encard, awayNatCastBaseChange_diagonal _ _ hu huK,
    iInf_congr fun i ↦ congrArg toSubmodule (hfam i)]

/-- **Having a given label is a locally closed condition.** -/
private theorem exists_isLocallyClosed_hasSuperbasicLabel_iff (r : ℕ) (d : ℤ)
    (E : ExtendedSemiModule m h μ) (Λ : (wittLatticeFunctor p h).obj A) :
    ∃ Z : Set (PrimeSpectrum A.obj), IsLocallyClosed Z ∧
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        PrimeSpectrum.comap φ ⊥ ∈ Z ↔
          HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ)) := by
  obtain ⟨Z, hZ, hZr⟩ := exists_isLocallyClosed_hasRelativePosition_iff (fun i ↦ (μ i : ℤ)) Λ
    (wittFrobeniusTwist r (wittSuperbasicElement p h m A.obj) Λ)
  -- Finitely many counts of integers determine `E` among all labels, and the condition that such a
  -- count is the one of `E` is locally closed.
  obtain ⟨I, hI, hIE⟩ := E.exists_finite_forall_encard_eq_imp_eq (m + d)
  have := hI.to_subtype
  choose k hk using fun i : I ↦ ENat.ne_top_iff_exists.mp
    (Set.encard_ne_top_iff.mpr (E.finite_setOf_φ_sub_lt_inter_Ici (m + d) i.val.1 i.val.2))
  choose W hW hWl using fun i : I ↦
    exists_isLocallyClosed_encard_eq_iff (m := m) (μ := μ) r Λ i.val.1 i.val.2 (k i)
  refine ⟨Z ∩ {x | wittDegree Λ x = d} ∩ ⋂ i, W i, (hZ.inter
    ((wittDegree Λ).isLocallyConstant.isOpen_fiber d).isLocallyClosed).inter
      (isLocallyClosed_iInter_of_finite hW), fun K _ _ _ φ ↦ ?_⟩
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_iInter, hZr,
    awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement, Set.mem_ofPred_eq,
    wittDegree_comap_bot]
  refine ⟨fun ⟨⟨hrel, hdeg⟩, hcount⟩ ↦ ?_, fun hE ↦
    ⟨⟨hE.hasRelativePosition, hE.degree_eq⟩, fun i ↦ (hWl i φ d E hE).mpr (hk i).symm⟩⟩
  obtain ⟨E₀, hE₀, -⟩ := existsUnique_hasSuperbasicLabel hrel
  rw [hdeg] at hE₀
  exact hIE E₀ (fun i hi ↦ ((hWl ⟨i, hi⟩ φ d E₀ hE₀).mp (hcount ⟨i, hi⟩)).trans (hk ⟨i, hi⟩)) ▸ hE₀

variable {Λ : (wittLatticeFunctor p h).obj A}

/-- The point of `Spec A` defined by a map from `A` to a perfect field `K` lies in the stratum of
`E` in degree `d` exactly when the base change of `Λ` to `W(K)` has this label. -/
theorem comap_bot_mem_superbasicStratumSet_iff {K : Type u} [Field K] [CharP K p]
    [PerfectRing K p] (φ : A.obj →+* K) :
    PrimeSpectrum.comap φ ⊥ ∈ superbasicStratumSet r d E Λ ↔
      HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ)) := by
  obtain ⟨Z, -, hZ⟩ := exists_isLocallyClosed_hasSuperbasicLabel_iff r d E Λ
  rw [mem_superbasicStratumSet_iff]
  refine ⟨fun ⟨K', _, _, _, φ', he, hφ'⟩ ↦ ?_, fun h ↦ ⟨K, _, _, _, φ, rfl, h⟩⟩
  rwa [← hZ, ← he, hZ]

/-- **The strata commute with base change.** The stratum of the base change of `Λ` along
`f : A → A'` is the preimage of the stratum of `Λ` under `Spec A' → Spec A`. -/
@[simp]
theorem superbasicStratumSet_awayNatCastBaseChange {A' : (isReducedFpAlgebra.{u} p).FullSubcategory}
    (f : A.obj →+* A'.obj) :
    superbasicStratumSet r d E (Λ.awayNatCastBaseChange (WittVector.map f)) =
      PrimeSpectrum.comap f ⁻¹' superbasicStratumSet r d E Λ := by
  ext x
  obtain ⟨K, _, _, _, φ, rfl⟩ := x.exists_ringHom_perfectField_comap_bot_eq
    (isReducedFpAlgebra_iff.mp A'.property).2
  rw [Set.mem_preimage, ← PrimeSpectrum.comap_comp_apply, comap_bot_mem_superbasicStratumSet_iff,
    comap_bot_mem_superbasicStratumSet_iff, WittVector.map_comp, awayNatCastBaseChange_comp]

/-- **The strata are locally closed.** -/
theorem isLocallyClosed_superbasicStratumSet : IsLocallyClosed (superbasicStratumSet r d E Λ) := by
  obtain ⟨Z, hZ, hZl⟩ := exists_isLocallyClosed_hasSuperbasicLabel_iff r d E Λ
  convert hZ using 1
  ext x
  obtain ⟨K, _, _, _, φ, rfl⟩ := x.exists_ringHom_perfectField_comap_bot_eq
    (isReducedFpAlgebra_iff.mp A.property).2
  rw [comap_bot_mem_superbasicStratumSet_iff, hZl]

/-- **The strata are disjoint**: those of different extended semi-modules or of different degrees do
not meet. -/
theorem pairwise_disjoint_superbasicStratumSet :
    Pairwise (Function.onFun Disjoint fun e : ℤ × ExtendedSemiModule m h μ ↦
      superbasicStratumSet r e.1 e.2 Λ) := by
  rintro ⟨d, E⟩ ⟨d', E'⟩ hne
  refine Set.disjoint_left.mpr fun x hx hx' ↦ hne ?_
  obtain ⟨K, _, _, _, φ, rfl, hE⟩ := mem_superbasicStratumSet_iff.mp hx
  have hE' := (comap_bot_mem_superbasicStratumSet_iff φ).mp hx'
  obtain rfl : d = d' := hE.degree_eq.symm.trans hE'.degree_eq
  exact Prod.ext rfl (hE.eq hE')

/-- **The strata cover the determinant components.** If `Λ` is a family of lattices in `X_μ(b)`,
the strata of the extended semi-modules for `μ` in degree `d` cover the open and closed set of
points at which `Λ` has degree `d`. For `m` coprime to `h` there are finitely many of them
(`TauCeti.finite_extendedSemiModule`). -/
theorem iUnion_superbasicStratumSet (hΛ : HasWittRelativePosition (fun i ↦ (μ i : ℤ)) Λ
      (wittFrobeniusTwist r (wittSuperbasicElement p h m A.obj) Λ)) :
    ⋃ E : ExtendedSemiModule m h μ, superbasicStratumSet r d E Λ = {x | wittDegree Λ x = d} := by
  ext x
  obtain ⟨K, _, _, _, φ, rfl⟩ := x.exists_ringHom_perfectField_comap_bot_eq
    (isReducedFpAlgebra_iff.mp A.property).2
  simp only [Set.mem_iUnion, comap_bot_mem_superbasicStratumSet_iff, Set.mem_ofPred_eq,
    wittDegree_comap_bot]
  refine ⟨fun ⟨E, hE⟩ ↦ hE.degree_eq, ?_⟩
  rintro rfl
  have hφ := hasWittRelativePosition_iff.mp hΛ φ
  rw [awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement] at hφ
  exact (existsUnique_hasSuperbasicLabel hφ).exists

end Family

/-! ### The strata as subfunctors -/

variable {k : Type v} [CommRing k]
  {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

variable (r d E k) in
/-- **The superbasic stratum** of the extended semi-module `E` in degree `d`: the lattices over a
perfect `k`-algebra whose base change to every perfect field has label `E` in degree `d`. -/
noncomputable def superbasicStratum :
    Subfunctor (perfectAlgebraWittLatticeFunctor.{v, w} p h k) where
  obj S := {Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
    (Fin h → Localization.Away (p : 𝕎 S.obj)) |
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ))}
  map {S T} f Λ hΛ K _ _ _ φ := by
    rw [perfectAlgebraWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp,
      ← WittVector.map_comp]
    exact hΛ _

/-- A lattice lies in the stratum exactly when its base change to every perfect field has the
label. -/
@[simp]
theorem mem_superbasicStratum {Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
    (Fin h → Localization.Away (p : 𝕎 S.obj))} :
    Λ ∈ (superbasicStratum r d E k).obj S ↔
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        HasSuperbasicLabel r d E (Λ.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- The strata lie in the spherical locus `X_μ(b)`. -/
theorem superbasicStratum_le_wittSphericalLocus : superbasicStratum r d E k ≤
    wittSphericalLocus.{w, v} r (wittSuperbasicElement p h m k) (fun i ↦ (μ i : ℤ)) := by
  intro S (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
    (Fin h → Localization.Away (p : 𝕎 S.obj))) hΛ
  rw [mem_superbasicStratum] at hΛ
  rw [mem_wittSphericalLocus, wittMapGL_wittSuperbasicElement, hasWittRelativePosition_iff]
  intro K _ _ _ φ
  rw [awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement]
  exact (hΛ φ).hasRelativePosition

/-- **The stratum is the locus of a locally closed set.** For a lattice `Λ` over `S`, the base
change of `Λ` along `f : S → T` lies in the stratum of `E` in degree `d` exactly when the map
`Spec T → Spec S` takes values in the locally closed set
`TauCeti.ADLV.superbasicStratumSet r d E Λ`. -/
theorem map_mem_superbasicStratum_iff (f : S ⟶ T)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin h → Localization.Away (p : 𝕎 S.obj))) :
    (perfectAlgebraWittLatticeFunctor p h k).map f Λ ∈ (superbasicStratum r d E k).obj T ↔
      Set.range (PrimeSpectrum.comap (f.hom.hom : S.obj →+* T.obj)) ⊆
        superbasicStratumSet r d E Λ := by
  let A (S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory) :
      (isReducedFpAlgebra.{w} p).FullSubcategory :=
    ⟨CommRingCat.of S.obj, isReducedFpAlgebra_iff.mpr ⟨inferInstance, S.property.natCast_eq_zero⟩⟩
  rw [mem_superbasicStratum, perfectAlgebraWittLatticeFunctor_map_apply, ← Set.preimage_eq_univ_iff,
    ← superbasicStratumSet_awayNatCastBaseChange (A := A S) (A' := A T), Set.eq_univ_iff_forall]
  refine ⟨fun h x ↦ ?_, fun h K _ _ _ φ ↦
    (comap_bot_mem_superbasicStratumSet_iff (A := A T) φ).mp (h _)⟩
  obtain ⟨K, _, _, _, φ, rfl⟩ :=
    x.exists_ringHom_perfectField_comap_bot_eq T.property.natCast_eq_zero
  exact (comap_bot_mem_superbasicStratumSet_iff (A := A T) φ).mpr (h φ)

/-- **The points of the stratum over a perfect field** `K` are the lattices over `W(K)` with label
`E` in degree `d`. -/
theorem mem_superbasicStratum_field_iff {K : Type w} [Field K] [CharP K p]
    [PerfectRing K p] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin h → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (superbasicStratum r d E k).obj ⟨CommAlgCat.of k K, hK⟩ ↔ HasSuperbasicLabel r d E Λ := by
  let A : (isReducedFpAlgebra.{w} p).FullSubcategory :=
    ⟨CommRingCat.of K, isReducedFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero K p⟩⟩
  have hid : Λ.awayNatCastBaseChange (WittVector.map (RingHom.id K)) = Λ := by
    rw [WittVector.map_id, awayNatCastBaseChange_id]
  rw [mem_superbasicStratum]
  refine ⟨fun h ↦ hid ▸ h (RingHom.id K), fun h K' _ _ _ φ ↦ ?_⟩
  refine (comap_bot_mem_superbasicStratumSet_iff (A := A) φ).mp ?_
  rw [Subsingleton.elim (PrimeSpectrum.comap φ ⊥) (PrimeSpectrum.comap (RingHom.id K) ⊥)]
  exact (comap_bot_mem_superbasicStratumSet_iff (A := A) (RingHom.id K)).mpr (hid.symm ▸ h)

/-- **The shift identifies the strata of successive determinant components.** Translation by the
superbasic element `b_n`, which commutes with `b` and is fixed by the Frobenius, carries the
stratum of `E` in degree `d` onto the stratum of `E` in degree `d + n`. This is a `simp↓` lemma so
that it fires before `simp` unfolds the functor in the type of the membership. -/
@[simp↓]
theorem wittSuperbasicElement_smul_mem_superbasicStratum_iff (n : ℕ)
    {Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin h → Localization.Away (p : 𝕎 S.obj))} :
    wittSuperbasicElement p h n S.obj • Λ ∈ (superbasicStratum r (d + n) E k).obj S ↔
      Λ ∈ (superbasicStratum r d E k).obj S := by
  simp only [mem_superbasicStratum, awayNatCastBaseChange_GL_smul, map_wittSuperbasicElement,
    hasSuperbasicLabel_wittSuperbasicElement_smul_iff]

/-! ### Points of the superbasic locus and central shift -/

section Shift

variable {k : Type v} [CommRing k] {ν : Fin h → ℤ}

/-- Every point of `X_μ(b)` over a perfect field lies in a stratum in its own degree. -/
theorem exists_mem_superbasicStratum_degree {K : Type w} [Field K]
    [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin h → Localization.Away (p : 𝕎 K))}
    (hΛ : Λ ∈ (wittSphericalLocus r (wittSuperbasicElement p h m k) (fun i ↦ (μ i : ℤ))).obj
      ⟨CommAlgCat.of k K, hK⟩) :
    ∃ E : ExtendedSemiModule m h μ,
      Λ ∈ (superbasicStratum r Λ.degree E k).obj ⟨CommAlgCat.of k K, hK⟩ := by
  have : CharP K p := hK.charP_of_nontrivial
  have : PerfectRing K p := hK.perfectRing
  rw [mem_wittSphericalLocus_field_iff, wittMapGL_wittSuperbasicElement] at hΛ
  exact (existsUnique_hasSuperbasicLabel hΛ).exists.imp fun _ ↦ mem_superbasicStratum_field_iff.2

/-- A point of `X_{≤ν}(b)` over a perfect field, for the superbasic element `b` of slope `m / h`,
forces `∑ i, ν i = m`. -/
theorem sum_eq_of_mem_wittBoundedSphericalLocus_wittSuperbasicElement {K : Type w} [Field K]
    [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin h → Localization.Away (p : 𝕎 K))}
    (hΛ : Λ ∈ (wittBoundedSphericalLocus r (wittSuperbasicElement p h m k) ν).obj
      ⟨CommAlgCat.of k K, hK⟩) : ∑ i, ν i = m := by
  have : CharP K p := hK.charP_of_nontrivial
  have : PerfectRing K p := hK.perfectRing
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  -- Compare the valuations of the two sides of `det b = u p ^ (∑ i, ν i)`, for a unit `u`.
  obtain ⟨u, hu⟩ := exists_det_wittMapGL_eq_of_mem_wittBoundedSphericalLocus hΛ
  rw [wittMapGL_wittSuperbasicElement, wittSuperbasicElement_def, Units.ext_iff,
    GeneralLinearGroup.val_det_apply] at hu
  have hp := WittVector.awayAddVal_natCast_p (p := p) (k := K)
  have hv : WittVector.awayAddVal p K (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) u) = 0 :=
    WittVector.integers_awayAddVal.one_of_isUnit u.isUnit
  have hval := congrArg (WittVector.awayAddVal p K) hu
  simp only [valuation_det_superbasicElement, IsUnit.unit_spec, map_natCast, hp, nsmul_one,
    Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val,
    AddValuation.map_mul, hv, AddValuation.map_zpow_of_map_eq_one hp, zero_add] at hval
  exact_mod_cast hval.symm

/-- Replacing the slope `m / h` by `m / h + n` and `ν` by `ν + (n, …, n)` does not change the locus
`X_ν(b)` of the superbasic element. -/
theorem wittSphericalLocus_wittSuperbasicElement_add_mul (n : ℕ) :
    wittSphericalLocus.{w, v} r (wittSuperbasicElement p h (m + n * h) k) (fun i ↦ ν i + n) =
      wittSphericalLocus r (wittSuperbasicElement p h m k) ν := by
  rw [wittSuperbasicElement_add_mul, wittSphericalLocus_scalar_mul]

/-- Replacing the slope `m / h` by `m / h + n` and `ν` by `ν + (n, …, n)` does not change the locus
`X_{≤ν}(b)` of the superbasic element. -/
theorem wittBoundedSphericalLocus_wittSuperbasicElement_add_mul (n : ℕ) :
    wittBoundedSphericalLocus.{w, v} r (wittSuperbasicElement p h (m + n * h) k)
        (fun i ↦ ν i + n) = wittBoundedSphericalLocus r (wittSuperbasicElement p h m k) ν := by
  rw [wittSuperbasicElement_add_mul, wittBoundedSphericalLocus_scalar_mul]

end Shift

end TauCeti.ADLV
