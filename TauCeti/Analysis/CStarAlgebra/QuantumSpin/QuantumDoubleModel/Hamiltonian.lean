/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.GroundProjector
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Star.Basic
import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Commuting Hamiltonian and integer spectrum of the quantum double model

Building on the ground projector of `QuantumDoubleModel.GroundProjector`, this file defines
Kitaev's commuting Hamiltonian `H = ∑_v (1 - A(v)) + ∑_p (1 - B(p))` and the joint
excitation-sector projectors `sectorProj`.

For a finite group `G`, finite vertex set `V`, finite edge set `E` with endpoints `src, tgt`, and
a finite face set `F` with closed oriented boundary words `bdry : F → List (E × Bool)`, `H` is
Hermitian and positive semidefinite, and its kernel coincides with the range of `groundProj`
(`ker_hamiltonian_eq_range_groundProj`, `ker_hamiltonian_ne_bot`).

For each pair of excitation subsets `(S_V, S_F)`, `sectorProj` is the product of `1 - A(v)` on
`S_V`, `A(v)` off `S_V`, `1 - B(p)` on `S_F`, and `B(p)` off `S_F`. These form a complete
orthogonal family of star projections (`completeOrthogonalIdempotents_sectorProj`,
`isStarProjection_sectorProj`) on whose ranges `H` acts by the scalar `#S_V + #S_F`, yielding the
exact integer spectrum via `CompleteOrthogonalIdempotents.spectrum_sum_smul`
(`spectrum_real_hamiltonian`). Consequently, `spectrum ℝ H ⊆ ℕ`, `0 ∈ spec H`, every nonzero
eigenvalue is at least `1` (`spectral_gap_hamiltonian`), and `H - (1 - groundProj)` is positive
semidefinite.

The file closes with two small witnesses on `Multiplicative (ZMod 2)` in this abstract
boundary-word framework: a single-loop one-plaquette model with `1` in its spectrum and an
edgeless, faceless single-vertex model with spectrum `{0}`, showing that `1` need not be attained
on every abstract boundary-word model.

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4,
  formula (14); arXiv:quant-ph/9707021v1.
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TauCeti.QuantumDoubleModel

section CommutingProjectionSectors

variable {R ι : Type*} [Ring R] [DecidableEq ι]

private def projFactor (P : ι → R) (S : Finset ι) (i : ι) : R :=
  if i ∈ S then 1 - P i else P i

private theorem commute_projFactor_left {x : R} {P : ι → R} (S : Finset ι) {i : ι}
    (hx : Commute x (P i)) : Commute x (projFactor P S i) := by
  unfold projFactor
  split_ifs
  · exact (Commute.one_right x).sub_right hx
  · exact hx

private theorem commute_projFactor {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j))
    (S₁ S₂ : Finset ι) (i j : ι) : Commute (projFactor P S₁ i) (projFactor P S₂ j) := by
  have h : Commute (P i) (projFactor P S₂ j) := commute_projFactor_left S₂ (hcomm i j)
  by_cases hi : i ∈ S₁
  · simpa [projFactor, hi] using (Commute.one_left _).sub_left h
  · simpa [projFactor, hi] using h

private def projSectorOn (P : ι → R) (hcomm : ∀ i j, Commute (P i) (P j))
    (t S : Finset ι) : R :=
  t.noncommProd (projFactor P S) fun _ _ _ _ _ => commute_projFactor hcomm S S _ _

private theorem projSectorOn_empty {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j))
    (S : Finset ι) : projSectorOn P hcomm ∅ S = 1 :=
  Finset.noncommProd_empty _ _

private theorem projSectorOn_insert {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j))
    {a : ι} {t : Finset ι} (ha : a ∉ t) (S : Finset ι) :
    projSectorOn P hcomm (insert a t) S =
      projFactor P S a * projSectorOn P hcomm t S := by
  unfold projSectorOn
  rw [← Finset.cons_eq_insert a t ha]
  exact Finset.noncommProd_cons t a _ ha _

private theorem projSectorOn_insert_set {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j))
    {a : ι} {t : Finset ι} (ha : a ∉ t) (S : Finset ι) :
    projSectorOn P hcomm t (insert a S) = projSectorOn P hcomm t S :=
  Finset.noncommProd_congr rfl (fun i hi => by
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    simp [projFactor, hne]) _

private theorem projFactor_mul_projFactor {P : ι → R} (hidem : ∀ i, IsIdempotentElem (P i))
    (S₁ S₂ : Finset ι) (i : ι) :
    projFactor P S₁ i * projFactor P S₂ i =
      if i ∈ S₁ ↔ i ∈ S₂ then projFactor P S₁ i else 0 := by
  unfold projFactor
  have hP := hidem i
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
    simp [h1, h2, hP.eq, hP.one_sub.eq, hP.mul_one_sub_self, hP.one_sub_mul_self]

private theorem projSectorOn_mul_projSectorOn {P : ι → R}
    (hcomm : ∀ i j, Commute (P i) (P j)) (hidem : ∀ i, IsIdempotentElem (P i))
    (t S₁ S₂ : Finset ι) :
    projSectorOn P hcomm t S₁ * projSectorOn P hcomm t S₂ =
      if ∀ i ∈ t, i ∈ S₁ ↔ i ∈ S₂ then projSectorOn P hcomm t S₁ else 0 := by
  induction t using Finset.cons_induction with
  | empty =>
    simp [projSectorOn_empty]
  | cons a t ha ih =>
    rw [Finset.cons_eq_insert, projSectorOn_insert hcomm ha, projSectorOn_insert hcomm ha]
    have hmid : projSectorOn P hcomm t S₁ * projFactor P S₂ a =
        projFactor P S₂ a * projSectorOn P hcomm t S₁ :=
      (Finset.noncommProd_commute _ _ _ _ fun i _ =>
        commute_projFactor hcomm S₂ S₁ a i).symm.eq
    rw [mul_assoc, ← mul_assoc (projSectorOn P hcomm t S₁), hmid, mul_assoc,
      ← mul_assoc (projFactor P S₁ a), ih, projFactor_mul_projFactor hidem]
    by_cases h1 : a ∈ S₁ ↔ a ∈ S₂ <;> by_cases h2 : ∀ i ∈ t, i ∈ S₁ ↔ i ∈ S₂ <;>
      simp [h1, h2]

private theorem sum_projSectorOn {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j)) (t : Finset ι) :
    ∑ S ∈ t.powerset, projSectorOn P hcomm t S = 1 := by
  induction t using Finset.cons_induction with
  | empty =>
    rw [Finset.powerset_empty, Finset.sum_singleton]
    exact Finset.noncommProd_empty _ _
  | cons a t ha ih =>
    rw [Finset.cons_eq_insert, Finset.sum_powerset_insert ha]
    have h0 : ∑ S ∈ t.powerset, projSectorOn P hcomm (insert a t) S = P a := by
      calc ∑ S ∈ t.powerset, projSectorOn P hcomm (insert a t) S
          = ∑ S ∈ t.powerset, P a * projSectorOn P hcomm t S :=
            Finset.sum_congr rfl fun S hS => by
              have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
              simp [projSectorOn_insert hcomm ha, projFactor, haS]
        _ = P a * ∑ S ∈ t.powerset, projSectorOn P hcomm t S := (Finset.mul_sum _ _ _).symm
        _ = P a := by rw [ih, mul_one]
    have h1 : ∑ S ∈ t.powerset, projSectorOn P hcomm (insert a t) (insert a S) = 1 - P a := by
      calc ∑ S ∈ t.powerset, projSectorOn P hcomm (insert a t) (insert a S)
          = ∑ S ∈ t.powerset, (1 - P a) * projSectorOn P hcomm t S :=
            Finset.sum_congr rfl fun S _ => by
              simp [projSectorOn_insert hcomm ha, projSectorOn_insert_set hcomm ha, projFactor]
        _ = (1 - P a) * ∑ S ∈ t.powerset, projSectorOn P hcomm t S := (Finset.mul_sum _ _ _).symm
        _ = 1 - P a := by rw [ih, mul_one]
    rw [h0, h1, add_sub_cancel]

private theorem star_projSectorOn [StarRing R] {P : ι → R}
    (hcomm : ∀ i j, Commute (P i) (P j)) (hstar : ∀ i, IsStarProjection (P i))
    (t S : Finset ι) :
    star (projSectorOn P hcomm t S) = projSectorOn P hcomm t S := by
  induction t using Finset.cons_induction with
  | empty =>
    simp [projSectorOn_empty]
  | cons a t ha ih =>
    have hfa : star (projFactor P S a) = projFactor P S a := by
      unfold projFactor
      split_ifs
      · exact (hstar a).one_sub.isSelfAdjoint.star_eq
      · exact (hstar a).isSelfAdjoint.star_eq
    rw [Finset.cons_eq_insert, projSectorOn_insert hcomm ha, star_mul, ih, hfa]
    exact (Finset.noncommProd_commute _ _ _ _ fun i _ =>
      commute_projFactor hcomm S S a i).symm.eq

variable [Fintype ι]

private def projSector (P : ι → R) (hcomm : ∀ i j, Commute (P i) (P j)) (S : Finset ι) : R :=
  projSectorOn P hcomm Finset.univ S

private theorem sum_projSector {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j)) :
    ∑ S : Finset ι, projSector P hcomm S = 1 := by
  simpa [projSector, Finset.powerset_univ] using sum_projSectorOn hcomm Finset.univ

private theorem completeOrthogonalIdempotents_projSector {P : ι → R}
    (hcomm : ∀ i j, Commute (P i) (P j)) (hidem : ∀ i, IsIdempotentElem (P i)) :
    CompleteOrthogonalIdempotents (projSector P hcomm) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.2
    ⟨fun S₁ S₂ hne => by
       have h := projSectorOn_mul_projSectorOn hcomm hidem Finset.univ S₁ S₂
       have hnot : ¬∀ i, i ∈ S₁ ↔ i ∈ S₂ := fun hall => hne (Finset.ext hall)
       simpa [projSector, hnot] using h,
     sum_projSector hcomm⟩

private theorem commute_projSector_right {x : R} {P : ι → R}
    (hcomm : ∀ i j, Commute (P i) (P j)) (S : Finset ι) (hx : ∀ i, Commute x (P i)) :
    Commute x (projSector P hcomm S) :=
  Finset.noncommProd_commute _ _ (fun _ _ _ _ _ => commute_projFactor hcomm S S _ _) x
    fun i _ => commute_projFactor_left S (hx i)

private theorem isStarProjection_projSector [StarRing R] {P : ι → R}
    (hcomm : ∀ i j, Commute (P i) (P j)) (hstar : ∀ i, IsStarProjection (P i)) (S : Finset ι) :
    IsStarProjection (projSector P hcomm S) :=
  ⟨(completeOrthogonalIdempotents_projSector hcomm fun i => (hstar i).isIdempotentElem).idem S,
    star_projSectorOn hcomm hstar Finset.univ S⟩

private theorem one_sub_mul_projSector {P : ι → R} (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, IsIdempotentElem (P i)) (S : Finset ι) (i : ι) :
    (1 - P i) * projSector P hcomm S = if i ∈ S then projSector P hcomm S else 0 := by
  have hsplit : projSector P hcomm S =
      projFactor P S i *
        (Finset.univ.erase i).noncommProd (projFactor P S)
          (fun _ _ _ _ _ => commute_projFactor hcomm S S _ _) :=
    (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) (projFactor P S)
      (fun _ _ _ _ _ => commute_projFactor hcomm S S _ _)).symm
  rw [hsplit, ← mul_assoc]
  have hP := hidem i
  unfold projFactor
  by_cases hi : i ∈ S
  · simp [hi, hP.one_sub.eq]
  · simp [hi, hP.one_sub_mul_self]

end CommutingProjectionSectors

variable {V E F G : Type*}

section HamiltonianAndSpectrum

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype F] [Group G] [Fintype G] [DecidableEq G]

variable (G) in
/-- Kitaev's quantum-double Hamiltonian `H = ∑_v (1 - A(v)) + ∑_p (1 - B(p))`. -/
noncomputable def hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    Matrix (E → G) (E → G) ℂ :=
  ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj (bdry p))

theorem hamiltonian_def (src tgt : E → V) (bdry : F → List (E × Bool)) :
    hamiltonian G src tgt bdry =
      ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj (bdry p)) :=
  (rfl)

theorem isHermitian_hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    (hamiltonian G src tgt bdry).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, hamiltonian_def, IsSelfAdjoint, star_add, star_sum, star_sum]
  congr 1
  · exact Finset.sum_congr rfl fun v _ =>
      (isStarProjection_vertexProj src tgt v).one_sub.isSelfAdjoint.star_eq
  · exact Finset.sum_congr rfl fun p _ =>
      (isStarProjection_faceProj (bdry p)).one_sub.isSelfAdjoint.star_eq

theorem posSemidef_hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    (hamiltonian G src tgt bdry).PosSemidef := by
  rw [hamiltonian_def]
  refine (posSemidef_sum _ fun v _ => ?_).add (posSemidef_sum _ fun p _ => ?_)
  · exact (isStarProjection_vertexProj src tgt v).one_sub.nonneg.posSemidef
  · exact (isStarProjection_faceProj (bdry p)).one_sub.nonneg.posSemidef

theorem commute_vertexProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (v : V) :
    Commute (vertexProj G src tgt v) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun w _ =>
      (Commute.one_right _).sub_right (commute_vertexProj src tgt v w)
  · exact Commute.sum_right _ _ _ fun p _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p))

theorem commute_faceProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (p : F) :
    Commute (faceProj (G := G) (bdry p)) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun v _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p)).symm
  · exact Commute.sum_right _ _ _ fun q _ =>
      (Commute.one_right _).sub_right (commute_faceProj (bdry p) (bdry q))

theorem commute_groundProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    Commute (groundProj G src tgt bdry) (hamiltonian G src tgt bdry) := by
  rw [groundProj_eq_noncommProd]
  refine Commute.mul_left ?_ ?_
  · exact (Finset.noncommProd_commute _ _ _ _ fun v _ =>
      (commute_vertexProj_hamiltonian src tgt hbdry v).symm).symm
  · exact (Finset.noncommProd_commute _ _ _ _ fun p _ =>
      (commute_faceProj_hamiltonian src tgt hbdry p).symm).symm

theorem hamiltonian_mul_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    hamiltonian G src tgt bdry * groundProj G src tgt bdry = 0 := by
  rw [hamiltonian_def, Matrix.add_mul, Finset.sum_mul, Finset.sum_mul]
  have hv (v : V) : (1 - vertexProj G src tgt v) * groundProj G src tgt bdry = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, vertexProj_mul_groundProj, sub_self]
  have hf (p : F) : (1 - faceProj (G := G) (bdry p)) * groundProj G src tgt bdry = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, faceProj_mul_groundProj src tgt hbdry p, sub_self]
  simp [hv, hf]

/-- A vector is annihilated by `hamiltonian` iff it is fixed by every `A(v)` and every `B(p)`. -/
theorem hamiltonian_mulVec_eq_zero_iff (src tgt : E → V) (bdry : F → List (E × Bool))
    (ψ : (E → G) → ℂ) :
    hamiltonian G src tgt bdry *ᵥ ψ = 0 ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = ψ) ∧
      (∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ = ψ) := by
  constructor
  · intro h
    have hsum :
        (∑ v : V, star ψ ⬝ᵥ ((1 - vertexProj G src tgt v) *ᵥ ψ)) +
          (∑ p : F, star ψ ⬝ᵥ ((1 - faceProj (G := G) (bdry p)) *ᵥ ψ)) = 0 := by
      have h0 : star ψ ⬝ᵥ (hamiltonian G src tgt bdry *ᵥ ψ) = 0 := by simp [h]
      rw [hamiltonian_def, add_mulVec, dotProduct_add] at h0
      simpa only [sum_mulVec, dotProduct_sum] using h0
    have hVpsd (v : V) : (1 - vertexProj G src tgt v).PosSemidef :=
      (isStarProjection_vertexProj src tgt v).one_sub.nonneg.posSemidef
    have hFpsd (p : F) : (1 - faceProj (G := G) (bdry p)).PosSemidef :=
      (isStarProjection_faceProj (bdry p)).one_sub.nonneg.posSemidef
    have hVnn (v : V) : 0 ≤ star ψ ⬝ᵥ ((1 - vertexProj G src tgt v) *ᵥ ψ) :=
      (hVpsd v).dotProduct_mulVec_nonneg ψ
    have hFnn (p : F) : 0 ≤ star ψ ⬝ᵥ ((1 - faceProj (G := G) (bdry p)) *ᵥ ψ) :=
      (hFpsd p).dotProduct_mulVec_nonneg ψ
    have hV0 : ∑ v : V, star ψ ⬝ᵥ ((1 - vertexProj G src tgt v) *ᵥ ψ) = 0 :=
      (add_eq_zero_iff_of_nonneg_left (Finset.sum_nonneg fun v _ => hVnn v)
        (Finset.sum_nonneg fun p _ => hFnn p)).mp hsum |>.1
    have hF0 : ∑ p : F, star ψ ⬝ᵥ ((1 - faceProj (G := G) (bdry p)) *ᵥ ψ) = 0 :=
      (add_eq_zero_iff_of_nonneg_left (Finset.sum_nonneg fun v _ => hVnn v)
        (Finset.sum_nonneg fun p _ => hFnn p)).mp hsum |>.2
    refine ⟨fun v => ?_, fun p => ?_⟩
    · have hv0 : (1 - vertexProj G src tgt v) *ᵥ ψ = 0 :=
        (hVpsd v).dotProduct_mulVec_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => hVnn w).mp hV0 v (Finset.mem_univ v))
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv0
      exact hv0.symm
    · have hp0 : (1 - faceProj (G := G) (bdry p)) *ᵥ ψ = 0 :=
        (hFpsd p).dotProduct_mulVec_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hFnn q).mp hF0 p (Finset.mem_univ p))
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hp0
      exact hp0.symm
  · rintro ⟨hv, hf⟩
    rw [hamiltonian_def, add_mulVec]
    have hV : (∑ v : V, (1 - vertexProj G src tgt v)) *ᵥ ψ = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero fun v _ => by rw [sub_mulVec, one_mulVec, hv v, sub_self]
    have hF : (∑ p : F, (1 - faceProj (G := G) (bdry p))) *ᵥ ψ = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero fun p _ => by rw [sub_mulVec, one_mulVec, hf p, sub_self]
    rw [hV, hF, add_zero]

/-- `ker H = range P`, the common fixed-point space of all vertex and flux projectors. -/
theorem ker_hamiltonian_eq_range_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    LinearMap.ker (hamiltonian G src tgt bdry).mulVecLin =
      LinearMap.range (groundProj G src tgt bdry).mulVecLin := by
  ext ψ
  simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply,
    hamiltonian_mulVec_eq_zero_iff]
  constructor
  · intro h
    exact ⟨ψ, (groundProj_mulVec_eq_self_iff src tgt hbdry ψ).mpr h⟩
  · rintro ⟨w, rfl⟩
    have hfix : groundProj G src tgt bdry *ᵥ (groundProj G src tgt bdry *ᵥ w) =
        groundProj G src tgt bdry *ᵥ w := by
      rw [mulVec_mulVec, (isStarProjection_groundProj src tgt hbdry).isIdempotentElem.eq]
    exact (groundProj_mulVec_eq_self_iff src tgt hbdry _).mp hfix

/-- The kernel of Kitaev's Hamiltonian is always nontrivial. -/
theorem ker_hamiltonian_ne_bot (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    LinearMap.ker (hamiltonian G src tgt bdry).mulVecLin ≠ ⊥ := by
  rw [ker_hamiltonian_eq_range_groundProj src tgt hbdry]
  exact range_groundProj_ne_bot src tgt hbdry

variable (G) in
/-- The vertex excitation-sector projector with violations precisely on `S_V`. -/
noncomputable def vertexSectorProj (src tgt : E → V) (S_V : Finset V) :
    Matrix (E → G) (E → G) ℂ :=
  projSector (vertexProj G src tgt) (commute_vertexProj src tgt) S_V

/-- The face excitation-sector projector with violations precisely on `S_F`. -/
noncomputable def faceSectorProj (bdry : F → List (E × Bool)) (S_F : Finset F) :
    Matrix (E → G) (E → G) ℂ :=
  open scoped Classical in
  projSector (fun p => faceProj (G := G) (bdry p))
    (fun p q => commute_faceProj (bdry p) (bdry q)) S_F

variable (G) in
/-- The joint excitation-sector projector with vertex violations `S_V` and face violations `S_F`. -/
noncomputable def sectorProj (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) : Matrix (E → G) (E → G) ℂ :=
  vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F

theorem sectorProj_def (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) :
    sectorProj G src tgt bdry S_V S_F =
      vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F :=
  (rfl)

theorem sectorProj_empty (src tgt : E → V) (bdry : F → List (E × Bool)) :
    sectorProj G src tgt bdry ∅ ∅ = groundProj G src tgt bdry := by
  classical
  rw [sectorProj_def, groundProj_eq_noncommProd, vertexSectorProj, faceSectorProj,
    projSector, projSector, projSectorOn, projSectorOn]
  congr 1

/-- The joint excitation-sector projectors resolve the identity. -/
theorem sum_sectorProj (src tgt : E → V) (bdry : F → List (E × Bool)) :
    ∑ S_V : Finset V, ∑ S_F : Finset F, sectorProj G src tgt bdry S_V S_F = 1 := by
  classical
  simp_rw [sectorProj_def, ← Finset.mul_sum]
  rw [show ∑ S_F : Finset F, faceSectorProj (G := G) bdry S_F = 1 from sum_projSector _]
  simp_rw [Matrix.mul_one]
  exact sum_projSector _

private theorem commute_vertexSectorProj_faceSectorProj (src tgt : E → V)
    {bdry : F → List (E × Bool)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    Commute (vertexSectorProj G src tgt S_V) (faceSectorProj bdry S_F) := by
  classical
  exact commute_projSector_right _ S_F fun p =>
    (commute_projSector_right _ S_V fun v =>
      (commute_vertexProj_faceProj (G := G) src tgt v (hbdry p)).symm).symm

/-- The joint excitation-sector projectors form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_sectorProj (src tgt : E → V)
    {bdry : F → List (E × Bool)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    CompleteOrthogonalIdempotents
      (fun x : Finset V × Finset F => sectorProj G src tgt bdry x.1 x.2) := by
  classical
  exact (completeOrthogonalIdempotents_projSector (commute_vertexProj (G := G) src tgt)
    (fun v => (isStarProjection_vertexProj src tgt v).isIdempotentElem)).mul_of_commute
    (completeOrthogonalIdempotents_projSector
      (fun p q => commute_faceProj (G := G) (bdry p) (bdry q))
      (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem))
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry)

/-- Mutual orthogonality and idempotence of the joint excitation-sector projectors. -/
theorem sectorProj_mul_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V₁ S_V₂ : Finset V) (S_F₁ S_F₂ : Finset F) :
    sectorProj G src tgt bdry S_V₁ S_F₁ * sectorProj G src tgt bdry S_V₂ S_F₂ =
      open scoped Classical in
      if S_V₁ = S_V₂ ∧ S_F₁ = S_F₂ then sectorProj G src tgt bdry S_V₁ S_F₁ else 0 := by
  classical
  simpa [Prod.ext_iff] using
    (completeOrthogonalIdempotents_sectorProj src tgt hbdry).mul_eq (S_V₁, S_F₁) (S_V₂, S_F₂)

theorem isStarProjection_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V : Finset V) (S_F : Finset F) :
    IsStarProjection (sectorProj G src tgt bdry S_V S_F) := by
  classical
  exact (isStarProjection_projSector _ (isStarProjection_vertexProj (G := G) src tgt) S_V).mul
    (isStarProjection_projSector _ (fun p => isStarProjection_faceProj (G := G) (bdry p)) S_F)
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V S_F)

theorem one_sub_vertexProj_mul_vertexSectorProj (src tgt : E → V) (S_V : Finset V) (v : V) :
    (1 - vertexProj G src tgt v) * vertexSectorProj G src tgt S_V =
      if v ∈ S_V then vertexSectorProj G src tgt S_V else 0 :=
  one_sub_mul_projSector _ (fun w => (isStarProjection_vertexProj src tgt w).isIdempotentElem) S_V v

theorem one_sub_faceProj_mul_faceSectorProj (bdry : F → List (E × Bool)) (S_F : Finset F)
    (p : F) :
    (1 - faceProj (G := G) (bdry p)) * faceSectorProj bdry S_F =
      open scoped Classical in if p ∈ S_F then faceSectorProj bdry S_F else 0 := by
  classical
  exact one_sub_mul_projSector _
    (fun q => (isStarProjection_faceProj (G := G) (bdry q)).isIdempotentElem) S_F p

/-- The Hamiltonian `H` acts by the scalar `#S_V + #S_F` on the range of the joint
excitation-sector projector `sectorProj G src tgt bdry S_V S_F`. Thus that range lies in the
corresponding eigenspace of `H`, yielding an eigenvalue `#S_V + #S_F` whenever the sector projector
is nonzero. -/
theorem hamiltonian_mul_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V : Finset V) (S_F : Finset F) :
    hamiltonian G src tgt bdry * sectorProj G src tgt bdry S_V S_F =
      ((S_V.card + S_F.card : ℕ) : ℂ) • sectorProj G src tgt bdry S_V S_F := by
  classical
  rw [hamiltonian_def, sectorProj_def, Matrix.add_mul, Finset.sum_mul, Finset.sum_mul]
  have hV : ∑ v : V, (1 - vertexProj G src tgt v) *
      (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) =
      (S_V.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) := by
    simp_rw [← Matrix.mul_assoc, one_sub_vertexProj_mul_vertexSectorProj, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hF : ∑ p : F, (1 - faceProj (G := G) (bdry p)) *
      (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) =
      (S_F.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) := by
    have hswap (p : F) : (1 - faceProj (G := G) (bdry p)) * vertexSectorProj G src tgt S_V =
        vertexSectorProj G src tgt S_V * (1 - faceProj (bdry p)) :=
      (commute_projSector_right _ S_V fun v =>
        (Commute.one_left _).sub_left
          (commute_vertexProj_faceProj (G := G) src tgt v (hbdry p)).symm).eq
    calc ∑ p : F, (1 - faceProj (G := G) (bdry p)) *
            (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F)
        = ∑ p : F, vertexSectorProj G src tgt S_V *
            ((1 - faceProj (G := G) (bdry p)) * faceSectorProj bdry S_F) :=
          Finset.sum_congr rfl fun p _ => by
            rw [← Matrix.mul_assoc, hswap p, Matrix.mul_assoc]
      _ = ∑ p : F, if p ∈ S_F then vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F
            else 0 :=
          Finset.sum_congr rfl fun p _ => by
            rw [one_sub_faceProj_mul_faceSectorProj]
            by_cases hp : p ∈ S_F <;> simp [hp]
      _ = (S_F.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) := by
          simp [Finset.sum_ite_mem, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hV, hF, ← add_smul, Nat.cast_add]

theorem hamiltonian_eq_sum_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    hamiltonian G src tgt bdry =
      ∑ S_V : Finset V, ∑ S_F : Finset F,
        ((S_V.card + S_F.card : ℕ) : ℂ) • sectorProj G src tgt bdry S_V S_F := by
  calc hamiltonian G src tgt bdry
      = hamiltonian G src tgt bdry *
          ∑ S_V : Finset V, ∑ S_F : Finset F, sectorProj G src tgt bdry S_V S_F := by
          rw [sum_sectorProj, Matrix.mul_one]
    _ = ∑ S_V : Finset V, ∑ S_F : Finset F,
          ((S_V.card + S_F.card : ℕ) : ℂ) • sectorProj G src tgt bdry S_V S_F := by
          simp_rw [Matrix.mul_sum, hamiltonian_mul_sectorProj src tgt hbdry]

theorem commute_sectorProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V : Finset V) (S_F : Finset F) :
    Commute (sectorProj G src tgt bdry S_V S_F) (hamiltonian G src tgt bdry) := by
  classical
  rw [hamiltonian_eq_sum_sectorProj src tgt hbdry]
  refine Commute.sum_right _ _ _ fun S_V' _ => Commute.sum_right _ _ _ fun S_F' _ => ?_
  refine Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, sectorProj_mul_sectorProj src tgt hbdry,
    sectorProj_mul_sectorProj src tgt hbdry]
  by_cases hV : S_V = S_V' <;> by_cases hF : S_F = S_F' <;> simp [hV, hF, eq_comm]

/-- The real spectrum of Kitaev's Hamiltonian is the set of energies `#S_V + #S_F` of all nonzero
joint excitation sectors. -/
theorem spectrum_real_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) =
      {μ : ℝ | ∃ S_V : Finset V, ∃ S_F : Finset F,
        sectorProj G src tgt bdry S_V S_F ≠ 0 ∧ μ = (S_V.card + S_F.card : ℕ)} := by
  have hH : hamiltonian G src tgt bdry =
      ∑ x : Finset V × Finset F,
        ((x.1.card + x.2.card : ℕ) : ℝ) • sectorProj G src tgt bdry x.1 x.2 := by
    rw [hamiltonian_eq_sum_sectorProj src tgt hbdry, Fintype.sum_prod_type]
    simp_rw [Nat.cast_smul_eq_nsmul]
  rw [hH, (completeOrthogonalIdempotents_sectorProj src tgt hbdry).spectrum_sum_smul]
  ext μ
  simp [Prod.exists, eq_comm]

/-- Every eigenvalue of Kitaev's Hamiltonian is a natural number. -/
theorem spectrum_real_hamiltonian_subset_natCast (src tgt : E → V)
    {bdry : F → List (E × Bool)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) ⊆ Set.range ((↑) : ℕ → ℝ) := by
  intro μ hμ
  rw [spectrum_real_hamiltonian src tgt hbdry] at hμ
  obtain ⟨S_V, S_F, -, rfl⟩ := hμ
  exact ⟨S_V.card + S_F.card, rfl⟩

/-- `0` is always an eigenvalue of Kitaev's Hamiltonian. -/
theorem zero_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    (0 : ℝ) ∈ spectrum ℝ (hamiltonian G src tgt bdry) := by
  rw [spectrum_real_hamiltonian src tgt hbdry]
  refine ⟨∅, ∅, ?_, by simp⟩
  rw [sectorProj_empty]
  exact groundProj_ne_zero src tgt hbdry

/-- Spectral gap: every nonzero eigenvalue of Kitaev's Hamiltonian is at least `1`. -/
theorem spectral_gap_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (hamiltonian G src tgt bdry)) :
    μ = 0 ∨ 1 ≤ μ := by
  obtain ⟨n, rfl⟩ := spectrum_real_hamiltonian_subset_natCast src tgt hbdry hμ
  cases n with
  | zero => exact Or.inl (by simp)
  | succ k => exact Or.inr (by exact_mod_cast Nat.succ_pos k)

private theorem one_sub_groundProj_eq_sum_sectorProj (src tgt : E → V)
    (bdry : F → List (E × Bool)) :
    open scoped Classical in
    (1 - groundProj G src tgt bdry : Matrix (E → G) (E → G) ℂ) =
      ∑ S_V : Finset V, ∑ S_F : Finset F,
        if S_V = ∅ ∧ S_F = ∅ then 0 else sectorProj G src tgt bdry S_V S_F := by
  classical
  have hsplit : ∑ S_V : Finset V, ∑ S_F : Finset F,
      (if S_V = ∅ ∧ S_F = ∅ then sectorProj G src tgt bdry S_V S_F else 0) =
      groundProj G src tgt bdry := by
    have hterm (S_V : Finset V) (S_F : Finset F) :
        (if S_V = ∅ ∧ S_F = ∅ then sectorProj G src tgt bdry S_V S_F else 0) =
        if S_V = ∅ then (if S_F = ∅ then sectorProj G src tgt bdry S_V S_F else 0) else 0 := by
      by_cases hV : S_V = ∅ <;> by_cases hF : S_F = ∅ <;> simp [hV, hF]
    simp_rw [hterm]
    simp [sectorProj_empty]
  calc 1 - groundProj G src tgt bdry
      = (∑ S_V : Finset V, ∑ S_F : Finset F, sectorProj G src tgt bdry S_V S_F) -
          (∑ S_V : Finset V, ∑ S_F : Finset F,
            if S_V = ∅ ∧ S_F = ∅ then sectorProj G src tgt bdry S_V S_F else 0) := by
          rw [sum_sectorProj, hsplit]
    _ = ∑ S_V : Finset V, ∑ S_F : Finset F,
          if S_V = ∅ ∧ S_F = ∅ then 0 else sectorProj G src tgt bdry S_V S_F := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S_V _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S_F _ => ?_
          by_cases h : S_V = ∅ ∧ S_F = ∅ <;> simp [h]

/-- Operator-order spectral gap: `H - (1 - P)` is positive semidefinite. -/
theorem posSemidef_hamiltonian_sub_one_sub_groundProj (src tgt : E → V)
    {bdry : F → List (E × Bool)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    (hamiltonian G src tgt bdry - (1 - groundProj G src tgt bdry)).PosSemidef := by
  classical
  rw [hamiltonian_eq_sum_sectorProj src tgt hbdry, one_sub_groundProj_eq_sum_sectorProj,
    ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun S_V _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun S_F _ => ?_
  by_cases h : S_V = ∅ ∧ S_F = ∅
  · rcases h with ⟨rfl, rfl⟩
    simp [PosSemidef.zero]
  · simp only [h, ↓reduceIte]
    have hpos : 1 ≤ S_V.card + S_F.card := by
      by_contra hlt
      exact h ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
    have hdiff : ((S_V.card + S_F.card : ℕ) : ℂ) • sectorProj G src tgt bdry S_V S_F -
        sectorProj G src tgt bdry S_V S_F =
        ((S_V.card + S_F.card - 1 : ℕ) : ℝ) • sectorProj G src tgt bdry S_V S_F := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_natCast]
      have hcast : ((S_V.card + S_F.card - 1 : ℕ) : ℂ) = ((S_V.card + S_F.card : ℕ) : ℂ) - 1 := by
        simpa using Nat.cast_sub (R := ℂ) hpos
      rw [hcast]; ring
    rw [hdiff]
    exact (isStarProjection_sectorProj src tgt hbdry S_V S_F).nonneg.posSemidef.smul
      (Nat.cast_nonneg _)

end HamiltonianAndSpectrum

section Witnesses

/-- On a single-vertex, single-loop, single-plaquette abstract boundary-word model with
`G = Multiplicative (ZMod 2)`, the excited energy `1` lies in the spectrum. -/
theorem one_mem_spectrum_real_hamiltonian_single_loop :
    (1 : ℝ) ∈ spectrum ℝ
      (hamiltonian (Multiplicative (ZMod 2)) (V := Unit) (E := Unit) (F := Unit)
        (fun _ => ()) (fun _ => ()) (fun _ => [((), true)])) := by
  have hclosed : ∀ _ : Unit,
      IsClosedWalk (V := Unit) (E := Unit) (fun _ => ()) (fun _ => ()) [((), true)] :=
    fun _ => IsClosedWalk.of_isWalk (isWalk_iff_cons_map_tgt.mpr rfl)
  rw [spectrum_real_hamiltonian _ _ hclosed]
  refine ⟨∅, {()}, ?_, by simp⟩
  intro h0
  let z : Unit → Multiplicative (ZMod 2) := fun _ => Multiplicative.ofAdd (1 : ZMod 2)
  have hz := congrFun (congrFun h0 z) z
  have hA : vertexProj (Multiplicative (ZMod 2)) (V := Unit) (E := Unit)
      (fun _ => ()) (fun _ => ()) () = 1 := by
    rw [vertexProj_def]
    have hterm : ∀ g : Multiplicative (ZMod 2),
        vertexOp (V := Unit) (E := Unit) (fun _ => ()) (fun _ => ()) () g = 1 := by
      intro g; ext x y
      rw [vertexOp_def, gaugeOp_apply, edgeOp_apply]
      have hp : edgePerm (gaugeToEdge (fun _ : Unit => ()) (fun _ => ()) (Pi.mulSingle () g)) y =
          y := by
        ext u; cases u
        rw [edgePerm_apply, gaugeToEdge_apply, Pi.mulSingle_eq_same, mul_comm g (y ()), mul_assoc,
          mul_inv_cancel, mul_one]
      rw [hp, Matrix.one_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp
  simp [sectorProj_def, vertexSectorProj, faceSectorProj, projSector, projSectorOn, projFactor, hA,
    faceProj_def, faceOp_apply, stepVal_mk_true, z] at hz

/-- On an edgeless, faceless single-vertex abstract boundary-word model, the spectrum of
`hamiltonian` is `{0}`, showing that `1` need not be attained on every abstract boundary-word
model. -/
theorem spectrum_real_hamiltonian_empty_eq_zero :
    spectrum ℝ
      (hamiltonian (Multiplicative (ZMod 2)) (V := Unit) (E := Empty) (F := Empty)
        Empty.elim Empty.elim Empty.elim) = {0} := by
  have hclosed : ∀ p : Empty,
      IsClosedWalk (V := Unit) (E := Empty) Empty.elim Empty.elim (Empty.elim p) :=
    fun p => p.elim
  ext μ
  rw [spectrum_real_hamiltonian _ _ hclosed, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S_V, S_F, hPne, rfl⟩
    have hSF : S_F = ∅ := Finset.eq_empty_of_isEmpty S_F
    subst hSF
    by_cases hSV : S_V = ∅
    · subst hSV; simp
    · exfalso
      apply hPne
      have hV : S_V = {()} := by
        obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hSV
        ext v; cases u; cases v
        simp [hu]
      subst hV
      have hA : vertexProj (Multiplicative (ZMod 2)) (V := Unit) (E := Empty)
          Empty.elim Empty.elim () = 1 := by
        rw [vertexProj_def]
        have hterm : ∀ g : Multiplicative (ZMod 2),
            vertexOp (V := Unit) (E := Empty) Empty.elim Empty.elim () g = 1 := by
          intro g; ext x y
          have hxy : x = y := funext fun e => e.elim
          subst hxy
          have hp : edgePerm (gaugeToEdge Empty.elim Empty.elim (Pi.mulSingle () g)) x = x :=
            funext fun e => e.elim
          rw [vertexOp_def, gaugeOp_apply, edgeOp_apply, hp]
          simp
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        simp
      simp [sectorProj_def, vertexSectorProj, projSector, projSectorOn, projFactor, hA]
  · rintro rfl
    exact ⟨∅, ∅, by rw [sectorProj_empty]; exact groundProj_ne_zero _ _ hclosed, by simp⟩

end Witnesses

end TauCeti.QuantumDoubleModel
