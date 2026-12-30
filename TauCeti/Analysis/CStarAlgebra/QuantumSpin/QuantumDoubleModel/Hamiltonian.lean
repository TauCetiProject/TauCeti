/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.GroundProjector
import Mathlib.Algebra.Order.Star.Basic
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Commuting Hamiltonian and integer spectrum of the quantum double model

Building on the ground projector of `QuantumDoubleModel.GroundProjector`, this file defines
Kitaev's commuting Hamiltonian `H = ∑_v (1 - A(v)) + ∑_p (1 - B(p))` and the joint
excitation-sector projectors `sectorProj`.

For a finite group `G`, finite vertex set `V`, finite edge set `E` with endpoints `src, tgt`, and
a finite face set `F` with closed oriented boundary words `bdry : F → List (OrientedEdge E)`, `H` is
Hermitian and positive semidefinite, and its kernel coincides with the range of `groundProj`
(`ker_hamiltonian_eq_range_groundProj`, `ker_hamiltonian_ne_bot`).

For each pair of excitation subsets `(S_V, S_F)`, `sectorProj` is the product of `1 - A(v)` on
`S_V`, `A(v)` off `S_V`, `1 - B(p)` on `S_F`, and `B(p)` off `S_F`. These are mutually orthogonal
star projections resolving the identity and diagonalizing `H` with eigenvalue `#S_V + #S_F` on
each nonzero sector (`spectrum_real_hamiltonian`). Consequently, `spectrum ℝ H ⊆ ℕ`, `0 ∈ spec H`,
every nonzero eigenvalue is at least `1` (`spectral_gap_hamiltonian`), and
`H - (1 - groundProj)` is positive semidefinite.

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

variable {V E F G : Type*}

section HamiltonianAndSpectrum

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype F] [Group G] [Fintype G] [DecidableEq G]

variable (G) in
/-- Kitaev's quantum-double Hamiltonian `H = ∑_v (1 - A(v)) + ∑_p (1 - B(p))`. -/
noncomputable def hamiltonian (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    Matrix (E → G) (E → G) ℂ :=
  ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj (bdry p))

theorem hamiltonian_def (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    hamiltonian G src tgt bdry =
      ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj (bdry p)) :=
  (rfl)

theorem isHermitian_hamiltonian (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    (hamiltonian G src tgt bdry).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, hamiltonian_def, IsSelfAdjoint, star_add, star_sum, star_sum]
  congr 1
  · exact Finset.sum_congr rfl fun v _ =>
      (isStarProjection_vertexProj src tgt v).one_sub.isSelfAdjoint.star_eq
  · exact Finset.sum_congr rfl fun p _ =>
      (isStarProjection_faceProj (bdry p)).one_sub.isSelfAdjoint.star_eq

theorem posSemidef_hamiltonian (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    (hamiltonian G src tgt bdry).PosSemidef := by
  rw [hamiltonian_def]
  refine (posSemidef_sum _ fun v _ => ?_).add (posSemidef_sum _ fun p _ => ?_)
  · exact (isStarProjection_vertexProj src tgt v).one_sub.nonneg.posSemidef
  · exact (isStarProjection_faceProj (bdry p)).one_sub.nonneg.posSemidef

theorem commute_vertexProj_hamiltonian (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (v : V) :
    Commute (vertexProj G src tgt v) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun w _ =>
      (Commute.one_right _).sub_right (commute_vertexProj src tgt v w)
  · exact Commute.sum_right _ _ _ fun p _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p))

theorem commute_faceProj_hamiltonian (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (p : F) :
    Commute (faceProj (G := G) (bdry p)) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun v _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p)).symm
  · exact Commute.sum_right _ _ _ fun q _ =>
      (Commute.one_right _).sub_right (commute_faceProj (bdry p) (bdry q))

theorem commute_groundProj_hamiltonian (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    Commute (groundProj G src tgt bdry) (hamiltonian G src tgt bdry) := by
  rw [groundProj_eq_noncommProd]
  refine Commute.mul_left ?_ ?_
  · exact (Finset.noncommProd_commute _ _ _ _ fun v _ =>
      (commute_vertexProj_hamiltonian src tgt hbdry v).symm).symm
  · exact (Finset.noncommProd_commute _ _ _ _ fun p _ =>
      (commute_faceProj_hamiltonian src tgt hbdry p).symm).symm

theorem hamiltonian_mul_groundProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    hamiltonian G src tgt bdry * groundProj G src tgt bdry = 0 := by
  rw [hamiltonian_def, Matrix.add_mul, Finset.sum_mul, Finset.sum_mul]
  have hv (v : V) : (1 - vertexProj G src tgt v) * groundProj G src tgt bdry = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, vertexProj_mul_groundProj, sub_self]
  have hf (p : F) : (1 - faceProj (G := G) (bdry p)) * groundProj G src tgt bdry = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, faceProj_mul_groundProj src tgt hbdry p, sub_self]
  simp [hv, hf]

/-- A vector is annihilated by `hamiltonian` iff it is fixed by every `A(v)` and every `B(p)`. -/
theorem hamiltonian_mulVec_eq_zero_iff (src tgt : E → V) (bdry : F → List (OrientedEdge E))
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
theorem ker_hamiltonian_eq_range_groundProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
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
theorem ker_hamiltonian_ne_bot (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    LinearMap.ker (hamiltonian G src tgt bdry).mulVecLin ≠ ⊥ := by
  rw [ker_hamiltonian_eq_range_groundProj src tgt hbdry]
  exact range_groundProj_ne_bot src tgt hbdry

/-- The factor at vertex `v` for the excitation subset `S_V`. -/
private noncomputable def vertexFactor (src tgt : E → V) (S_V : Finset V) (v : V) :
    Matrix (E → G) (E → G) ℂ :=
  if v ∈ S_V then 1 - vertexProj G src tgt v else vertexProj G src tgt v

omit [Fintype V] in
private theorem commute_vertexFactor (src tgt : E → V) (S₁ S₂ : Finset V) (v w : V) :
    Commute (vertexFactor (G := G) src tgt S₁ v) (vertexFactor src tgt S₂ w) := by
  unfold vertexFactor
  have hc := commute_vertexProj (G := G) src tgt v w
  split_ifs
  · exact Commute.sub_right (Commute.sub_left (Commute.one_left _) (Commute.one_right _))
      (Commute.sub_left (Commute.one_left _) hc)
  · exact (Commute.one_left _).sub_left hc
  · exact (Commute.one_right _).sub_right hc
  · exact hc

/-- The factor at face `p` for the excitation subset `S_F`. -/
private noncomputable def faceFactor (bdry : F → List (OrientedEdge E)) (S_F : Finset F) (p : F) :
    Matrix (E → G) (E → G) ℂ :=
  open scoped Classical in
  if p ∈ S_F then 1 - faceProj (G := G) (bdry p) else faceProj (G := G) (bdry p)

omit [Fintype F] in
private theorem commute_faceFactor (bdry : F → List (OrientedEdge E)) (S₁ S₂ : Finset F)
    (p q : F) :
    Commute (faceFactor (G := G) bdry S₁ p) (faceFactor bdry S₂ q) := by
  classical
  unfold faceFactor
  have hc := commute_faceProj (G := G) (bdry p) (bdry q)
  split_ifs
  · exact Commute.sub_right (Commute.sub_left (Commute.one_left _) (Commute.one_right _))
      (Commute.sub_left (Commute.one_left _) hc)
  · exact (Commute.one_left _).sub_left hc
  · exact (Commute.one_right _).sub_right hc
  · exact hc

variable (G) in
/-- The vertex excitation-sector projector with violations precisely on `S_V`. -/
noncomputable def vertexSectorProj (src tgt : E → V) (S_V : Finset V) :
    Matrix (E → G) (E → G) ℂ :=
  Finset.univ.noncommProd (vertexFactor src tgt S_V)
    (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _)

/-- The face excitation-sector projector with violations precisely on `S_F`. -/
noncomputable def faceSectorProj (bdry : F → List (OrientedEdge E)) (S_F : Finset F) :
    Matrix (E → G) (E → G) ℂ :=
  Finset.univ.noncommProd (faceFactor (G := G) bdry S_F)
    (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _)

variable (G) in
/-- The joint excitation-sector projector with vertex violations `S_V` and face violations `S_F`. -/
noncomputable def sectorProj (src tgt : E → V) (bdry : F → List (OrientedEdge E))
    (S_V : Finset V) (S_F : Finset F) : Matrix (E → G) (E → G) ℂ :=
  vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F

theorem sectorProj_def (src tgt : E → V) (bdry : F → List (OrientedEdge E))
    (S_V : Finset V) (S_F : Finset F) :
    sectorProj G src tgt bdry S_V S_F =
      vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F :=
  (rfl)

theorem sectorProj_empty (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    sectorProj G src tgt bdry ∅ ∅ = groundProj G src tgt bdry := by
  rw [sectorProj_def, groundProj_eq_noncommProd, vertexSectorProj, faceSectorProj]
  congr 1

omit [Fintype V] in
private theorem vertexFactor_mul_vertexFactor (src tgt : E → V) (S₁ S₂ : Finset V) (v : V) :
    vertexFactor (G := G) src tgt S₁ v * vertexFactor src tgt S₂ v =
      if v ∈ S₁ ↔ v ∈ S₂ then vertexFactor src tgt S₁ v else 0 := by
  unfold vertexFactor
  have hP := isStarProjection_vertexProj (G := G) src tgt v
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;>
    simp [h1, h2, hP.isIdempotentElem.eq, hP.one_sub.isIdempotentElem.eq,
      hP.mul_one_sub_self, hP.one_sub_mul_self]

omit [Fintype F] in
private theorem faceFactor_mul_faceFactor (bdry : F → List (OrientedEdge E)) (S₁ S₂ : Finset F)
    (p : F) :
    open scoped Classical in
    faceFactor (G := G) bdry S₁ p * faceFactor bdry S₂ p =
      if p ∈ S₁ ↔ p ∈ S₂ then faceFactor bdry S₁ p else 0 := by
  classical
  unfold faceFactor
  have hP := isStarProjection_faceProj (G := G) (bdry p)
  by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂ <;>
    simp [h1, h2, hP.isIdempotentElem.eq, hP.one_sub.isIdempotentElem.eq,
      hP.mul_one_sub_self, hP.one_sub_mul_self]

private theorem vertexSectorProj_mul_vertexSectorProj (src tgt : E → V) (S₁ S₂ : Finset V) :
    vertexSectorProj G src tgt S₁ * vertexSectorProj G src tgt S₂ =
      if S₁ = S₂ then vertexSectorProj G src tgt S₁ else 0 := by
  let P (S : Finset V) (t : Finset V) := t.noncommProd (vertexFactor (G := G) src tgt S)
    (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _)
  have haux (t : Finset V) : P S₁ t * P S₂ t =
      if ∀ v ∈ t, v ∈ S₁ ↔ v ∈ S₂ then P S₁ t else 0 := by
    induction t using Finset.cons_induction with
    | empty =>
      simp [P, show P S₁ ∅ = 1 from Finset.noncommProd_empty _ _,
        show P S₂ ∅ = 1 from Finset.noncommProd_empty _ _]
    | cons v t hv ih =>
      have hc₁ : P S₁ (Finset.cons v t hv) = vertexFactor src tgt S₁ v * P S₁ t :=
        Finset.noncommProd_cons t v _ hv _
      have hc₂ : P S₂ (Finset.cons v t hv) = vertexFactor src tgt S₂ v * P S₂ t :=
        Finset.noncommProd_cons t v _ hv _
      have hmid : P S₁ t * vertexFactor src tgt S₂ v = vertexFactor src tgt S₂ v * P S₁ t :=
        (Finset.noncommProd_commute _ _ _ _ fun w _ =>
          commute_vertexFactor src tgt S₂ S₁ v w).symm.eq
      rw [hc₁, hc₂, Matrix.mul_assoc, ← Matrix.mul_assoc (P S₁ t), hmid, Matrix.mul_assoc,
        ← Matrix.mul_assoc, ih, vertexFactor_mul_vertexFactor]
      by_cases h1 : v ∈ S₁ ↔ v ∈ S₂ <;> by_cases h2 : ∀ w ∈ t, w ∈ S₁ ↔ w ∈ S₂ <;>
        simp [h1, h2]
  simpa [P, vertexSectorProj, Finset.ext_iff] using haux Finset.univ

private theorem faceSectorProj_mul_faceSectorProj (bdry : F → List (OrientedEdge E))
    (S₁ S₂ : Finset F) :
    faceSectorProj (G := G) bdry S₁ * faceSectorProj bdry S₂ =
      open scoped Classical in if S₁ = S₂ then faceSectorProj bdry S₁ else 0 := by
  classical
  let P (S : Finset F) (t : Finset F) := t.noncommProd (faceFactor (G := G) bdry S)
    (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _)
  have haux (t : Finset F) : P S₁ t * P S₂ t =
      if ∀ p ∈ t, p ∈ S₁ ↔ p ∈ S₂ then P S₁ t else 0 := by
    induction t using Finset.cons_induction with
    | empty =>
      simp [P, show P S₁ ∅ = 1 from Finset.noncommProd_empty _ _,
        show P S₂ ∅ = 1 from Finset.noncommProd_empty _ _]
    | cons p t hp ih =>
      have hc₁ : P S₁ (Finset.cons p t hp) = faceFactor bdry S₁ p * P S₁ t :=
        Finset.noncommProd_cons t p _ hp _
      have hc₂ : P S₂ (Finset.cons p t hp) = faceFactor bdry S₂ p * P S₂ t :=
        Finset.noncommProd_cons t p _ hp _
      have hmid : P S₁ t * faceFactor bdry S₂ p = faceFactor bdry S₂ p * P S₁ t :=
        (Finset.noncommProd_commute _ _ _ _ fun q _ =>
          commute_faceFactor bdry S₂ S₁ p q).symm.eq
      rw [hc₁, hc₂, Matrix.mul_assoc, ← Matrix.mul_assoc (P S₁ t), hmid, Matrix.mul_assoc,
        ← Matrix.mul_assoc, ih, faceFactor_mul_faceFactor]
      by_cases h1 : p ∈ S₁ ↔ p ∈ S₂ <;> by_cases h2 : ∀ q ∈ t, q ∈ S₁ ↔ q ∈ S₂ <;>
        simp [h1, h2]
  simpa [P, faceSectorProj, Finset.ext_iff] using haux Finset.univ

omit [Fintype V] in
private theorem sum_vertexFactor_image_insert (src tgt : E → V) {v : V} {t : Finset V}
    (hv : v ∉ t) :
    ∑ S ∈ t.powerset.image (insert v),
        (insert v t).noncommProd (vertexFactor (G := G) src tgt S)
          (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) =
      (1 - vertexProj G src tgt v) *
        ∑ S ∈ t.powerset,
          t.noncommProd (vertexFactor src tgt S)
            (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) := by
  rw [Finset.sum_image (by
    intro S₁ hS₁ S₂ hS₂ heq
    have hv₁ : v ∉ S₁ := fun h => hv (Finset.mem_powerset.mp hS₁ h)
    have hv₂ : v ∉ S₂ := fun h => hv (Finset.mem_powerset.mp hS₂ h)
    simpa [hv₁, hv₂] using congrArg (·.erase v) heq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.cons_eq_insert v t hv,
    show (Finset.cons v t hv).noncommProd (vertexFactor (G := G) src tgt (insert v S))
      (fun _ _ _ _ _ => commute_vertexFactor src tgt (insert v S) (insert v S) _ _) =
      vertexFactor src tgt (insert v S) v *
        t.noncommProd (vertexFactor src tgt (insert v S))
          (fun _ _ _ _ _ => commute_vertexFactor src tgt (insert v S) (insert v S) _ _) from
      Finset.noncommProd_cons t v _ hv _]
  have hcong : t.noncommProd (vertexFactor (G := G) src tgt (insert v S))
      (fun _ _ _ _ _ => commute_vertexFactor src tgt (insert v S) (insert v S) _ _) =
      t.noncommProd (vertexFactor src tgt S)
        (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) :=
    Finset.noncommProd_congr rfl (fun w hw => by
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [vertexFactor, hne]) _
  simp [vertexFactor, hcong]

private theorem sum_vertexSectorProj (src tgt : E → V) :
    ∑ S_V : Finset V, vertexSectorProj G src tgt S_V = 1 := by
  have haux : ∀ t : Finset V,
      ∑ S ∈ t.powerset,
        t.noncommProd (vertexFactor (G := G) src tgt S)
          (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) = 1 := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      rw [Finset.powerset_empty, Finset.sum_singleton]
      exact Finset.noncommProd_empty _ _
    | cons v t hv ih =>
      rw [Finset.cons_eq_insert, Finset.powerset_insert, Finset.sum_union]
      · have h0 : ∑ S ∈ t.powerset,
            (insert v t).noncommProd (vertexFactor (G := G) src tgt S)
              (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) =
            vertexProj G src tgt v *
              ∑ S ∈ t.powerset,
                t.noncommProd (vertexFactor src tgt S)
                  (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hvS : v ∉ S := fun h => hv (Finset.mem_powerset.mp hS h)
          rw [← Finset.cons_eq_insert v t hv,
            show (Finset.cons v t hv).noncommProd (vertexFactor (G := G) src tgt S)
              (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) =
              vertexFactor src tgt S v *
                t.noncommProd (vertexFactor src tgt S)
                  (fun _ _ _ _ _ => commute_vertexFactor src tgt S S _ _) from
              Finset.noncommProd_cons t v _ hv _]
          simp [vertexFactor, hvS]
        rw [h0, sum_vertexFactor_image_insert src tgt hv, ih, Matrix.mul_one, Matrix.mul_one,
          add_sub_cancel]
      · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ => ?_
        obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS₂
        exact hv (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self v T))
  simpa [vertexSectorProj] using haux Finset.univ

omit [Fintype F] in
private theorem sum_faceFactor_image_insert (bdry : F → List (OrientedEdge E)) {p : F}
    {t : Finset F} (hp : p ∉ t) :
    open scoped Classical in
    ∑ S ∈ t.powerset.image (insert p),
        (insert p t).noncommProd (faceFactor (G := G) bdry S)
          (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) =
      (1 - faceProj (bdry p)) *
        ∑ S ∈ t.powerset,
          t.noncommProd (faceFactor bdry S)
            (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) := by
  classical
  rw [Finset.sum_image (by
    intro S₁ hS₁ S₂ hS₂ heq
    have hp₁ : p ∉ S₁ := fun h => hp (Finset.mem_powerset.mp hS₁ h)
    have hp₂ : p ∉ S₂ := fun h => hp (Finset.mem_powerset.mp hS₂ h)
    simpa [hp₁, hp₂] using congrArg (·.erase p) heq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.cons_eq_insert p t hp,
    show (Finset.cons p t hp).noncommProd (faceFactor (G := G) bdry (insert p S))
      (fun _ _ _ _ _ => commute_faceFactor bdry (insert p S) (insert p S) _ _) =
      faceFactor bdry (insert p S) p *
        t.noncommProd (faceFactor bdry (insert p S))
          (fun _ _ _ _ _ => commute_faceFactor bdry (insert p S) (insert p S) _ _) from
      Finset.noncommProd_cons t p _ hp _]
  have hcong : t.noncommProd (faceFactor (G := G) bdry (insert p S))
      (fun _ _ _ _ _ => commute_faceFactor bdry (insert p S) (insert p S) _ _) =
      t.noncommProd (faceFactor bdry S)
        (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) :=
    Finset.noncommProd_congr rfl (fun q hq => by
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      simp [faceFactor, hne]) _
  simp [faceFactor, hcong]

private theorem sum_faceSectorProj (bdry : F → List (OrientedEdge E)) :
    ∑ S_F : Finset F, faceSectorProj (G := G) bdry S_F = 1 := by
  classical
  have haux : ∀ t : Finset F,
      ∑ S ∈ t.powerset,
        t.noncommProd (faceFactor (G := G) bdry S)
          (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) = 1 := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      rw [Finset.powerset_empty, Finset.sum_singleton]
      exact Finset.noncommProd_empty _ _
    | cons p t hp ih =>
      rw [Finset.cons_eq_insert, Finset.powerset_insert, Finset.sum_union]
      · have h0 : ∑ S ∈ t.powerset,
            (insert p t).noncommProd (faceFactor (G := G) bdry S)
              (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) =
            faceProj (bdry p) *
              ∑ S ∈ t.powerset,
                t.noncommProd (faceFactor bdry S)
                  (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hpS : p ∉ S := fun h => hp (Finset.mem_powerset.mp hS h)
          rw [← Finset.cons_eq_insert p t hp,
            show (Finset.cons p t hp).noncommProd (faceFactor (G := G) bdry S)
              (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) =
              faceFactor bdry S p *
                t.noncommProd (faceFactor bdry S)
                  (fun _ _ _ _ _ => commute_faceFactor bdry S S _ _) from
              Finset.noncommProd_cons t p _ hp _]
          simp [faceFactor, hpS]
        rw [h0, sum_faceFactor_image_insert bdry hp, ih, Matrix.mul_one, Matrix.mul_one,
          add_sub_cancel]
      · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ => ?_
        obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS₂
        exact hp (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self p T))
  simpa [faceSectorProj] using haux Finset.univ

/-- The joint excitation-sector projectors resolve the identity. -/
theorem sum_sectorProj (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    ∑ S_V : Finset V, ∑ S_F : Finset F, sectorProj G src tgt bdry S_V S_F = 1 := by
  simp_rw [sectorProj_def, ← Finset.mul_sum, sum_faceSectorProj, Matrix.mul_one,
    sum_vertexSectorProj]

private theorem commute_vertexSectorProj_faceSectorProj (src tgt : E → V)
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    Commute (vertexSectorProj G src tgt S_V) (faceSectorProj bdry S_F) := by
  classical
  refine Finset.noncommProd_commute _ _ _ _ fun p _ =>
    (Finset.noncommProd_commute _ _ _ _ fun v _ => ?_).symm
  unfold vertexFactor faceFactor
  have hc := (commute_vertexProj_faceProj (G := G) src tgt v (hbdry p)).symm
  split_ifs
  · exact Commute.sub_right (Commute.sub_left (Commute.one_left _) (Commute.one_right _))
      (Commute.sub_left (Commute.one_left _) hc)
  · exact (Commute.one_left _).sub_left hc
  · exact (Commute.one_right _).sub_right hc
  · exact hc

/-- Mutual orthogonality and idempotence of the joint excitation-sector projectors. -/
theorem sectorProj_mul_sectorProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V₁ S_V₂ : Finset V) (S_F₁ S_F₂ : Finset F) :
    sectorProj G src tgt bdry S_V₁ S_F₁ * sectorProj G src tgt bdry S_V₂ S_F₂ =
      open scoped Classical in
      if S_V₁ = S_V₂ ∧ S_F₁ = S_F₂ then sectorProj G src tgt bdry S_V₁ S_F₁ else 0 := by
  classical
  rw [sectorProj_def, sectorProj_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (faceSectorProj bdry S_F₁),
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V₂ S_F₁).symm.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (vertexSectorProj G src tgt S_V₁),
    vertexSectorProj_mul_vertexSectorProj, faceSectorProj_mul_faceSectorProj]
  by_cases hV : S_V₁ = S_V₂ <;> by_cases hF : S_F₁ = S_F₂ <;> simp [hV, hF]

private theorem star_vertexSectorProj (src tgt : E → V) (S_V : Finset V) :
    star (vertexSectorProj G src tgt S_V) = vertexSectorProj G src tgt S_V := by
  unfold vertexSectorProj
  have haux : ∀ t : Finset V,
      star (t.noncommProd (vertexFactor (G := G) src tgt S_V)
        (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _)) =
      t.noncommProd (vertexFactor src tgt S_V)
        (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _) := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      rw [show (∅ : Finset V).noncommProd (vertexFactor (G := G) src tgt S_V)
          (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _) = 1 from
        Finset.noncommProd_empty _ _, star_one]
    | cons v t hv ih =>
      have hfv : star (vertexFactor (G := G) src tgt S_V v) = vertexFactor src tgt S_V v := by
        unfold vertexFactor
        split_ifs
        · exact (isStarProjection_vertexProj src tgt v).one_sub.isSelfAdjoint.star_eq
        · exact (isStarProjection_vertexProj src tgt v).isSelfAdjoint.star_eq
      rw [show (Finset.cons v t hv).noncommProd (vertexFactor (G := G) src tgt S_V)
          (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _) =
          vertexFactor src tgt S_V v * t.noncommProd (vertexFactor src tgt S_V)
            (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _) from
        Finset.noncommProd_cons t v _ hv _, star_mul, ih, hfv]
      exact (Finset.noncommProd_commute _ _ _ _ fun w _ =>
        commute_vertexFactor src tgt S_V S_V v w).symm.eq
  exact haux Finset.univ

private theorem star_faceSectorProj (bdry : F → List (OrientedEdge E)) (S_F : Finset F) :
    star (faceSectorProj (G := G) bdry S_F) = faceSectorProj bdry S_F := by
  classical
  unfold faceSectorProj
  have haux : ∀ t : Finset F,
      star (t.noncommProd (faceFactor (G := G) bdry S_F)
        (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _)) =
      t.noncommProd (faceFactor bdry S_F)
        (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _) := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      rw [show (∅ : Finset F).noncommProd (faceFactor (G := G) bdry S_F)
          (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _) = 1 from
        Finset.noncommProd_empty _ _, star_one]
    | cons p t hp ih =>
      have hfp : star (faceFactor (G := G) bdry S_F p) = faceFactor bdry S_F p := by
        unfold faceFactor
        split_ifs
        · exact (isStarProjection_faceProj (bdry p)).one_sub.isSelfAdjoint.star_eq
        · exact (isStarProjection_faceProj (bdry p)).isSelfAdjoint.star_eq
      rw [show (Finset.cons p t hp).noncommProd (faceFactor (G := G) bdry S_F)
          (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _) =
          faceFactor bdry S_F p * t.noncommProd (faceFactor bdry S_F)
            (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _) from
        Finset.noncommProd_cons t p _ hp _, star_mul, ih, hfp]
      exact (Finset.noncommProd_commute _ _ _ _ fun q _ =>
        commute_faceFactor bdry S_F S_F p q).symm.eq
  exact haux Finset.univ

theorem isStarProjection_sectorProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V : Finset V) (S_F : Finset F) :
    IsStarProjection (sectorProj G src tgt bdry S_V S_F) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa [IsIdempotentElem] using sectorProj_mul_sectorProj src tgt hbdry S_V S_V S_F S_F
  · rw [IsSelfAdjoint, sectorProj_def, star_mul, star_vertexSectorProj, star_faceSectorProj,
      (commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V S_F).symm.eq]

theorem one_sub_vertexProj_mul_vertexSectorProj (src tgt : E → V) (S_V : Finset V) (v : V) :
    (1 - vertexProj G src tgt v) * vertexSectorProj G src tgt S_V =
      if v ∈ S_V then vertexSectorProj G src tgt S_V else 0 := by
  have hsplit : vertexSectorProj G src tgt S_V =
      vertexFactor src tgt S_V v *
        (Finset.univ.erase v).noncommProd (vertexFactor src tgt S_V)
          (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _) :=
    (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ v) _ _).symm
  rw [hsplit, ← Matrix.mul_assoc]
  have hP := isStarProjection_vertexProj (G := G) src tgt v
  unfold vertexFactor
  by_cases hv : v ∈ S_V
  · simp [hv, hP.one_sub.isIdempotentElem.eq]
  · simp [hv, hP.one_sub_mul_self]

theorem one_sub_faceProj_mul_faceSectorProj (bdry : F → List (OrientedEdge E)) (S_F : Finset F)
    (p : F) :
    (1 - faceProj (G := G) (bdry p)) * faceSectorProj bdry S_F =
      open scoped Classical in if p ∈ S_F then faceSectorProj bdry S_F else 0 := by
  classical
  have hsplit : faceSectorProj (G := G) bdry S_F =
      faceFactor bdry S_F p *
        (Finset.univ.erase p).noncommProd (faceFactor bdry S_F)
          (fun _ _ _ _ _ => commute_faceFactor bdry S_F S_F _ _) :=
    (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ p) _ _).symm
  rw [hsplit, ← Matrix.mul_assoc]
  have hP := isStarProjection_faceProj (G := G) (bdry p)
  unfold faceFactor
  by_cases hp : p ∈ S_F
  · simp [hp, hP.one_sub.isIdempotentElem.eq]
  · simp [hp, hP.one_sub_mul_self]

/-- The Hamiltonian `H` acts by the scalar `#S_V + #S_F` on the range of the joint
excitation-sector projector `sectorProj G src tgt bdry S_V S_F`. Thus that range lies in the
corresponding eigenspace of `H`, yielding an eigenvalue `#S_V + #S_F` whenever the sector projector
is nonzero. -/
theorem hamiltonian_mul_sectorProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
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
        vertexSectorProj G src tgt S_V * (1 - faceProj (bdry p)) := by
      have hc (v : V) : Commute (1 - faceProj (G := G) (bdry p)) (vertexFactor src tgt S_V v) := by
        unfold vertexFactor
        have hvf := (commute_vertexProj_faceProj (G := G) src tgt v (hbdry p)).symm
        split_ifs
        · exact Commute.sub_right (Commute.sub_left (Commute.one_left _) (Commute.one_right _))
            (Commute.sub_left (Commute.one_left _) hvf)
        · exact (Commute.one_left _).sub_left hvf
      exact (Finset.noncommProd_commute Finset.univ (vertexFactor (G := G) src tgt S_V)
        (fun _ _ _ _ _ => commute_vertexFactor src tgt S_V S_V _ _)
        (1 - faceProj (G := G) (bdry p)) fun v _ => hc v).eq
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

theorem hamiltonian_eq_sum_sectorProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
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

theorem commute_sectorProj_hamiltonian (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (S_V : Finset V) (S_F : Finset F) :
    Commute (sectorProj G src tgt bdry S_V S_F) (hamiltonian G src tgt bdry) := by
  classical
  rw [hamiltonian_eq_sum_sectorProj src tgt hbdry]
  refine Commute.sum_right _ _ _ fun S_V' _ => Commute.sum_right _ _ _ fun S_F' _ => ?_
  refine Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, sectorProj_mul_sectorProj src tgt hbdry,
    sectorProj_mul_sectorProj src tgt hbdry]
  by_cases hV : S_V = S_V' <;> by_cases hF : S_F = S_F' <;> simp [hV, hF, eq_comm]

private theorem exists_sectorProj_ne_zero_of_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p))
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (hamiltonian G src tgt bdry)) :
    ∃ S_V : Finset V, ∃ S_F : Finset F,
      sectorProj G src tgt bdry S_V S_F ≠ 0 ∧ μ = (S_V.card + S_F.card : ℕ) := by
  set H := hamiltonian G src tgt bdry
  have hH : H.IsHermitian := isHermitian_hamiltonian src tgt bdry
  rw [hH.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, hi⟩ := hμ
  set ψ : (E → G) → ℂ := ⇑(hH.eigenvectorBasis i)
  have hψ_ne : ψ ≠ 0 := by
    simpa [ψ, WithLp.ofLp_eq_zero] using hH.eigenvectorBasis.orthonormal.ne_zero i
  have hHψ : H *ᵥ ψ = (μ : ℂ) • ψ := by
    rw [← hi]
    simpa [ψ, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  have hsum : ∑ S_V : Finset V, ∑ S_F : Finset F,
      sectorProj G src tgt bdry S_V S_F *ᵥ ψ = ψ := by
    simp_rw [← sum_mulVec, sum_sectorProj, one_mulVec]
  have hex : ∃ S_V : Finset V, ∃ S_F : Finset F,
      sectorProj G src tgt bdry S_V S_F *ᵥ ψ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hψ_ne (by rw [← hsum]; simp [hall])
  obtain ⟨S_V, S_F, hne⟩ := hex
  have hPne : sectorProj G src tgt bdry S_V S_F ≠ 0 := fun h0 => hne (by simp [h0])
  have heig : ((S_V.card + S_F.card : ℕ) : ℂ) • (sectorProj G src tgt bdry S_V S_F *ᵥ ψ) =
      (μ : ℂ) • (sectorProj G src tgt bdry S_V S_F *ᵥ ψ) := by
    calc ((S_V.card + S_F.card : ℕ) : ℂ) • (sectorProj G src tgt bdry S_V S_F *ᵥ ψ)
        = (H * sectorProj G src tgt bdry S_V S_F) *ᵥ ψ := by
            rw [hamiltonian_mul_sectorProj src tgt hbdry, smul_mulVec]
      _ = (sectorProj G src tgt bdry S_V S_F * H) *ᵥ ψ := by
            rw [(commute_sectorProj_hamiltonian src tgt hbdry S_V S_F).symm.eq]
      _ = sectorProj G src tgt bdry S_V S_F *ᵥ (H *ᵥ ψ) := by rw [← mulVec_mulVec]
      _ = (μ : ℂ) • (sectorProj G src tgt bdry S_V S_F *ᵥ ψ) := by rw [hHψ, mulVec_smul]
  have hceq : ((S_V.card + S_F.card : ℕ) : ℂ) = (μ : ℂ) := smul_left_injective ℂ hne heig
  exact ⟨S_V, S_F, hPne, by exact_mod_cast hceq.symm⟩

private theorem mem_spectrum_real_hamiltonian_of_sectorProj_ne_zero (src tgt : E → V)
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p))
    {S_V : Finset V} {S_F : Finset F} (hPne : sectorProj G src tgt bdry S_V S_F ≠ 0) :
    ((S_V.card + S_F.card : ℕ) : ℝ) ∈ spectrum ℝ (hamiltonian G src tgt bdry) := by
  set H := hamiltonian G src tgt bdry
  have hvec : ∃ w : (E → G) → ℂ, sectorProj G src tgt bdry S_V S_F *ᵥ w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPne (Matrix.ext fun x y => by simpa using congrFun (hall (Pi.single y 1)) x)
  obtain ⟨w, hw⟩ := hvec
  set v := sectorProj G src tgt bdry S_V S_F *ᵥ w
  have hHv : H *ᵥ v = ((S_V.card + S_F.card : ℕ) : ℝ) • v := by
    rw [show v = sectorProj G src tgt bdry S_V S_F *ᵥ w from rfl, mulVec_mulVec,
      hamiltonian_mul_sectorProj src tgt hbdry, smul_mulVec]
    ext z; simp [Complex.real_smul]
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hzero : (algebraMap ℝ (Matrix (E → G) (E → G) ℂ) ((S_V.card + S_F.card : ℕ) : ℝ) - H) *ᵥ
      v = 0 := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hHv, sub_self]
  have h0 : (↑u⁻¹ : Matrix (E → G) (E → G) ℂ) *ᵥ
      ((algebraMap ℝ (Matrix (E → G) (E → G) ℂ) ((S_V.card + S_F.card : ℕ) : ℝ) - H) *ᵥ v) = 0 := by
    rw [hzero, mulVec_zero]
  rw [mulVec_mulVec, ← hu, Units.inv_mul, one_mulVec] at h0
  exact hw h0

/-- The real spectrum of Kitaev's Hamiltonian is the set of energies `#S_V + #S_F` of all nonzero
joint excitation sectors. -/
theorem spectrum_real_hamiltonian (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) =
      {μ : ℝ | ∃ S_V : Finset V, ∃ S_F : Finset F,
        sectorProj G src tgt bdry S_V S_F ≠ 0 ∧ μ = (S_V.card + S_F.card : ℕ)} := by
  ext μ
  refine ⟨exists_sectorProj_ne_zero_of_mem_spectrum_real_hamiltonian src tgt hbdry, ?_⟩
  rintro ⟨S_V, S_F, hPne, rfl⟩
  exact mem_spectrum_real_hamiltonian_of_sectorProj_ne_zero src tgt hbdry hPne

/-- Every eigenvalue of Kitaev's Hamiltonian is a natural number. -/
theorem spectrum_real_hamiltonian_subset_natCast (src tgt : E → V)
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) ⊆ Set.range ((↑) : ℕ → ℝ) := by
  intro μ hμ
  rw [spectrum_real_hamiltonian src tgt hbdry] at hμ
  obtain ⟨S_V, S_F, -, rfl⟩ := hμ
  exact ⟨S_V.card + S_F.card, rfl⟩

/-- `0` is always an eigenvalue of Kitaev's Hamiltonian. -/
theorem zero_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    (0 : ℝ) ∈ spectrum ℝ (hamiltonian G src tgt bdry) := by
  rw [spectrum_real_hamiltonian src tgt hbdry]
  refine ⟨∅, ∅, ?_, by simp⟩
  rw [sectorProj_empty]
  exact groundProj_ne_zero src tgt hbdry

/-- Spectral gap: every nonzero eigenvalue of Kitaev's Hamiltonian is at least `1`. -/
theorem spectral_gap_hamiltonian (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (hamiltonian G src tgt bdry)) :
    μ = 0 ∨ 1 ≤ μ := by
  obtain ⟨n, rfl⟩ := spectrum_real_hamiltonian_subset_natCast src tgt hbdry hμ
  cases n with
  | zero => exact Or.inl (by simp)
  | succ k => exact Or.inr (by exact_mod_cast Nat.succ_pos k)

private theorem one_sub_groundProj_eq_sum_sectorProj (src tgt : E → V)
    (bdry : F → List (OrientedEdge E)) :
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
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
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
        (fun _ => ()) (fun _ => ()) (fun _ => [⟨(), true⟩])) := by
  have hclosed : ∀ _ : Unit,
      IsClosedWalk (V := Unit) (E := Unit) (fun _ => ()) (fun _ => ()) [⟨(), true⟩] :=
    fun _ => IsClosedWalk.of_isWalk (.cons ⟨(), true⟩ rfl (.nil ()))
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
  simp [sectorProj_def, vertexSectorProj, faceSectorProj, vertexFactor, faceFactor, hA,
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
      simp [sectorProj_def, vertexSectorProj, vertexFactor, hA]
  · rintro rfl
    exact ⟨∅, ∅, by rw [sectorProj_empty]; exact groundProj_ne_zero _ _ hclosed, by simp⟩

end Witnesses

end TauCeti.QuantumDoubleModel
