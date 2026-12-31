/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.GroundProjector
public import TauCeti.RingTheory.Idempotents.Refinement
import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.LinearAlgebra.Matrix.Idempotent.Refinement
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Commuting Hamiltonian and integer spectrum of the quantum double model

Building on the ground projector of `QuantumDoubleModel.GroundProjector` and the noncommutative
commuting-family refinement `TauCeti.projSector` of `TauCeti.RingTheory.Idempotents.Refinement`,
this file defines Kitaev's commuting Hamiltonian `H = ∑_v (1 - A(v)) + ∑_p (1 - B(p))` and the
excitation-sector projectors `vertexSectorProj`, `faceSectorProj`, and `sectorProj`.

For a finite group `G`, finite vertex set `V`, finite edge set `E` with endpoints `src, tgt`, and
a finite face set `F` with closed oriented boundary words `bdry : F → List (E × Bool)`, `H` is
Hermitian and positive semidefinite, and its kernel coincides with the range of `groundProj`
(`ker_hamiltonian_eq_range_groundProj`, `ker_hamiltonian_ne_bot`).

For each pair of excitation subsets `(S_V, S_F)`, `sectorProj` is the product of `1 - A(v)` on
`S_V`, `A(v)` off `S_V`, `1 - B(p)` on `S_F`, and `B(p)` off `S_F`. These form a complete
orthogonal family of star projections (`completeOrthogonalIdempotents_sectorProj`,
`isStarProjection_sectorProj`) whose fixed vectors are characterized by
`sectorProj_mulVec_eq_self_iff`, and on whose ranges `H` acts by the scalar `#S_V + #S_F`
(`hamiltonian_mul_sectorProj`). This yields the spectral decomposition
`hamiltonian_eq_sum_sectorProj` (via `TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul`). Specializing
the general commuting-projector spectrum and operator-gap theorems (`TauCeti.spectrum_sum_one_sub`,
`TauCeti.spectrum_sum_one_sub_subset_natCast`,
`TauCeti.eq_zero_or_one_le_of_mem_spectrum_sum_one_sub`, and
`TauCeti.one_sub_projSector_empty_le_sum_one_sub`) yields the exact integer spectrum
`spectrum_real_hamiltonian`, `spectrum ℝ H ⊆ ℕ`, `0 ∈ spectrum ℝ H`, that every nonzero eigenvalue
is at least `1` (`eq_zero_or_one_le_of_mem_spectrum_real_hamiltonian`), and that
`H - (1 - groundProj)` is positive semidefinite (`posSemidef_hamiltonian_sub_one_sub_groundProj`).

Concrete spectrum witnesses live in
`TauCeti.Examples.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel`.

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
noncomputable def hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    Matrix (E → G) (E → G) ℂ :=
  ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj G (bdry p))

theorem hamiltonian_def (src tgt : E → V) (bdry : F → List (E × Bool)) :
    hamiltonian G src tgt bdry =
      ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj G (bdry p)) :=
  (rfl)

/-- Kitaev's Hamiltonian is positive semidefinite. -/
theorem posSemidef_hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    (hamiltonian G src tgt bdry).PosSemidef := by
  rw [hamiltonian_def]
  refine (posSemidef_sum _ fun v _ => ?_).add (posSemidef_sum _ fun p _ => ?_)
  · exact (isStarProjection_vertexProj src tgt v).one_sub.nonneg.posSemidef
  · exact (isStarProjection_faceProj (bdry p)).one_sub.nonneg.posSemidef

/-- Kitaev's Hamiltonian is Hermitian. -/
theorem isHermitian_hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    (hamiltonian G src tgt bdry).IsHermitian :=
  (posSemidef_hamiltonian src tgt bdry).isHermitian

/-- If every face boundary is a closed walk, every vertex projector commutes with `hamiltonian`. -/
theorem commute_vertexProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) (v : V) :
    Commute (vertexProj G src tgt v) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun w _ =>
      (Commute.one_right _).sub_right (commute_vertexProj src tgt v w)
  · exact Commute.sum_right _ _ _ fun p _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p))

/-- If the boundary word of face `p` is a closed walk, `B(p)` commutes with `hamiltonian`. -/
theorem commute_faceProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)} {p : F}
    (hp : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    Commute (faceProj G (bdry p)) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun v _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v hp).symm
  · exact Commute.sum_right _ _ _ fun q _ =>
      (Commute.one_right _).sub_right (commute_faceProj (bdry p) (bdry q))

private theorem hamiltonian_eq_sum_one_sub_sumElim (src tgt : E → V)
    (bdry : F → List (E × Bool)) :
    hamiltonian G src tgt bdry =
      ∑ i : V ⊕ F, (1 - Sum.elim (vertexProj G src tgt) (fun p => faceProj G (bdry p)) i) := by
  rw [hamiltonian_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

omit [Fintype V] [Fintype F] in
private theorem isStarProjection_sumElim_vertexProj_faceProj (src tgt : E → V)
    (bdry : F → List (E × Bool)) (i : V ⊕ F) :
    IsStarProjection (Sum.elim (vertexProj G src tgt) (fun p => faceProj G (bdry p)) i) := by
  rcases i with v | p
  · exact isStarProjection_vertexProj src tgt v
  · exact isStarProjection_faceProj (bdry p)

omit [Fintype V] [Fintype F] in
private theorem commute_sumElim_vertexProj_faceProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (i j : V ⊕ F) :
    Commute (Sum.elim (vertexProj G src tgt) (fun p => faceProj G (bdry p)) i)
      (Sum.elim (vertexProj G src tgt) (fun p => faceProj G (bdry p)) j) := by
  rcases i with v | p <;> rcases j with w | q
  · exact commute_vertexProj src tgt v w
  · exact commute_vertexProj_faceProj src tgt v (hbdry q)
  · exact (commute_vertexProj_faceProj src tgt w (hbdry p)).symm
  · exact commute_faceProj (bdry p) (bdry q)

/-- A vector is annihilated by `hamiltonian` iff it is fixed by every `A(v)` and every `B(p)`. -/
theorem hamiltonian_mulVec_eq_zero_iff (src tgt : E → V) (bdry : F → List (E × Bool))
    (ψ : (E → G) → ℂ) :
    hamiltonian G src tgt bdry *ᵥ ψ = 0 ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = ψ) ∧
      (∀ p : F, faceProj G (bdry p) *ᵥ ψ = ψ) := by
  rw [hamiltonian_eq_sum_one_sub_sumElim,
    Matrix.sum_one_sub_mulVec_eq_zero_iff Finset.univ
      (fun i _ => isStarProjection_sumElim_vertexProj_faceProj src tgt bdry i) ψ]
  simp only [Finset.mem_univ, forall_true_left, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- If every face boundary is a closed walk, `ker H = range P`, the common fixed-point space of all
vertex and flux projectors. -/
theorem ker_hamiltonian_eq_range_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    LinearMap.ker (hamiltonian G src tgt bdry).mulVecLin =
      LinearMap.range (groundProj G src tgt bdry).mulVecLin := by
  have hidem : IsIdempotentElem (groundProj G src tgt bdry).mulVecLin := by
    simpa only [Matrix.mulVecModuleEnd_apply] using
      (isStarProjection_groundProj src tgt hbdry).isIdempotentElem.map Matrix.mulVecModuleEnd
  ext ψ
  rw [LinearMap.mem_ker, LinearMap.IsIdempotentElem.mem_range_iff hidem, mulVecLin_apply,
    mulVecLin_apply, hamiltonian_mulVec_eq_zero_iff,
    groundProj_mulVec_eq_self_iff src tgt bdry]

/-- The kernel of Kitaev's Hamiltonian is nontrivial whenever every face boundary is a closed
walk. -/
theorem ker_hamiltonian_ne_bot (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    LinearMap.ker (hamiltonian G src tgt bdry).mulVecLin ≠ ⊥ := by
  rw [ker_hamiltonian_eq_range_groundProj src tgt hbdry]
  exact range_groundProj_ne_bot src tgt bdry

variable [DecidableEq F]

variable (G) in
/-- The vertex excitation-sector projector with violations precisely on `S_V`. -/
noncomputable def vertexSectorProj (src tgt : E → V) (S_V : Finset V) :
    Matrix (E → G) (E → G) ℂ :=
  projSector (vertexProj G src tgt) (commute_vertexProj src tgt) S_V

variable (G) in
/-- The face excitation-sector projector with violations precisely on `S_F`. -/
noncomputable def faceSectorProj (bdry : F → List (E × Bool)) (S_F : Finset F) :
    Matrix (E → G) (E → G) ℂ :=
  projSector (fun p => faceProj G (bdry p))
    (fun p q => commute_faceProj (bdry p) (bdry q)) S_F

/-- Expresses `vertexSectorProj` directly as a `TauCeti.projSector`. -/
theorem vertexSectorProj_eq_projSector (src tgt : E → V) (S_V : Finset V) :
    vertexSectorProj G src tgt S_V =
      projSector (vertexProj G src tgt) (commute_vertexProj src tgt) S_V :=
  (rfl)

/-- Expresses `faceSectorProj` directly as a `TauCeti.projSector`. -/
theorem faceSectorProj_eq_projSector (bdry : F → List (E × Bool))
    (S_F : Finset F) :
    faceSectorProj G bdry S_F =
      projSector (fun p => faceProj G (bdry p))
        (fun p q => commute_faceProj (bdry p) (bdry q)) S_F :=
  (rfl)

/-- Defining `Finset.noncommProd` formula for `vertexSectorProj`. -/
theorem vertexSectorProj_def (src tgt : E → V) (S_V : Finset V) :
    vertexSectorProj G src tgt S_V =
      Finset.univ.noncommProd
        (fun v => if v ∈ S_V then 1 - vertexProj G src tgt v else vertexProj G src tgt v)
        (fun v₁ _ v₂ _ _ =>
          (commute_vertexProj src tgt v₁ v₂).ite_one_sub (v₁ ∈ S_V) (v₂ ∈ S_V)) := by
  rw [vertexSectorProj_eq_projSector, projSector_def]

/-- Defining `Finset.noncommProd` formula for `faceSectorProj`. -/
theorem faceSectorProj_def (bdry : F → List (E × Bool)) (S_F : Finset F) :
    faceSectorProj G bdry S_F =
      Finset.univ.noncommProd
        (fun p => if p ∈ S_F then 1 - faceProj G (bdry p) else faceProj G (bdry p))
        (fun p₁ _ p₂ _ _ =>
          (commute_faceProj (bdry p₁) (bdry p₂)).ite_one_sub (p₁ ∈ S_F) (p₂ ∈ S_F)) := by
  rw [faceSectorProj_eq_projSector, projSector_def]

/-- The empty vertex excitation sector is the global gauge projector `gaugeProj`. -/
@[simp]
theorem vertexSectorProj_empty (src tgt : E → V) :
    vertexSectorProj G src tgt ∅ = gaugeProj G src tgt := by
  rw [vertexSectorProj_eq_projSector, projSector_empty, gaugeProj_eq_noncommProd_vertexProj]

/-- The empty face excitation sector is the global flatness projector `flatProj`. -/
@[simp]
theorem faceSectorProj_empty (bdry : F → List (E × Bool)) :
    faceSectorProj G bdry ∅ = flatProj G bdry := by
  rw [faceSectorProj_eq_projSector, projSector_empty, flatProj_eq_noncommProd_faceProj]

/-- The vertex excitation-sector projectors form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_vertexSectorProj (src tgt : E → V) :
    CompleteOrthogonalIdempotents (vertexSectorProj G src tgt) := by
  have heq : vertexSectorProj G src tgt =
      projSector (vertexProj G src tgt) (commute_vertexProj src tgt) :=
    funext fun S_V => vertexSectorProj_eq_projSector src tgt S_V
  rw [heq]
  exact completeOrthogonalIdempotents_projSector (commute_vertexProj (G := G) src tgt)
    (fun v => (isStarProjection_vertexProj src tgt v).isIdempotentElem)

/-- The face excitation-sector projectors form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_faceSectorProj (bdry : F → List (E × Bool)) :
    CompleteOrthogonalIdempotents (faceSectorProj G bdry) := by
  have h := completeOrthogonalIdempotents_projSector
    (fun p q => commute_faceProj (G := G) (bdry p) (bdry q))
    (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem)
  have heq : faceSectorProj G bdry =
      projSector (fun p => faceProj G (bdry p))
        (fun p q => commute_faceProj (bdry p) (bdry q)) :=
    funext fun S_F => faceSectorProj_eq_projSector bdry S_F
  rwa [heq]

/-- Every vertex excitation-sector projector is an orthogonal projection. -/
theorem isStarProjection_vertexSectorProj (src tgt : E → V) (S_V : Finset V) :
    IsStarProjection (vertexSectorProj G src tgt S_V) := by
  rw [vertexSectorProj_eq_projSector]
  exact isStarProjection_projSector _ (isStarProjection_vertexProj (G := G) src tgt) S_V

/-- Every face excitation-sector projector is an orthogonal projection. -/
theorem isStarProjection_faceSectorProj (bdry : F → List (E × Bool)) (S_F : Finset F) :
    IsStarProjection (faceSectorProj G bdry S_F) := by
  rw [faceSectorProj_eq_projSector]
  exact isStarProjection_projSector _ (fun p => isStarProjection_faceProj (G := G) (bdry p)) S_F

/-- If every face boundary is a closed walk, every vertex sector projector commutes with every face
sector projector. -/
theorem commute_vertexSectorProj_faceSectorProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    Commute (vertexSectorProj G src tgt S_V) (faceSectorProj G bdry S_F) := by
  rw [vertexSectorProj_eq_projSector, faceSectorProj_eq_projSector]
  exact commute_projSector_right _ S_F fun p =>
    (commute_projSector_right _ S_V fun v =>
      (commute_vertexProj_faceProj (G := G) src tgt v (hbdry p)).symm).symm

/-- Fixed-point characterization of a vertex excitation-sector projector. -/
theorem vertexSectorProj_mulVec_eq_self_iff (src tgt : E → V) (S_V : Finset V)
    (ψ : (E → G) → ℂ) :
    vertexSectorProj G src tgt S_V *ᵥ ψ = ψ ↔
      ∀ v : V, vertexProj G src tgt v *ᵥ ψ = if v ∈ S_V then 0 else ψ := by
  rw [vertexSectorProj_eq_projSector]
  exact projSector_mulVec_eq_self_iff _
    (fun v => (isStarProjection_vertexProj src tgt v).isIdempotentElem) S_V ψ

/-- Fixed-point characterization of a face excitation-sector projector. -/
theorem faceSectorProj_mulVec_eq_self_iff (bdry : F → List (E × Bool)) (S_F : Finset F)
    (ψ : (E → G) → ℂ) :
    faceSectorProj G bdry S_F *ᵥ ψ = ψ ↔
      ∀ p : F, faceProj G (bdry p) *ᵥ ψ = if p ∈ S_F then 0 else ψ := by
  rw [faceSectorProj_eq_projSector]
  exact projSector_mulVec_eq_self_iff _
    (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem) S_F ψ

variable (G) in
/-- The product `vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F`. When every face
boundary is a closed walk, this is the joint orthogonal excitation-sector projector with vertex
violations `S_V` and face violations `S_F` (`isStarProjection_sectorProj`). -/
noncomputable def sectorProj (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) : Matrix (E → G) (E → G) ℂ :=
  vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F

theorem sectorProj_def (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) :
    sectorProj G src tgt bdry S_V S_F =
      vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F :=
  (rfl)

/-- The operator for empty violation sets is `groundProj`. -/
@[simp]
theorem sectorProj_empty (src tgt : E → V) (bdry : F → List (E × Bool)) :
    sectorProj G src tgt bdry ∅ ∅ = groundProj G src tgt bdry := by
  rw [sectorProj_def, vertexSectorProj_empty, faceSectorProj_empty, groundProj_def]

/-- The operators `sectorProj G src tgt bdry S_V S_F` sum to `1`. -/
@[simp]
theorem sum_sectorProj (src tgt : E → V) (bdry : F → List (E × Bool)) :
    ∑ S_V : Finset V, ∑ S_F : Finset F, sectorProj G src tgt bdry S_V S_F = 1 := by
  simp_rw [sectorProj_def]
  rw [← Fintype.sum_mul_sum,
    (completeOrthogonalIdempotents_vertexSectorProj src tgt).complete,
    (completeOrthogonalIdempotents_faceSectorProj bdry).complete, Matrix.one_mul]

/-- If every face boundary is a closed walk, the joint excitation-sector projectors form a complete
orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_sectorProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    CompleteOrthogonalIdempotents
      (fun x : Finset V × Finset F => sectorProj G src tgt bdry x.1 x.2) :=
  (completeOrthogonalIdempotents_vertexSectorProj src tgt).mul_of_commute
    (completeOrthogonalIdempotents_faceSectorProj bdry)
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry)

/-- Mutual orthogonality and idempotence of the joint excitation-sector projectors when every face
boundary is a closed walk. -/
theorem sectorProj_mul_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (S_V₁ S_V₂ : Finset V) (S_F₁ S_F₂ : Finset F) :
    sectorProj G src tgt bdry S_V₁ S_F₁ * sectorProj G src tgt bdry S_V₂ S_F₂ =
      if S_V₁ = S_V₂ ∧ S_F₁ = S_F₂ then sectorProj G src tgt bdry S_V₁ S_F₁ else 0 := by
  simpa [Prod.ext_iff] using
    (completeOrthogonalIdempotents_sectorProj src tgt hbdry).mul_eq (S_V₁, S_F₁) (S_V₂, S_F₂)

/-- If every face boundary is a closed walk, every joint excitation-sector projector is an
orthogonal projection. -/
theorem isStarProjection_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    IsStarProjection (sectorProj G src tgt bdry S_V S_F) :=
  (isStarProjection_vertexSectorProj src tgt S_V).mul
    (isStarProjection_faceSectorProj bdry S_F)
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V S_F)

theorem one_sub_vertexProj_mul_vertexSectorProj (src tgt : E → V) (S_V : Finset V) (v : V) :
    (1 - vertexProj G src tgt v) * vertexSectorProj G src tgt S_V =
      if v ∈ S_V then vertexSectorProj G src tgt S_V else 0 := by
  rw [vertexSectorProj_eq_projSector]
  exact one_sub_mul_projSector _ S_V (isStarProjection_vertexProj src tgt v).isIdempotentElem

theorem one_sub_faceProj_mul_faceSectorProj (bdry : F → List (E × Bool)) (S_F : Finset F)
    (p : F) :
    (1 - faceProj G (bdry p)) * faceSectorProj G bdry S_F =
      if p ∈ S_F then faceSectorProj G bdry S_F else 0 := by
  rw [faceSectorProj_eq_projSector]
  exact one_sub_mul_projSector (P := fun q => faceProj G (bdry q)) _ S_F (i := p)
    (isStarProjection_faceProj (bdry p)).isIdempotentElem

/-- A vector is fixed by `sectorProj S_V S_F` iff each `A(v)` kills it for `v ∈ S_V` and fixes it
otherwise, and each `B(p)` kills it for `p ∈ S_F` and fixes it otherwise. -/
theorem sectorProj_mulVec_eq_self_iff (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) (ψ : (E → G) → ℂ) :
    sectorProj G src tgt bdry S_V S_F *ᵥ ψ = ψ ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = if v ∈ S_V then 0 else ψ) ∧
      (∀ p : F, faceProj G (bdry p) *ᵥ ψ = if p ∈ S_F then 0 else ψ) := by
  rw [sectorProj_def,
    (isStarProjection_vertexSectorProj src tgt S_V).mul_mulVec_eq_self_iff
      (isStarProjection_faceSectorProj bdry S_F) ψ,
    vertexSectorProj_mulVec_eq_self_iff, faceSectorProj_mulVec_eq_self_iff]

/-- If every face boundary is a closed walk, the Hamiltonian `H` acts by the scalar `#S_V + #S_F`
on the range of `sectorProj G src tgt bdry S_V S_F`. Thus that range lies in the corresponding
eigenspace of `H`, yielding an eigenvalue `#S_V + #S_F` whenever the sector projector is
nonzero. -/
theorem hamiltonian_mul_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    hamiltonian G src tgt bdry * sectorProj G src tgt bdry S_V S_F =
      ((S_V.card + S_F.card : ℕ) : ℂ) • sectorProj G src tgt bdry S_V S_F := by
  rw [hamiltonian_def, sectorProj_def, Matrix.add_mul]
  have hV : (∑ v : V, (1 - vertexProj G src tgt v)) *
      (vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F) =
      (S_V.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F) := by
    rw [← Matrix.mul_assoc, vertexSectorProj_eq_projSector,
      sum_one_sub_mul_projSector _
        (fun v => (isStarProjection_vertexProj src tgt v).isIdempotentElem),
      smul_mul_assoc, Nat.cast_smul_eq_nsmul ℂ]
  have hF : (∑ p : F, (1 - faceProj G (bdry p))) *
      (vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F) =
      (S_F.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj G bdry S_F) := by
    rw [(commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V S_F).eq, ← Matrix.mul_assoc,
      faceSectorProj_eq_projSector,
      sum_one_sub_mul_projSector _ (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem),
      smul_mul_assoc, Nat.cast_smul_eq_nsmul ℂ]
  rw [hV, hF, ← add_smul, Nat.cast_add]

omit [DecidableEq F] in
/-- If every face boundary is a closed walk, `hamiltonian` annihilates `groundProj`. -/
theorem hamiltonian_mul_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    hamiltonian G src tgt bdry * groundProj G src tgt bdry = 0 := by
  classical
  simpa only [sectorProj_empty, Finset.card_empty, add_zero, Nat.cast_zero, zero_smul] using
    hamiltonian_mul_sectorProj src tgt hbdry ∅ ∅

omit [DecidableEq F] in
/-- If every face boundary is a closed walk, `groundProj` commutes with `hamiltonian`. -/
theorem commute_groundProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    Commute (groundProj G src tgt bdry) (hamiltonian G src tgt bdry) :=
  ((isHermitian_hamiltonian src tgt bdry).isSelfAdjoint.commute_of_mul_eq_zero
    (isStarProjection_groundProj src tgt hbdry).isSelfAdjoint
    (hamiltonian_mul_groundProj src tgt hbdry)).symm

/-- Expansion of `H` as the sum of the sector operators `sectorProj` weighted by `#S_V + #S_F`.
This holds unconditionally; when every face boundary is a closed walk, it is the spectral
decomposition of `H`. -/
theorem hamiltonian_eq_sum_sectorProj (src tgt : E → V) (bdry : F → List (E × Bool)) :
    hamiltonian G src tgt bdry =
      ∑ S_V : Finset V, ∑ S_F : Finset F,
        ((S_V.card + S_F.card : ℕ) : ℂ) • sectorProj G src tgt bdry S_V S_F := by
  rw [hamiltonian_def,
    sum_one_sub_eq_sum_card_nsmul_projSector (commute_vertexProj src tgt),
    sum_one_sub_eq_sum_card_nsmul_projSector (fun p q => commute_faceProj (bdry p) (bdry q))]
  simp_rw [← vertexSectorProj_eq_projSector, ← faceSectorProj_eq_projSector,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul
    (completeOrthogonalIdempotents_vertexSectorProj src tgt).complete
    (completeOrthogonalIdempotents_faceSectorProj bdry).complete,
    Fintype.sum_prod_type]
  simp_rw [← Nat.cast_add, ← sectorProj_def]

/-- If every face boundary is a closed walk, every sector projector commutes with `hamiltonian`. -/
theorem commute_sectorProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    Commute (sectorProj G src tgt bdry S_V S_F) (hamiltonian G src tgt bdry) := by
  refine (((isHermitian_hamiltonian src tgt bdry).isSelfAdjoint.commute_iff
    (isStarProjection_sectorProj src tgt hbdry S_V S_F).isSelfAdjoint).mpr ?_).symm
  rw [hamiltonian_mul_sectorProj src tgt hbdry]
  exact (IsSelfAdjoint.natCast _).smul
    (isStarProjection_sectorProj src tgt hbdry S_V S_F).isSelfAdjoint

/-- If every face boundary is a closed walk, the real spectrum of Kitaev's Hamiltonian is the set
of energies `#S_V + #S_F` of all nonzero joint excitation sectors. -/
theorem spectrum_real_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) =
      {μ : ℝ | ∃ S_V : Finset V, ∃ S_F : Finset F,
        sectorProj G src tgt bdry S_V S_F ≠ 0 ∧ μ = (S_V.card + S_F.card : ℕ)} := by
  have hcomm := commute_sumElim_vertexProj_faceProj (G := G) src tgt hbdry
  have hidem := fun i =>
    (isStarProjection_sumElim_vertexProj_faceProj (G := G) src tgt bdry i).isIdempotentElem
  rw [hamiltonian_eq_sum_one_sub_sumElim, TauCeti.spectrum_sum_one_sub hcomm hidem]
  ext μ
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.toLeft, S.toRight, ?_, by rw [Finset.card_toLeft_add_card_toRight]⟩
    rw [sectorProj_def, vertexSectorProj_eq_projSector, faceSectorProj_eq_projSector,
      ← TauCeti.projSector_sumElim hcomm, Finset.toLeft_disjSum_toRight]
    exact hS
  · rintro ⟨S_V, S_F, hne, rfl⟩
    refine ⟨S_V.disjSum S_F, ?_, by dsimp only; rw [Finset.card_disjSum]⟩
    change projSector _ hcomm (S_V.disjSum S_F) ≠ 0
    rw [TauCeti.projSector_sumElim hcomm, ← vertexSectorProj_eq_projSector,
      ← faceSectorProj_eq_projSector, ← sectorProj_def]
    exact hne

omit [DecidableEq F] in
/-- If every face boundary is a closed walk, every eigenvalue of Kitaev's Hamiltonian is a natural
number. -/
theorem spectrum_real_hamiltonian_subset_natCast (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) ⊆ Set.range ((↑) : ℕ → ℝ) := by
  rw [hamiltonian_eq_sum_one_sub_sumElim]
  exact TauCeti.spectrum_sum_one_sub_subset_natCast
    (commute_sumElim_vertexProj_faceProj src tgt hbdry)
    fun i => (isStarProjection_sumElim_vertexProj_faceProj src tgt bdry i).isIdempotentElem

omit [DecidableEq F] in
/-- If every face boundary is a closed walk, `0` is always an eigenvalue of Kitaev's
Hamiltonian. -/
theorem zero_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    (0 : ℝ) ∈ spectrum ℝ (hamiltonian G src tgt bdry) := by
  classical
  rw [spectrum_real_hamiltonian src tgt hbdry]
  refine ⟨∅, ∅, ?_, by simp⟩
  rw [sectorProj_empty]
  exact groundProj_ne_zero src tgt bdry

omit [DecidableEq F] in
/-- Spectral gap (when every face boundary is a closed walk): every element of
`spectrum ℝ (hamiltonian G src tgt bdry)` is either `0` or at least `1`. -/
theorem eq_zero_or_one_le_of_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (hamiltonian G src tgt bdry)) :
    μ = 0 ∨ 1 ≤ μ := by
  rw [hamiltonian_eq_sum_one_sub_sumElim] at hμ
  exact TauCeti.eq_zero_or_one_le_of_mem_spectrum_sum_one_sub
    (commute_sumElim_vertexProj_faceProj src tgt hbdry)
    (fun i => (isStarProjection_sumElim_vertexProj_faceProj src tgt bdry i).isIdempotentElem) hμ

omit [DecidableEq F] in
/-- Operator-order spectral gap (when every face boundary is a closed walk): `H - (1 - P)` is
positive semidefinite. -/
theorem posSemidef_hamiltonian_sub_one_sub_groundProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    (hamiltonian G src tgt bdry - (1 - groundProj G src tgt bdry)).PosSemidef := by
  classical
  have hcomm := commute_sumElim_vertexProj_faceProj (G := G) src tgt hbdry
  have hle := TauCeti.one_sub_projSector_empty_le_sum_one_sub hcomm
    (isStarProjection_sumElim_vertexProj_faceProj src tgt bdry)
  have hP0 : projSector (Sum.elim (vertexProj G src tgt) (fun p => faceProj G (bdry p)))
      hcomm ∅ = groundProj G src tgt bdry := by
    have hdisj : (∅ : Finset V).disjSum (∅ : Finset F) = ∅ := by simp
    rw [← hdisj, TauCeti.projSector_sumElim hcomm, ← vertexSectorProj_eq_projSector,
      ← faceSectorProj_eq_projSector, vertexSectorProj_empty, faceSectorProj_empty,
      groundProj_def]
  rw [hP0, ← hamiltonian_eq_sum_one_sub_sumElim] at hle
  exact Matrix.le_iff.mp hle

end HamiltonianAndSpectrum

end TauCeti.QuantumDoubleModel
