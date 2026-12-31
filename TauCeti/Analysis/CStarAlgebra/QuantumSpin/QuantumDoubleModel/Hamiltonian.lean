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
`hamiltonian_eq_sum_sectorProj` and the exact integer spectrum via
`CompleteOrthogonalIdempotents.spectrum_sum_smul` (`spectrum_real_hamiltonian`). Consequently,
`spectrum ℝ H ⊆ ℕ`, `0 ∈ spectrum ℝ H`, every nonzero eigenvalue is at least `1`
(`eq_zero_or_one_le_of_mem_spectrum_real_hamiltonian`), and `H - (1 - groundProj)` is positive
semidefinite (`posSemidef_hamiltonian_sub_one_sub_groundProj`).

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
  ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj (bdry p))

theorem hamiltonian_def (src tgt : E → V) (bdry : F → List (E × Bool)) :
    hamiltonian G src tgt bdry =
      ∑ v : V, (1 - vertexProj G src tgt v) + ∑ p : F, (1 - faceProj (bdry p)) :=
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
    Commute (faceProj (G := G) (bdry p)) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun v _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v hp).symm
  · exact Commute.sum_right _ _ _ fun q _ =>
      (Commute.one_right _).sub_right (commute_faceProj (bdry p) (bdry q))

/-- A vector is annihilated by `hamiltonian` iff it is fixed by every `A(v)` and every `B(p)`. -/
theorem hamiltonian_mulVec_eq_zero_iff (src tgt : E → V) (bdry : F → List (E × Bool))
    (ψ : (E → G) → ℂ) :
    hamiltonian G src tgt bdry *ᵥ ψ = 0 ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = ψ) ∧
      (∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ = ψ) := by
  let P : V ⊕ F → Matrix (E → G) (E → G) ℂ :=
    Sum.elim (vertexProj G src tgt) (fun p => faceProj (G := G) (bdry p))
  have hH : hamiltonian G src tgt bdry = ∑ i : V ⊕ F, (1 - P i) := by
    rw [hamiltonian_def, Fintype.sum_sum_type]
    rfl
  have hP : ∀ i : V ⊕ F, IsStarProjection (P i) :=
    Sum.forall.mpr
      ⟨isStarProjection_vertexProj src tgt, fun p => isStarProjection_faceProj (bdry p)⟩
  rw [hH, Matrix.sum_one_sub_mulVec_eq_zero_iff Finset.univ (fun i _ => hP i) ψ]
  simp only [Finset.mem_univ, forall_true_left, Sum.forall]
  rfl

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

/-- Expresses `vertexSectorProj` directly as a `TauCeti.projSector`. -/
theorem vertexSectorProj_eq_projSector (src tgt : E → V) (S_V : Finset V) :
    vertexSectorProj G src tgt S_V =
      projSector (vertexProj G src tgt) (commute_vertexProj src tgt) S_V :=
  (rfl)

/-- Expresses `faceSectorProj` directly as a `TauCeti.projSector`. -/
theorem faceSectorProj_eq_projSector [DecidableEq F] (bdry : F → List (E × Bool))
    (S_F : Finset F) :
    faceSectorProj (G := G) bdry S_F =
      projSector (fun p => faceProj (G := G) (bdry p))
        (fun p q => commute_faceProj (bdry p) (bdry q)) S_F := by
  rw [faceSectorProj]
  convert rfl

/-- Defining `Finset.noncommProd` formula for `vertexSectorProj`. -/
theorem vertexSectorProj_def (src tgt : E → V) (S_V : Finset V) :
    vertexSectorProj G src tgt S_V =
      Finset.univ.noncommProd
        (fun v => if v ∈ S_V then 1 - vertexProj G src tgt v else vertexProj G src tgt v)
        (fun v₁ _ v₂ _ _ =>
          (commute_vertexProj src tgt v₁ v₂).ite_one_sub (v₁ ∈ S_V) (v₂ ∈ S_V)) := by
  rw [vertexSectorProj_eq_projSector, projSector_def]

/-- Defining `Finset.noncommProd` formula for `faceSectorProj`. -/
theorem faceSectorProj_def [DecidableEq F] (bdry : F → List (E × Bool)) (S_F : Finset F) :
    faceSectorProj (G := G) bdry S_F =
      Finset.univ.noncommProd
        (fun p => if p ∈ S_F then 1 - faceProj (G := G) (bdry p) else faceProj (bdry p))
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
    faceSectorProj (G := G) bdry ∅ = flatProj bdry := by
  classical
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
    CompleteOrthogonalIdempotents (faceSectorProj (G := G) bdry) := by
  classical
  have h := completeOrthogonalIdempotents_projSector
    (fun p q => commute_faceProj (G := G) (bdry p) (bdry q))
    (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem)
  have heq : faceSectorProj (G := G) bdry =
      projSector (fun p => faceProj (G := G) (bdry p))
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
    IsStarProjection (faceSectorProj (G := G) bdry S_F) := by
  classical
  rw [faceSectorProj_eq_projSector]
  exact isStarProjection_projSector _ (fun p => isStarProjection_faceProj (G := G) (bdry p)) S_F

/-- If every face boundary is a closed walk, every vertex sector projector commutes with every face
sector projector. -/
theorem commute_vertexSectorProj_faceSectorProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    Commute (vertexSectorProj G src tgt S_V) (faceSectorProj bdry S_F) := by
  classical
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
    faceSectorProj (G := G) bdry S_F *ᵥ ψ = ψ ↔
      open scoped Classical in
      ∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ = if p ∈ S_F then 0 else ψ := by
  classical
  rw [faceSectorProj_eq_projSector]
  exact projSector_mulVec_eq_self_iff _
    (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem) S_F ψ

variable (G) in
/-- The product `vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F`. When every face
boundary is a closed walk, this is the joint orthogonal excitation-sector projector with vertex
violations `S_V` and face violations `S_F` (`isStarProjection_sectorProj`). -/
noncomputable def sectorProj (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) : Matrix (E → G) (E → G) ℂ :=
  vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F

theorem sectorProj_def (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) :
    sectorProj G src tgt bdry S_V S_F =
      vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F :=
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
      open scoped Classical in
      if S_V₁ = S_V₂ ∧ S_F₁ = S_F₂ then sectorProj G src tgt bdry S_V₁ S_F₁ else 0 := by
  classical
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
    (1 - faceProj (G := G) (bdry p)) * faceSectorProj bdry S_F =
      open scoped Classical in if p ∈ S_F then faceSectorProj bdry S_F else 0 := by
  classical
  rw [faceSectorProj_eq_projSector]
  exact one_sub_mul_projSector (P := fun q => faceProj (G := G) (bdry q)) _ S_F (i := p)
    (isStarProjection_faceProj (bdry p)).isIdempotentElem

/-- A vector is fixed by `sectorProj S_V S_F` iff each `A(v)` kills it for `v ∈ S_V` and fixes it
otherwise, and each `B(p)` kills it for `p ∈ S_F` and fixes it otherwise. -/
theorem sectorProj_mulVec_eq_self_iff (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) (ψ : (E → G) → ℂ) :
    sectorProj G src tgt bdry S_V S_F *ᵥ ψ = ψ ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = if v ∈ S_V then 0 else ψ) ∧
      (∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ =
        open scoped Classical in if p ∈ S_F then 0 else ψ) := by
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
  classical
  rw [hamiltonian_def, sectorProj_def, Matrix.add_mul]
  have hV : (∑ v : V, (1 - vertexProj G src tgt v)) *
      (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) =
      (S_V.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) := by
    rw [← Matrix.mul_assoc, vertexSectorProj_eq_projSector,
      sum_one_sub_mul_projSector _
        (fun v => (isStarProjection_vertexProj src tgt v).isIdempotentElem),
      smul_mul_assoc, Nat.cast_smul_eq_nsmul ℂ]
  have hF : (∑ p : F, (1 - faceProj (G := G) (bdry p))) *
      (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) =
      (S_F.card : ℂ) • (vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F) := by
    rw [(commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V S_F).eq, ← Matrix.mul_assoc,
      faceSectorProj_eq_projSector,
      sum_one_sub_mul_projSector _ (fun p => (isStarProjection_faceProj (bdry p)).isIdempotentElem),
      smul_mul_assoc, Nat.cast_smul_eq_nsmul ℂ]
  rw [hV, hF, ← add_smul, Nat.cast_add]

/-- If every face boundary is a closed walk, `hamiltonian` annihilates `groundProj`. -/
theorem hamiltonian_mul_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    hamiltonian G src tgt bdry * groundProj G src tgt bdry = 0 := by
  simpa only [sectorProj_empty, Finset.card_empty, add_zero, Nat.cast_zero, zero_smul] using
    hamiltonian_mul_sectorProj src tgt hbdry ∅ ∅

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
  classical
  have hV : ∑ v : V, (1 - vertexProj G src tgt v) =
      ∑ S_V : Finset V, ∑ S_F : Finset F, (S_V.card : ℂ) • sectorProj G src tgt bdry S_V S_F := by
    calc ∑ v : V, (1 - vertexProj G src tgt v)
        = (∑ S_V : Finset V, S_V.card • vertexSectorProj G src tgt S_V) *
            ∑ S_F : Finset F, faceSectorProj (G := G) bdry S_F := by
            rw [(completeOrthogonalIdempotents_faceSectorProj bdry).complete, Matrix.mul_one]
            simp_rw [vertexSectorProj_eq_projSector]
            exact sum_one_sub_eq_sum_card_nsmul_projSector (commute_vertexProj src tgt)
      _ = ∑ S_V : Finset V, ∑ S_F : Finset F,
            (S_V.card : ℂ) • sectorProj G src tgt bdry S_V S_F := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S_V _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S_F _ => ?_
            rw [smul_mul_assoc, Nat.cast_smul_eq_nsmul ℂ, sectorProj_def]
  have hF : ∑ p : F, (1 - faceProj (G := G) (bdry p)) =
      ∑ S_V : Finset V, ∑ S_F : Finset F, (S_F.card : ℂ) • sectorProj G src tgt bdry S_V S_F := by
    calc ∑ p : F, (1 - faceProj (G := G) (bdry p))
        = (∑ S_V : Finset V, vertexSectorProj G src tgt S_V) *
            ∑ S_F : Finset F, S_F.card • faceSectorProj (G := G) bdry S_F := by
            rw [(completeOrthogonalIdempotents_vertexSectorProj src tgt).complete, Matrix.one_mul]
            simp_rw [faceSectorProj_eq_projSector]
            exact sum_one_sub_eq_sum_card_nsmul_projSector
              (fun p q => commute_faceProj (bdry p) (bdry q))
      _ = ∑ S_V : Finset V, ∑ S_F : Finset F,
            (S_F.card : ℂ) • sectorProj G src tgt bdry S_V S_F := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S_V _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S_F _ => ?_
            rw [mul_smul_comm, Nat.cast_smul_eq_nsmul ℂ, sectorProj_def]
  rw [hamiltonian_def, hV, hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S_V _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S_F _ => ?_
  rw [← add_smul, Nat.cast_add]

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
  have hH : hamiltonian G src tgt bdry =
      ∑ x : Finset V × Finset F,
        ((x.1.card + x.2.card : ℕ) : ℝ) • sectorProj G src tgt bdry x.1 x.2 := by
    rw [hamiltonian_eq_sum_sectorProj src tgt bdry, Fintype.sum_prod_type]
    simp_rw [Nat.cast_smul_eq_nsmul]
  rw [hH, (completeOrthogonalIdempotents_sectorProj src tgt hbdry).spectrum_sum_smul]
  ext μ
  simp [Prod.exists, eq_comm]

/-- If every face boundary is a closed walk, every eigenvalue of Kitaev's Hamiltonian is a natural
number. -/
theorem spectrum_real_hamiltonian_subset_natCast (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) ⊆ Set.range ((↑) : ℕ → ℝ) := by
  intro μ hμ
  rw [spectrum_real_hamiltonian src tgt hbdry] at hμ
  obtain ⟨S_V, S_F, -, rfl⟩ := hμ
  exact ⟨S_V.card + S_F.card, rfl⟩

/-- If every face boundary is a closed walk, `0` is always an eigenvalue of Kitaev's
Hamiltonian. -/
theorem zero_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    (0 : ℝ) ∈ spectrum ℝ (hamiltonian G src tgt bdry) := by
  rw [spectrum_real_hamiltonian src tgt hbdry]
  refine ⟨∅, ∅, ?_, by simp⟩
  rw [sectorProj_empty]
  exact groundProj_ne_zero src tgt bdry

/-- Spectral gap (when every face boundary is a closed walk): every element of
`spectrum ℝ (hamiltonian G src tgt bdry)` is either `0` or at least `1`. -/
theorem eq_zero_or_one_le_of_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (hamiltonian G src tgt bdry)) :
    μ = 0 ∨ 1 ≤ μ := by
  obtain ⟨n, rfl⟩ := spectrum_real_hamiltonian_subset_natCast src tgt hbdry hμ
  cases n with
  | zero => exact Or.inl (by simp)
  | succ k => exact Or.inr (by exact_mod_cast Nat.succ_pos k)

/-- Operator-order spectral gap (when every face boundary is a closed walk): `H - (1 - P)` is
positive semidefinite. -/
theorem posSemidef_hamiltonian_sub_one_sub_groundProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    (hamiltonian G src tgt bdry - (1 - groundProj G src tgt bdry)).PosSemidef := by
  classical
  have hcompl : (1 - groundProj G src tgt bdry : Matrix (E → G) (E → G) ℂ) =
      ∑ x ∈ Finset.univ.erase ((∅ : Finset V), (∅ : Finset F)),
        sectorProj G src tgt bdry x.1 x.2 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ ((∅ : Finset V), (∅ : Finset F))),
      (completeOrthogonalIdempotents_sectorProj src tgt hbdry).complete, sectorProj_empty]
  have hH : hamiltonian G src tgt bdry =
      ∑ x ∈ Finset.univ.erase ((∅ : Finset V), (∅ : Finset F)),
        ((x.1.card + x.2.card : ℕ) : ℂ) • sectorProj G src tgt bdry x.1 x.2 := by
    rw [hamiltonian_eq_sum_sectorProj src tgt bdry, ← Fintype.sum_prod_type',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ((∅ : Finset V), (∅ : Finset F)))]
    simp
  rw [hH, hcompl, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun x hx => ?_
  have hne : x ≠ (∅, ∅) := Finset.ne_of_mem_erase hx
  have hpos : 1 ≤ x.1.card + x.2.card := by
    by_contra hlt
    exact hne (Prod.ext (Finset.card_eq_zero.mp (by omega)) (Finset.card_eq_zero.mp (by omega)))
  have hdiff : ((x.1.card + x.2.card : ℕ) : ℂ) • sectorProj G src tgt bdry x.1 x.2 -
      sectorProj G src tgt bdry x.1 x.2 =
      ((x.1.card + x.2.card - 1 : ℕ) : ℝ) • sectorProj G src tgt bdry x.1 x.2 := by
    simp only [Nat.cast_smul_eq_nsmul, sub_nsmul _ hpos, one_nsmul, sub_eq_add_neg]
  rw [hdiff]
  exact (isStarProjection_sectorProj src tgt hbdry x.1 x.2).nonneg.posSemidef.smul
    (Nat.cast_nonneg _)

end HamiltonianAndSpectrum

end TauCeti.QuantumDoubleModel
