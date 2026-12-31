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
import Mathlib.Algebra.Order.Star.Basic
import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.RingTheory.Idempotents.Refinement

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

section Helpers

/-- A sum of complements `1 - P i` of star projections kills `ψ` iff every `P i` fixes `ψ`. -/
private theorem sum_one_sub_mulVec_eq_zero_iff {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {P : ι → Matrix n n ℂ} (hP : ∀ i, IsStarProjection (P i)) (ψ : n → ℂ) :
    (∑ i : ι, (1 - P i)) *ᵥ ψ = 0 ↔ ∀ i : ι, P i *ᵥ ψ = ψ := by
  classical
  have hpsd (i : ι) : (1 - P i).PosSemidef := (hP i).one_sub.nonneg.posSemidef
  constructor
  · intro h i
    have hrem : ((∑ j : ι, (1 - P j)) - (1 - P i)).PosSemidef := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      exact posSemidef_sum _ fun j _ => hpsd j
    have hi : (1 - P i) *ᵥ ψ = 0 := (hpsd i).mulVec_eq_zero_of_posSemidef_sub hrem h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hi
    exact hi.symm
  · intro h
    rw [sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [sub_mulVec, one_mulVec, h i, sub_self]

/-- Characterization of the fixed vectors of a commuting-family sector projector. -/
private theorem projSector_mulVec_eq_self_iff {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {P : ι → Matrix n n ℂ}
    (hcomm : ∀ i j, Commute (P i) (P j)) (hidem : ∀ i, IsIdempotentElem (P i))
    (S : Finset ι) (ψ : n → ℂ) :
    projSector P hcomm S *ᵥ ψ = ψ ↔
      ∀ i : ι, P i *ᵥ ψ = if i ∈ S then 0 else ψ := by
  constructor
  · intro h i
    rw [← h, mulVec_mulVec, mul_projSector hcomm hidem S i]
    by_cases hi : i ∈ S <;> simp [hi, h]
  · intro h
    rw [projSector_def]
    refine Finset.noncommProd_induction _ _ _ (fun x => x *ᵥ ψ = ψ)
      (fun x y hx hy => by rw [← mulVec_mulVec, hy, hx]) (one_mulVec ψ) fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, sub_mulVec, one_mulVec, h i]
    · simp [hi, h i]

end Helpers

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

/-- Kitaev's Hamiltonian is Hermitian. -/
theorem isHermitian_hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    (hamiltonian G src tgt bdry).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, hamiltonian_def, IsSelfAdjoint, star_add, star_sum, star_sum]
  congr 1
  · exact Finset.sum_congr rfl fun v _ =>
      (isStarProjection_vertexProj src tgt v).one_sub.isSelfAdjoint.star_eq
  · exact Finset.sum_congr rfl fun p _ =>
      (isStarProjection_faceProj (bdry p)).one_sub.isSelfAdjoint.star_eq

/-- Kitaev's Hamiltonian is positive semidefinite. -/
theorem posSemidef_hamiltonian (src tgt : E → V) (bdry : F → List (E × Bool)) :
    (hamiltonian G src tgt bdry).PosSemidef := by
  rw [hamiltonian_def]
  refine (posSemidef_sum _ fun v _ => ?_).add (posSemidef_sum _ fun p _ => ?_)
  · exact (isStarProjection_vertexProj src tgt v).one_sub.nonneg.posSemidef
  · exact (isStarProjection_faceProj (bdry p)).one_sub.nonneg.posSemidef

/-- If every face boundary is a closed walk, every vertex projector commutes with `hamiltonian`. -/
theorem commute_vertexProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) (v : V) :
    Commute (vertexProj G src tgt v) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun w _ =>
      (Commute.one_right _).sub_right (commute_vertexProj src tgt v w)
  · exact Commute.sum_right _ _ _ fun p _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p))

/-- If every face boundary is a closed walk, every flux projector commutes with `hamiltonian`. -/
theorem commute_faceProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) (p : F) :
    Commute (faceProj (G := G) (bdry p)) (hamiltonian G src tgt bdry) := by
  rw [hamiltonian_def]
  refine Commute.add_right ?_ ?_
  · exact Commute.sum_right _ _ _ fun v _ =>
      (Commute.one_right _).sub_right (commute_vertexProj_faceProj src tgt v (hbdry p)).symm
  · exact Commute.sum_right _ _ _ fun q _ =>
      (Commute.one_right _).sub_right (commute_faceProj (bdry p) (bdry q))

/-- If every face boundary is a closed walk, `groundProj` commutes with `hamiltonian`. -/
theorem commute_groundProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
    Commute (groundProj G src tgt bdry) (hamiltonian G src tgt bdry) := by
  rw [groundProj_eq_noncommProd]
  refine Commute.mul_left ?_ ?_
  · exact (Finset.noncommProd_commute _ _ _ _ fun v _ =>
      (commute_vertexProj_hamiltonian src tgt hbdry v).symm).symm
  · exact (Finset.noncommProd_commute _ _ _ _ fun p _ =>
      (commute_faceProj_hamiltonian src tgt hbdry p).symm).symm

/-- If every face boundary is a closed walk, `hamiltonian` annihilates `groundProj`. -/
theorem hamiltonian_mul_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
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
  let P : V ⊕ F → Matrix (E → G) (E → G) ℂ :=
    Sum.elim (vertexProj G src tgt) (fun p => faceProj (G := G) (bdry p))
  have hH : hamiltonian G src tgt bdry = ∑ i : V ⊕ F, (1 - P i) := by
    rw [hamiltonian_def, Fintype.sum_sum_type]
    rfl
  have hP : ∀ i : V ⊕ F, IsStarProjection (P i) :=
    Sum.forall.mpr
      ⟨isStarProjection_vertexProj src tgt, fun p => isStarProjection_faceProj (bdry p)⟩
  rw [hH, sum_one_sub_mulVec_eq_zero_iff hP ψ, Sum.forall]
  rfl

/-- If every face boundary is a closed walk, `ker H = range P`, the common fixed-point space of all
vertex and flux projectors. -/
theorem ker_hamiltonian_eq_range_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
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

/-- If every face boundary is a closed walk, the kernel of Kitaev's Hamiltonian is nontrivial. -/
theorem ker_hamiltonian_ne_bot (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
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

private theorem vertexSectorProj_eq_projSector (src tgt : E → V) (S_V : Finset V) :
    vertexSectorProj G src tgt S_V =
      projSector (vertexProj G src tgt) (commute_vertexProj src tgt) S_V :=
  (rfl)

private theorem faceSectorProj_eq_projSector [DecidableEq F] (bdry : F → List (E × Bool))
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
        (fun v₁ _ v₂ _ _ => by
          have h1 : Commute (vertexProj G src tgt v₁)
              (if v₂ ∈ S_V then 1 - vertexProj G src tgt v₂ else vertexProj G src tgt v₂) := by
            by_cases h2 : v₂ ∈ S_V
            · simpa only [h2, ↓reduceIte] using
                (Commute.one_right _).sub_right (commute_vertexProj src tgt v₁ v₂)
            · simpa only [h2, ↓reduceIte] using commute_vertexProj src tgt v₁ v₂
          change Commute (if v₁ ∈ S_V then 1 - vertexProj G src tgt v₁ else vertexProj G src tgt v₁)
            (if v₂ ∈ S_V then 1 - vertexProj G src tgt v₂ else vertexProj G src tgt v₂)
          by_cases h1' : v₁ ∈ S_V
          · simpa only [h1', ↓reduceIte] using (Commute.one_left _).sub_left h1
          · simpa only [h1', ↓reduceIte] using h1) := by
  rw [vertexSectorProj_eq_projSector, projSector_def]

/-- Defining `Finset.noncommProd` formula for `faceSectorProj`. -/
theorem faceSectorProj_def [DecidableEq F] (bdry : F → List (E × Bool)) (S_F : Finset F) :
    faceSectorProj (G := G) bdry S_F =
      Finset.univ.noncommProd
        (fun p => if p ∈ S_F then 1 - faceProj (G := G) (bdry p) else faceProj (bdry p))
        (fun p₁ _ p₂ _ _ => by
          have h1 : Commute (faceProj (G := G) (bdry p₁))
              (if p₂ ∈ S_F then 1 - faceProj (G := G) (bdry p₂) else faceProj (bdry p₂)) := by
            by_cases h2 : p₂ ∈ S_F
            · simpa only [h2, ↓reduceIte] using
                (Commute.one_right _).sub_right (commute_faceProj (bdry p₁) (bdry p₂))
            · simpa only [h2, ↓reduceIte] using commute_faceProj (bdry p₁) (bdry p₂)
          change Commute
            (if p₁ ∈ S_F then 1 - faceProj (G := G) (bdry p₁) else faceProj (bdry p₁))
            (if p₂ ∈ S_F then 1 - faceProj (G := G) (bdry p₂) else faceProj (bdry p₂))
          by_cases h1' : p₁ ∈ S_F
          · simpa only [h1', ↓reduceIte] using (Commute.one_left _).sub_left h1
          · simpa only [h1', ↓reduceIte] using h1) := by
  rw [faceSectorProj_eq_projSector, projSector_def]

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
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p))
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
/-- The joint excitation-sector projector with vertex violations `S_V` and face violations `S_F`. -/
noncomputable def sectorProj (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) : Matrix (E → G) (E → G) ℂ :=
  vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F

theorem sectorProj_def (src tgt : E → V) (bdry : F → List (E × Bool))
    (S_V : Finset V) (S_F : Finset F) :
    sectorProj G src tgt bdry S_V S_F =
      vertexSectorProj G src tgt S_V * faceSectorProj bdry S_F :=
  (rfl)

/-- The sector with no violations is the ground projector. -/
theorem sectorProj_empty (src tgt : E → V) (bdry : F → List (E × Bool)) :
    sectorProj G src tgt bdry ∅ ∅ = groundProj G src tgt bdry := by
  classical
  rw [sectorProj_def, groundProj_eq_noncommProd, vertexSectorProj_eq_projSector,
    faceSectorProj_eq_projSector, projSector_empty, projSector_empty]

/-- The joint excitation-sector projectors resolve the identity. -/
theorem sum_sectorProj (src tgt : E → V) (bdry : F → List (E × Bool)) :
    ∑ S_V : Finset V, ∑ S_F : Finset F, sectorProj G src tgt bdry S_V S_F = 1 := by
  classical
  simp_rw [sectorProj_def, ← Finset.mul_sum]
  have hF : ∑ S_F : Finset F, faceSectorProj (G := G) bdry S_F = 1 := by
    simp_rw [faceSectorProj_eq_projSector]
    exact sum_projSector _
  rw [hF]
  simp_rw [Matrix.mul_one, vertexSectorProj_eq_projSector]
  exact sum_projSector _

/-- If every face boundary is a closed walk, the joint excitation-sector projectors form a complete
orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_sectorProj (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
    CompleteOrthogonalIdempotents
      (fun x : Finset V × Finset F => sectorProj G src tgt bdry x.1 x.2) :=
  (completeOrthogonalIdempotents_vertexSectorProj src tgt).mul_of_commute
    (completeOrthogonalIdempotents_faceSectorProj bdry)
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry)

/-- Mutual orthogonality and idempotence of the joint excitation-sector projectors when every face
boundary is a closed walk. -/
theorem sectorProj_mul_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p))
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
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    IsStarProjection (sectorProj G src tgt bdry S_V S_F) :=
  (isStarProjection_vertexSectorProj src tgt S_V).mul
    (isStarProjection_faceSectorProj bdry S_F)
    (commute_vertexSectorProj_faceSectorProj src tgt hbdry S_V S_F)

theorem one_sub_vertexProj_mul_vertexSectorProj (src tgt : E → V) (S_V : Finset V) (v : V) :
    (1 - vertexProj G src tgt v) * vertexSectorProj G src tgt S_V =
      if v ∈ S_V then vertexSectorProj G src tgt S_V else 0 := by
  rw [vertexSectorProj_eq_projSector]
  exact one_sub_mul_projSector _ (fun w => (isStarProjection_vertexProj src tgt w).isIdempotentElem)
    S_V v

theorem one_sub_faceProj_mul_faceSectorProj (bdry : F → List (E × Bool)) (S_F : Finset F)
    (p : F) :
    (1 - faceProj (G := G) (bdry p)) * faceSectorProj bdry S_F =
      open scoped Classical in if p ∈ S_F then faceSectorProj bdry S_F else 0 := by
  classical
  rw [faceSectorProj_eq_projSector]
  exact one_sub_mul_projSector _
    (fun q => (isStarProjection_faceProj (G := G) (bdry q)).isIdempotentElem) S_F p

/-- If every face boundary is a closed walk, a vector is fixed by `sectorProj S_V S_F` iff each
`A(v)` kills it for `v ∈ S_V` and fixes it otherwise, and each `B(p)` kills it for `p ∈ S_F` and
fixes it otherwise. -/
theorem sectorProj_mulVec_eq_self_iff (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) (ψ : (E → G) → ℂ) :
    sectorProj G src tgt bdry S_V S_F *ᵥ ψ = ψ ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = if v ∈ S_V then 0 else ψ) ∧
      (∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ =
        open scoped Classical in if p ∈ S_F then 0 else ψ) := by
  classical
  have hcomm := commute_vertexSectorProj_faceSectorProj (G := G) src tgt hbdry S_V S_F
  rw [← vertexSectorProj_mulVec_eq_self_iff src tgt S_V ψ,
    ← faceSectorProj_mulVec_eq_self_iff bdry S_F ψ]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h, sectorProj_def, mulVec_mulVec, ← Matrix.mul_assoc,
        (isStarProjection_vertexSectorProj src tgt S_V).isIdempotentElem.eq]
    · rw [← h, sectorProj_def, mulVec_mulVec, hcomm.eq, ← Matrix.mul_assoc,
        (isStarProjection_faceSectorProj bdry S_F).isIdempotentElem.eq]
  · rintro ⟨hv, hf⟩
    rw [sectorProj_def, ← mulVec_mulVec, hf, hv]

/-- If every face boundary is a closed walk, the Hamiltonian `H` acts by the scalar `#S_V + #S_F`
on the range of `sectorProj G src tgt bdry S_V S_F`. Thus that range lies in the corresponding
eigenspace of `H`, yielding an eigenvalue `#S_V + #S_F` whenever the sector projector is
nonzero. -/
theorem hamiltonian_mul_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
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
      rw [vertexSectorProj_eq_projSector]
      exact (commute_projSector_right _ S_V fun v =>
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

/-- Spectral decomposition of `H` (when every face boundary is a closed walk): the sum of the
sector projectors weighted by their energies `#S_V + #S_F`. -/
theorem hamiltonian_eq_sum_sectorProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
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

/-- If every face boundary is a closed walk, every sector projector commutes with `hamiltonian`. -/
theorem commute_sectorProj_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p))
    (S_V : Finset V) (S_F : Finset F) :
    Commute (sectorProj G src tgt bdry S_V S_F) (hamiltonian G src tgt bdry) := by
  classical
  rw [hamiltonian_eq_sum_sectorProj src tgt hbdry]
  refine Commute.sum_right _ _ _ fun S_V' _ => Commute.sum_right _ _ _ fun S_F' _ => ?_
  refine Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, sectorProj_mul_sectorProj src tgt hbdry,
    sectorProj_mul_sectorProj src tgt hbdry]
  by_cases hV : S_V = S_V' <;> by_cases hF : S_F = S_F' <;> simp [hV, hF, eq_comm]

/-- If every face boundary is a closed walk, the real spectrum of Kitaev's Hamiltonian is the set
of energies `#S_V + #S_F` of all nonzero joint excitation sectors. -/
theorem spectrum_real_hamiltonian (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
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

/-- If every face boundary is a closed walk, every eigenvalue of Kitaev's Hamiltonian is a natural
number. -/
theorem spectrum_real_hamiltonian_subset_natCast (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
    spectrum ℝ (hamiltonian G src tgt bdry) ⊆ Set.range ((↑) : ℕ → ℝ) := by
  intro μ hμ
  rw [spectrum_real_hamiltonian src tgt hbdry] at hμ
  obtain ⟨S_V, S_F, -, rfl⟩ := hμ
  exact ⟨S_V.card + S_F.card, rfl⟩

/-- If every face boundary is a closed walk, `0` is always an eigenvalue of Kitaev's
Hamiltonian. -/
theorem zero_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
    (0 : ℝ) ∈ spectrum ℝ (hamiltonian G src tgt bdry) := by
  rw [spectrum_real_hamiltonian src tgt hbdry]
  refine ⟨∅, ∅, ?_, by simp⟩
  rw [sectorProj_empty]
  exact groundProj_ne_zero src tgt hbdry

/-- Spectral gap (when every face boundary is a closed walk): every element of
`spectrum ℝ (hamiltonian G src tgt bdry)` is either `0` or at least `1`. -/
theorem eq_zero_or_one_le_of_mem_spectrum_real_hamiltonian (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) {μ : ℝ}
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
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).IsClosedWalk (bdry p)) :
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
    rw [hamiltonian_eq_sum_sectorProj src tgt hbdry, ← Fintype.sum_prod_type',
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
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_natCast]
    have hcast : ((x.1.card + x.2.card - 1 : ℕ) : ℂ) = ((x.1.card + x.2.card : ℕ) : ℂ) - 1 := by
      simpa using Nat.cast_sub (R := ℂ) hpos
    rw [hcast]; ring
  rw [hdiff]
  exact (isStarProjection_sectorProj src tgt hbdry x.1 x.2).nonneg.posSemidef.smul
    (Nat.cast_nonneg _)

end HamiltonianAndSpectrum

end TauCeti.QuantumDoubleModel
