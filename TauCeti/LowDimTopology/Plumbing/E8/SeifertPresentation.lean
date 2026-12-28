/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.E8
public import TauCeti.LowDimTopology.Plumbing.Seifert
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Pi
import TauCeti.LowDimTopology.Plumbing.Map

/-!
# The marked Seifert presentation of the negative E₈ plumbing

The centre is vertex 2 and the ordered arms are (7), (1, 0), and (3, 4, 5, 6).
The native integer matrix uses diagonal −2 and adjacency +1. Its cokernel, with the
transverse-disc generators retained, is explicitly equivalent to the presentation
with generators h, x₁, x₂, x₃ and relations −2h + x₁ + x₂ + x₃ and
2x₁ − h, 3x₂ − 2h, 5x₃ − 4h. The maps and their two composites are established
before the reduced presentation is shown to have trivial cokernel.

The marked star has normalized invariants (2; (2, 1), (3, 2), (5, 4)) and Euler
number −1/30. The oriented geometric boundary identification and capping construction
remain separate obligations; no topological boundary equivalence is asserted here.

## References

* A. Némethi, *Lattice Cohomology of Normal Surface Singularities*,
  arXiv:0709.0841v1, §§2.1.1–2.2.1, p. 3.
* L. Brillon, R. Ramazashvili, V. Schechtman and A. Varchenko,
  *Vanishing Cycles and Cartan Eigenvectors*, §4.8, Lemma 2 and Figure 2.
-/

public section

namespace TauCeti

open Matrix

/-- The three Hirzebruch–Jung digit lists, ordered by arm length. -/
abbrev e8SeifertLegs : Fin 3 → List ℕ := ![[2], [2, 2], [2, 2, 2, 2]]

/-- The normalized Seifert invariants give exactly the three native digit lists. -/
theorem e8SeifertLegs_hjExpansion :
    e8SeifertLegs = fun i ↦ HirzebruchJung.hjExpansion (![2, 3, 5] i) (![1, 2, 4] i) := by
  funext i
  fin_cases i
  · simpa using (HirzebruchJung.hjExpansion_self_sub_one 2).symm
  · simpa using (HirzebruchJung.hjExpansion_self_sub_one 3).symm
  · simpa using (HirzebruchJung.hjExpansion_self_sub_one 5).symm

/-- The vertices of the marked Seifert star, including its centre. -/
abbrev E8SeifertVertex := Option (Σ i : Fin 3, Fin (e8SeifertLegs i).length)

/-- The vertex marking retains the centre 2 and the ordered arms (7), (1, 0), (3, 4, 5, 6). -/
noncomputable def e8SeifertVertexEquiv : Fin 8 ≃ E8SeifertVertex :=
  Equiv.ofBijective
    ![some ⟨1, ⟨1, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩, none,
      some ⟨2, ⟨0, by decide⟩⟩, some ⟨2, ⟨1, by decide⟩⟩,
      some ⟨2, ⟨2, by decide⟩⟩, some ⟨2, ⟨3, by decide⟩⟩, some ⟨0, ⟨0, by decide⟩⟩]
    (by decide)

/-- The vertex 0 is the second vertex of the arm (1, 0). -/
@[simp]
theorem e8SeifertVertexEquiv_zero : e8SeifertVertexEquiv 0 = some ⟨1, ⟨1, by decide⟩⟩ := (rfl)

/-- The vertex 1 is the first vertex of the arm (1, 0). -/
@[simp]
theorem e8SeifertVertexEquiv_one : e8SeifertVertexEquiv 1 = some ⟨1, ⟨0, by decide⟩⟩ := (rfl)

/-- The vertex 2 is the centre of the marked star. -/
@[simp]
theorem e8SeifertVertexEquiv_two : e8SeifertVertexEquiv 2 = none := (rfl)

/-- The vertex 3 is the first vertex of the arm (3, 4, 5, 6). -/
@[simp]
theorem e8SeifertVertexEquiv_three : e8SeifertVertexEquiv 3 = some ⟨2, ⟨0, by decide⟩⟩ := (rfl)

/-- The vertex 4 is the second vertex of the arm (3, 4, 5, 6). -/
@[simp]
theorem e8SeifertVertexEquiv_four : e8SeifertVertexEquiv 4 = some ⟨2, ⟨1, by decide⟩⟩ := (rfl)

/-- The vertex 5 is the third vertex of the arm (3, 4, 5, 6). -/
@[simp]
theorem e8SeifertVertexEquiv_five : e8SeifertVertexEquiv 5 = some ⟨2, ⟨2, by decide⟩⟩ := (rfl)

/-- The vertex 6 is the fourth and final vertex of the arm (3, 4, 5, 6). -/
@[simp]
theorem e8SeifertVertexEquiv_six : e8SeifertVertexEquiv 6 = some ⟨2, ⟨3, by decide⟩⟩ := (rfl)

/-- The vertex 7 is the only vertex of the arm (7). -/
@[simp]
theorem e8SeifertVertexEquiv_seven : e8SeifertVertexEquiv 7 = some ⟨0, ⟨0, by decide⟩⟩ := (rfl)

/-- The centre of the marked star is the native vertex 2. -/
@[simp]
theorem e8SeifertVertexEquiv_symm_none : e8SeifertVertexEquiv.symm none = 2 :=
  e8SeifertVertexEquiv.symm_apply_eq.mpr e8SeifertVertexEquiv_two.symm

/-- The marking preserves all native weights. -/
theorem e8SeifertVertexEquiv_weight (v : Fin 8) :
    (seifertPlumbing 2 e8SeifertLegs).weight (e8SeifertVertexEquiv v) =
      e8Plumbing.weight v := by
  fin_cases v <;> norm_num [e8SeifertVertexEquiv, e8SeifertLegs, e8Plumbing_weight,
    seifertPlumbing_weight_none, seifertPlumbing_weight_some]

/-- The marking preserves adjacency and nonadjacency. -/
theorem e8SeifertVertexEquiv_adj (v w : Fin 8) :
    (seifertPlumbing 2 e8SeifertLegs).toSimpleGraph.Adj
      (e8SeifertVertexEquiv v) (e8SeifertVertexEquiv w) ↔
        e8Plumbing.toSimpleGraph.Adj v w := by
  fin_cases v <;> fin_cases w <;>
    norm_num [e8SeifertVertexEquiv, e8SeifertLegs, e8Plumbing_adj,
      seifertPlumbing_adj_none_some, seifertPlumbing_adj_some_none,
      seifertPlumbing_adj_some_some, SimpleGraph.irrefl]

/-- The marked Seifert star has the exact native negative plumbing matrix. -/
theorem e8Seifert_intersectionMatrix :
    (seifertPlumbing 2 e8SeifertLegs).intersectionMatrix.submatrix
      e8SeifertVertexEquiv e8SeifertVertexEquiv = e8Plumbing.intersectionMatrix := by
  ext v w
  simp only [submatrix_apply, PlumbingGraph.intersectionMatrix_apply,
    e8SeifertVertexEquiv_weight, e8SeifertVertexEquiv_adj, e8SeifertVertexEquiv.injective.eq_iff]

/-- The linear coordinate transport associated to the marked vertex equivalence. -/
noncomputable def e8SeifertCoordinateEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] (E8SeifertVertex → ℤ) :=
  LinearEquiv.piCongrLeft ℤ (fun _ : E8SeifertVertex ↦ ℤ) e8SeifertVertexEquiv

/-- The coordinate transport reads each marked coordinate at its native vertex. -/
@[simp]
theorem e8SeifertCoordinateEquiv_apply (x : Fin 8 → ℤ) (w : E8SeifertVertex) :
    e8SeifertCoordinateEquiv x w = x (e8SeifertVertexEquiv.symm w) := by
  obtain ⟨v, rfl⟩ := e8SeifertVertexEquiv.surjective w
  rw [e8SeifertCoordinateEquiv, LinearEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]

/-- The inverse coordinate transport reads each native coordinate at its marked vertex. -/
@[simp]
theorem e8SeifertCoordinateEquiv_symm_apply (y : E8SeifertVertex → ℤ) (v : Fin 8) :
    e8SeifertCoordinateEquiv.symm y v = y (e8SeifertVertexEquiv v) :=
  LinearEquiv.piCongrLeft_symm_apply _ _ y v

/-- The coordinate transport retains the marked core-sphere basis. -/
@[simp]
theorem e8SeifertCoordinateEquiv_single (v : Fin 8) :
    e8SeifertCoordinateEquiv (Pi.single v 1) = Pi.single (e8SeifertVertexEquiv v) 1 :=
  LinearEquiv.piCongrLeft_single (R := ℤ) (fun _ : E8SeifertVertex ↦ ℤ) e8SeifertVertexEquiv v 1

/-- The whole bilinear form transports with the native negative diagonal and positive adjacency. -/
theorem e8Seifert_intersectionForm (x y : Fin 8 → ℤ) :
    (seifertPlumbing 2 e8SeifertLegs).intersectionForm
      (e8SeifertCoordinateEquiv x) (e8SeifertCoordinateEquiv y) =
        e8Plumbing.intersectionForm x y := by
  -- Both forms are double sums over their matrices, and the marked matrix is the native matrix
  -- relabelled along the vertex equivalence, so relabelling invariance gives the claim.
  have hM (a b : E8SeifertVertex) : (seifertPlumbing 2 e8SeifertLegs).intersectionMatrix a b =
      (e8Plumbing.map e8SeifertVertexEquiv).intersectionMatrix a b := by
    rw [PlumbingGraph.intersectionMatrix_map, ← e8Seifert_intersectionMatrix, submatrix_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hx : e8SeifertCoordinateEquiv x = x ∘ e8SeifertVertexEquiv.symm :=
    funext (e8SeifertCoordinateEquiv_apply x)
  have hy : e8SeifertCoordinateEquiv y = y ∘ e8SeifertVertexEquiv.symm :=
    funext (e8SeifertCoordinateEquiv_apply y)
  rw [hx, hy, ← PlumbingGraph.intersectionForm_map e8SeifertVertexEquiv e8Plumbing x y,
    PlumbingGraph.intersectionForm_apply, PlumbingGraph.intersectionForm_apply]
  simp only [hM]

/-- The reduced relation matrix, whose columns are the four marked meridian relations. -/
def e8SeifertRelationMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-2, -1, -2, -4;
    1, 2, 0, 0;
    1, 0, 3, 0;
    1, 0, 0, 5]

/-- Integer elimination sends the centre to h and each first arm vertex to its x generator. -/
def e8SeifertReductionMatrix : Matrix (Fin 4) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, -1, -2, -3, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    2, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 2, 3, 4, 0]

/-- The reverse marking includes the centre and three first arm vertices. -/
def e8SeifertGeneratorMatrix : Matrix (Fin 8) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
    0, 0, 1, 0;
    1, 0, 0, 0;
    0, 0, 0, 1;
    0, 0, 0, 0;
    0, 0, 0, 0;
    0, 0, 0, 0;
    0, 1, 0, 0]

private def forwardRelationMatrix : Matrix (Fin 4) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1;
    -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0]

private def reverseRelationMatrix : Matrix (Fin 8) (Fin 4) ℤ :=
  !![0, 0, -1, 0;
    0, 0, -2, 0;
    1, 0, 0, 0;
    0, 0, 0, -4;
    0, 0, 0, -3;
    0, 0, 0, -2;
    0, 0, 0, -1;
    0, -1, 0, 0]

private def eliminationHomotopy : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, -2, -3, 0;
    0, 0, 0, 0, 0, -1, -2, 0;
    0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0]

private theorem forward_relation :
    e8SeifertReductionMatrix * e8Plumbing.intersectionMatrix =
      e8SeifertRelationMatrix * forwardRelationMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, e8SeifertReductionMatrix,
      e8SeifertGeneratorMatrix, e8SeifertRelationMatrix, forwardRelationMatrix,
      reverseRelationMatrix, eliminationHomotopy, PlumbingGraph.intersectionMatrix_apply,
      e8Plumbing_weight, e8Plumbing_adj]

private theorem reverse_relation :
    e8SeifertGeneratorMatrix * e8SeifertRelationMatrix =
      e8Plumbing.intersectionMatrix * reverseRelationMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, e8SeifertReductionMatrix,
      e8SeifertGeneratorMatrix, e8SeifertRelationMatrix, forwardRelationMatrix,
      reverseRelationMatrix, eliminationHomotopy, PlumbingGraph.intersectionMatrix_apply,
      e8Plumbing_weight, e8Plumbing_adj]

private theorem reduction_generator :
    e8SeifertReductionMatrix * e8SeifertGeneratorMatrix = 1 := by
  decide

private theorem generator_reduction :
    e8SeifertGeneratorMatrix * e8SeifertReductionMatrix - 1 =
      e8Plumbing.intersectionMatrix * eliminationHomotopy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, e8SeifertReductionMatrix,
      e8SeifertGeneratorMatrix, e8SeifertRelationMatrix, forwardRelationMatrix,
      reverseRelationMatrix, eliminationHomotopy, PlumbingGraph.intersectionMatrix_apply,
      e8Plumbing_weight, e8Plumbing_adj]

-- Reducible, because `E8DiscCokernel` is the native `intersectionCokernel`, whose relation
-- submodule is exactly this one.
/-- The relations in the native transverse-disc basis are the image of the native integer matrix. -/
noncomputable abbrev e8DiscRelations : Submodule ℤ (Fin 8 → ℤ) :=
  LinearMap.range (Matrix.mulVecLin e8Plumbing.intersectionMatrix)

/-- The marked four-generator relations are the image of their integer relation matrix. -/
noncomputable def e8SeifertRelations : Submodule ℤ (Fin 4 → ℤ) :=
  LinearMap.range (Matrix.mulVecLin e8SeifertRelationMatrix)

/-- A vector is a reduced relation exactly when it is an integer combination of the relation
columns. -/
theorem mem_e8SeifertRelations_iff (x : Fin 4 → ℤ) :
    x ∈ e8SeifertRelations ↔ ∃ y, e8SeifertRelationMatrix *ᵥ y = x := by
  rw [e8SeifertRelations, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]

/-- The native plumbing matrix cokernel, in transverse-disc coordinates. -/
abbrev E8DiscCokernel := e8Plumbing.intersectionCokernel

/-- The reduced, marked Seifert meridian presentation. -/
abbrev E8SeifertCokernel := (Fin 4 → ℤ) ⧸ e8SeifertRelations

/-- The native transverse-disc generator at a plumbing vertex. -/
noncomputable def e8Disc (v : Fin 8) : E8DiscCokernel :=
  e8DiscRelations.mkQ (Pi.single v 1)

/-- The transverse-disc generator is the class of the corresponding basis vector. -/
theorem e8Disc_def (v : Fin 8) : e8Disc v = e8DiscRelations.mkQ (Pi.single v 1) := (rfl)

/-- The reduced generators: h at 0, and the first arm meridians at 1, 2, 3. -/
noncomputable def e8SeifertMeridian (v : Fin 4) : E8SeifertCokernel :=
  e8SeifertRelations.mkQ (Pi.single v 1)

/-- The reduced generator is the class of the corresponding basis vector. -/
theorem e8SeifertMeridian_def (v : Fin 4) :
    e8SeifertMeridian v = e8SeifertRelations.mkQ (Pi.single v 1) := (rfl)

/-- Integral arm elimination induces a linear map of the actual native matrix cokernel. -/
noncomputable def e8DiscToSeifert : E8DiscCokernel →ₗ[ℤ] E8SeifertCokernel :=
  e8DiscRelations.mapQ e8SeifertRelations (Matrix.mulVecLin e8SeifertReductionMatrix)
    (by
      rw [e8SeifertRelations]
      exact LinearMap.range_le_comap_range_of_comp_eq (f := Matrix.mulVecLin forwardRelationMatrix)
        (by rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, forward_relation]))

/-- The centre and first arm vertices induce the inverse map of marked presentations. -/
noncomputable def e8SeifertToDisc : E8SeifertCokernel →ₗ[ℤ] E8DiscCokernel :=
  e8SeifertRelations.mapQ e8DiscRelations (Matrix.mulVecLin e8SeifertGeneratorMatrix)
    (by
      rw [e8SeifertRelations]
      exact LinearMap.range_le_comap_range_of_comp_eq (f := Matrix.mulVecLin reverseRelationMatrix)
        (by rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, reverse_relation]))

/-- The forward map retains its explicit integer formula on every representative. -/
theorem e8DiscToSeifert_mk (x : Fin 8 → ℤ) :
    e8DiscToSeifert (e8DiscRelations.mkQ x) =
      e8SeifertRelations.mkQ (e8SeifertReductionMatrix *ᵥ x) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, e8DiscToSeifert, Submodule.mapQ_apply,
    Matrix.mulVecLin_apply]

/-- The reverse map includes the four marked generators on every representative. -/
theorem e8SeifertToDisc_mk (x : Fin 4 → ℤ) :
    e8SeifertToDisc (e8SeifertRelations.mkQ x) =
      e8DiscRelations.mkQ (e8SeifertGeneratorMatrix *ᵥ x) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, e8SeifertToDisc, Submodule.mapQ_apply,
    Matrix.mulVecLin_apply]

/-- Include and then eliminate: the reduced composite is exactly the identity. -/
theorem e8DiscToSeifert_comp_e8SeifertToDisc :
    e8DiscToSeifert.comp e8SeifertToDisc = LinearMap.id := by
  apply e8SeifertRelations.linearMap_qext
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, e8SeifertToDisc_mk,
    e8DiscToSeifert_mk, Matrix.mulVec_mulVec, reduction_generator, Matrix.one_mulVec,
    LinearMap.id_apply]

/-- Eliminate and then include: the native composite is the identity, because the two
representatives differ by explicit native relations. -/
theorem e8SeifertToDisc_comp_e8DiscToSeifert :
    e8SeifertToDisc.comp e8DiscToSeifert = LinearMap.id := by
  apply e8DiscRelations.linearMap_qext
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, e8DiscToSeifert_mk,
    e8SeifertToDisc_mk, LinearMap.id_apply, Submodule.mkQ_apply, Submodule.mkQ_apply]
  apply (Submodule.Quotient.eq e8DiscRelations).mpr
  refine ⟨eliminationHomotopy *ᵥ x, ?_⟩
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec] using congrArg (fun M ↦ M *ᵥ x) generator_reduction.symm

/-- The inverse integral maps identify the two marked cokernel presentations. -/
noncomputable def e8SeifertCokernelEquiv : E8DiscCokernel ≃ₗ[ℤ] E8SeifertCokernel :=
  LinearEquiv.ofLinearMap e8DiscToSeifert e8SeifertToDisc
    e8DiscToSeifert_comp_e8SeifertToDisc e8SeifertToDisc_comp_e8DiscToSeifert

/-- The marked cokernel equivalence is the arm-elimination map. -/
@[simp]
theorem e8SeifertCokernelEquiv_apply (z : E8DiscCokernel) :
    e8SeifertCokernelEquiv z = e8DiscToSeifert z := (rfl)

/-- The inverse of the marked cokernel equivalence is the generator-inclusion map. -/
@[simp]
theorem e8SeifertCokernelEquiv_symm_apply (z : E8SeifertCokernel) :
    e8SeifertCokernelEquiv.symm z = e8SeifertToDisc z := (rfl)

/-- The columns of the elimination matrix: the image of each native basis vector in h, x₁, x₂, x₃
coordinates. -/
theorem e8SeifertReductionMatrix_col (v : Fin 8) :
    e8SeifertReductionMatrix.col v =
      ![(2 : ℤ) • Pi.single 2 1 - Pi.single 0 1, Pi.single 2 1, Pi.single 0 1,
        Pi.single 3 1, (2 : ℤ) • Pi.single 3 1 - Pi.single 0 1,
        (3 : ℤ) • Pi.single 3 1 - (2 : ℤ) • Pi.single 0 1,
        (4 : ℤ) • Pi.single 3 1 - (3 : ℤ) • Pi.single 0 1, Pi.single 1 1] v := by
  fin_cases v <;> decide

/-- The columns of the inclusion matrix: h, x₁, x₂, x₃ are the native vertices 2, 7, 1, 3. -/
theorem e8SeifertGeneratorMatrix_col (v : Fin 4) :
    e8SeifertGeneratorMatrix.col v = Pi.single (![2, 7, 1, 3] v) 1 := by
  fin_cases v <;> decide

/-- All eight transverse-disc generator images in the reduced presentation. -/
theorem e8DiscToSeifert_disc (v : Fin 8) :
    e8DiscToSeifert (e8Disc v) =
      ![(2 : ℤ) • e8SeifertMeridian 2 - e8SeifertMeridian 0,
        e8SeifertMeridian 2, e8SeifertMeridian 0, e8SeifertMeridian 3,
        (2 : ℤ) • e8SeifertMeridian 3 - e8SeifertMeridian 0,
        (3 : ℤ) • e8SeifertMeridian 3 - (2 : ℤ) • e8SeifertMeridian 0,
        (4 : ℤ) • e8SeifertMeridian 3 - (3 : ℤ) • e8SeifertMeridian 0,
        e8SeifertMeridian 1] v := by
  rw [e8Disc_def, e8DiscToSeifert_mk, Matrix.mulVec_single_one, e8SeifertReductionMatrix_col]
  fin_cases v <;> simp only [Fin.reduceFinMk, Matrix.cons_val,
    e8SeifertMeridian_def, map_sub, map_smul]

/-- The reverse map retains the centre and each ordered first arm generator exactly. -/
@[simp]
theorem e8SeifertToDisc_meridian (v : Fin 4) :
    e8SeifertToDisc (e8SeifertMeridian v) = e8Disc (![2, 7, 1, 3] v) := by
  rw [e8SeifertMeridian_def, e8SeifertToDisc_mk, Matrix.mulVec_single_one,
    e8SeifertGeneratorMatrix_col, e8Disc_def]

/-- The columns of the reduced relation matrix: the four marked meridian relations. -/
theorem e8SeifertRelationMatrix_col (v : Fin 4) :
    e8SeifertRelationMatrix.col v =
      ![(-2 : ℤ) • Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1,
        (2 : ℤ) • Pi.single 1 1 - Pi.single 0 1,
        (3 : ℤ) • Pi.single 2 1 - (2 : ℤ) • Pi.single 0 1,
        (5 : ℤ) • Pi.single 3 1 - (4 : ℤ) • Pi.single 0 1] v := by
  fin_cases v <;> decide

/-- The four defining relations in the reduced, marked meridian presentation. -/
theorem e8Seifert_meridian_relation (v : Fin 4) :
    ![(-2 : ℤ) • e8SeifertMeridian 0 + e8SeifertMeridian 1 +
        e8SeifertMeridian 2 + e8SeifertMeridian 3,
      (2 : ℤ) • e8SeifertMeridian 1 - e8SeifertMeridian 0,
      (3 : ℤ) • e8SeifertMeridian 2 - (2 : ℤ) • e8SeifertMeridian 0,
      (5 : ℤ) • e8SeifertMeridian 3 - (4 : ℤ) • e8SeifertMeridian 0] v = 0 := by
  have h : e8SeifertRelations.mkQ (e8SeifertRelationMatrix.col v) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (mem_e8SeifertRelations_iff _).mpr ⟨Pi.single v 1, Matrix.mulVec_single_one _ _⟩
  rw [e8SeifertRelationMatrix_col] at h
  fin_cases v <;> simpa only [Fin.reduceFinMk, Matrix.cons_val,
    e8SeifertMeridian_def, map_add, map_sub, map_smul] using h

/-- The ordered first-vertex relations in the actual native transverse-disc cokernel. -/
theorem e8Disc_first_vertex_relations :
    (2 : ℤ) • e8Disc 7 = e8Disc 2 ∧
      (3 : ℤ) • e8Disc 1 = (2 : ℤ) • e8Disc 2 ∧
        (5 : ℤ) • e8Disc 3 = (4 : ℤ) • e8Disc 2 := by
  have h₁ := congrArg e8SeifertToDisc (e8Seifert_meridian_relation 1)
  have h₂ := congrArg e8SeifertToDisc (e8Seifert_meridian_relation 2)
  have h₃ := congrArg e8SeifertToDisc (e8Seifert_meridian_relation 3)
  simp only [Matrix.cons_val,
    map_sub, map_smul, map_zero, e8SeifertToDisc_meridian] at h₁ h₂ h₃
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂, sub_eq_zero.mp h₃⟩

private theorem endpoint_col (i : Fin 3) :
    e8SeifertReductionMatrix.col (![7, 0, 6] i) - (Pi.single 0 1 - Pi.single i.succ 1) =
      e8SeifertRelationMatrix.col i.succ := by
  fin_cases i <;> decide

/-- The final vertex of each arm maps to h minus its first meridian. -/
theorem e8DiscToSeifert_endpoint (i : Fin 3) :
    e8DiscToSeifert (e8Disc (![7, 0, 6] i)) =
      e8SeifertMeridian 0 - e8SeifertMeridian i.succ := by
  rw [e8Disc_def, e8DiscToSeifert_mk, Matrix.mulVec_single_one, e8SeifertMeridian_def,
    e8SeifertMeridian_def, ← map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply]
  apply (Submodule.Quotient.eq e8SeifertRelations).mpr
  exact (mem_e8SeifertRelations_iff _).mpr
    ⟨Pi.single i.succ 1, by rw [Matrix.mulVec_single_one, endpoint_col]⟩

/-- An explicit integral right inverse of the reduced relation matrix. -/
def e8SeifertRelationInverse : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-30, -15, -20, -24;
    15, 8, 10, 12;
    10, 5, 7, 8;
    6, 3, 4, 5]

/-- The right inverse certifies trivial integral cokernel without rational elimination. -/
theorem e8SeifertRelationMatrix_mul_inverse :
    e8SeifertRelationMatrix * e8SeifertRelationInverse = 1 := by
  decide

/-- All reduced meridian vectors are integral relations. -/
theorem e8SeifertRelations_eq_top : e8SeifertRelations = ⊤ := by
  rw [e8SeifertRelations, LinearMap.range_eq_top, Matrix.coe_mulVecLin]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨e8SeifertRelationInverse, e8SeifertRelationMatrix_mul_inverse⟩

/-- The reduced presentation has trivial cokernel. -/
theorem e8SeifertCokernel_eq_zero (z : E8SeifertCokernel) : z = 0 :=
  haveI := Submodule.Quotient.subsingleton_iff.mpr e8SeifertRelations_eq_top
  Subsingleton.elim z 0

/-- The native plumbing cokernel is trivial, through the explicit marked equivalence. -/
theorem e8DiscCokernel_eq_zero (z : E8DiscCokernel) : z = 0 := by
  apply e8SeifertCokernelEquiv.injective
  simpa using e8SeifertCokernel_eq_zero (e8SeifertCokernelEquiv z)

/-- The Euler number in the native negative plumbing convention. -/
theorem e8Seifert_eulerNumber :
    -(2 : ℚ) + ∑ i : Fin 3, ((![1, 2, 4] i : ℕ) : ℚ) / (![2, 3, 5] i : ℕ) = -1 / 30 := by
  norm_num [Fin.sum_univ_three]

end TauCeti
