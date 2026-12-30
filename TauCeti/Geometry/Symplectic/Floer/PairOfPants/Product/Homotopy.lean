/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family

/-!
# The mod-two homotopy between pair-of-pants products

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. The mod-two pair-of-pants product `TauCeti.SymplecticForm.pairOfPantsProduct`
depends on a perturbation `K` and almost complex structures `J` on `S = ℂ ∖ {0, 1}`. Two choices
`(K_0, J_0)` and `(K_1, J_1)` with the same data on the ends can be joined by a path `(K_p, J_p)`,
`0 ≤ p ≤ 1`, with the same data on the ends. This file counts, modulo two, the solutions of index
`-1` in such a path, that is, the pairs `(p, u)` of a parameter and a solution `u` for `(K_p, J_p)`
whose ends `x`, `y` and `z` satisfy `deg x + deg y + 1 = deg z + n`. The counts form the matrix of a
bilinear map `T` on chains, the candidate for a chain homotopy between the two products `m_0` and
`m_1`, and the file expresses the failure of the homotopy equation

`m_0(a, b) + m_1(a, b) = ∂ T(a, b) + T(∂a, b) + T(a, ∂b)`

as a count of boundary points.

The definitions and the finiteness theorem are for families over a set `C` of parameters in a
finite-dimensional space `P`, whose solutions of index `-dim P` are counted; the case above is
`P = ℝ` and `C = [0, 1]`. The assumptions on each datum `(K_p, J_p)` are those of the product, `B`
is a compact set in which all one-periodic orbits of the end Hamiltonians are nondegenerate, and
only solutions with values in `B` are counted. The family is called *regular* if the extended
operators `(ξ, μ) ↦ D_{p,u} ξ + S μ` (`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`) at
all its solutions over `C` are surjective, and so are the linearized operators of the nonstationary
connecting trajectories in `B` at the three ends.

* **Index.** The extended operator at a solution with ends `x`, `y` and `z` is Fredholm of index
  `deg x + deg y - deg z - n + dim P`
  (`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`).
  So the ends of a solution in a regular family satisfy `deg z + n ≤ deg x + deg y + dim P`
  (`floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator`).
* **Finiteness.** In a family which is smooth over an open neighbourhood `O` of a compact set `C` of
  parameters and regular over `C`, the pairs `(p, u)` with `p ∈ C` and given ends which satisfy
  `deg x + deg y + dim P = deg z + n` are finite in number, without a bound on the energy
  (`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds`). So the
  entries of `TauCeti.SymplecticForm.pairOfPantsFamilyMatrix` are true counts for such a family.
* **Operation.** `TauCeti.SymplecticForm.pairOfPantsFamilyProduct` is the bilinear map on chains
  with this matrix. It respects the action filtrations up to the curvature
  (`TauCeti.SymplecticForm.pairOfPantsFamilyProduct_apply_eq_zero`).
* **Families of regular data.** If `dim P > 0` and the linearized operators `D_{p,u}` for the single
  data are themselves surjective, the matrix of the family is zero
  (`TauCeti.SymplecticForm.pairOfPantsFamilyMatrix_eq_zero`).
* **Boundary.** For a regular path and `deg x + deg y = deg z + n`, the coefficient at
  `(z, (x, y))` of `m_0 + m_1 + ∂T + T∂` is the number modulo two of boundary points
  (`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount`): the pairs of pants for the two data
  at the ends of the path, and the pairs of a solution of index `-1` in the path and a connecting
  trajectory at one of its ends
  (`TauCeti.SymplecticForm.pairOfPantsMatrix_add_add_floerMatrix_mul_add_apply`). This and the
  next statement assume only that each datum of the path is smooth. The finiteness theorem shows
  that the entries of `T` are true counts if the path extends to a smooth family of such data over
  an open interval containing `[0, 1]`; in general an infinite set of solutions is counted as zero.
* **Homotopy.** So `T` is a chain homotopy between the products exactly when all these numbers are
  even (`TauCeti.SymplecticForm.forall_pairOfPantsProduct_add_eq_iff`), and in this case the two
  products of two cycles differ by the boundary of `T(a, b)`
  (`TauCeti.SymplecticForm.pairOfPantsProduct_add_eq_floerMatrix_mulVec_of_even`).

The boundary points are those of the compactified space of the pairs `(p, u)` of index `0`. Their
number is expected to be even if the data at `p = 0` and `p = 1` are regular as well and `B`
satisfies an a priori bound: every finite-energy solution in the path, and every finite-energy Floer
trajectory of the end data, whose ends are orbits in `B`, has all its values in `B`. For an
arbitrary compact set `B` a one-dimensional family of solutions may leave `B`, and the numbers need
not be even. The evenness is not proved here, and no result of this file assumes the bound.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev TauCeti.Floer
open scoped Kronecker NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {C : Set P}

variable (ω K J C) in
/-- **Floer pairs of pants with prescribed ends in a family of data.** For data `(K_p, J_p)`
depending on a parameter `p` and orbits `x_r` in `B` of the end Hamiltonians `H_r`, this is the set
of pairs `(p, u)` of a parameter `p ∈ C` and a finite-energy solution `u` in `B` of the Floer
equation for `(K_p, J_p)` on `S = ℂ ∖ {0, 1}` which converges to `x_r` along every end `r`, read in
the positive end chart (`TauCeti.SymplecticForm.floerPairsOfPantsWithEnds`). -/
def floerPairsOfPantsFamilyWithEnds (x : ∀ r, ω.periodicOrbitsIn (H r) B) :
    Set (P × (ℝ × ℝ → V)) :=
  {q | q.1 ∈ C ∧ q.2 ∈ ω.floerPairsOfPantsWithEnds (K q.1) (J q.1) positiveEndChart x}

/-- Membership in the set of Floer pairs of pants with prescribed ends in a family of data. -/
@[simp]
theorem mem_floerPairsOfPantsFamilyWithEnds {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {q : P × (ℝ × ℝ → V)} : q ∈ ω.floerPairsOfPantsFamilyWithEnds K J C x ↔
      q.1 ∈ C ∧ q.2 ∈ ω.floerPairsOfPantsWithEnds (K q.1) (J q.1) positiveEndChart x :=
  Iff.rfl

variable (ω K J C) in
/-- **The number of Floer pairs of pants in a family of data**, with inputs `x` and `y` and output
`z`: the number of pairs `(p, u)` of a parameter `p ∈ C` and a solution `u` in `B` for `(K_p, J_p)`
with these ends. The maps are counted by their restrictions to `S = ℂ ∖ {0, 1}`. The number is
`Set.ncard`, which is zero for an infinite set; the set is finite if `C` is compact, the family is
smooth over an open neighbourhood of `C` and regular over `C`, and
`deg x + deg y + dim P = deg z + n`, by
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds`. -/
def pairOfPantsFamilyCount (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
    (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  (Prod.map id thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPantsFamilyWithEnds K J C
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The number of Floer pairs of pants with given ends in a family, as the cardinality of the set of
pairs of a parameter and the restriction of a solution to `S`. -/
theorem pairOfPantsFamilyCount_def : ω.pairOfPantsFamilyCount K J C x y z =
    (Prod.map id thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPantsFamilyWithEnds K J C
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard :=
  (rfl)

/-- A family over one parameter `p` has the solutions of the datum `(K_p, J_p)`. -/
@[simp]
theorem pairOfPantsFamilyCount_singleton {p : P} :
    ω.pairOfPantsFamilyCount K J {p} x y z =
      ω.pairOfPantsCount (K p) (J p) positiveEndChart x y z := by
  have h : ω.floerPairsOfPantsFamilyWithEnds K J {p}
        (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) =
      {p} ×ˢ ω.floerPairsOfPantsWithEnds (K p) (J p) positiveEndChart
        (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) := by
    ext ⟨p', u⟩
    simp only [mem_floerPairsOfPantsFamilyWithEnds, mem_prod, mem_singleton_iff]
    exact and_congr_right (by rintro rfl; rfl)
  rw [pairOfPantsFamilyCount_def, h, prodMap_image_prod, image_id, singleton_prod,
    ncard_image_of_injective _ (Prod.mk_right_injective p), pairOfPantsCount_def]

/-- A family over no parameters has no solutions. -/
@[simp]
theorem pairOfPantsFamilyCount_empty : ω.pairOfPantsFamilyCount K J ∅ x y z = 0 := by
  simp [pairOfPantsFamilyCount_def, floerPairsOfPantsFamilyWithEnds]

/-- If the number of Floer pairs of pants with given ends in a family is not zero, there is one. -/
theorem nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero
    (h : ω.pairOfPantsFamilyCount K J C x y z ≠ 0) : (ω.floerPairsOfPantsFamilyWithEnds K J C
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).Nonempty :=
  image_nonempty.1 (nonempty_of_ncard_ne_zero h)

section Matrix

variable [AddCommGroup P] [Module ℝ P]

variable (ω K J C) in
/-- **The matrix of the mod-two count of pairs of pants in a family of data.** The entry at
`(z, (x, y))` is `TauCeti.SymplecticForm.pairOfPantsFamilyCount` modulo two, the number of pairs
`(p, u)` of a parameter `p ∈ C` and a Floer pair of pants `u` in `B` for `(K_p, J_p)` with inputs
`x` and `y` and output `z`, if `deg x + deg y + dim P = deg z + n` for `2n` the dimension of `V`,
and zero otherwise. As there, this number is `Set.ncard`, which is zero if there are infinitely many
such pairs. Under the condition on the degrees the solutions have index `-dim P`.

For `P = ℝ` and `C = [0, 1]` this is the matrix of the candidate for a chain homotopy between the
products `TauCeti.SymplecticForm.pairOfPantsMatrix` for the data at `0` and `1`. As there, solutions
which leave `B` are not counted, and the matrix is meant for a set `B` with an a priori bound. -/
def pairOfPantsFamilyMatrix (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) :
    Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) (ZMod 2) :=
  productCountMatrix hH ((Module.finrank ℝ V / 2 : ℕ) - Module.finrank ℝ P)
    (ω.pairOfPantsFamilyCount K J C)

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

variable (ω K J B C hH) in
/-- The matrix of a family is the matrix of the numbers of Floer pairs of pants in the family. -/
theorem pairOfPantsFamilyMatrix_def : ω.pairOfPantsFamilyMatrix K J (B := B) C hH =
    productCountMatrix hH ((Module.finrank ℝ V / 2 : ℕ) - Module.finrank ℝ P)
      (ω.pairOfPantsFamilyCount K J C) :=
  (rfl)

/-- The entry of the matrix of a family at `(z, (x, y))`, for orbits of any degrees. -/
theorem pairOfPantsFamilyMatrix_apply
    {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    ω.pairOfPantsFamilyMatrix K J C hH z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 + Module.finrank ℝ P =
        floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
      (ω.pairOfPantsFamilyCount K J C p.1 p.2 z : ZMod 2) else 0 := by
  rw [pairOfPantsFamilyMatrix_def, productCountMatrix_apply]
  exact if_congr (by omega) rfl rfl

/-- If the degrees satisfy `deg x + deg y + dim P = deg z + n`, the entry of the matrix of a family
is the number of its Floer pairs of pants modulo two. -/
theorem pairOfPantsFamilyMatrix_apply_of_floerDegree_eq
    (h : floerDegree (hH zero) x + floerDegree (hH one) y + Module.finrank ℝ P =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pairOfPantsFamilyMatrix K J C hH z (x, y) =
      (ω.pairOfPantsFamilyCount K J C x y z : ZMod 2) := by
  rw [pairOfPantsFamilyMatrix_apply, ite_eq_left h]

/-- The entry of the matrix of a family vanishes unless `deg x + deg y + dim P = deg z + n`. -/
theorem pairOfPantsFamilyMatrix_apply_of_floerDegree_ne
    (h : floerDegree (hH zero) x + floerDegree (hH one) y + Module.finrank ℝ P ≠
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pairOfPantsFamilyMatrix K J C hH z (x, y) = 0 := by
  rw [pairOfPantsFamilyMatrix_apply, ite_eq_right h]

/-- **The matrix of a family has degree `dim P - n`**: if its entry at `(z, (x, y))` is nonzero,
then `deg x + deg y + dim P = deg z + n`. -/
theorem floerDegree_add_floerDegree_add_finrank_eq_of_pairOfPantsFamilyMatrix_ne_zero
    (h : ω.pairOfPantsFamilyMatrix K J C hH z (x, y) ≠ 0) :
    floerDegree (hH zero) x + floerDegree (hH one) y + Module.finrank ℝ P =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 pairOfPantsFamilyMatrix_apply_of_floerDegree_ne h

variable [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]

variable (ω K J B C hH) in
/-- **The mod-two operation of a family of data on the pair of pants**: the bilinear map which takes
chains on the one-periodic orbits in `B` of the input Hamiltonians `H_0` and `H_1` to a chain on
those of the output Hamiltonian `H_∞`, with the matrix
`TauCeti.SymplecticForm.pairOfPantsFamilyMatrix`. -/
def pairOfPantsFamilyProduct : (ω.periodicOrbitsIn (H zero) B → ZMod 2) →ₗ[ZMod 2]
    (ω.periodicOrbitsIn (H one) B → ZMod 2) →ₗ[ZMod 2] ω.periodicOrbitsIn (H inf) B → ZMod 2 :=
  (ω.pairOfPantsFamilyMatrix K J C hH).mulVecLin₂

variable (ω K J B C hH) in
/-- The operation of a family is the bilinear map with the matrix of the family. -/
theorem pairOfPantsFamilyProduct_def :
    ω.pairOfPantsFamilyProduct K J B C hH = (ω.pairOfPantsFamilyMatrix K J C hH).mulVecLin₂ :=
  (rfl)

/-- The coefficient of `z` in the operation of a family on the orbits `x` and `y`. -/
@[simp]
theorem pairOfPantsFamilyProduct_single_single [DecidableEq (ω.periodicOrbitsIn (H zero) B)]
    [DecidableEq (ω.periodicOrbitsIn (H one) B)] :
    ω.pairOfPantsFamilyProduct K J B C hH (Pi.single x 1) (Pi.single y 1) z =
      ω.pairOfPantsFamilyMatrix K J C hH z (x, y) := by
  rw [pairOfPantsFamilyProduct_def, mulVecLin₂_single_one_single_one]

/-- **The operation of a family respects the action filtrations up to the curvature.** Suppose that
the integrated curvature of `K_p` is at least `-A` along every Floer pair of pants in `B` for the
data at every `p ∈ C`. If the chains `a` and `b` are supported on orbits of action at most `α` and
`β`, then the operation of the family takes them to a chain supported on orbits of action at most
`α + β + A`. -/
theorem pairOfPantsFamilyProduct_apply_eq_zero {T₀ : ℝ}
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHp : ∀ q, Periodic (H q) 1)
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J p z x))
    (hKs : ∀ p ∈ C, ContDiffOn ℝ 3 (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ p ∈ C, ContDiffOn ℝ 3
      (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ p ∈ C, ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ)) {A : ℝ}
    (hA : ∀ p ∈ C, ∀ x : ∀ r, ω.periodicOrbitsIn (H r) B,
      ∀ u ∈ ω.floerPairsOfPantsWithEnds (K p) (J p) positiveEndChart x,
      -A ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    {α β : ℝ} (ha : ∀ x : ω.periodicOrbitsIn (H zero) B, α < ω.hamiltonianAction (H zero) x →
      a x = 0)
    (hb : ∀ y : ω.periodicOrbitsIn (H one) B, β < ω.hamiltonianAction (H one) y → b y = 0)
    (hz : α + β + A < ω.hamiltonianAction (H inf) z) :
    ω.pairOfPantsFamilyProduct K J B C hH a b z = 0 := by
  rw [pairOfPantsFamilyProduct_def, pairOfPantsFamilyMatrix_def]
  refine mulVecLin₂_productCountMatrix_apply_eq_zero (fun x y z h ↦ ?_) ha hb hz
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero h
  exact hamiltonianAction_le_of_mem_floerPairsOfPantsWithEnds (hKH p hp) hHp (hJt p hp) (hKs p hp)
    (hKt p hp) (hJ p hp) hu (hA p hp _ u hu)

end Matrix

section Boundary

variable {K : ℝ → ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)] [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

variable (ω K J Je) in
/-- **The number of boundary points of a path of data** `(K_p, J_p)`, `0 ≤ p ≤ 1`, for the inputs
`x` and `y` and the output `z`. It is the sum of the numbers of Floer pairs of pants in `B` with
these ends for the data at `p = 0` and at `p = 1`, and of the number of once-broken solutions of the
path: pairs of a solution `(p, u)` with `p ∈ [0, 1]` and a connecting trajectory modulo translation,
at one of the three ends, between different orbits (`TauCeti.SymplecticForm.onceBrokenCount`). If
`deg x + deg y = deg z + n`, these are the boundary points that the compactified one-dimensional
space of solutions `(p, u)` with ends `x`, `y` and `z` is expected to have.

The numbers of solutions are `Set.ncard` and those of trajectories are `Nat.card`, which are zero
for infinite sets. For `deg x + deg y = deg z + n`, the numbers at `p = 0` and `p = 1` are shown to
be finite only if the data `(K_0, J_0)` and `(K_1, J_1)` are themselves regular, by
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsWithEnds`. This is not part of the
regularity of the path. -/
def pairOfPantsHomotopyBoundaryCount (x : ω.periodicOrbitsIn (H zero) B)
    (y : ω.periodicOrbitsIn (H one) B) (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  ω.pairOfPantsCount (K 0) (J 0) positiveEndChart x y z +
    ω.pairOfPantsCount (K 1) (J 1) positiveEndChart x y z +
    ω.onceBrokenCount Je (ω.pairOfPantsFamilyCount K J (Icc 0 1)) x y z

/-- The number of boundary points of a path of data, as a sum over the two ends of the path and the
once-broken solutions. -/
theorem pairOfPantsHomotopyBoundaryCount_def :
    ω.pairOfPantsHomotopyBoundaryCount K J Je x y z =
      ω.pairOfPantsCount (K 0) (J 0) positiveEndChart x y z +
        ω.pairOfPantsCount (K 1) (J 1) positiveEndChart x y z +
        ω.onceBrokenCount Je (ω.pairOfPantsFamilyCount K J (Icc 0 1)) x y z :=
  (rfl)

end Boundary

end Defs

section Regular

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {L : Puncture → ℝ≥0}
  {O : Set P}

attribute [local instance] InnerProductSpace.complexToReal

omit [FiniteDimensional ℝ P] in
variable (ω K J B) in
/-- In a complex vector space, the matrix of a family is the matrix of the numbers of Floer pairs of
pants in the degrees `deg x + deg y = deg z + dim_ℂ F - dim P`. -/
theorem pairOfPantsFamilyMatrix_eq_productCountMatrix (C : Set P)
    (hH : ∀ q, ContDiff ℝ 2 (uncurry (H q))) : ω.pairOfPantsFamilyMatrix K J (B := B) C hH =
      productCountMatrix hH (Module.finrank ℂ F - Module.finrank ℝ P)
        (ω.pairOfPantsFamilyCount K J C) := by
  rw [pairOfPantsFamilyMatrix_def, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}

include hω hH hB hnd

/-- **The index of a solution in a family is given by the degrees of its ends.** Let `(K_p, J_p)` be
data depending on a parameter `p` in a finite-dimensional space `P`, and let `p₀ ∈ P`. Suppose that
`K_{p₀}` and `J_{p₀}` are smooth, that `J_{p₀}` is compatible with `ω`, and that they are equal,
beyond `T₀` on every end `q`, to `H_q(t) dt` and `J_q(t, x)`. Suppose that `B` is compact, that the
suspended Hamiltonian vector fields of the `H_q` are globally Lipschitz (`hL`), and that the
one-periodic orbits in `B` of the `H_q` are nondegenerate. Then the extended operator at a solution
`(p₀, u)` with inputs `x_0` and `x_1` and output `x_∞` is Fredholm of index
`deg x_0 + deg x_1 - deg x_∞ - dim_ℂ F + dim P`. -/
theorem isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree {p₀ : P}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p₀ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p₀ (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × F ↦ (J p₀ q.1 q.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p₀ z x))
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds (K p₀) (J p₀) positiveEndChart x) :
    (ω.floerPairOfPantsExtendedOperator K J p₀ u).IsFredholm ∧
      (ω.floerPairOfPantsExtendedOperator K J p₀ u).index =
        floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) -
          floerDegree (hHs inf) (x inf) - Module.finrank ℂ F + Module.finrank ℝ P := by
  obtain ⟨⟨E, hE⟩, hux⟩ := mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu
  obtain ⟨hf, hi⟩ := isFredholm_floerPairOfPantsExtendedOperator_and_index_eq hω hKH hH hHs hB
    (Je := fun r t ↦ Je r (r.endSign * t)) hJeq
    (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
    (fun r _ ↦
      isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
        (hHs r) (hH r) (hL r) _ (hnd r)) hKs hKt hJ hJc hE
    (fun r ↦ hasDerivAt_comp_endSign_mul_positiveEndHamiltonian
      (periodicOrbitsIn.hasDerivAt (x r))) hux
  refine ⟨hf, ?_⟩
  rw [sum_orbitConleyZehnderIndex_eq hHs hH hL hnd] at hi
  exact_mod_cast hi

/-- **The degrees of the ends of a regular solution in a family.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`, if
the extended operator at a solution `(p₀, u)` with inputs `x_0` and `x_1` and output `x_∞` is
surjective, then its index is nonnegative: `deg x_∞ + dim_ℂ F ≤ deg x_0 + deg x_1 + dim P`. -/
theorem floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator {p₀ : P}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p₀ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p₀ (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × F ↦ (J p₀ q.1 q.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p₀ z x))
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds (K p₀) (J p₀) positiveEndChart x)
    (hsurj : Surjective (ω.floerPairOfPantsExtendedOperator K J p₀ u)) :
    floerDegree (hHs inf) (x inf) + Module.finrank ℂ F ≤
      floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) + Module.finrank ℝ P := by
  have hi := (isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree (hHs := hHs) hω
    hH hB hL hnd hKH hJeq hKs hKt hJ hJc hu).2
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at hi
  omega

variable
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
    J p (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
  (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H r w.2) v))

include hKH hJeq hJc hregC

section Finite

variable
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))

include hKs hKt hJ

/-- **Rigid pairs of pants in a family are finite in number**, without a bound on the energy. Let
`O` be an open set of parameters, and let the family `(K_p, J_p)` be smooth in all variables over
`O` and satisfy at every `p ∈ O` the assumptions of
`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`.
Suppose that the family is regular over a compact set `C ⊆ O` of parameters: the extended operator
at every finite-energy solution `(p, u)` in `B` with `p ∈ C` is surjective (`hreg`), and so is the
linearized operator of every nonstationary connecting trajectory in `B` for `(H_q, J_q)`, at every
end `q` (`hregC`). If `deg x_0 + deg x_1 + dim P = deg x_∞ + dim_ℂ F`, there are only finitely many
pairs `(p, u)` of a parameter `p ∈ C` and a Floer pair of pants `u` in `B` for `(K_p, J_p)` with
inputs `x_0` and `x_1` and output `x_∞`. So the entries of
`TauCeti.SymplecticForm.pairOfPantsFamilyMatrix` over `C` are true counts for a family which is
smooth over an open neighbourhood `O` of the compact set `C` and regular over `C`. -/
theorem finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds (hO : IsOpen O) {C : Set P}
    (hC : IsCompact C) (hCO : C ⊆ O)
    (hreg : ∀ p ∈ C, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hdeg : floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) +
      Module.finrank ℝ P = floerDegree (hHs inf) (x inf) + Module.finrank ℂ F) :
    (Prod.map id thricePuncturedSphereReal.domRestrict ''
      ω.floerPairsOfPantsFamilyWithEnds K J C x).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain rfl | ⟨p₀, hp₀⟩ := C.eq_empty_or_nonempty
  · simp [floerPairsOfPantsFamilyWithEnds]
  -- The integrated curvature is bounded over `C` and `B`, and so is the energy.
  obtain ⟨A, hA⟩ :=
    ω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family hO
      (hKs.of_le (hle (n := 1))) (hKt.of_le (hle (n := 1))) (fun p hp ↦ hKH p (hCO hp)) hH hC
      hCO hB
  refine
    (finite_image_domRestrict_floerPairsOfPants_family_of_orbitConleyZehnderIndex_add_finrank_eq
      hω hO hKH hH hHs hB (Je := fun r t ↦ Je r (r.endSign * t)) hJeq
    (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
    (fun r _ ↦
      isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
        (hHs r) (hH r) (hL r) _ (hnd r)) hKs hKt hJ hJc hC hCO
    (E := ω.hamiltonianAction (H zero) (x zero) + ω.hamiltonianAction (H one) (x one) -
      ω.hamiltonianAction (H inf) (x inf) + A) (fun p hp ↦ hreg p hp _)
    (fun r _ _ _ hv hns ↦ hv.surjective_floerSobolevOperator_of_positiveEndHamiltonian hns (hH r)
      (periodic_of_forall_positiveEndChart_eq_endSign_mul r (hJeq p₀ (hCO hp₀) r)) (hregC r))
    (fun r ↦ hasDerivAt_comp_endSign_mul_positiveEndHamiltonian
      (periodicOrbitsIn.hasDerivAt (x r))) ?_).subset
        (image_mono fun q hq ↦
          ⟨hq.1, ?_, (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hq.2).2⟩)
  · rw [sum_orbitConleyZehnderIndex_eq hHs hH hL hnd]
    have : (floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) +
      Module.finrank ℝ P : ℝ) = floerDegree (hHs inf) (x inf) + Module.finrank ℂ F :=
      mod_cast hdeg
    linarith
  · obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hq.2).1
    have hs : MapsTo (Prod.mk q.1) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
      fun _ ↦ mk_mem_prod (hCO hq.1)
    exact mem_floerPairsOfPants_of_mem_floerPairsOfPantsWithEnds (hKH _ (hCO hq.1)) hH
      (fun z hz x _ ↦ (hJc _ (hCO hq.1) z hz x).tames)
      ((hKs.comp_prodMap_prodMk_right hs).of_le (hle (n := 3)))
      ((hKt.comp_prodMap_prodMk_right hs).of_le (hle (n := 3)))
      ((hJ.comp_prodMap_prodMk_right hs).of_le (hle (n := 2))) hq.2
      (neg_le_of_abs_le (hA _ hq.1 _ (mapsTo_of_mem_floerPairsOfPants hE)))

end Finite

variable
  (hKs : ∀ p ∈ O, ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ∀ p ∈ O, ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ∀ p ∈ O, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun q : (ℝ × ℝ) × F ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))

include hKs hKt hJ

omit hregC in
/-- **Families of regular data have no rigid solutions.** Let the data `(K_p, J_p)` satisfy, at
every parameter `p` of a set `O`, the assumptions of
`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`.
Suppose that the linearized operator `D_{p,u}` of every finite-energy Floer pair of pants in `B` for
the data at every single `p ∈ O` is surjective, and that `P` has positive dimension. Then the matrix
of the family over `O` is zero, since the index of `D_{p,u}` would be `-dim P` at a solution which
is counted. For example, the matrix of a constant family with regular datum is zero. -/
theorem pairOfPantsFamilyMatrix_eq_zero [Nontrivial P]
    (hreg : ∀ p ∈ O, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b, Surjective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ω.pairOfPantsFamilyMatrix K J (B := B) O hHs = 0 := by
  refine Matrix.ext fun z ⟨x, y⟩ ↦ not_not.1 fun hne ↦ ?_
  rw [pairOfPantsFamilyMatrix_eq_productCountMatrix] at hne
  have hdeg := floerDegree_add_floerDegree_eq_of_productCountMatrix_ne_zero hne
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero
      (ne_zero_of_productCountMatrix_ne_zero hne)
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
  have h := floerDegree_add_finrank_le_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω
    (hKH p hp) hH hB (hJeq p hp) hL hnd (hKs p hp) (hKt p hp) (hJ p hp) (hJc p hp) hu
    (hreg p hp E _ u hE)
  have hP : 0 < Module.finrank ℝ P := Module.finrank_pos
  dsimp only at h
  omega

omit hregC in
/-- **The degrees of the ends of the solutions counted in a regular family.** Let the data
`(K_p, J_p)` satisfy, at every parameter `p` of a set `O`, the assumptions of
`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`. If
the extended operators at all finite-energy solutions in `B` over `O` are surjective (`hreg`) and
the number of solutions with inputs `x` and `y` and output `z` is not zero, then
`deg z + dim_ℂ F ≤ deg x + deg y + dim P`. -/
theorem floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero
    (hreg : ∀ p ∈ O, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B} (h : ω.pairOfPantsFamilyCount K J O x y z ≠ 0) :
    floerDegree (hHs inf) z + Module.finrank ℂ F ≤
      floerDegree (hHs zero) x + floerDegree (hHs one) y + Module.finrank ℝ P := by
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero h
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu).1
  exact floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator hω hH hB hL hnd
    (hKH p hp) (hJeq p hp) (hKs p hp) (hKt p hp) (hJ p hp) (hJc p hp) hu (hreg p hp E _ u hE)

variable [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)]
  [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

/-- **The boundary of the matrix of a family counts once-broken solutions.** Let the data
`(K_p, J_p)` satisfy, at every parameter `p` of a set `O`, the assumptions of
`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`,
and suppose that the family is regular over `O`: the extended operator at every finite-energy
solution `(p, u)` in `B` with `p ∈ O` is surjective (`hreg`), and so is the linearized operator of
every nonstationary connecting trajectory in `B` for `(H_q, J_q)`, at every end `q` (`hregC`). Let
`T` be the matrix `TauCeti.SymplecticForm.pairOfPantsFamilyMatrix` of the family over `O`, and let
`M_q` be that of the Floer differential of `(H_q, J_q)`. If
`deg x + deg y + dim P = deg z + dim_ℂ F + 1`, the entry at `(z, (x, y))` of
`M_∞ T + T (M_0 ⊗ 1 + 1 ⊗ M_1)` is the number modulo two of once-broken solutions
(`TauCeti.SymplecticForm.onceBrokenCount`): pairs of a solution `(p, u)` with `p ∈ O` and a
connecting trajectory at one of its ends. The numbers of solutions `(p, u)` are
`TauCeti.SymplecticForm.pairOfPantsFamilyCount`, a `Set.ncard`, which is zero for an infinite set;
they are finite if `O` is compact and the family is smooth over an open neighbourhood of `O`, by
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds`. -/
theorem floerMatrix_mul_pairOfPantsFamilyMatrix_add_apply
    (hreg : ∀ p ∈ O, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B}
    (h : floerDegree (hHs zero) x + floerDegree (hHs one) y + Module.finrank ℝ P =
      floerDegree (hHs inf) z + Module.finrank ℂ F + 1) :
    (ω.floerMatrix (Je inf) B (hHs inf) * ω.pairOfPantsFamilyMatrix K J O hHs +
      ω.pairOfPantsFamilyMatrix K J O hHs * (ω.floerMatrix (Je zero) B (hHs zero) ⊗ₖ 1 +
        1 ⊗ₖ ω.floerMatrix (Je one) B (hHs one)) : Matrix _ _ (ZMod 2)) z (x, y) =
      (ω.onceBrokenCount Je (ω.pairOfPantsFamilyCount K J O) x y z : ZMod 2) := by
  obtain rfl | ⟨p, hp⟩ := O.eq_empty_or_nonempty
  · -- Over no parameters there is nothing to count.
    have h0 : ω.pairOfPantsFamilyCount (B := B) (H := H) K J ∅ = 0 := by
      funext x y z
      exact pairOfPantsFamilyCount_empty
    simp [pairOfPantsFamilyMatrix_def, h0]
  -- The data at the ends inherit their regularity from the datum at `p`.
  refine floerMatrix_mul_add_apply_eq_onceBrokenCount (hH := hHs)
    (m := Module.finrank ℂ F - Module.finrank ℝ P)
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω (hKH p hp) hH
      (hJeq p hp) hL hnd (hKs p hp) (hKt p hp) (hJ p hp) (hJc p hp) hregC)
    (fun x y z hne ↦ ?_)
    (fun _ _ _ ↦ by rw [pairOfPantsFamilyMatrix_eq_productCountMatrix, productCountMatrix_apply])
    (by omega)
  have := floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero (hHs := hHs) hω hH hB hL hnd
    hKH hJeq hJc hKs hKt hJ hreg hne
  omega

end Regular

section Homotopy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {L : Puncture → ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ p ∈ Icc (0 : ℝ) 1, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
    J p (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  (hKs : ∀ p ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ∀ p ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ∀ p ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun q : (ℝ × ℝ) × F ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
  {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}
  (hreg : ∀ p ∈ Icc (0 : ℝ) 1, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
    Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
  (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H r w.2) v))
  [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)] [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hreg hregC

/-- **The failure of the homotopy equation counts boundary points.** Let `(K_p, J_p)`, `0 ≤ p ≤ 1`,
be a path of data which satisfies at every `p ∈ [0, 1]` the assumptions of
`TauCeti.SymplecticForm.isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_floerDegree`
and is regular: the extended operator at every finite-energy solution `(p, u)` in `B` with
`p ∈ [0, 1]` is surjective (`hreg`), and so is the linearized operator of every nonstationary
connecting trajectory in `B` for `(H_q, J_q)`, at every end `q` (`hregC`). Let `N_0` and `N_1` be
the matrices of the products for the data at `p = 0` and `p = 1`, let `T` be the matrix of the path,
and let `M_q` be that of the Floer differential of `(H_q, J_q)`. If
`deg x + deg y = deg z + dim_ℂ F`, the entry at `(z, (x, y))` of
`N_0 + N_1 + M_∞ T + T (M_0 ⊗ 1 + 1 ⊗ M_1)` is the number modulo two of boundary points of the path
(`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount`). The numbers of solutions in the path
are `Set.ncard`, which is zero for an infinite set; they are shown to be finite by
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds` if the path
extends to a smooth family of such data over an open interval containing `[0, 1]`. The numbers of
pairs of pants at `p = 0` and `p = 1` are `Set.ncard` as well. The assumptions here do not make them
finite: `TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsWithEnds` shows this if
the data at `p = 0` and `p = 1` are themselves regular. -/
theorem pairOfPantsMatrix_add_add_floerMatrix_mul_add_apply
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B}
    (h : floerDegree (hHs zero) x + floerDegree (hHs one) y =
      floerDegree (hHs inf) z + Module.finrank ℂ F) :
    (ω.pairOfPantsMatrix (K 0) (J 0) positiveEndChart hHs +
      ω.pairOfPantsMatrix (K 1) (J 1) positiveEndChart hHs +
      (ω.floerMatrix (Je inf) B (hHs inf) * ω.pairOfPantsFamilyMatrix K J (Icc 0 1) hHs +
        ω.pairOfPantsFamilyMatrix K J (Icc 0 1) hHs * (ω.floerMatrix (Je zero) B (hHs zero) ⊗ₖ 1 +
          1 ⊗ₖ ω.floerMatrix (Je one) B (hHs one))) : Matrix _ _ (ZMod 2)) z (x, y) =
      (ω.pairOfPantsHomotopyBoundaryCount K J Je x y z : ZMod 2) := by
  have hn : Module.finrank ℝ F / 2 = Module.finrank ℂ F := by
    rw [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]
  rw [Matrix.add_apply, Matrix.add_apply,
    floerMatrix_mul_pairOfPantsFamilyMatrix_add_apply hω hH hB hL hnd hKH hJeq hJc hregC hKs hKt
      hJ hreg (by rw [Module.finrank_self, h, Nat.cast_one]),
    pairOfPantsMatrix_apply_of_floerDegree_eq (by rw [hn, h]),
    pairOfPantsMatrix_apply_of_floerDegree_eq (by rw [hn, h]), pairOfPantsHomotopyBoundaryCount_def,
    Nat.cast_add, Nat.cast_add]

/-- **The homotopy equation between two products reduces to a parity of boundary points.** For a
regular path of data as in
`TauCeti.SymplecticForm.pairOfPantsMatrix_add_add_floerMatrix_mul_add_apply`, let `m_0` and `m_1` be
the products for the data at `p = 0` and `p = 1`, and let `T` be the operation of the path
(`TauCeti.SymplecticForm.pairOfPantsFamilyProduct`). The equation
`m_0(a, b) + m_1(a, b) = ∂ T(a, b) + T(∂a, b) + T(a, ∂b)` holds for all chains `a` and `b` on the
orbits in `B` exactly when, for all orbits with `deg x + deg y = deg z + dim_ℂ F`, the number of
boundary points of the path with inputs `x` and `y` and output `z` is even. In these numbers
(`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount`) infinite sets count as zero, and the
sets are shown to be finite only under the further conditions given in
`TauCeti.SymplecticForm.pairOfPantsMatrix_add_add_floerMatrix_mul_add_apply`. For an arbitrary
compact set `B` the numbers need not be even, since solutions may leave `B`. -/
theorem forall_pairOfPantsProduct_add_eq_iff :
    (∀ a b, ω.pairOfPantsProduct (K 0) (J 0) B hHs a b +
        ω.pairOfPantsProduct (K 1) (J 1) B hHs a b =
      ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
          ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b +
        (ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs
            (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
          ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a
            (ω.floerMatrix (Je one) B (hHs one) *ᵥ b))) ↔
      ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
        (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
          floerDegree (hHs inf) z + Module.finrank ℂ F →
          Even (ω.pairOfPantsHomotopyBoundaryCount K J Je x y z) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e {G : Type _} [AddCommGroup G] [Module (ZMod 2) G] (u v w : G) :
      u + v = w ↔ v = u + w := by
    rw [← sub_eq_iff_eq_add', ZModModule.sub_eq_add, add_comm v]
  simp only [pairOfPantsProduct_def, pairOfPantsFamilyProduct_def,
    pairOfPantsHomotopyBoundaryCount_def]
  -- The equation says that the matrix of the differentials and `T` is that of the two products.
  refine (forall₂_congr fun _ _ ↦ e _ _ _).trans ?_
  rw [forall_mulVecLin₂_eq_add_iff_eq_add_mul_kronecker, ← e, eq_comm]
  simp only [pairOfPantsMatrix_eq_productCountMatrix, pairOfPantsFamilyMatrix_eq_productCountMatrix,
    ← productCountMatrix_add]
  refine floerMatrix_mul_productCountMatrix_add_eq_iff (by simp)
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω (hKH 0 h0) hH
      (hJeq 0 h0) hL hnd (hKs 0 h0) (hKt 0 h0) (hJ 0 h0) (hJc 0 h0) hregC)
    fun x y z hne ↦ ?_
  have := floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero (hHs := hHs) hω hH hB hL hnd
    hKH hJeq hJc hKs hKt hJ hreg hne
  omega

/-- **Two products joined by a path of data agree on homology if boundary points are even in
number.** For a regular path of data as in
`TauCeti.SymplecticForm.forall_pairOfPantsProduct_add_eq_iff`, suppose that for all orbits with
`deg x + deg y = deg z + dim_ℂ F` the number of boundary points of the path is even, where infinite
sets count as zero as described there. Then, for cycles `a` and `b`, the products of `a` and `b` for
the data at `p = 0` and `p = 1` differ by the boundary of `T(a, b)`, for the operation `T` of the
path. -/
theorem pairOfPantsProduct_add_eq_floerMatrix_mulVec_of_even
    (heven : ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
      (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
        floerDegree (hHs inf) z + Module.finrank ℂ F →
        Even (ω.pairOfPantsHomotopyBoundaryCount K J Je x y z))
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    (ha : ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a = 0)
    (hb : ω.floerMatrix (Je one) B (hHs one) *ᵥ b = 0) :
    ω.pairOfPantsProduct (K 0) (J 0) B hHs a b + ω.pairOfPantsProduct (K 1) (J 1) B hHs a b =
      ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
        ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b := by
  rw [(forall_pairOfPantsProduct_add_eq_iff hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg
    hregC).2 heven a b, ha, hb, map_zero, LinearMap.zero_apply, map_zero, add_zero, add_zero]

end Homotopy

end TauCeti.SymplecticForm
