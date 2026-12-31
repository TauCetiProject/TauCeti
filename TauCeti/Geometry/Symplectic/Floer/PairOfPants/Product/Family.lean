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
# Mod-two counts of pairs of pants in families of data

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, let the perturbation `K_p` and the
compatible almost complex structures `J_p(z, x)` depend on a parameter `p` in a finite-dimensional
space `P`, with data on the ends which do not depend on `p`, and let `C` be a set of parameters.
This file counts, modulo two, the pairs `(p, u)` of a parameter `p ∈ C` and a solution `u` in a
compact set `B` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p` with given ends, and
organises the counts into a bilinear map on chains. For `P = ℝ` and `C = [0, 1]` this is the
candidate for the chain homotopy between the pair-of-pants products of the data at `0` and at `1`;
the homotopy equation reduces to a parity of counts, see
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Homotopy`.

The linearization at `(p, u)` is the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` on
`W^{1,2}(S) × P` (`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`). The family is called
*regular* below if these operators are surjective at all pairs with `p ∈ C`, and so are those of
the nonstationary connecting trajectories in `B` at the three ends. The operator `D_{p,u}` need not
be surjective. The standing assumptions on the data, and the role of the compact set `B`, are those
of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic`, at every parameter. The finiteness
theorem assumes moreover that the family is smooth in all variables over an open neighbourhood of
`C`; in general an infinite set of solutions is counted as zero.

* **Index.** The extended operator at a pair with ends `x`, `y` and `z` has index
  `deg x + deg y - deg z - n + dim P`
  (`isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds`).
* **Finiteness.** If this index is zero, the family is regular and `C` is compact, there are
  finitely many such pairs, without a bound on the energy
  (`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds`).
* **Operation.** The entry of `TauCeti.SymplecticForm.pairOfPantsFamilyMatrix` at `(z, (x, y))` is
  the number of these pairs modulo two if `deg x + deg y + dim P = deg z + n`, and zero otherwise.
  `TauCeti.SymplecticForm.pairOfPantsFamilyProduct` is the bilinear map with this matrix. It
  respects the action filtrations up to the curvature
  (`TauCeti.SymplecticForm.pairOfPantsFamilyProduct_apply_eq_zero`).
* **Breaking.** If the family is regular and `deg x + deg y + dim P = deg z + n + 1`, the
  coefficient at `(z, (x, y))` of `∂ h(a, b) + h(∂a, b) + h(a, ∂b)`, for the operation `h` of the
  family, is the number modulo two of once-broken pairs
  (`TauCeti.SymplecticForm.floerMatrix_mul_pairOfPantsFamilyMatrix_add_apply`).
* **Families of regular data.** If `dim P > 0` and the operators `D_{p,u}` are themselves
  surjective, the operation of the family is zero
  (`TauCeti.SymplecticForm.pairOfPantsFamilyMatrix_eq_zero`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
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
theorem floerPairsOfPantsFamilyWithEnds_empty {x : ∀ r, ω.periodicOrbitsIn (H r) B} :
    ω.floerPairsOfPantsFamilyWithEnds K J ∅ x = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (mem_floerPairsOfPantsFamilyWithEnds.1 h).1

/-- The number of solutions in a family over no parameters is zero. -/
@[simp]
theorem pairOfPantsFamilyCount_empty : ω.pairOfPantsFamilyCount (B := B) (H := H) K J ∅ = 0 := by
  funext x y z
  simp [pairOfPantsFamilyCount_def]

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

/-- The operation of a family on two chains is its matrix applied to their tensor product. -/
theorem pairOfPantsFamilyProduct_apply {a : ω.periodicOrbitsIn (H zero) B → ZMod 2}
    {b : ω.periodicOrbitsIn (H one) B → ZMod 2} : ω.pairOfPantsFamilyProduct K J B C hH a b =
      ω.pairOfPantsFamilyMatrix K J C hH *ᵥ fun p ↦ a p.1 * b p.2 := by
  rw [pairOfPantsFamilyProduct_def, mulVecLin₂_apply]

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
variable (ω K J B O) in
/-- In a complex vector space, the matrix of a family is the matrix of the numbers of Floer pairs of
pants in the degrees `deg x + deg y = deg z + dim_ℂ F - dim P`. -/
theorem pairOfPantsFamilyMatrix_eq_productCountMatrix (hH : ∀ q, ContDiff ℝ 2 (uncurry (H q))) :
    ω.pairOfPantsFamilyMatrix K J (B := B) O hH =
      productCountMatrix hH (Module.finrank ℂ F - Module.finrank ℝ P)
        (ω.pairOfPantsFamilyCount K J O) := by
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

section Index

variable {p₀ : P}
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

include hKH hJeq hKs hKt hJ hJc

/-- **The index of a pair of pants in a family is given by the degrees of its ends.** Let
`(K_p, J_p)` be data depending on a parameter `p` in a finite-dimensional space `P`, and let
`p₀ ∈ P`. Suppose that `K_{p₀}` and `J_{p₀}` are smooth, that `J_{p₀}` is compatible with `ω`, and
that they are equal, beyond `T₀` on every end `q`, to `H_q(t) dt` and `J_q(t, x)`. Suppose that `B`
is compact, that the suspended Hamiltonian vector fields of the `H_q` are globally Lipschitz (`hL`),
and that the one-periodic orbits in `B` of the `H_q` are nondegenerate. Then the extended operator
at a solution `(p₀, u)` with inputs `x_0` and `x_1` and output `x_∞` is Fredholm of index
`deg x_0 + deg x_1 - deg x_∞ - dim_ℂ F + dim P`. -/
theorem isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds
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
`isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds`, if the
extended operator at a solution `(p₀, u)` with inputs `x_0` and `x_1` and output `x_∞` is
surjective, then its index is nonnegative: `deg x_∞ + dim_ℂ F ≤ deg x_0 + deg x_1 + dim P`. -/
theorem floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds (K p₀) (J p₀) positiveEndChart x)
    (hsurj : Surjective (ω.floerPairOfPantsExtendedOperator K J p₀ u)) :
    floerDegree (hHs inf) (x inf) + Module.finrank ℂ F ≤
      floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) + Module.finrank ℝ P := by
  obtain ⟨-, hi⟩ :=
    isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds
      (hHs := hHs) hω hH hB hL hnd hKH hJeq hKs hKt hJ hJc hu
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at hi
  omega

end Index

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
`TauCeti.SymplecticForm.floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator`.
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
  · simp
  -- The integrated curvature is bounded over `C` and `B`, and so is the energy.
  obtain ⟨A, hA⟩ :=
    ω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family hO
      (hKs.of_le (hle (n := 1))) (hKt.of_le (hle (n := 1))) (H := fun _ ↦ H)
      (fun p hp ↦ hKH p (hCO hp)) (fun _ _ ↦ hH) hC hCO hB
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
`isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds`. Suppose
that the linearized operator `D_{p,u}` of every finite-energy Floer pair of pants in `B` for the
data at every single `p ∈ O` is surjective, and that `P` has positive dimension. Then the matrix of
the family is zero, since the index of `D_{p,u}` would be `-dim P` at a solution which is counted.
For example, the matrix of a constant family with regular datum is zero. -/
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
/-- **The degrees of the ends of the solutions which are counted.** Let the data `(K_p, J_p)`
satisfy, at every parameter `p` of a set `O`, the assumptions of
`isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds`. If the
extended operators at all solutions over `O` are surjective (`hreg`) and there is one with inputs
`x` and `y` and output `z`, then `deg z + dim_ℂ F ≤ deg x + deg y + dim P`. -/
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
  exact floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator (hHs := hHs)
    hω hH hB hL hnd (hKH p hp) (hJeq p hp) (hKs p hp) (hKt p hp) (hJ p hp) (hJc p hp) hu
    (hreg p hp E _ u hE)

variable [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)]
  [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

/-- **The boundary of the matrix of a family counts once-broken solutions.** Let the data
`(K_p, J_p)` satisfy, at every parameter `p` of a set `O`, the assumptions of
`TauCeti.SymplecticForm.floerDegree_add_finrank_le_of_surjective_floerPairOfPantsExtendedOperator`,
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
  -- The end data inherit their regularity from the data at any parameter, if there is one.
  obtain rfl | ⟨p, hp⟩ := O.eq_empty_or_nonempty
  · simp [pairOfPantsFamilyMatrix_def]
  rw [pairOfPantsFamilyMatrix_eq_productCountMatrix]
  refine floerMatrix_mul_productCountMatrix_add_apply
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω (hKH p hp)
      hH (hJeq p hp) hL hnd (hKs p hp) (hKt p hp) (hJ p hp) (hJc p hp) hregC)
    (fun x y z hne ↦ ?_) (by omega)
  have := floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero (hHs := hHs) hω hH hB hL
    hnd hKH hJeq hJc hKs hKt hJ hreg hne
  omega

end Regular

end TauCeti.SymplecticForm
