/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Mod-two counts of pairs of pants in families of data

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, let the perturbation `K_p` and the
compatible almost complex structures `J_p(z, x)` depend on a parameter `p` in a finite-dimensional
space `P`, with data on the ends which do not depend on `p`, and let `C` be a set of parameters.
This file counts, modulo two, the pairs `(p, u)` of a parameter `p ∈ C` and a solution `u` in a
compact set `B` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p` with given ends, and
organises the counts into a bilinear map on chains. For `P = ℝ` and `C = [0, 1]` this is the chain
homotopy between the pair-of-pants products of the data at `0` and at `1`; see
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Homotopy`.

The linearization at `(p, u)` is the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` on
`W^{1,2}(S) × P` (`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`). The family is called
*regular* below if these operators are surjective at all pairs with `p ∈ C`, and so are those of
the nonstationary connecting trajectories in `B` at the three ends. The operator `D_{p,u}` need not
be surjective. The standing assumptions on the data, and the role of the compact set `B`, are those
of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic`.

* **Index.** The extended operator at a pair with ends `x`, `y` and `z` has index
  `deg x + deg y - deg z - n + dim P`
  (`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds`).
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
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev TauCeti.Floer
open scoped Kronecker NNReal Manifold

namespace TauCeti.SymplecticForm

section Count

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {C : Set P}

variable (ω K J C) in
/-- **Floer pairs of pants with prescribed ends in a family of data.** For one-periodic orbits `x_r`
in `B` of the end Hamiltonians `H_r`, this is the set of pairs `(p, u)` of a parameter `p ∈ C` and a
Floer pair of pants `u` in `B` for the data `(K_p, J_p)` with ends `x_r`
(`TauCeti.SymplecticForm.floerPairsOfPantsWithEnds`). -/
def floerPairsOfPantsFamilyWithEnds (x : ∀ r, ω.periodicOrbitsIn (H r) B) :
    Set (P × (ℝ × ℝ → V)) :=
  {q | q.1 ∈ C ∧ q.2 ∈ ω.floerPairsOfPantsWithEnds (K q.1) (J q.1) x}

/-- Membership in the set of Floer pairs of pants with prescribed ends in a family of data. -/
theorem mem_floerPairsOfPantsFamilyWithEnds {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {q : P × (ℝ × ℝ → V)} : q ∈ ω.floerPairsOfPantsFamilyWithEnds K J C x ↔
      q.1 ∈ C ∧ q.2 ∈ ω.floerPairsOfPantsWithEnds (K q.1) (J q.1) x :=
  Iff.rfl

/-- There are no solutions over the empty set of parameters. -/
@[simp]
theorem floerPairsOfPantsFamilyWithEnds_empty {x : ∀ r, ω.periodicOrbitsIn (H r) B} :
    ω.floerPairsOfPantsFamilyWithEnds K J ∅ x = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (mem_floerPairsOfPantsFamilyWithEnds.1 h).1

variable (ω K J C) in
/-- **The number of Floer pairs of pants in a family of data**: the number of pairs `(p, u)` of a
parameter `p ∈ C` and a Floer pair of pants `u` in `B` for the data at `p`, with inputs `x` and `y`
and output `z`. The maps are counted by their restrictions to `S = ℂ ∖ {0, 1}`. The number is
`Set.ncard`, which is zero for an infinite set; for smooth regular families and compact `C` the set
is finite if the index of the extended operator is zero, by
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds`. -/
def pairOfPantsFamilyCount (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
    (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  (Prod.map id thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPantsFamilyWithEnds K J C
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The number of Floer pairs of pants with given ends in a family of data, as the cardinality of
the set of the pairs of a parameter and the restriction of a solution to `S`. -/
theorem pairOfPantsFamilyCount_def : ω.pairOfPantsFamilyCount K J C x y z =
    (Prod.map id thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPantsFamilyWithEnds K J C
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard :=
  (rfl)

/-- If the number of Floer pairs of pants with given ends in a family is not zero, there is one. -/
theorem nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero
    (h : ω.pairOfPantsFamilyCount K J C x y z ≠ 0) : (ω.floerPairsOfPantsFamilyWithEnds K J C
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).Nonempty :=
  image_nonempty.1 (nonempty_of_ncard_ne_zero h)

/-- The number of solutions over the empty set of parameters is zero. -/
@[simp]
theorem pairOfPantsFamilyCount_empty : ω.pairOfPantsFamilyCount (B := B) (H := H) K J ∅ = 0 := by
  funext x y z
  rw [pairOfPantsFamilyCount_def, floerPairsOfPantsFamilyWithEnds_empty, image_empty, ncard_empty,
    Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)] [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

variable (ω K J C Je) in
/-- **The number of once-broken pairs of pants in a family of data**, with inputs `x` and `y` and
output `z`. A once-broken pair consists of a parameter in `C` with a Floer pair of pants for the
data at this parameter, and of a connecting trajectory modulo translation at one of the three ends,
between different orbits, as described at `TauCeti.SymplecticForm.brokenProductCount`. The numbers
are those of `TauCeti.SymplecticForm.pairOfPantsFamilyCount` and `Nat.card`. -/
def brokenPairOfPantsFamilyCount (x : ω.periodicOrbitsIn (H zero) B)
    (y : ω.periodicOrbitsIn (H one) B) (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  brokenProductCount (ω.pairOfPantsFamilyCount K J C) Je x y z

/-- The number of once-broken pairs of pants in a family of data, as the number of once-broken
solutions for the counts of the family. -/
theorem brokenPairOfPantsFamilyCount_def : ω.brokenPairOfPantsFamilyCount K J C Je x y z =
    brokenProductCount (ω.pairOfPantsFamilyCount K J C) Je x y z :=
  (rfl)

end Count

section Matrix

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {C : Set P}

variable (ω K J C) in
/-- **The mod-two matrix of a family of data on the pair of pants.** The entry at `(z, (x, y))` is
the number modulo two of pairs of a parameter in `C` and a Floer pair of pants in `B` with inputs
`x` and `y` and output `z` if `deg x + deg y + dim P = deg z + n`, for `2n` the dimension of `V`,
and zero otherwise. Under the condition on the degrees the extended operators have index zero. -/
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
theorem pairOfPantsFamilyMatrix_apply {z : ω.periodicOrbitsIn (H inf) B}
    {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    ω.pairOfPantsFamilyMatrix K J C hH z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 + Module.finrank ℝ P =
        floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
      (ω.pairOfPantsFamilyCount K J C p.1 p.2 z : ZMod 2) else 0 :=
  productCountMatrix_apply.trans (if_congr (by omega) rfl rfl)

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
    [DecidableEq (ω.periodicOrbitsIn (H one) B)] {x : ω.periodicOrbitsIn (H zero) B}
    {y : ω.periodicOrbitsIn (H one) B} {z : ω.periodicOrbitsIn (H inf) B} :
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
      ∀ u ∈ ω.floerPairsOfPantsWithEnds (K p) (J p) x,
      -A ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    {α β : ℝ} (ha : ∀ x : ω.periodicOrbitsIn (H zero) B, α < ω.hamiltonianAction (H zero) x →
      a x = 0)
    (hb : ∀ y : ω.periodicOrbitsIn (H one) B, β < ω.hamiltonianAction (H one) y → b y = 0)
    {z : ω.periodicOrbitsIn (H inf) B} (hz : α + β + A < ω.hamiltonianAction (H inf) z) :
    ω.pairOfPantsFamilyProduct K J B C hH a b z = 0 := by
  refine mulVecLin₂_productCountMatrix_apply_eq_zero (fun x y z h ↦ ?_) ha hb hz
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero h
  exact hamiltonianAction_le_of_mem_floerPairsOfPantsWithEnds (hKH p hp) hHp (hJt p hp) (hKs p hp)
    (hKt p hp) (hJ p hp) hu (hA p hp _ u hu)

end Matrix

section Regular

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {O C : Set P}
  {L : Puncture → ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

omit [FiniteDimensional ℝ P] in
variable (ω K J B C) in
/-- In a complex vector space, the matrix of a family is the matrix of the numbers of Floer pairs of
pants in the degrees `deg x + deg y = deg z + dim_ℂ F - dim P`. -/
theorem pairOfPantsFamilyMatrix_eq_productCountMatrix (hH : ∀ q, ContDiff ℝ 2 (uncurry (H q))) :
    ω.pairOfPantsFamilyMatrix K J (B := B) C hH =
      productCountMatrix hH (Module.finrank ℂ F - Module.finrank ℝ P)
        (ω.pairOfPantsFamilyCount K J C) := by
  rw [pairOfPantsFamilyMatrix_def, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
    J p (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
  (hCO : C ⊆ O) {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hCO

/-- **The index of a pair of pants in a family is given by the degrees of its ends.** Let `O` be a
set of parameters in a finite-dimensional space `P`. For `p ∈ O` let `K_p` be equal to `H_q(t) dt`
beyond `T₀` on each end `q`, and let the structures `J_p(z, x)` be `J_q(t, x)` there, read in the
end chart `φ_q`, where `H_q` and `J_q` do not depend on `p`. Suppose that `B` is compact, that the
perturbation and `J_p(z, x)` are smooth in `(p, z, x)` on `O × S × F`, that `J_p` is compatible with
`ω`, that the suspended Hamiltonian vector fields of the `H_q` are globally Lipschitz (`hL`), and
that the one-periodic orbits in `B` of the `H_q` are nondegenerate. Then the extended operator at a
pair `(p, u)` with `p ∈ C ⊆ O`, inputs `x_0` and `x_1` and output `x_∞` is Fredholm of index
`deg x_0 + deg x_1 - deg x_∞ - dim_ℂ F + dim P`. -/
theorem isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {q : P × (ℝ × ℝ → F)}
    (hq : q ∈ ω.floerPairsOfPantsFamilyWithEnds K J C x) :
    (ω.floerPairOfPantsExtendedOperator K J q.1 q.2).IsFredholm ∧
      (ω.floerPairOfPantsExtendedOperator K J q.1 q.2).index =
        floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) -
          floerDegree (hHs inf) (x inf) - Module.finrank ℂ F + Module.finrank ℝ P := by
  obtain ⟨hp, hu⟩ := mem_floerPairsOfPantsFamilyWithEnds.1 hq
  have hs : MapsTo (Prod.mk _) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp)
  obtain ⟨hfred, hind⟩ := isFredholm_and_index_eq_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω
    (hKH _ (hCO hp)) hH hB (hJeq _ (hCO hp)) hL hnd (hKs.comp_prodMap_prodMk_right hs)
    (hKt.comp_prodMap_prodMk_right hs) (hJ.comp_prodMap_prodMk_right hs) (hJc _ (hCO hp)) hu
  have := hfred.finite_ker
  have := hfred.finite_coker
  rw [floerPairOfPantsExtendedOperator_def]
  refine ⟨hfred.coprod_of_finiteDimensional _, ?_⟩
  rw [ContinuousLinearMap.index_coprod, hind]

/-- **Families of regular data have no rigid solutions.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds`, suppose
that the linearized operator `D_{p,u}` of every finite-energy Floer pair of pants in `B` for the
data at every single `p ∈ C` is surjective, and that `P` has positive dimension. Then the matrix of
the family is zero, since the index of `D_{p,u}` would be `-dim P` at a solution which is counted.
For example, the matrix of a constant family with regular datum is zero. -/
theorem pairOfPantsFamilyMatrix_eq_zero [Nontrivial P]
    (hreg : ∀ p ∈ C, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b, Surjective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ω.pairOfPantsFamilyMatrix K J (B := B) C hHs = 0 := by
  refine Matrix.ext fun z ⟨x, y⟩ ↦ not_not.1 fun hne ↦ ?_
  rw [pairOfPantsFamilyMatrix_eq_productCountMatrix] at hne
  have hdeg := floerDegree_add_floerDegree_eq_of_productCountMatrix_ne_zero hne
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero
      (ne_zero_of_productCountMatrix_ne_zero hne)
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds.1 hu).1
  have hs : MapsTo (Prod.mk _) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp)
  have h := floerDegree_add_finrank_le_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω
    (hKH _ (hCO hp)) hH hB (hJeq _ (hCO hp)) hL hnd (hKs.comp_prodMap_prodMk_right hs)
    (hKt.comp_prodMap_prodMk_right hs) (hJ.comp_prodMap_prodMk_right hs) (hJc _ (hCO hp)) hu
    (hreg p hp E _ u hE)
  have hP : 0 < Module.finrank ℝ P := Module.finrank_pos
  dsimp only at h
  omega

variable
  (hreg : ∀ p ∈ C, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
    Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
  (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H r w.2) v))

include hreg

/-- **The degrees of the ends of a regular pair of pants in a family.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds`, if the
extended operators at all pairs over `C` are surjective (`hreg`) and there is a pair with inputs `x`
and `y` and output `z`, then `deg z + dim_ℂ F ≤ deg x + deg y + dim P`. -/
theorem floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B} (h : ω.pairOfPantsFamilyCount K J C x y z ≠ 0) :
    floerDegree (hHs inf) z + Module.finrank ℂ F ≤
      floerDegree (hHs zero) x + floerDegree (hHs one) y + Module.finrank ℝ P := by
  obtain ⟨q, hq⟩ := nonempty_floerPairsOfPantsFamilyWithEnds_of_pairOfPantsFamilyCount_ne_zero h
  obtain ⟨hp, hu⟩ := mem_floerPairsOfPantsFamilyWithEnds.1 hq
  obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds.1 hu).1
  have hind := (isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds (hHs := hHs) hω hKH
    hH hB hJeq hL hnd hKs hKt hJ hJc hCO hq).2
  rw [ContinuousLinearMap.index_of_surjective _ (hreg _ hp E _ _ hE)] at hind
  dsimp only at hind
  omega

include hO hregC in
/-- **Rigid pairs of pants in a regular family are finite in number**, without a bound on the
energy. In addition to the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds`, suppose
that `O` is open, that `C` is compact, and that the family is regular: the extended operator at
every finite-energy Floer pair of pants in `B` for the data at every `p ∈ C` is surjective (`hreg`),
and so is the linearized operator of every nonstationary connecting trajectory in `B` for
`(H_q, J_q)`, at every end `q` (`hregC`). If `deg x_0 + deg x_1 + dim P = deg x_∞ + dim_ℂ F`, there
are only finitely many pairs `(p, u)` with `p ∈ C`, inputs `x_0` and `x_1` and output `x_∞`. So the
entries of `TauCeti.SymplecticForm.pairOfPantsFamilyMatrix` are true counts for regular
families. -/
theorem finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds (hC : IsCompact C)
    {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hdeg : floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) +
      Module.finrank ℝ P = floerDegree (hHs inf) (x inf) + Module.finrank ℂ F) :
    (Prod.map id thricePuncturedSphereReal.domRestrict ''
      ω.floerPairsOfPantsFamilyWithEnds K J C x).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- The integrated curvature is bounded over `C` and `B`, and so is the energy.
  obtain ⟨A, -, hA⟩ :=
    ω.exists_forall_mem_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm hO
      (K := K) (fun v ↦ (((hKs.of_le (hle (n := 1))).const_smul v.re).add
        ((hKt.of_le (hle (n := 1))).const_smul v.im)).congr fun q _ ↦
          (K q.1.1 (Complex.equivRealProdCLM.symm q.1.2) q.2).apply_eq_re_smul_one_add_im_smul_I v)
      hKH hH (fun q ↦ (hHs q).of_le (by norm_num)) hC hCO hB
  have hx (r : Puncture) := hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (H := H)
    (periodicOrbitsIn.hasDerivAt (x r))
  obtain rfl | ⟨p₀, hp₀⟩ := C.eq_empty_or_nonempty
  · simp
  refine Finite.subset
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
    hx ?_) (image_mono fun q hq ↦ ?_)
  · rw [sum_orbitConleyZehnderIndex_positiveEndHamiltonian_eq hHs hH hL hnd]
    have h : ((floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) +
      Module.finrank ℝ P : ℤ) : ℝ) = (floerDegree (hHs inf) (x inf) + Module.finrank ℂ F : ℤ) :=
        congr_arg _ hdeg
    push_cast at h
    linarith
  · obtain ⟨hp, hu⟩ := mem_floerPairsOfPantsFamilyWithEnds.1 hq
    have hs : MapsTo (Prod.mk _) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
      fun _ ↦ mk_mem_prod (hCO hp)
    obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds.1 hu).1
    exact ⟨hp, mem_floerPairsOfPants_of_mem_floerPairsOfPantsWithEnds (hKH _ (hCO hp)) hH
      (fun z hz y _ ↦ (hJc _ (hCO hp) z hz y).tames)
      ((hKs.comp_prodMap_prodMk_right hs).of_le (hle (n := 3)))
      ((hKt.comp_prodMap_prodMk_right hs).of_le (hle (n := 3)))
      ((hJ.comp_prodMap_prodMk_right hs).of_le (hle (n := 2))) hu
      (hA _ hp _ (mapsTo_of_mem_floerPairsOfPants hE)), (mem_floerPairsOfPantsWithEnds.1 hu).2⟩

variable [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)]
  [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

include hregC

/-- **The operation of a regular family and the differentials.** In addition to the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_mem_floerPairsOfPantsFamilyWithEnds`, suppose
that the family is regular: the extended operator at every finite-energy Floer pair of pants in `B`
for the data at every `p ∈ C` is surjective (`hreg`), and so is the linearized operator of every
nonstationary connecting trajectory in `B` for `(H_q, J_q)`, at every end `q` (`hregC`). Let `M_q`
be the matrix of the Floer differential of `(H_q, J_q)` and `T` that of the family. If
`deg x + deg y + dim P = deg z + dim_ℂ F + 1`, the entry at `(z, (x, y))` of
`M_∞ T + T (M_0 ⊗ 1 + 1 ⊗ M_1)` is the number modulo two of once-broken pairs of pants in the family
with inputs `x` and `y` and output `z`. -/
theorem floerMatrix_mul_pairOfPantsFamilyMatrix_add_apply
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B}
    (h : floerDegree (hHs zero) x + floerDegree (hHs one) y + Module.finrank ℝ P =
      floerDegree (hHs inf) z + Module.finrank ℂ F + 1) :
    (ω.floerMatrix (Je inf) B (hHs inf) * ω.pairOfPantsFamilyMatrix K J C hHs +
      ω.pairOfPantsFamilyMatrix K J C hHs * (ω.floerMatrix (Je zero) B (hHs zero) ⊗ₖ 1 +
        1 ⊗ₖ ω.floerMatrix (Je one) B (hHs one)) : Matrix _ _ (ZMod 2)) z (x, y) =
      (ω.brokenPairOfPantsFamilyCount K J C Je x y z : ZMod 2) := by
  obtain rfl | ⟨p, hp⟩ := C.eq_empty_or_nonempty
  · simp [pairOfPantsFamilyMatrix_def, brokenPairOfPantsFamilyCount_def]
  have hs : MapsTo (Prod.mk _) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp)
  rw [pairOfPantsFamilyMatrix_eq_productCountMatrix]
  refine floerMatrix_mul_productCountMatrix_add_apply
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω (hKH _ (hCO hp))
      hH hB (hJeq _ (hCO hp)) hL hnd (hKs.comp_prodMap_prodMk_right hs)
      (hKt.comp_prodMap_prodMk_right hs) (hJ.comp_prodMap_prodMk_right hs) (hJc _ (hCO hp)) hregC)
    (fun x y z hne ↦ ?_) (by omega)
  have := floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hKs hKt hJ hJc hCO hreg hne
  omega

end Regular

end TauCeti.SymplecticForm
