/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Family
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.BrokenCount

/-!
# The mod-two homotopy between pair-of-pants products

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. The mod-two pair-of-pants product `TauCeti.SymplecticForm.pairOfPantsProduct`
depends on a perturbation `K` and almost complex structures `J` on `S = ℂ ∖ {0, 1}`. Two choices
`(K_0, J_0)` and `(K_1, J_1)` with the same data on the ends can be joined by a path `(K_p, J_p)`,
`0 ≤ p ≤ 1`, with the same data on the ends. The candidate for a chain homotopy between the two
products `m_0` and `m_1` is the operation `h` of the path
(`TauCeti.SymplecticForm.pairOfPantsFamilyProduct`), with matrix `T`. It counts, modulo two, the
solutions of index `-1` in the path, that is, the pairs `(p, u)` of a parameter and a solution `u`
for `(K_p, J_p)` whose ends `x`, `y` and `z` satisfy `deg x + deg y + 1 = deg z + n`. This file
expresses the failure of the homotopy equation

`m_0(a, b) + m_1(a, b) = ∂ h(a, b) + h(∂a, b) + h(a, ∂b)`

as a count of boundary points. The path is assumed to be regular, in the sense of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Family`, where the operations of families are
defined and studied.

* **Boundary.** For a regular path and `deg x + deg y = deg z + n`, the coefficient at
  `(z, (x, y))` of `m_0 + m_1 + ∂T + T∂` is the number modulo two of boundary points
  (`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount`): the pairs of pants for the two data
  at the ends of the path, and the pairs of a solution of index `-1` in the path and a connecting
  trajectory at one of its ends
  (`TauCeti.SymplecticForm.pairOfPantsMatrix_add_add_floerMatrix_mul_add_apply`). This and the
  next statement assume only that each datum of the path is smooth. The finiteness theorem
  (`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPantsFamilyWithEnds`) shows
  that the entries of `T` are true counts if the path extends to a smooth family of such data over
  an open interval containing `[0, 1]`; in general an infinite set of solutions is counted as zero.
* **Homotopy.** So `h` is a chain homotopy between the products exactly when all these numbers are
  even (`TauCeti.SymplecticForm.forall_pairOfPantsProduct_add_eq_iff`), and in this case the two
  products of two cycles differ by the boundary of `h(a, b)`
  (`TauCeti.SymplecticForm.pairOfPantsProduct_add_eq_floerMatrix_mulVec_of_even`).

The boundary points are those of the compactified space of the pairs `(p, u)` for which `D_{p,u}`
has index `0`, so that the extended operator has index one, that is
`TauCeti.SymplecticForm.CompactifiedPairOfPantsFamilySpace` for `C = [0, 1]`: the solutions at the
parameters `0` and `1` and the once-broken solutions
(`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount_eq_natCard`). Their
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
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on chain homotopies defined by homotopies of the data.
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
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V} {C : Set P}

/-- The moduli space of a family of Floer pairs of pants whose ends are the orbits `x_r`, read in
the positive end charts, has as many elements as `TauCeti.SymplecticForm.pairOfPantsFamilyCount`
counts. -/
theorem natCard_floerPairOfPantsFamilySpace_eq_pairOfPantsFamilyCount
    (X : ∀ r, ω.periodicOrbitsIn (H r) B) :
    Nat.card (ω.floerPairOfPantsFamilySpace K J H B C fun r t ↦ (X r).val (r.endSign * t)) =
      ω.pairOfPantsFamilyCount K J C (X zero) (X one) (X inf) := by
  have hX : (Puncture.rec (X zero) (X one) (X inf) : ∀ r, ω.periodicOrbitsIn (H r) B) = X :=
    funext fun r ↦ by cases r <;> rfl
  rw [Nat.card_coe_set_eq, ← ncard_image_of_injective _ (injective_id.prodMap
    (DFunLike.coe_injective (F := C(thricePuncturedSphereReal, V)))), pairOfPantsFamilyCount_def,
    hX]
  congr 1
  ext ⟨p, g⟩
  have h := Set.ext_iff.1 (coe_image_floerPairOfPantsSpace_eq (K := K p) (J := J p) X) g
  simp only [mem_image, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq,
    mem_floerPairOfPantsFamilySpace, mem_floerPairsOfPantsFamilyWithEnds] at h ⊢
  constructor
  · rintro ⟨_, f, ⟨hp, hf⟩, rfl, hfg⟩
    obtain ⟨u, hu, hug⟩ := h.1 ⟨f, hf, hfg⟩
    exact ⟨_, u, ⟨hp, hu⟩, rfl, hug⟩
  · rintro ⟨_, u, ⟨hp, hu⟩, rfl, hug⟩
    obtain ⟨f, hf, hfg⟩ := h.2 ⟨u, hu, hug⟩
    exact ⟨_, f, ⟨hp, hf⟩, rfl, hfg⟩

/-- **The once-broken solutions of a family are those counted by the once-broken count.** For
one-periodic Hamiltonians `H_r` at the ends and orbits `x`, `y` and `z` in `B` of `H_0`, `H_1` and
`H_∞`, suppose that there are finitely many once-broken solutions of the family over `C` in `B`, for
the end structures `t ↦ J_r(±t)`, whose asymptotic orbits, read in the positive end charts, are
`t ↦ x(t)`, `t ↦ y(t)` and `t ↦ z(-t)`; the sign is that of the end. Then their number is
`TauCeti.SymplecticForm.onceBrokenCount` for the numbers of solutions of the family. For smooth
families, regular over a compact set `C`, and `deg x + deg y + dim P = deg z + n + 1` there are
finitely many, by `TauCeti.SymplecticForm.finite_brokenPairOfPantsFamilySpace`. -/
theorem natCard_brokenPairOfPantsFamilySpace_eq_onceBrokenCount
    [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)] [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]
    (hH : ∀ q, Periodic (H q) 1) (x : ω.periodicOrbitsIn (H zero) B)
    (y : ω.periodicOrbitsIn (H one) B) (z : ω.periodicOrbitsIn (H inf) B)
    [Finite (ω.BrokenPairOfPantsFamilySpace K J H (fun r t ↦ Je r (r.endSign * t)) B C fun r t ↦
      (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t))] :
    Nat.card (ω.BrokenPairOfPantsFamilySpace K J H (fun r t ↦ Je r (r.endSign * t)) B C fun r t ↦
        (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) =
      ω.onceBrokenCount Je (ω.pairOfPantsFamilyCount K J C) x y z :=
  natCard_sigma_prod_connectingModuliSpace_eq_onceBrokenCount
    (N := fun q w ↦ ω.floerPairOfPantsFamilySpace K J H B C (update (fun r t ↦
      (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) q w)) hH
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) fun q w ↦ by
      rw [update_comp_endSign_mul, natCard_floerPairOfPantsFamilySpace_eq_pairOfPantsFamilyCount]

end Count

section Boundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ} {B : Set V}
  {K : ℝ → ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}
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

/-- **The boundary points of a path of data as elements of moduli spaces.** For one-periodic
Hamiltonians `H_r` at the ends and orbits `x`, `y` and `z` in `B` of `H_0`, `H_1` and `H_∞`, let
`x_r` be these orbits read in the positive end charts, and suppose that there are finitely many
once-broken solutions of the path with asymptotic orbits `x_r`. Then the number of boundary points
of the path is the sum of the numbers of elements of the moduli spaces of Floer pairs of pants in
`B` with asymptotic orbits `x_r` for the data at `p = 0` and at `p = 1`, and of the number of
once-broken solutions, the points added to the moduli space of the path in
`TauCeti.SymplecticForm.CompactifiedPairOfPantsFamilySpace`. -/
theorem pairOfPantsHomotopyBoundaryCount_eq_natCard (hH : ∀ q, Periodic (H q) 1)
    [Finite (ω.BrokenPairOfPantsFamilySpace K J H (fun r t ↦ Je r (r.endSign * t)) B (Icc 0 1)
      fun r t ↦ (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t))] :
    ω.pairOfPantsHomotopyBoundaryCount K J Je x y z =
      Nat.card (ω.floerPairOfPantsSpace (K 0) (J 0) H B fun r t ↦
          (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) +
        Nat.card (ω.floerPairOfPantsSpace (K 1) (J 1) H B fun r t ↦
          (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) +
        Nat.card (ω.BrokenPairOfPantsFamilySpace K J H (fun r t ↦ Je r (r.endSign * t)) B (Icc 0 1)
          fun r t ↦ (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) := by
  rw [natCard_brokenPairOfPantsFamilySpace_eq_onceBrokenCount hH,
    natCard_floerPairOfPantsSpace_eq_pairOfPantsCount,
    natCard_floerPairOfPantsSpace_eq_pairOfPantsCount, pairOfPantsHomotopyBoundaryCount_def]

end Boundary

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
`isFredholm_floerPairOfPantsExtendedOperator_and_index_eq_of_mem_floerPairsOfPantsWithEnds`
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
the products for the data at `p = 0` and `p = 1`, and let `h` be the operation of the path
(`TauCeti.SymplecticForm.pairOfPantsFamilyProduct`). The equation
`m_0(a, b) + m_1(a, b) = ∂ h(a, b) + h(∂a, b) + h(a, ∂b)` holds for all chains `a` and `b` on the
orbits in `B` exactly when, for all orbits with `deg x + deg y = deg z + dim_ℂ F`, the number of
boundary points of the path with inputs `x` and `y` and output `z` is even. In these numbers
(`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount`) infinite sets count as zero, and the
sets are shown to be finite only under the further conditions given in
`TauCeti.SymplecticForm.pairOfPantsMatrix_add_add_floerMatrix_mul_add_apply`. For an arbitrary
compact set `B` the numbers need not be even, since solutions may leave `B`. -/
theorem forall_pairOfPantsProduct_add_eq_iff :
    (∀ a b, ω.pairOfPantsProduct (K 0) (J 0) positiveEndChart B hHs a b +
        ω.pairOfPantsProduct (K 1) (J 1) positiveEndChart B hHs a b =
      ω.floerMatrix (Je inf) B (hHs inf) *ᵥ ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b +
        (ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs
            (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
          ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a
            (ω.floerMatrix (Je one) B (hHs one) *ᵥ b))) ↔
      ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
        (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
          floerDegree (hHs inf) z + Module.finrank ℂ F →
          Even (ω.pairOfPantsHomotopyBoundaryCount K J Je x y z) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  simp only [pairOfPantsProduct_def, pairOfPantsFamilyProduct_def,
    pairOfPantsHomotopyBoundaryCount_def]
  have hadd {u v w : ω.periodicOrbitsIn (H inf) B → ZMod 2} : u + v = w ↔ v = u + w := by
    rw [add_comm, ← ZModModule.sub_eq_add, sub_eq_iff_eq_add']
  -- The equation says that the matrix of the differentials and `h` is that of the two products.
  simp only [hadd]
  rw [forall_mulVecLin₂_eq_add_iff_eq_add_mul_kronecker, ← sub_eq_iff_eq_add',
    ZModModule.sub_eq_add, eq_comm,
    add_comm (ω.pairOfPantsMatrix (K 1) (J 1) positiveEndChart hHs)]
  simp only [pairOfPantsMatrix_eq_productCountMatrix, pairOfPantsFamilyMatrix_eq_productCountMatrix,
    ← productCountMatrix_add]
  -- The end data are the same for all parameters, and as regular as the data at the parameter `0`.
  refine floerMatrix_mul_productCountMatrix_add_eq_iff (by simp)
    (fun _ _ _ ↦ floerDegree_add_one_le_of_card_connectingModuliSpace_ne_zero hω (hKH 0 h0) hH
      (hJeq 0 h0) hL hnd (hKs 0 h0) (hKt 0 h0) (hJ 0 h0) (hJc 0 h0) hregC) fun x y z hne ↦ ?_
  have := floerDegree_add_finrank_le_of_pairOfPantsFamilyCount_ne_zero (hHs := hHs) hω hH hB hL
    hnd hKH hJeq hJc hKs hKt hJ hreg hne
  omega

/-- **Two products joined by a path of data agree on homology if boundary points are even in
number.** For a regular path of data as in
`TauCeti.SymplecticForm.forall_pairOfPantsProduct_add_eq_iff`, suppose that for all orbits with
`deg x + deg y = deg z + dim_ℂ F` the number of boundary points of the path is even, where infinite
sets count as zero as described there. Then, for cycles `a` and `b`, the products of `a` and `b` for
the data at `p = 0` and `p = 1` differ by the boundary of `h(a, b)`, for the operation `h` of the
path. So if both products also satisfy the Leibniz rule, and hence descend to homology, the induced
products agree. -/
theorem pairOfPantsProduct_add_eq_floerMatrix_mulVec_of_even
    (heven : ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
      (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
        floerDegree (hHs inf) z + Module.finrank ℂ F →
        Even (ω.pairOfPantsHomotopyBoundaryCount K J Je x y z))
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    (ha : ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a = 0)
    (hb : ω.floerMatrix (Je one) B (hHs one) *ᵥ b = 0) :
    ω.pairOfPantsProduct (K 0) (J 0) positiveEndChart B hHs a b +
        ω.pairOfPantsProduct (K 1) (J 1) positiveEndChart B hHs a b =
      ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
        ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b := by
  rw [(forall_pairOfPantsProduct_add_eq_iff hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg
    hregC).2 heven a b, ha, hb, map_zero, LinearMap.zero_apply, map_zero, add_zero, add_zero]

end Homotopy

end TauCeti.SymplecticForm
