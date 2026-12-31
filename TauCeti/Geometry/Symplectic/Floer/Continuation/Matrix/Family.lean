/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index

/-!
# Mod-two counts of continuation cylinders in families of data

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `(J_p, K_{s,p}, K_{t,p})` be Floer
data on the cylinder that depend on a parameter `p` in a finite-dimensional space `P`, let `C` be a
set of parameters and `B` a subset of `V`. The solutions of the family from a loop `x₋` to a loop
`x₊` are the pairs `(p, u)` of a parameter `p ∈ C` and a Floer cylinder `u` from `x₋` to `x₊` for
the data at `p`, with values in `B` (`TauCeti.SymplecticForm.connectingCylinderFamilySet`).

The matrix `TauCeti.SymplecticForm.continuationFamilyMatrix` has its rows indexed by the
one-periodic orbits of `H₋` in `B` and its columns by those of `H₊`. Its entry at `(x, y)` is the
number modulo two of the solutions from `x` to `y` if `deg y + dim P = deg x`, and zero otherwise.
So it lowers the degree by `dim P`. For `P = ℝ` and `C = [0, 1]` it is the candidate for a chain
homotopy between the continuation maps of the data at `0` and at `1`. For a regular path it is one
exactly when the numbers of boundary points are even
(`TauCeti.SymplecticForm.continuationMatrix_add_eq_iff`, in
`TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap.Homotopy`), which is not proved here.

The results are about data `(J_p, 0, H_p)` that are smooth over an open neighbourhood of `C`, of
period one in `t`, and equal to `(J₋, H₋)` and `(J₊, H₊)` near the ends, and about compact sets `B`
and `C`.

* **Action.** If `-∂_s H_p ≤ b_p` on `B` with `∫ b_p ≤ c` for every `p ∈ C`, a nonzero entry at
  `(x, y)` gives `A(x) ≤ A(y) + c`
  (`TauCeti.SymplecticForm.hamiltonianAction_le_add_of_continuationFamilyMatrix_ne_zero`).

The other results assume moreover that `V` is a complex inner product space with `ω = Im ⟪·, ·⟫`,
that `J_p` is compatible with `ω`, that the suspended vector fields of `H₋` and `H₊` are globally
Lipschitz, and that the one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate. The family is
*regular* if the extended operator
(`TauCeti.SymplecticForm.floerCylinderExtendedOperator`) at each of its solutions is surjective.

* **Degree.** For a regular family, a solution lowers the degree by at most `dim P`
  (`TauCeti.SymplecticForm.floerDegree_le_add_finrank_of_nonempty_connectingCylinderFamilySet`).
* **Finiteness.** For a regular family with regular ends, the solutions counted by an entry are
  finite in number
  (`TauCeti.SymplecticForm.finite_connectingCylinderFamilySet_of_floerDegree_add_finrank_eq`).
* **Families of regular data.** If `dim P > 0` and the data at every single parameter are regular,
  the matrix is zero (`TauCeti.SymplecticForm.continuationFamilyMatrix_eq_zero_of_surjective`). This
  applies to a constant family of regular data.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Function MeasureTheory Module Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The set of the **Floer cylinders of a family of data from `x₋` to `x₊`**: the pairs `(p, u)` of
a parameter `p ∈ C` and a Floer cylinder `u` from `x₋` to `x₊` with values in `B`
(`TauCeti.SymplecticForm.connectingCylinderSet`) for the data `(J_p, K_{s,p}, K_{t,p})`. -/
def connectingCylinderFamilySet (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (C : Set P)
    (B : Set V) (xm xp : ℝ → V) : Set (P × (ℝ × ℝ → V)) :=
  {q | q.1 ∈ C ∧ q.2 ∈ ω.connectingCylinderSet (J q.1) (Ks q.1) (Kt q.1) B xm xp}

variable {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {C : Set P} {B : Set V}

/-- Membership in the set of Floer cylinders of a family of data. -/
@[simp]
theorem mem_connectingCylinderFamilySet {xm xp : ℝ → V} {q : P × (ℝ × ℝ → V)} :
    q ∈ ω.connectingCylinderFamilySet J Ks Kt C B xm xp ↔
      q.1 ∈ C ∧ q.2 ∈ ω.connectingCylinderSet (J q.1) (Ks q.1) (Kt q.1) B xm xp :=
  .rfl

variable [AddCommGroup P] [Module ℝ P] {Hm Hp : ℝ → V → ℝ}

/-- **The matrix of the mod-two count of a family of continuation data** `(J_p, K_{s,p}, K_{t,p})`
between `H₋` and `H₊`, over the set `C` of parameters and for solutions with values in `B`. The rows
are indexed by the one-periodic orbits of `H₋` in `B` and the columns by those of `H₊`. The entry at
`(x, y)` is the number modulo two of the pairs of a parameter `p ∈ C` and a Floer cylinder in `B`
from `x` to `y` for the data at `p` if `deg y + dim P = deg x`, and zero otherwise. The count is
`Nat.card`, which is zero for an infinite set; under the hypotheses of
`finite_connectingCylinderFamilySet_of_floerDegree_add_finrank_eq` the set is finite. -/
noncomputable def continuationFamilyMatrix (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ)
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp)) (C : Set P) (B : Set V) :
    Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2) :=
  Matrix.of fun x y ↦ if floerDegree hHp y + finrank ℝ P = floerDegree hHm x then
    (Nat.card (ω.connectingCylinderFamilySet J Ks Kt C B x y) : ZMod 2) else 0

variable {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

/-- If `deg y + dim P = deg x`, the entry at `(x, y)` of the matrix of a family counts its solutions
from `x` to `y` modulo two. -/
theorem continuationFamilyMatrix_apply_of_floerDegree_eq {x y}
    (h : floerDegree hHp y + finrank ℝ P = floerDegree hHm x) :
    ω.continuationFamilyMatrix J Ks Kt hHm hHp C B x y =
      Nat.card (ω.connectingCylinderFamilySet J Ks Kt C B x y) := by
  rw [continuationFamilyMatrix, Matrix.of_apply, ite_eq_left h]

/-- The entry at `(x, y)` of the matrix of a family vanishes unless `deg y + dim P = deg x`. -/
theorem continuationFamilyMatrix_apply_of_floerDegree_ne {x y}
    (h : floerDegree hHp y + finrank ℝ P ≠ floerDegree hHm x) :
    ω.continuationFamilyMatrix J Ks Kt hHm hHp C B x y = 0 := by
  rw [continuationFamilyMatrix, Matrix.of_apply, ite_eq_right h]

/-- **The matrix of a family lowers the degree by the dimension of the space of parameters.** -/
theorem floerDegree_add_finrank_eq_of_continuationFamilyMatrix_ne_zero {x y}
    (h : ω.continuationFamilyMatrix J Ks Kt hHm hHp C B x y ≠ 0) :
    floerDegree hHp y + finrank ℝ P = floerDegree hHm x :=
  not_imp_comm.1 continuationFamilyMatrix_apply_of_floerDegree_ne h

/-- If an entry of the matrix of a family is not zero, the family has a solution between the two
orbits. -/
theorem nonempty_connectingCylinderFamilySet_of_continuationFamilyMatrix_ne_zero {x y}
    (h : ω.continuationFamilyMatrix J Ks Kt hHm hHp C B x y ≠ 0) :
    (ω.connectingCylinderFamilySet J Ks Kt C B x y).Nonempty := by
  rw [continuationFamilyMatrix_apply_of_floerDegree_eq
    (floerDegree_add_finrank_eq_of_continuationFamilyMatrix_ne_zero h)] at h
  by_contra hne
  exact h (by simp [not_nonempty_iff_eq_empty.1 hne])

end Defs

section Action

variable {P V : Type*} [AddCommGroup P] [Module ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)} {B : Set V} {C : Set P}

/-- **The action shift of the matrix of a family.** For `p ∈ C`, let `H_p` be a smooth homotopy of
period one in `t` from `H₋` to `H₊`, let `J_p` be smooth, cylindrical near the ends and tamed by `ω`
on the compact set `B`, and let `b_p` be integrable on `ℝ × [0, 1]` with `-∂_s H_p ≤ b_p` on `B` and
`∫ b_p ≤ c`. If the entry of the matrix of the family at `(x, y)` is not zero, then
`A(x) ≤ A(y) + c`. -/
theorem hamiltonianAction_le_add_of_continuationFamilyMatrix_ne_zero
    (hcyl : ∀ p ∈ C, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H p)))
    (hJ : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞)
      fun q : (ℝ × ℝ) × V ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hHper : ∀ p ∈ C, ∀ s t, H p (s, t + 1) = H p (s, t)) (hB : IsCompact B)
    (hJt : ∀ p ∈ C, ∀ z, ∀ x ∈ B, ω.Tames (J p z x)) {b : P → ℝ × ℝ → ℝ} {c : ℝ}
    (hb : ∀ p ∈ C, IntegrableOn (b p) ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ p ∈ C, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H p w x) z stdComplexLineReal ≤ b p z)
    (hc : ∀ p ∈ C, ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b p z ≤ c) {x y}
    (h : ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp C B x y ≠ 0) :
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c := by
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_connectingCylinderFamilySet_of_continuationFamilyMatrix_ne_zero h
  exact (hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet (hcyl p hp) (hH p hp)
    (hJ p hp) (hHper p hp) hB (hJt p hp) (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y) (hb p hp) (hHb p hp) hu).trans (by linarith [hc p hp])

end Action

section Regular

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Ks Kt : P → ℝ × ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ}
  {R : ℝ} {u₀ : ℝ × ℝ → F} {B : Set F} {C : Set P} {Lm Lp : ℝ≥0}
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Solutions of a regular family lower the degree by at most the dimension of the space of
parameters.** Let `ω = Im ⟪·, ·⟫`. For `p ∈ C` let the Floer data `(J_p, K_{s,p}, K_{t,p})` be
smooth and cylindrical near the ends, with `K_{s,p}` and `K_{t,p}` of period one in `t` and `J_p`
compatible with `ω`, and let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz.
Suppose that the extended operator at every finite-energy Floer cylinder in the compact set `B` for
the data at a parameter in `C` is surjective. If the family has a solution over `C` from the
nondegenerate orbit `x` of `H₋` to the nondegenerate orbit `y` of `H₊`, then
`deg x ≤ deg y + dim P`. -/
theorem floerDegree_le_add_finrank_of_nonempty_connectingCylinderFamilySet
    [FiniteDimensional ℝ P] (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : ∀ p ∈ C, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ks p)))
    (hKt : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt p)))
    (hJ : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞)
      fun q : (ℝ × ℝ) × F ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ p ∈ C, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
    (hKtper : ∀ p ∈ C, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
    (hB : IsCompact B) (hJc : ∀ p ∈ C, ∀ z x, ω.Compatible (J p z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hreg : ∀ p ∈ C, ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E,
      Surjective (ω.floerCylinderExtendedOperator J Ks Kt p u))
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (hx : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x.val 0))
    (hy : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y.val 0))
    (h : (ω.connectingCylinderFamilySet J Ks Kt C B x y).Nonempty) :
    floerDegree hHm x ≤ floerDegree hHp y + finrank ℝ P := by
  obtain ⟨⟨p, u⟩, hp, hu⟩ := h
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  have hle := orbitConleyZehnderIndex_le_add_finrank_of_mem_floerCylinderSet hω (hcyl p hp)
    (hKs p hp) (hKt p hp) (hJ p hp) (hKsper p hp) (hKtper p hp) hHm hHp hB (hJc p hp) hLm hLp
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y) hx hy hu hum hup
    (floerCylinderExtendedOperator_def ω J Ks Kt p u ▸ hreg p hp E u hu)
  rw [← intCast_floerDegree hHm hLm x hx, ← intCast_floerDegree hHp hLp y hy] at hle
  exact_mod_cast hle

/-- **The solutions counted by the matrix of a regular family are finite in number.** Let
`ω = Im ⟪·, ·⟫`, and let `O` be an open set of parameters in a finite-dimensional space `P`. Let the
homotopies `H_p` from `H₋` to `H₊` and the almost complex structures `J_p`, compatible with `ω`, be
smooth in `(p, z, x)` for `p ∈ O`, of period one in `t` and cylindrical near the ends, with radius
and end data independent of `p`. Let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Let `C ⊆ O` be compact, and suppose that the extended operator at every finite-energy Floer cylinder
in `B` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized operator
of every nonstationary connecting trajectory in `B` for `(H₋, J₋)` (`hregm`) and for `(H₊, J₊)`
(`hregp`). If `deg y + dim P = deg x`, the family has only finitely many solutions over `C` from `x`
to `y`. No bound on the energy is assumed. -/
theorem finite_connectingCylinderFamilySet_of_floerDegree_add_finrank_eq
    [FiniteDimensional ℝ P] {H : P → ℝ × ℝ → F → ℝ} {O : Set P}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
    (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
    (hB : IsCompact B) (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hreg : ∀ p ∈ C, ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (fun _ _ ↦ 0) (H p) B E,
      Surjective (ω.floerCylinderExtendedOperator J (fun _ _ _ ↦ 0) H p u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp y + finrank ℝ P = floerDegree hHm x) :
    (ω.connectingCylinderFamilySet J (fun _ _ _ ↦ 0) H C B x y).Finite := by
  have hx := hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.apply_mem x)
  have hy := hndp _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
    (periodicOrbitsIn.apply_mem y)
  have hindex : ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y) -
      ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) + finrank ℝ P = 0 := by
    rw [← intCast_floerDegree hHm hLm x hx, ← intCast_floerDegree hHp hLp y hy, ← h]
    push_cast
    ring
  -- All these cylinders have energy below one bound `E`.
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_subset_floerCylinderSet hO hC hCO
    (fun p hp ↦ hcyl p (hCO hp)) hH (fun p hp ↦ hJ.contDiff_slice (hCO hp))
    (fun p hp ↦ hHper p (hCO hp)) hB (fun p hp z x _ ↦ (hJc p (hCO hp) z x).tames)
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y)
  exact (finite_setOf_mem_floerCylinderSet_family_of_orbitConleyZehnderIndex_sub_add_finrank_eq_zero
    hω hO hcyl contDiffOn_const hH hJ (fun _ _ _ _ ↦ rfl) hHper hJper hHm hHp hB hJc hLm hLp hndm
    hndp hC hCO (fun p hp ↦ hreg p hp E) hregm hregp (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y) hindex).subset fun q hq ↦ by
      obtain ⟨-, hum, hup⟩ := mem_connectingCylinderSet.1 hq.2
      exact ⟨hq.1, hE q.1 hq.1 hq.2, hum.tendsto_at 0, hup.tendsto_at 0⟩

end Regular

section RegularData

variable {P F : Type*} [AddCommGroup P] [Module ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Ks Kt : P → ℝ × ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ}
  {R : ℝ} {u₀ : ℝ × ℝ → F} {B : Set F} {C : Set P} {Lm Lp : ℝ≥0}
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The matrix of a family of regular data vanishes.** Under the hypotheses of
`TauCeti.SymplecticForm.floerDegree_le_add_finrank_of_nonempty_connectingCylinderFamilySet` on the
data, let the one-periodic orbits of `H₋` and `H₊` in `B` be nondegenerate and let `P` have positive
dimension. If the linearized operator of every finite-energy Floer cylinder in `B`, for the data at
every single parameter in `C`, is surjective, then the matrix of the family is zero: its entries
count cylinders of negative index. For instance, this holds for a constant family of regular
data. -/
theorem continuationFamilyMatrix_eq_zero_of_surjective
    (hP : 0 < finrank ℝ P) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : ∀ p ∈ C, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ks p)))
    (hKt : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt p)))
    (hJ : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞)
      fun q : (ℝ × ℝ) × F ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ p ∈ C, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
    (hKtper : ∀ p ∈ C, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
    (hB : IsCompact B) (hJc : ∀ p ∈ C, ∀ z x, ω.Compatible (J p z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ x : ω.periodicOrbitsIn Hm B,
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x.val 0))
    (hndp : ∀ y : ω.periodicOrbitsIn Hp B,
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y.val 0))
    (hreg : ∀ p ∈ C, ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J p w y).toLinearMap.toContinuousLinearMap) (Ks p) (Kt p) u)) :
    ω.continuationFamilyMatrix J Ks Kt hHm hHp C B = 0 := by
  refine Matrix.ext fun x y ↦ by_contra fun hne ↦ ?_
  have hdeg := floerDegree_add_finrank_eq_of_continuationFamilyMatrix_ne_zero hne
  obtain ⟨⟨p, u⟩, hp, hu⟩ :=
    nonempty_connectingCylinderFamilySet_of_continuationFamilyMatrix_ne_zero hne
  have := floerDegree_le_of_nonempty_connectingCylinderSet (hHm := hHm) (hHp := hHp) hω (hcyl p hp)
    (hKs p hp) (hKt p hp) (hJ p hp) (hKsper p hp) (hKtper p hp) hB (hJc p hp) hLm hLp (hreg p hp)
    (hndm x) (hndp y) ⟨u, hu⟩
  omega

end RegularData

end TauCeti.SymplecticForm
