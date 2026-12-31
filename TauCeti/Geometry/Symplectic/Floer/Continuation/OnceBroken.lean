/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential

/-!
# Once-broken configurations and the Floer differentials

Let `(H₋, J₋)` and `(H₊, J₊)` be Floer data on a finite-dimensional complex inner product space with
the symplectic form `ω = Im ⟪·, ·⟫`, and let `B` be a compact set. Suppose that `S x z` is a space
of solutions for every one-periodic orbit `x` of `H₋` and every one-periodic orbit `z` of `H₊` in
`B`, for instance the Floer cylinders of a homotopy from `(H₋, J₋)` to `(H₊, J₊)`, or the pairs of a
parameter and a Floer cylinder for a family of such homotopies. This file relates the Floer
differentials to the counts of these solutions.

* `TauCeti.SymplecticForm.OnceBrokenSpace` is the space of once-broken configurations from `x` to
  `z`: a connecting trajectory of one of the two ends, modulo translation, together with an element
  of `S` that starts or ends where the trajectory does. Every configuration has a representative
  trajectory (`TauCeti.SymplecticForm.OnceBrokenSpace.induction`).
* Let `S` have expected degree `d`: the matrix `M` over `ZMod 2` counts `S x z` if
  `deg z = deg x + d`, where `S x z` is finite, and is zero otherwise, and `S x z` is empty if
  `deg z < deg x + d`. If the data of the two ends are regular and `deg z = deg x + d + 1`, there
  are finitely many once-broken configurations from `x` to `z`, and their number modulo two is the
  entry of `∂₋ M + M ∂₊` at `(x, z)`
  (`TauCeti.SymplecticForm.finite_onceBrokenSpace_and_floerMatrix_mul_add_mul_floerMatrix_apply`).
  Here `∂₋` and `∂₊` are the matrices `TauCeti.SymplecticForm.floerMatrix` of the mod-two Floer
  differentials.

For the Floer cylinders of a homotopy, `d = 0` and `M` is the matrix of the continuation map. For a
regular family of homotopies with parameters in a space of dimension `k`, `d = -k`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Function Matrix Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space of **once-broken configurations** from the orbit `x` of `H₋` to the orbit `z` of `H₊`,
for spaces `S x z` of solutions between orbits of `H₋` and orbits of `H₊` in `B`. An element is of
one of two kinds:

* an orbit `y ≠ x` of `H₋` in `B`, the class modulo translation of a connecting trajectory of
  `(H₋, J₋)` from `x` to `y`, and an element of `S y z`;
* an orbit `y ≠ z` of `H₊` in `B`, an element of `S x y`, and the class modulo translation of a
  connecting trajectory of `(H₊, J₊)` from `y` to `z`.

The orbits `y = x` and `y = z` are excluded since the stationary cylinder over an orbit connects it
to itself. -/
abbrev OnceBrokenSpace (ω : SymplecticForm V) (Jm Jp : ℝ → V → AlmostComplexStructure V)
    {Hm Hp : ℝ → V → ℝ} {B : Set V}
    (S : ω.periodicOrbitsIn Hm B → ω.periodicOrbitsIn Hp B → Type*)
    (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  (Σ y : {y : ω.periodicOrbitsIn Hm B // y ≠ x},
      ω.ConnectingModuliSpace Hm Jm B x y.val × S y z) ⊕
    Σ y : {y : ω.periodicOrbitsIn Hp B // y ≠ z}, S x y × ω.ConnectingModuliSpace Hp Jp B y.val z

/-- **Induction on once-broken configurations.** Every once-broken configuration is given by a
connecting trajectory `g` at `-∞` and a solution `v`, or by a solution `v` and a connecting
trajectory `g` at `+∞`. -/
@[elab_as_elim]
theorem OnceBrokenSpace.induction {ω : SymplecticForm V} {Jm Jp : ℝ → V → AlmostComplexStructure V}
    {Hm Hp : ℝ → V → ℝ} {B : Set V} {S : ω.periodicOrbitsIn Hm B → ω.periodicOrbitsIn Hp B → Type*}
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    {P : ω.OnceBrokenSpace Jm Jp S x z → Prop}
    (inl : ∀ y g v, P (.inl ⟨y, Quotient.mk _ g, v⟩))
    (inr : ∀ y v g, P (.inr ⟨y, v, Quotient.mk _ g⟩)) (b) : P b := by
  obtain ⟨y, g, v⟩ | ⟨y, v, g⟩ := b
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact inl y g v
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact inr y v g

/-- A nonzero entry of `∂₋ M` or of `M ∂₊` raises the degree by `d + 1` if the nonzero entries of
`M` raise it by `d`. So both products vanish at `(x, z)` if `deg z ≠ deg x + d + 1`. -/
theorem floerMatrix_mul_apply_eq_zero_and_mul_floerMatrix_apply_eq_zero {ω : SymplecticForm V}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {B : Set V}
    {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}
    [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]
    {M : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2)} {d : ℤ}
    (hM : ∀ x z, M x z ≠ 0 → floerDegree hHp z = floerDegree hHm x + d)
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z ≠ floerDegree hHm x + d + 1) :
    (ω.floerMatrix Jm B hHm * M) x z = 0 ∧ (M * ω.floerMatrix Jp B hHp) x z = 0 := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  constructor <;> refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ h ?_
  · rw [hM _ _ (right_ne_zero_of_mul hne),
      floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne)]
    ring
  · rw [floerDegree_eq_add_one_of_floerMatrix_ne_zero (right_ne_zero_of_mul hne),
      hM _ _ (left_ne_zero_of_mul hne)]

end Defs

section Trajectory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hHper : Periodic H 1) (hJper : Periodic J 1) (hK : IsCompact K)
  (hJc : ∀ t x, ω.Compatible (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  {hH₂ : ContDiff ℝ 2 (uncurry H)} {x y : ω.periodicOrbitsIn H K} {S : Type*} {m : ZMod 2}

include hω hHper hJper hK hJc hnd hreg hH hJ

/-- Let `S` be a space which is finite with `m` elements modulo two if `deg y = deg x + 1`, and
which is empty if `deg y > deg x + 1`. For regular data and `x ≠ y`, the pairs of a trajectory from
`x` to `y` modulo translation and an element of `S` are finite in number, and the entry of the Floer
matrix at `(x, y)` times `m` counts them. -/
private theorem finite_connectingModuliSpace_prod_and_floerMatrix_mul (hxy : x ≠ y)
    (hS : floerDegree hH₂ y = floerDegree hH₂ x + 1 → Finite S ∧ m = Nat.card S)
    (hS' : Nonempty S → floerDegree hH₂ y ≤ floerDegree hH₂ x + 1) :
    Finite (ω.ConnectingModuliSpace H J K x y × S) ∧
      ω.floerMatrix J K hH₂ x y * m =
        (Nat.card (ω.ConnectingModuliSpace H J K x y × S) : ZMod 2) := by
  by_cases h : floerDegree hH₂ y = floerDegree hH₂ x + 1
  · obtain ⟨_, rfl⟩ := hS h
    have := finite_connectingModuliSpace_of_floerDegree_eq_add_one (hH₂ := hH₂) hω hHper hJper hJc
      hL hnd hreg hK hH hJ h
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq h, Nat.card_prod, Nat.cast_mul]⟩
  · -- Otherwise there is no trajectory, or `S` is empty.
    have : IsEmpty (ω.ConnectingModuliSpace H J K x y × S) := by
      refine ⟨fun p ↦ h (le_antisymm (hS' ⟨p.2⟩) ?_)⟩
      have : Nonempty (ω.ConnectingModuliSpace H J K x y) := ⟨p.1⟩
      exact floerDegree_add_one_le hω hHper hJper hJc hL hnd hreg (hH.of_le (by simp))
        (hJ.of_le (by simp)) hxy
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_ne h, zero_mul, Nat.card_of_isEmpty, Nat.cast_zero]⟩

end Trajectory

section Count

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {Lm Lp : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

/-- **`∂₋ M + M ∂₊` counts once-broken configurations.** Let `ω = Im ⟪·, ·⟫`, let `(H₋, J₋)` and
`(H₊, J₊)` be smooth and of period one in time, with `J₋` and `J₊` compatible with `ω` and with
globally Lipschitz suspended vector fields, let the one-periodic orbits in the compact set `B` be
nondegenerate, and let the linearized operator of every nonstationary connecting trajectory in `B`
of the two ends be surjective.

Let `S x z` be spaces of expected degree `d` between the orbits `x` of `H₋` and `z` of `H₊`, counted
by the matrix `M`: if `deg z = deg x + d`, then `S x z` is finite and the entry of `M` at `(x, z)`
is its cardinality modulo two (`hS`), and if `deg z < deg x + d`, then `S x z` is empty (`hS'`).

If `deg z = deg x + d + 1`, then the once-broken configurations from `x` to `z` are finite in
number, and the entry of `∂₋ M + M ∂₊` at `(x, z)` is their number modulo two. -/
theorem finite_onceBrokenSpace_and_floerMatrix_mul_add_mul_floerMatrix_apply
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hB : IsCompact B)
    (hHm : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hm)) (hHp : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hp))
    (hJm : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × F ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × F ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHmper : Periodic Hm 1) (hHpper : Periodic Hp 1) (hJmper : Periodic Jm 1)
    (hJpper : Periodic Jp 1) (hJmc : ∀ t x, ω.Compatible (Jm t x))
    (hJpc : ∀ t x, ω.Compatible (Jp t x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]
    {hHm₂ : ContDiff ℝ 2 (uncurry Hm)} {hHp₂ : ContDiff ℝ 2 (uncurry Hp)}
    {S : ω.periodicOrbitsIn Hm B → ω.periodicOrbitsIn Hp B → Type*}
    {M : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2)} {d : ℤ}
    (hS : ∀ x z, floerDegree hHp₂ z = floerDegree hHm₂ x + d →
      Finite (S x z) ∧ M x z = Nat.card (S x z))
    (hS' : ∀ x z, Nonempty (S x z) → floerDegree hHm₂ x + d ≤ floerDegree hHp₂ z)
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp₂ z = floerDegree hHm₂ x + d + 1) :
    Finite (ω.OnceBrokenSpace Jm Jp S x z) ∧
      (ω.floerMatrix Jm B hHm₂ * M + M * ω.floerMatrix Jp B hHp₂) x z =
        (Nat.card (ω.OnceBrokenSpace Jm Jp S x z) : ZMod 2) := by
  classical
  have hm (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x}) :=
    finite_connectingModuliSpace_prod_and_floerMatrix_mul (hH₂ := hHm₂) (S := S y z) (m := M y z)
      hω hHmper hJmper hB hJmc hLm hndm hregm hHm hJm y.property.symm (fun hy ↦ hS y z (by omega))
      fun hne ↦ by have := hS' y z hne; omega
  -- At the positive end the trajectory comes second.
  have hp (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z}) :
      Finite (S x y × ω.ConnectingModuliSpace Hp Jp B y.val z) ∧
        M x y * ω.floerMatrix Jp B hHp₂ y z =
          (Nat.card (S x y × ω.ConnectingModuliSpace Hp Jp B y.val z) : ZMod 2) := by
    obtain ⟨_, hcard⟩ :=
      finite_connectingModuliSpace_prod_and_floerMatrix_mul (hH₂ := hHp₂) (S := S x y) (m := M x y)
        hω hHpper hJpper hB hJpc hLp hndp hregp hHp hJp y.property (fun hy ↦ hS x y (by omega))
        fun hne ↦ by have := hS' x y hne; omega
    exact ⟨.of_equiv _ (Equiv.prodComm _ _), by
      rw [mul_comm, hcard, Nat.card_congr (Equiv.prodComm _ _)]⟩
  have := fun y ↦ (hm y).1
  have := fun y ↦ (hp y).1
  refine ⟨inferInstance, ?_⟩
  -- The terms with `y = x` or `y = z` vanish, since a diagonal entry of a Floer matrix does.
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_eq_add_sum_subtype_ne _ x, Fintype.sum_eq_add_sum_subtype_ne _ z]
  simp only [floerMatrix_apply_self, zero_mul, mul_zero, zero_add, Nat.card_sum, Nat.card_sigma,
    Nat.cast_add, Nat.cast_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun y _ ↦ (hm y).2)
    (Finset.sum_congr rfl fun y _ ↦ (hp y).2)

end Count

end TauCeti.SymplecticForm
