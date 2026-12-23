/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Pi.External
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Permutation
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Degrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Diagonal
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Examples of basic invariants

These examples test the definition `Representation.IsBasicInvariants` of a system of basic
invariants, and the statement that the multiset of its degrees is intrinsic.

* **Permutations of coordinates.** The elementary symmetric polynomials `e₁, …, eₙ` and the power
  sums `p₁, …, pₙ` are different families for `n ≥ 2`. When `n!` is invertible both are systems of
  basic invariants, of the same degrees `1, …, n`. So in general a representation has no
  distinguished system of basic invariants. The case `n = 3` is spelled out.
* **Sign changes of coordinates.** Let `σ` be finite. If `2 ≠ 0` in the domain `K`, the squares of
  the coordinates are basic invariants of the group of all sign changes of the coordinates of `K^σ`.
  The degree `2` occurs once for each coordinate, and the set of degrees would not remember their
  number. In characteristic two the sign changes act trivially and the coordinates themselves are
  basic invariants.
* **Roots of unity on a line.** If the domain `K` contains `m` distinct `m`-th roots of unity, the
  group of these roots, acting on the line `K` by multiplication, has the one basic invariant
  `x ^ m`, of degree `m`.
* **The zero space.** A faithful action on the zero space is that of a trivial group, the invariants
  are the scalars, and the empty family is a system of basic invariants.
-/

public section

open MvPolynomial MonoidAlgebra Representation TauCeti.SymmetricAlgebra

namespace TauCeti.Examples.BasicInvariants

/-! ### Permutations of coordinates -/

section Permutations

/-- In `n ≥ 2` coordinates the family `e₁, …, eₙ` of elementary symmetric polynomials differs from
the family `p₁, …, pₙ` of power sums. When `n!` is invertible, both are systems of basic invariants
of the permutations of the coordinates, so basic invariants are not unique. -/
theorem esymm_ne_psum (K σ : Type*) [CommRing K] [Nontrivial K] [Fintype σ] [DecidableEq σ] {n : ℕ}
    (hn : Fintype.card σ = n) (h2 : 2 ≤ n) :
    (fun i : Fin n ↦ esymmSymmetricAlgebraInvariantsEquiv K σ hn (X i)) ≠
      fun i : Fin n ↦ (symmetricAlgebraInvariantsPermEquiv K σ).symm
        ⟨psum σ K (i + 1), psum_isSymmetric σ K _⟩ := by
  intro h
  have h1 := congrArg Subtype.val (congrFun h ⟨1, h2⟩)
  rw [coe_esymmSymmetricAlgebraInvariantsEquiv_X,
    coe_symmetricAlgebraInvariantsPermEquiv_symm_apply, AlgEquiv.symm_apply_eq,
    AlgEquiv.apply_symm_apply] at h1
  -- At a coordinate vector `e₂ = ∑_{i < j} xᵢ xⱼ` vanishes, and `p₂ = ∑ᵢ xᵢ²` is `1`.
  obtain ⟨j⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have he : eval (Pi.single j 1) (esymm σ K 2) = 0 := by
    simpa [eval_zero] using TauCeti.eval_add_smul_single_esymm_succ (0 : σ → K) j 1 1
  have hp : eval (Pi.single j 1) (psum σ K 2) = 1 := by
    simp [psum, Pi.single_apply]
  exact zero_ne_one (he.symm.trans ((congrArg (eval (Pi.single j 1)) h1).trans hp))

variable (K : Type*) [Field K]

/-- The elementary symmetric polynomials `e₁, e₂, e₃` are a system of basic invariants of the
permutations of three coordinates, of degrees `1, 2, 3`. -/
example : (ofMulAction K (Equiv.Perm (Fin 3)) (Fin 3)).dual.IsBasicInvariants
    (fun i ↦ esymmSymmetricAlgebraInvariantsEquiv K (Fin 3) (Fintype.card_fin 3) (X i))
    ![1, 2, 3] := by
  rw [show (![1, 2, 3] : Fin 3 → ℕ) = fun i : Fin 3 ↦ (i : ℕ) + 1 by decide]
  exact isBasicInvariants_esymm_ofMulAction_perm_dual K (Fin 3) (Fintype.card_fin 3)

/-- In characteristic zero, so are the power sums `p₁, p₂, p₃`, of the same degrees. -/
example [CharZero K] : (ofMulAction K (Equiv.Perm (Fin 3)) (Fin 3)).dual.IsBasicInvariants
    (fun i : Fin 3 ↦ (symmetricAlgebraInvariantsPermEquiv K (Fin 3)).symm
      ⟨psum (Fin 3) K (i + 1), psum_isSymmetric (Fin 3) K _⟩) ![1, 2, 3] := by
  rw [show (![1, 2, 3] : Fin 3 → ℕ) = fun i : Fin 3 ↦ (i : ℕ) + 1 by decide]
  exact isBasicInvariants_psum_ofMulAction_perm_dual K (Fin 3) (Fintype.card_fin 3)
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 3)))

end Permutations

/-! ### Sign changes of coordinates -/

section SignChanges

variable {K σ : Type*} [CommRing K]

/-- **Sign changes of the coordinates.** Let `2 ≠ 0` in the domain `K`, and let the group `σ → ℤˣ`
act on `K^σ` by `(ε • v) i = ε i • v i`. The squares `(x i) ^ 2` of the coordinates are a system of
basic invariants, all of degree `2`. -/
theorem exists_isBasicInvariants_signChanges_dual [NoZeroDivisors K] [NeZero (2 : K)] [Finite σ] :
    ∃ f : σ → (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.symmetricAlgebraInvariants,
      (∀ i, (f i : SymmetricAlgebra K (Module.Dual K (σ → K))) =
        SymmetricAlgebra.ι K _ (LinearMap.proj i) ^ 2) ∧
      (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.IsBasicInvariants f fun _ ↦ 2 := by
  -- The sign character `ℤˣ →* Kˣ` has order two.
  have h : orderOf (Units.map (Int.castRingHom K : ℤ →* K)) = 2 := by
    refine orderOf_eq_prime (MonoidHom.ext fun u ↦ ?_) fun h ↦ two_ne_zero (α := K) ?_
    · rw [pow_apply, ← map_pow, Int.units_sq, map_one, one_apply]
    · exact ((Int.unitsMap_castRingHom_eq_one_iff (-1)).1 (DFunLike.congr_fun h (-1))).resolve_left
        (by decide)
  rw [← ofLinearCharacter_unitsMap_intCastRingHom]
  simpa only [h] using
    exists_isBasicInvariants_externalPi_ofLinearCharacter_dual (σ := σ)
      (χ := fun _ ↦ Units.map (Int.castRingHom K : ℤ →* K)) fun _ ↦
        orderOf_pos_iff.1 (h.symm ▸ two_pos)

/-- **The degrees of the sign changes.** If `2 ≠ 0` in the domain `K`, every system of basic
invariants of the sign changes of the coordinates of `K^σ` has as many members as there are
coordinates, all of degree `2`. -/
theorem map_univ_eq_replicate_of_isBasicInvariants_signChanges_dual [NoZeroDivisors K]
    [NeZero (2 : K)] [Fintype σ] {ι : Type*} [Fintype ι]
    {f : ι → (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.symmetricAlgebraInvariants}
    {d : ι → ℕ}
    (h : (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.IsBasicInvariants f d) :
    Finset.univ.val.map d = Multiset.replicate (Fintype.card σ) 2 := by
  have := NeZero.nontrivial (2 : K)
  obtain ⟨f', -, h'⟩ := exists_isBasicInvariants_signChanges_dual (K := K) (σ := σ)
  rw [h.map_univ_eq h', Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- For two coordinates the multiset of degrees is `{2, 2}`, not the set `{2}`. -/
example {ι : Type*} [Fintype ι] {f : ι → (externalPi fun _ : Fin 2 ↦
      ofDistribMulAction ℚ ℤˣ ℚ).dual.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : (externalPi fun _ : Fin 2 ↦ ofDistribMulAction ℚ ℤˣ ℚ).dual.IsBasicInvariants f d) :
    Finset.univ.val.map d = {2, 2} :=
  map_univ_eq_replicate_of_isBasicInvariants_signChanges_dual h

/-- In characteristic two the sign changes of the coordinates act trivially. -/
theorem signChanges_eq_trivial [CharP K 2] :
    (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K) = trivial K (σ → ℤˣ) (σ → K) := by
  ext ε v i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, CharTwo.neg_eq, Units.smul_def]

/-- **Sign changes in characteristic two.** The coordinates of `K^σ` themselves are a system of
basic invariants of the sign changes, of degree `1`. -/
theorem exists_isBasicInvariants_signChanges_dual_of_charP_two [NoZeroDivisors K] [CharP K 2]
    [Finite σ] :
    ∃ f : σ → (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.symmetricAlgebraInvariants,
      (∀ i, (f i : SymmetricAlgebra K (Module.Dual K (σ → K))) =
        SymmetricAlgebra.ι K _ (LinearMap.proj i)) ∧
      (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.IsBasicInvariants f fun _ ↦ 1 := by
  have h : Units.map (Int.castRingHom K : ℤ →* K) = 1 := MonoidHom.ext fun u ↦
    (Int.unitsMap_castRingHom_eq_one_iff u).2 (.inr CharTwo.two_eq_zero)
  rw [← ofLinearCharacter_unitsMap_intCastRingHom, h]
  simpa only [orderOf_one, pow_one] using
    exists_isBasicInvariants_externalPi_ofLinearCharacter_dual (σ := σ)
      (χ := fun _ ↦ (1 : ℤˣ →* Kˣ)) fun _ ↦ IsOfFinOrder.one

end SignChanges

/-! ### Roots of unity on a line -/

/-- If the domain `K` contains `m ≠ 0` distinct `m`-th roots of unity, the group of these roots
acting on the line `K` has one basic invariant, the power `x ^ m` of the coordinate, of degree
`m`. -/
example {K : Type*} [CommRing K] [IsDomain K] {m : ℕ} [NeZero m]
    (h : Nat.card (rootsOfUnity m K) = m) :
    ∃ f : Fin 1 → (ofLinearCharacter (rootsOfUnity m K).subtype).dual.symmetricAlgebraInvariants,
      (f 0 : SymmetricAlgebra K (Module.Dual K K)) = SymmetricAlgebra.ι K _ LinearMap.id ^ m ∧
      (ofLinearCharacter (rootsOfUnity m K).subtype).dual.IsBasicInvariants f fun _ ↦ m := by
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.1 h
  exact exists_isBasicInvariants_rootsOfUnity_dual (NeZero.ne m) hζ

/-! ### The zero space -/

/-- A faithful action of `G` on the zero space forces `G` to be trivial, its invariants are the
scalars, and the empty family is a system of basic invariants. -/
example {K G V : Type*} [CommSemiring K] [Group G] [AddCommMonoid V] [Module K V] [Subsingleton V]
    {ρ : Representation K G V} (hρ : Function.Injective ρ) :
    Subsingleton G ∧ ρ.dual.symmetricAlgebraInvariants = ⊥ ∧
      ρ.dual.IsBasicInvariants (Fin.elim0 : Fin 0 → _) Fin.elim0 :=
  ⟨hρ.subsingleton, ρ.dual.symmetricAlgebraInvariants_eq_bot_of_subsingleton,
    ρ.dual.isBasicInvariants_of_subsingleton _ _⟩

end TauCeti.Examples.BasicInvariants
