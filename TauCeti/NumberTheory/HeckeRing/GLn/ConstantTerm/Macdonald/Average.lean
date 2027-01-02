/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Macdonald.RankOne
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Action
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Spherical averages of functions invariant under unitriangular matrices

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and a residue field
with `q` elements. Let `Ψ` be a function on `GL_n(K)`, with values in an abelian group on which
multiplication by `q` is injective, which is left invariant under the upper unitriangular matrices
`N(K)` and right invariant under `GL_n(R)`, so that it is determined by its values at the matrices
`ϖ ^ μ`. Suppose that for every pair of consecutive indices `i < j` and every `μ` with
`μ_i - μ_j = d ≥ 0` these values satisfy the *rank one relation*

`∑_{k < d} q ^ (d - k) (Ψ (ϖ ^ (μ + (k + 1) α)) - Ψ (ϖ ^ (μ + k α))) = 0`, where `α = e_j - e_i`.

Then for a decreasing `λ` the sum of `Ψ` over the left cosets of `GL_n(R)` in the double coset
`GL_n(R) ϖ ^ λ GL_n(R)` is the number of these cosets times `Ψ (ϖ ^ λ)`
(`HeckeRing.GLn.finsum_mem_apply_out_eq_card_nsmul`).

In the proof `Ψ` is first summed over the pro-`p` Iwahori subgroup `I₁`, which acts on the finite
set of these cosets through a `p`-group, so that the orders which have to be cancelled divide powers
of `q`. Let `A x` be the sum at a coset `x`, and let `s` be the permutation matrix of the
transposition of `i` and `j`. By the relation, which is used in the
form of `HeckeRing.GLn.exists_forall_finsum_apply_permutationGL_swap_mul_transvectionUnit_mul_eq`,
the translate of `Ψ` by `s` has the same sums over `I₁` as `Ψ`. If `x` is fixed by the transvections
at `(i, j)`, it follows that `A (s x) = A x`. The coset `x₀` of `ϖ ^ λ` is fixed by the lower
triangular matrices over `R`, so for a permutation `τ` with `τ j < τ i` this applies to `τ⁻¹ x₀`. By
sorting with adjacent transpositions, `A (w x₀) = A x₀` for every permutation matrix `w`, and the
decomposition of `GL_n(R)` into the sets `I₁ w B⁻`, with `B⁻` the lower triangular matrices, shows
that `A` is constant. Finally `Ψ` is constant on `I₁ x₀`, by the factorization of the elements of
`I₁` into an upper unitriangular and a lower triangular matrix.

## Main results

* `HeckeRing.GLn.finsum_mem_apply_out_eq_card_nsmul`: the sum of `Ψ` over the left cosets of
  `GL_n(R)` in `GL_n(R) ϖ ^ λ GL_n(R)`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. 40 (1980), 387–406.
-/

public section

open Matrix TauCeti IsLocalRing Finset

namespace HeckeRing.GLn

section Integral

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ} {Ψ : GL (Fin n) K → V}

/-- If `Ψ` satisfies the rank one relation for `i ⋖ j`, and `f` is given by `Ψ` on a finite
`GL_n(R)`-set, then the translate of `f` by the permutation matrix of the transposition of `i` and
`j` has the same sums over the pro-`p` Iwahori subgroup as `f`. -/
private theorem actionSum_comp_swap_smul [AddCommGroup V]
    (hq : IsSMulRegular V (Nat.card (ResidueField R))) [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup (Fin n) K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K (Fin n), Ψ (g * κ) = Ψ g) {i j : Fin n} (hij : i ⋖ j)
    (hrel : ∀ (μ : Fin n → ℤ) (d : ℕ), μ i = μ j + d →
      ∑ k ∈ range d, Nat.card (ResidueField R) ^ (d - k) •
        (Ψ (GeneralLinearGroup.diagonal fun l ↦
            π ^ (μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1) : Fin n → ℤ) l) -
          Ψ (GeneralLinearGroup.diagonal fun l ↦
            π ^ (μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1) : Fin n → ℤ) l)) = 0)
    {X : Type*} [Finite X] [MulAction (GL (Fin n) R) X] {f : X → V} {r : X → GL (Fin n) K}
    (hf : ∀ g x, f (g • x) = Ψ (GeneralLinearGroup.map (algebraMap R K) g * r x)) (x : X) :
    (iwahoriOne (Fin n) R).actionSum
        (fun y ↦ f (permutationGL (k := R) (Equiv.swap i j) • y)) x =
      (iwahoriOne (Fin n) R).actionSum f x := by
  have := Fintype.ofFinite X
  have hlt := hij.1
  choose M hM using fun y : X ↦
    exists_forall_finsum_apply_permutationGL_swap_mul_transvectionUnit_mul_eq hϖ hπ hN hK hij
      hrel (r y)
  have := Fintype.ofFinite (R ⧸ maximalIdeal R ^ univ.sup M)
  refine Subgroup.actionSum_comp_smul_of_sum_eq _ ?_
    (u := fun e : R ⧸ maximalIdeal R ^ univ.sup M ↦ transvectionUnit hlt.ne e.out)
    (v := fun e ↦ transvectionUnit hlt.ne' (ϖ * e.out)) (fun e ↦ ?_) (fun e ↦ ?_) (fun y ↦ ?_) x
  · rw [← Nat.card_eq_fintype_card, IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
    exact hq.pow _
  · exact (transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff _ _).2 (.inl hlt)
  · exact (transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff _ _).2
      (.inr (Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hϖ.not_isUnit)))
  · simpa only [← mul_smul, hf, map_mul, map_transvectionUnit, map_permutationGL, mul_assoc,
      finsum_eq_sum_of_fintype] using hM y _ (le_sup (mem_univ y))

/-- A double coset of `GL_n(R)` in `GL_n(K)` consists of finitely many left cosets. -/
private theorem finite_of_mk_mem_iff [Finite (ResidueField R)] {D : GL (Fin n) K}
    {X : Set (GL (Fin n) K ⧸ integralGL R K (Fin n))}
    (hX : ∀ g : GL (Fin n) K, QuotientGroup.mk g ∈ X ↔ g ∈ DoubleCoset.doubleCoset D
      (integralGL R K (Fin n) : Set (GL (Fin n) K)) (integralGL R K (Fin n))) : X.Finite := by
  refine ((Subgroup.isCosetSystem_out_mul _ _ D).finite_iff.1 inferInstance).subset fun x hx ↦
    ⟨x.out, (hX _).1 (by rwa [QuotientGroup.out_eq']), QuotientGroup.out_eq' x⟩

/-- Let `Ψ` have values in an abelian group on which multiplication by the number `q` of elements of
the residue field of `R` is injective, for example in a commutative ring in which `q` is a unit.
Suppose that `Ψ` is left invariant under the upper unitriangular matrices and right invariant under
`GL_n(R)`, and that its values at the matrices `ϖ ^ μ` satisfy the rank one relation `hrel` for all
pairs of consecutive indices. For a decreasing `λ`, the sum of `Ψ` over the finite set `X` of left
cosets of `GL_n(R)` in `GL_n(R) ϖ ^ λ GL_n(R)` is `|X| Ψ (ϖ ^ λ)`. -/
theorem finsum_mem_apply_out_eq_card_nsmul [AddCommGroup V]
    (hq : IsSMulRegular V (Nat.card (ResidueField R))) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup (Fin n) K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K (Fin n), Ψ (g * κ) = Ψ g)
    (hrel : ∀ i j : Fin n, i ⋖ j → ∀ (μ : Fin n → ℤ) (d : ℕ), μ i = μ j + d →
      ∑ k ∈ range d, Nat.card (ResidueField R) ^ (d - k) •
        (Ψ (GeneralLinearGroup.diagonal fun l ↦
            π ^ (μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1) : Fin n → ℤ) l) -
          Ψ (GeneralLinearGroup.diagonal fun l ↦
            π ^ (μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1) : Fin n → ℤ) l)) = 0)
    {lam : Fin n → ℤ} (hlam : Antitone lam)
    {X : Set (GL (Fin n) K ⧸ integralGL R K (Fin n))}
    (hX : ∀ g : GL (Fin n) K, QuotientGroup.mk g ∈ X ↔ g ∈ DoubleCoset.doubleCoset
      (GeneralLinearGroup.diagonal fun l ↦ π ^ lam l)
      (integralGL R K (Fin n) : Set (GL (Fin n) K)) (integralGL R K (Fin n))) :
    ∑ᶠ x ∈ X, Ψ x.out = Nat.card X • Ψ (GeneralLinearGroup.diagonal fun l ↦ π ^ lam l) := by
  set D : GL (Fin n) K := GeneralLinearGroup.diagonal fun l ↦ π ^ lam l
  rcases finite_or_infinite (ResidueField R) with _ | _
  swap
  · exact (⟨fun a b ↦ hq (by simp)⟩ : Subsingleton V).elim _ _
  have hmk (g : GL (Fin n) K) :
      Ψ (QuotientGroup.mk g : GL (Fin n) K ⧸ integralGL R K (Fin n)).out = Ψ g :=
    QuotientGroup.apply_out_mk hK g
  -- `GL_n(R)` acts on `X`, transitively
  let _ : MulAction (GL (Fin n) R) (GL (Fin n) K ⧸ integralGL R K (Fin n)) :=
    MulAction.compHom _ (GeneralLinearGroup.map (algebraMap R K))
  have hsmul (g : GL (Fin n) R) (h : GL (Fin n) K) :
      g • (QuotientGroup.mk h : GL (Fin n) K ⧸ integralGL R K (Fin n)) =
        QuotientGroup.mk (GeneralLinearGroup.map (algebraMap R K) g * h) := by
    rw [MulAction.compHom_smul_def, MulAction.Quotient.smul_mk, smul_eq_mul]
  let x₀ : GL (Fin n) K ⧸ integralGL R K (Fin n) := QuotientGroup.mk D
  have hXorb : X = MulAction.orbit (GL (Fin n) R) x₀ := by
    ext x
    induction x using QuotientGroup.induction_on with | H g => ?_
    exact (hX g).trans (mem_doubleCoset_range_iff_mk_mem_orbit _ hsmul)
  have hfin := finite_of_mk_mem_iff hX
  subst hXorb
  have := hfin.fintype
  let f (x : MulAction.orbit (GL (Fin n) R) x₀) : V := Ψ x.val.out
  have hf (g : GL (Fin n) R) (x : MulAction.orbit (GL (Fin n) R) x₀) :
      f (g • x) = Ψ (GeneralLinearGroup.map (algebraMap R K) g * x.val.out) := by
    rw [← hmk, ← hsmul, QuotientGroup.out_eq', ← MulAction.orbit.coe_smul]
  have hfu : ∀ u ∈ upperUnitriangularGroup (Fin n) R, ∀ x, f (u • x) = f x := fun u hu x ↦ by
    rw [hf, hN _ (UpperUnitriangularGroup.coe_map (algebraMap R K) ⟨u, hu⟩ ▸ Subtype.property _)]
  let y₀ : MulAction.orbit (GL (Fin n) R) x₀ := ⟨x₀, MulAction.mem_orbit_self x₀⟩
  have hfix (l : GL (Fin n) R) (hl : l ∈ diagonalLatticeStabilizer lam ϖ) : l • y₀ = y₀ := by
    refine Subtype.ext ?_
    rw [MulAction.orbit.coe_smul, hsmul, eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact diagGL_zpow_inv_mul_map_mul_mem_integralGL hπ hl
  have hlow (l : GL (Fin n) R) (hl : (l : Matrix (Fin n) (Fin n) R).IsLowerTriangular) :
      l • y₀ = y₀ :=
    hfix l (mem_diagonalLatticeStabilizer_of_isLowerTriangular hlam hl)
  obtain ⟨N, hker⟩ := exists_ker_map_quotientMk_le_diagonalLatticeStabilizer lam ϖ
  obtain ⟨M, c, hM⟩ := exists_natCard_map_toPermHom_iwahoriOne_dvd_pow
    (by rw [hϖ.maximalIdeal_eq]; exact fun a ha ↦ ⟨N, Ideal.pow_mem_pow ha N⟩)
      fun g hg ↦ hfix g (hker hg)
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← hmk D]
  refine (iwahoriOne (Fin n) R).sum_eq_card_nsmul_of_actionSum_eq (f := f) (x₀ := y₀)
    (.of_mul (a := c) (by rw [mul_comm, ← hM]; exact hq.pow M)) (fun x ↦ ?_) fun g hg ↦ ?_
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) R) y₀ x
    exact actionSum_iwahoriOne_smul_eq hfu (fun i j hij ↦
      actionSum_comp_swap_smul hq hϖ hπ hN hK hij (hrel i j hij) hf) hlow g
  · -- `g` is the product of an upper unitriangular and a lower triangular matrix
    obtain ⟨u, hu, hl⟩ := exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
      (ringJacobson_eq_maximalIdeal R).ge (iwahoriOne_le_iwahori hg)
    rw [← mul_inv_cancel_left u g, mul_smul, hlow _ hl, hfu u hu]

end Integral

end HeckeRing.GLn
