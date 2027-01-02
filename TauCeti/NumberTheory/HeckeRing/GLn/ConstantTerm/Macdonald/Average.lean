/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Macdonald.RankOne
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.GroupAction.SubgroupSum
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.PGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.SimpleReflection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Spherical averages of functions invariant under unitriangular matrices

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and a residue field
with `q` elements. Let `Ψ` be a function on `GL_n(K)`, with values in a field in which `q` is not
zero, which is left invariant under the upper unitriangular matrices `N(K)` and right invariant
under `GL_n(R)`, so that it is determined by its values at the matrices `ϖ ^ μ`. Suppose that for
every pair of consecutive indices `i < j` and every `μ` with `μ_i - μ_j = d ≥ 0` these values
satisfy the *rank one relation*

`∑_{k < d} q ^ (-k) (Ψ (ϖ ^ (μ + (k + 1) α)) - Ψ (ϖ ^ (μ + k α))) = 0`, where `α = e_j - e_i`.

Then for a decreasing `λ` the sum of `Ψ` over the left cosets of `GL_n(R)` in the double coset
`GL_n(R) ϖ ^ λ GL_n(R)` is the number of these cosets times `Ψ (ϖ ^ λ)`
(`HeckeRing.GLn.finsum_mem_apply_out_eq_card_nsmul`).

In the proof `Ψ` is first summed over the pro-`p` Iwahori subgroup `I₁`, which acts on the finite
set of these cosets through a `p`-group, so that the orders which have to be cancelled are powers of
`p` and hence not zero in the field of values. Let `A x` be the sum at a coset `x`, and let `s` be
the permutation matrix of the transposition of `i` and `j`. By the relation, which is used in the
form of `HeckeRing.GLn.exists_forall_finsum_apply_swap_mul_eq`, the translate of `Ψ` by `s` has the
same sums over `I₁` as `Ψ`. If `x` is fixed by the transvections at `(i, j)`, it follows that
`A (s x) = A x`. For a permutation matrix `w` and the coset `x₀` of `ϖ ^ λ`, which is fixed by the
lower triangular matrices over `R`, this applies to `w x₀` or to `s w x₀`. So `A (w x₀) = A x₀` for
all `w`, and the decomposition of `GL_n(R)` into the sets `I₁ w B⁻`, with `B⁻` the lower triangular
matrices, shows that `A` is constant. Finally `Ψ` is constant on `I₁ x₀`, by the factorization of
the elements of `I₁` into an upper unitriangular and a lower triangular matrix.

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

section Decomposition

variable {R : Type*} [CommRing R] [IsLocalRing R] {m : Type*} [Fintype m] [LinearOrder m] {i j : m}

variable (R) in
/-- The elements of the pro-`p` Iwahori subgroup whose conjugate by the permutation matrix of the
transposition of `i` and `j` lies in this subgroup, too. -/
private def iwahoriOneInfConj (i j : m) : Subgroup (GL m R) :=
  iwahoriOne m R ⊓ (iwahoriOne m R).comap (MulAut.conj (permutationGL (Equiv.swap i j))).toMonoidHom

/-- Conjugation by the permutation matrix exchanges the two conditions. -/
private theorem permutationGL_swap_mem_normalizer (i j : m) :
    permutationGL (Equiv.swap i j) ∈
      Subgroup.normalizer (iwahoriOneInfConj R i j : Set (GL m R)) := by
  refine Subgroup.mem_normalizer_iff.2 fun g ↦ ?_
  have h : permutationGL (k := R) (Equiv.swap i j) * (permutationGL (Equiv.swap i j) * g *
      permutationGL (Equiv.swap i j)) * permutationGL (Equiv.swap i j) = g := by
    simp only [mul_assoc, permutationGL_swap_mul_self, mul_one]
    rw [← mul_assoc, permutationGL_swap_mul_self, one_mul]
  simp [iwahoriOneInfConj, -mem_upperUnitriangularCongruenceSubgroup_iff, MulAut.conj_apply, h,
    and_comm]

/-- For `i ⋖ j`, every element of the pro-`p` Iwahori subgroup is the product of an element of
`iwahoriOneInfConj R i j` and a transvection at `(i, j)`. -/
private theorem exists_eq_mul_transvectionUnit_of_mem_iwahoriOne (hij : i ⋖ j) {g : GL m R}
    (hg : g ∈ iwahoriOne m R) :
    ∃ y ∈ iwahoriOneInfConj R i j, ∃ c, g = y * transvectionUnit hij.1.ne c := by
  obtain ⟨y, -, hys, c, rfl⟩ :=
    exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy hij
      (iwahoriOne_le_iwahori hg)
  have hy₁ : y ∈ iwahoriOne m R := (Subgroup.mul_mem_cancel_right _
    ((transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff _ c).2 (.inl hij.1))).1 hg
  refine ⟨y, ⟨hy₁, ?_⟩, c, rfl⟩
  refine mem_upperUnitriangularCongruenceSubgroup_iff.2
    ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
  · simpa [MulAut.conj_apply] using mem_upperTriangularCongruenceSubgroup_iff.1 hys hba
  · have h := coe_permutationGL_inv_mul_mul_permutationGL_apply (Equiv.swap i j) y a a
    rw [permutationGL_swap_inv] at h
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, permutationGL_swap_inv, h]
    exact (mem_upperUnitriangularCongruenceSubgroup_iff.1 hy₁).2 _

end Decomposition

section Action

variable {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommMonoid V] {n : ℕ} {X : Type*} [Finite X]
  [MulAction (GL (Fin n) R) X] {f : X → V} {x₀ : X}

/-- The step at an adjacent pair `i ⋖ j`. Let `f` be a function on a finite `GL_n(R)`-set, invariant
under the upper unitriangular matrices, and let `x` be fixed by the transvections at `(i, j)`. If
the translate of `f` by the permutation matrix `s` of the transposition of `i` and `j` has the same
sums over the pro-`p` Iwahori subgroup as `f`, then these sums agree at `s x` and at `x`. -/
private theorem actionSum_swap_smul
    (hfu : ∀ u ∈ upperUnitriangularGroup (Fin n) R, ∀ x, f (u • x) = f x) {i j : Fin n}
    (hij : i ⋖ j) {x : X} (hx : ∀ c : R, transvectionUnit hij.1.ne c • x = x)
    (hswap : (iwahoriOne (Fin n) R).actionSum
      (fun y ↦ f (permutationGL (k := R) (Equiv.swap i j) • y)) x =
        (iwahoriOne (Fin n) R).actionSum f x) :
    (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) (Equiv.swap i j) • x) =
      (iwahoriOne (Fin n) R).actionSum f x := by
  refine Subgroup.actionSum_smul_eq_of_forall_exists_eq_mul (J := iwahoriOneInfConj R i j)
    inf_le_left (permutationGL_swap_mem_normalizer i j) (fun h hh ↦ ?_) hswap
  obtain ⟨y, hy, c, rfl⟩ := exists_eq_mul_transvectionUnit_of_mem_iwahoriOne hij hh
  exact ⟨y, hy, _, rfl, hx c, hfu _ (transvectionUnit_mem_upperUnitriangularGroup hij.1 c)⟩

/-- Let `f` be a function on a finite `GL_n(R)`-set, invariant under the upper unitriangular
matrices, whose translates by the permutation matrices of adjacent transpositions have the same sums
over the pro-`p` Iwahori subgroup as `f`. If `x₀` is fixed by the lower triangular matrices, then
these sums are constant on the orbit of `x₀`. -/
private theorem actionSum_smul_eq
    (hfu : ∀ u ∈ upperUnitriangularGroup (Fin n) R, ∀ x, f (u • x) = f x)
    (hswap : ∀ i j : Fin n, i ⋖ j → ∀ x, (iwahoriOne (Fin n) R).actionSum
      (fun y ↦ f (permutationGL (k := R) (Equiv.swap i j) • y)) x =
        (iwahoriOne (Fin n) R).actionSum f x)
    (hx₀ : ∀ l : GL (Fin n) R, (l : Matrix (Fin n) (Fin n) R).IsLowerTriangular → l • x₀ = x₀)
    (g : GL (Fin n) R) :
    (iwahoriOne (Fin n) R).actionSum f (g • x₀) = (iwahoriOne (Fin n) R).actionSum f x₀ := by
  -- the transvection at `(a, b)` fixes `σ x₀` if `σ⁻¹ b < σ⁻¹ a`
  have hfix (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (h : σ.symm b < σ.symm a) (c : R) :
      transvectionUnit hab c • permutationGL (k := R) σ • x₀ = permutationGL (k := R) σ • x₀ := by
    rw [← mul_smul, transvectionUnit_mul_permutationGL, mul_smul, hx₀]
    refine isLowerTriangular_iff.2 fun k l hkl ↦ ?_
    rw [coe_transvectionUnit_apply_of_ne _ hkl.ne, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hkl
  have hstep (τ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ⋖ j) :
      (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) (τ * Equiv.swap i j)⁻¹ • x₀) =
        (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) τ⁻¹ • x₀) := by
    rw [_root_.mul_inv_rev, Equiv.swap_inv, map_mul, mul_smul]
    rcases (τ.injective.ne hij.1.ne).lt_or_gt with h | h
    · -- here the transvections at `(i, j)` fix `s τ⁻¹ x₀`
      have key := actionSum_swap_smul hfu hij
        (x := permutationGL (k := R) (Equiv.swap i j) • permutationGL (k := R) τ⁻¹ • x₀)
        (fun c ↦ ?_) (hswap i j hij _)
      · rw [← mul_smul, permutationGL_swap_mul_self, one_smul] at key
        exact key.symm
      · rw [← mul_smul (permutationGL _), ← map_mul]
        exact hfix _ _ (by simpa [← Equiv.Perm.inv_def] using h) c
    · exact actionSum_swap_smul hfu hij
        (fun c ↦ hfix _ _ (by simpa [← Equiv.Perm.inv_def] using h) c) (hswap i j hij _)
  have hperm (σ : Equiv.Perm (Fin n)) : (iwahoriOne (Fin n) R).actionSum f
      (permutationGL (k := R) σ • x₀) = (iwahoriOne (Fin n) R).actionSum f x₀ := by
    obtain ⟨τ, hτ, hmono⟩ := exists_strictMono_of_covBy_swap (f := id) Function.injective_id
      (fun τ : Equiv.Perm (Fin n) ↦ (iwahoriOne (Fin n) R).actionSum f
        (permutationGL (k := R) τ⁻¹ • x₀) =
          (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) σ • x₀))
      ⟨σ⁻¹, by rw [inv_inv]⟩ fun τ i j hij _ hτ ↦ (hstep τ hij).trans hτ
    have hτ₁ : τ = 1 := Equiv.ext fun a ↦ DFunLike.congr_fun (Subsingleton.elim
      (hmono.orderIsoOfSurjective _ τ.surjective) (OrderIso.refl _)) a
    rw [← hτ, hτ₁, inv_one, map_one, one_smul]
  -- write `g w₀ = h σ b` with `b` upper triangular, for the longest permutation `w₀`
  obtain ⟨h, hh, σ, b, hb, hg⟩ :=
    exists_mem_iwahoriOne_eq_mul_permutationGL_mul (g * permutationGL Fin.revPerm)
  have hg' : g = h * (permutationGL (σ * Fin.revPerm⁻¹) *
      (permutationGL Fin.revPerm * b * (permutationGL Fin.revPerm)⁻¹)) := by
    rw [eq_mul_inv_of_mul_eq hg, map_mul, map_inv]
    group
  rw [hg', mul_smul, Subgroup.actionSum_smul _ _ hh, mul_smul, hx₀, hperm]
  refine isLowerTriangular_iff.2 fun k l hkl ↦ ?_
  rw [permutationGL_mul_mul_inv, Equiv.coe_reindexGL]
  exact (UpperTriangularGroup.mem_iff.1 hb) (Fin.rev_lt_rev.2 hkl)

end Action

section Integral

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ} {Ψ : GL (Fin n) K → V}

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- For a decreasing `λ`, the lower triangular matrices satisfy the divisibility condition of
`diagonal_inv_mul_map_mul_diagonal_mem`. -/
private theorem pow_dvd_of_isLowerTriangular {lam : Fin n → ℤ} (hlam : Antitone lam)
    {l : Matrix (Fin n) (Fin n) R} (hl : l.IsLowerTriangular) (a b : Fin n) (hab : lam b ≤ lam a) :
    ϖ ^ (lam a - lam b).toNat ∣ l a b := by
  rcases lt_or_ge a b with h | h
  · rw [hl h]
    exact dvd_zero _
  · rw [le_antisymm (hlam h) hab, sub_self, Int.toNat_zero, pow_zero]
    exact one_dvd _

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Conjugation by `ϖ ^ λ` keeps an element `l` of `GL_n(R)` integral if `ϖ ^ (λ_a - λ_b)` divides
the entry `l_{ab}` whenever `λ_b ≤ λ_a`. -/
private theorem diagonal_inv_mul_map_mul_diagonal_mem (hπ : algebraMap R K ϖ = π)
    {lam : Fin n → ℤ} {l : GL (Fin n) R}
    (hl : ∀ a b, lam b ≤ lam a → ϖ ^ (lam a - lam b).toNat ∣ (l : Matrix (Fin n) (Fin n) R) a b) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i)⁻¹ * GeneralLinearGroup.map (algebraMap R K) l *
      GeneralLinearGroup.diagonal (fun i ↦ π ^ lam i) ∈ integralGL R K (Fin n) := by
  have hent (a b : Fin n) : ∃ r : R, algebraMap R K r =
      (((GeneralLinearGroup.diagonal fun i ↦ π ^ lam i)⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) l *
          GeneralLinearGroup.diagonal (fun i ↦ π ^ lam i) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) a b := by
    rw [diagGL_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
    rcases le_total (lam b) (lam a) with h | h
    · obtain ⟨c, hc⟩ := hl a b h
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
      refine ⟨c, ?_⟩
      rw [hc, hd, Int.toNat_natCast, map_mul, map_pow, hπ,
        show lam a = lam b + d by omega, _root_.zpow_add, zpow_natCast]
      simp
      field_simp
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
      refine ⟨ϖ ^ d * (l : Matrix (Fin n) (Fin n) R) a b, ?_⟩
      rw [map_mul, map_pow, hπ, show lam b = lam a + d by omega, _root_.zpow_add, zpow_natCast]
      simp
      field_simp
  choose A hA using hent
  exact inv_mul_map_mul_mem_integralGL_of_map_eq (IsFractionRing.injective R K)
    (A := Matrix.of A) (by ext a b; exact hA a b)

/-- If `N` is large, then `ϖ ^ (λ_a - λ_b)` divides the entry `g_{ab}` of every matrix `g` which is
congruent to `1` modulo `ϖ ^ (N + 1)`, whenever `λ_b ≤ λ_a`. -/
private theorem exists_forall_pow_dvd_of_mem_ker (hϖ : Irreducible ϖ) (lam : Fin n → ℤ) :
    ∃ N : ℕ, ∀ g ∈ (GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (maximalIdeal R ^ (N + 1)))).ker, ∀ a b, lam b ≤ lam a →
        ϖ ^ (lam a - lam b).toNat ∣ (g : Matrix (Fin n) (Fin n) R) a b := by
  refine ⟨univ.sup fun e : Fin n × Fin n ↦ (lam e.1 - lam e.2).toNat, fun g hg a b _ ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hne
  · simp
  have h := GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hg hne
  rw [← hϖ.span_pow_eq_maximalIdeal_pow, Ideal.mem_span_singleton] at h
  exact (pow_dvd_pow _ ((le_sup (f := fun e : Fin n × Fin n ↦ (lam e.1 - lam e.2).toNat)
    (mem_univ (a, b))).trans (Nat.le_succ _))).trans h

/-- Let `GL_n(R)` act transitively on a finite set `X`, and let a point `x₀` be fixed by a principal
congruence subgroup. This subgroup is normal, so it acts trivially on `X`, and the permutations of
`X` which come from the pro-`p` Iwahori subgroup form a `p`-group, where `p` is the characteristic of the residue field. So the order of this group is not zero in a field in which
the number of elements of the residue field is not zero. -/
private theorem natCast_card_map_toPermHom_ne_zero [Field V]
    (hq : (Nat.card (ResidueField R) : V) ≠ 0) {X : Type*} [Finite X] [MulAction (GL (Fin n) R) X]
    [MulAction.IsPretransitive (GL (Fin n) R) X] {x₀ : X} {N : ℕ}
    (hN : ∀ g ∈ (GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (maximalIdeal R ^ (N + 1)))).ker, g • x₀ = x₀) :
    (Nat.card ((iwahoriOne (Fin n) R).map (MulAction.toPermHom _ X)) : V) ≠ 0 := by
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero fun h ↦ hq (by simp [h])
  have := Fintype.ofFinite (ResidueField R)
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField R)
  obtain ⟨k, hprime, hk⟩ := FiniteField.card (ResidueField R) p
  have := Fact.mk hprime
  have hpR : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hrad : maximalIdeal R ≤ (maximalIdeal R ^ (N + 1)).radical :=
    fun a ha ↦ ⟨N + 1, Ideal.pow_mem_pow ha _⟩
  have hpV : (p : V) ≠ 0 := fun h ↦ hq (by
    rw [Nat.card_eq_fintype_card, hk, Nat.cast_pow, h, zero_pow k.ne_zero])
  have hpg : IsPGroup p ((iwahoriOne (Fin n) R).map (MulAction.toPermHom _ X)) := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨e, he⟩ := isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup
      (I := maximalIdeal R) (J := maximalIdeal R ^ (N + 1)) hrad (hrad hpR)
      ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    refine ⟨e, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
    have hker : g ^ p ^ e ∈ (GeneralLinearGroup.map (n := Fin n)
        (Ideal.Quotient.mk (maximalIdeal R ^ (N + 1)))).ker := by
      simpa [MonoidHom.mem_ker, Subtype.ext_iff] using he
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) R) x₀ x
    have key := hN _ ((MonoidHom.normal_ker _).conj_mem _ hker h⁻¹)
    rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at key
    rw [Subgroup.coe_pow, ← map_pow]
    exact key
  obtain ⟨e, he⟩ := hpg.exists_card_eq
  rw [he, Nat.cast_pow]
  exact pow_ne_zero _ hpV

/-- If `Ψ` satisfies the rank one relation for `i ⋖ j`, and `f` is given by `Ψ` on a finite
`GL_n(R)`-set, then the translate of `f` by the permutation matrix of the transposition of `i` and
`j` has the same sums over the pro-`p` Iwahori subgroup as `f`. -/
private theorem actionSum_comp_swap_smul [Field V] (hq : (Nat.card (ResidueField R) : V) ≠ 0)
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup (Fin n) K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K (Fin n), Ψ (g * κ) = Ψ g) {i j : Fin n} (hij : i ⋖ j)
    (hrel : ∀ (μ : Fin n → ℤ) (d : ℕ), μ i = μ j + d →
      ∑ k ∈ range d, (Nat.card (ResidueField R) : V)⁻¹ ^ k *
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
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero fun h ↦ hq (by simp [h])
  have hlt := hij.1
  choose M hM using fun y : X ↦
    exists_forall_finsum_apply_swap_mul_eq hϖ hπ hN hK hij hrel (r y)
  have := Fintype.ofFinite (R ⧸ maximalIdeal R ^ univ.sup M)
  refine Subgroup.actionSum_comp_smul_of_sum_eq _ (isRegular_natCast.1 (.of_ne_zero ?_))
    (u := fun e : R ⧸ maximalIdeal R ^ univ.sup M ↦ transvectionUnit hlt.ne e.out)
    (v := fun e ↦ transvectionUnit hlt.ne' (ϖ * e.out)) (fun e ↦ ?_) (fun e ↦ ?_) (fun y ↦ ?_) x
  · rw [← Nat.card_eq_fintype_card, IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
      Nat.cast_pow]
    exact pow_ne_zero _ hq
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
  refine (Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset (integralGL R K (Fin n)) ℕ
    D).isHeckeFunction.finite_support.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, ← Function.mem_support,
    Subgroup.HeckeFunctionAlgebra.support_indicatorDoubleCoset, ← hX, QuotientGroup.out_eq']
  exact hx

/-- Let `Ψ` have values in a field in which the number of elements of the residue field of `R` is
not zero. Suppose that `Ψ` is left invariant under the upper unitriangular matrices and right
invariant under `GL_n(R)`, and that its values at the matrices `ϖ ^ μ` satisfy the rank one relation
`hrel` for all pairs of consecutive indices. For a decreasing `λ`, the sum of `Ψ` over the finite
set `X` of left cosets of `GL_n(R)` in `GL_n(R) ϖ ^ λ GL_n(R)` is `|X| Ψ (ϖ ^ λ)`. -/
theorem finsum_mem_apply_out_eq_card_nsmul [Field V] (hq : (Nat.card (ResidueField R) : V) ≠ 0)
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup (Fin n) K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K (Fin n), Ψ (g * κ) = Ψ g)
    (hrel : ∀ i j : Fin n, i ⋖ j → ∀ (μ : Fin n → ℤ) (d : ℕ), μ i = μ j + d →
      ∑ k ∈ range d, (Nat.card (ResidueField R) : V)⁻¹ ^ k *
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
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero fun h ↦ hq (by simp [h])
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
  have hfix (l : GL (Fin n) R) (hl : ∀ a b, lam b ≤ lam a →
      ϖ ^ (lam a - lam b).toNat ∣ (l : Matrix (Fin n) (Fin n) R) a b) : l • y₀ = y₀ := by
    refine Subtype.ext ?_
    rw [MulAction.orbit.coe_smul, hsmul, eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact diagonal_inv_mul_map_mul_diagonal_mem hπ hl
  have hlow (l : GL (Fin n) R) (hl : (l : Matrix (Fin n) (Fin n) R).IsLowerTriangular) :
      l • y₀ = y₀ := hfix l (pow_dvd_of_isLowerTriangular hlam hl)
  obtain ⟨N, hker⟩ := exists_forall_pow_dvd_of_mem_ker (R := R) hϖ lam
  have hcard := natCast_card_map_toPermHom_ne_zero hq fun g hg ↦ hfix g (hker g hg)
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← hmk D]
  refine (iwahoriOne (Fin n) R).sum_eq_card_nsmul_of_actionSum_eq (f := f) (x₀ := y₀)
    (isRegular_natCast.1 (.of_ne_zero hcard)) (fun x ↦ ?_) fun g hg ↦ ?_
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) R) y₀ x
    exact actionSum_smul_eq hfu (fun i j hij ↦
      actionSum_comp_swap_smul hq hϖ hπ hN hK hij (hrel i j hij) hf) hlow g
  · -- `g` is the product of an upper unitriangular and a lower triangular matrix
    obtain ⟨u, hu, hl⟩ := exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
      (ringJacobson_eq_maximalIdeal R).ge (iwahoriOne_le_iwahori hg)
    rw [← mul_inv_cancel_left u g, mul_smul, hlow _ hl, hfu u hu]

end Integral

end HeckeRing.GLn
