/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Macdonald.RankOne
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.GroupTheory.GroupAction.SubgroupSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Adjacent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Spherical averages of functions invariant under unitriangular matrices

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and a residue field
with `q` elements. Let `Ψ` be a function on `GL_n(K)`, with values in a field of characteristic
zero, which is left invariant under the upper unitriangular matrices `N(K)` and right invariant
under `GL_n(R)`, so that it is determined by its values at the matrices `ϖ ^ μ`. Suppose that for
every pair of consecutive indices `i < j` and every `μ` with `μ_i - μ_j = d ≥ 0` these values
satisfy the *rank one relation*

`∑_{k < d} q ^ (-k) (Ψ (ϖ ^ (μ + (k + 1) α)) - Ψ (ϖ ^ (μ + k α))) = 0`, where `α = e_j - e_i`.

Then for a decreasing `λ` the average of `Ψ` over the double coset `GL_n(R) ϖ ^ λ GL_n(R)` is its
value `Ψ (ϖ ^ λ)` (`HeckeRing.GLn.finsum_mem_apply_out_eq_card_nsmul`).

In the proof `Ψ` is first averaged over the Iwahori subgroup `I`. By the relation, which is used in
the form of `HeckeRing.GLn.exists_forall_sum_apply_swap_mul_eq`, the averages do not change under
the permutation matrices of the transpositions of consecutive indices. These matrices generate
`GL_n(R)` together with `I`, so the average over `I` is already the average over `GL_n(R)`. Since
`λ` is decreasing, `Ψ` is constant on `I ϖ ^ λ`, by the factorization of the elements of `I` into an
upper unitriangular and a lower triangular matrix.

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

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ} {Ψ : GL (Fin n) K → V}

/-- For antitone `λ` the Iwahori subgroup moves `ϖ ^ λ` inside `N(R) ϖ ^ λ GL_n(R)`. -/
private theorem apply_map_iwahori_mul_diagonal (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup (Fin n) K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K (Fin n), Ψ (g * κ) = Ψ g) {lam : Fin n → ℤ}
    (hlam : Antitone lam) {g : GL (Fin n) R} (hg : g ∈ iwahori (Fin n) R) :
    Ψ (GeneralLinearGroup.map (algebraMap R K) g *
        GeneralLinearGroup.diagonal fun l ↦ π ^ lam l) =
      Ψ (GeneralLinearGroup.diagonal fun l ↦ π ^ lam l) := by
  obtain ⟨u, hu, hl⟩ := exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
    (ringJacobson_eq_maximalIdeal R).ge hg
  set l := u⁻¹ * g with hldef
  have hu' : GeneralLinearGroup.map (algebraMap R K) u ∈ upperUnitriangularGroup (Fin n) K :=
    UpperUnitriangularGroup.coe_map (algebraMap R K) ⟨u, hu⟩ ▸ Subtype.property _
  set D : GL (Fin n) K := GeneralLinearGroup.diagonal fun l ↦ π ^ lam l
  have hκ : D⁻¹ * GeneralLinearGroup.map (algebraMap R K) l * D ∈ integralGL R K (Fin n) := by
    let A : Matrix (Fin n) (Fin n) R := fun a b ↦
      ϖ ^ (lam b - lam a).toNat * (l : Matrix (Fin n) (Fin n) R) a b
    refine inv_mul_map_mul_mem_integralGL_of_map_eq (IsFractionRing.injective R K) (A := A) ?_
    ext a b
    have hent : ((D⁻¹ * GeneralLinearGroup.map (algebraMap R K) l * D : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) a b = ((π ^ (lam b - lam a) : Kˣ) : K) *
          algebraMap R K ((l : Matrix (Fin n) (Fin n) R) a b) := by
      rw [diagGL_inv_mul_mul_apply, GeneralLinearGroup.map_apply, _root_.zpow_sub,
        Units.val_mul (π ^ lam b), mul_right_comm, mul_comm ((π ^ lam b : Kˣ) : K)]
    rw [hent, Matrix.map_apply, map_mul]
    rcases le_or_gt b a with hab | hab
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (hlam hab))
      simp [hd, hπ]
    · have : (l : Matrix (Fin n) (Fin n) R) a b = 0 := hl hab
      simp [this]
  rw [show g = u * l by rw [hldef, mul_inv_cancel_left], map_mul, mul_assoc, hN _ hu',
    show GeneralLinearGroup.map (algebraMap R K) l * D =
      D * (D⁻¹ * GeneralLinearGroup.map (algebraMap R K) l * D) by group, hK _ _ hκ]

/-- The step at an adjacent pair `i ⋖ j`: if `f` is given by `Ψ` on a finite `GL_n(R)`-set, then
the sum of `f` over an orbit of the Iwahori subgroup does not change when the orbit is moved by the
permutation matrix of the transposition of `i` and `j`. -/
private theorem actionSum_swap_smul [Finite (ResidueField R)] [Field V] [CharZero V]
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
    (iwahori (Fin n) R).actionSum f (permutationGL (k := R) (Equiv.swap i j) • x) =
      (iwahori (Fin n) R).actionSum f x := by
  have := Fintype.ofFinite X
  -- the parahoric subgroup with the single block `{i, j}` contains the Iwahori subgroup and `s`
  have hanti : Antitone (OrderDual.toDual ∘ Function.update id j i) := fun a b hab ↦ by
    have h₁ := hij.1
    have h₂ := hij.2 (c := a)
    simp only [Function.comp_apply, OrderDual.toDual_le_toDual, Function.update_apply, id]
    grind
  have hs : permutationGL (Equiv.swap i j) ∈
      parahoricSubgroup (OrderDual.toDual ∘ Function.update id j i) (maximalIdeal R) :=
    leviSubgroup_le_parahoricSubgroup _ _ <| permutationGL_mem_leviSubgroup fun a ↦
      Equiv.apply_swap_eq_self (by simp [Function.update_apply]) a
  refine Subgroup.actionSum_smul_of_le
    (hanti.upperTriangularCongruenceSubgroup_le_parahoricSubgroup _) (fun p hp x ↦ ?_) hs x
  by_cases hpI : p ∈ iwahori (Fin n) R
  · exact Subgroup.actionSum_comp_smul _ f hpI x
  obtain ⟨c, κ, hκ, rfl⟩ := exists_eq_transvectionUnit_mul_permutationGL_swap_mul hij hp hpI
  have hlt := hij.1
  have hu (y : X) :
      f ((transvectionUnit hlt.ne c * permutationGL (Equiv.swap i j) * κ) • y) =
        f (permutationGL (k := R) (Equiv.swap i j) • κ • y) := by
    rw [← mul_smul, hf, hf, mul_assoc, map_mul, mul_assoc, map_transvectionUnit,
      hN _ (transvectionUnit_mem_upperUnitriangularGroup hlt _)]
  simp only [hu]
  rw [Subgroup.actionSum_comp_smul _ (fun y ↦ f (permutationGL (k := R) (Equiv.swap i j) • y)) hκ]
  choose M hM using fun y : X ↦
    exists_forall_sum_apply_swap_mul_eq hϖ hπ hN hK hij hrel (r y)
  have := Fintype.ofFinite (R ⧸ maximalIdeal R ^ univ.sup M)
  refine Subgroup.actionSum_comp_smul_of_sum_eq _
    (u := fun e : R ⧸ maximalIdeal R ^ univ.sup M ↦ transvectionUnit hlt.ne e.out)
    (v := fun e ↦ transvectionUnit hlt.ne' (ϖ * e.out)) (fun e ↦ ?_) (fun e ↦ ?_) (fun y ↦ ?_) x
  · exact (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl hlt)
  · exact (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2
      (.inr (Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hϖ.not_isUnit)))
  · simpa only [← mul_smul, hf, map_mul, map_transvectionUnit, map_permutationGL, mul_assoc]
      using hM y _ (le_sup (mem_univ y))

/-- Let `Ψ` have values in a field of characteristic zero, be left invariant under the upper
unitriangular matrices and right invariant under `GL_n(R)`, and suppose that its values at the
matrices `ϖ ^ μ` satisfy the rank one relation `hrel` for all pairs of consecutive indices. For a
decreasing `λ`, the sum of `Ψ` over the finite set `X` of left cosets of `GL_n(R)` in
`GL_n(R) ϖ ^ λ GL_n(R)` is `|X| Ψ (ϖ ^ λ)`. -/
theorem finsum_mem_apply_out_eq_card_nsmul [Finite (ResidueField R)] [Field V] [CharZero V]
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
    rw [hX, MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩
      exact ⟨a, by rw [hsmul, QuotientGroup.mk_mul_of_mem _ hb]⟩
    · rintro ⟨a, ha⟩
      rw [hsmul, QuotientGroup.eq] at ha
      exact ⟨_, ⟨a, rfl⟩, _, ha, by group⟩
  have hfin : X.Finite := by
    refine (Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset (integralGL R K (Fin n)) ℕ
      D).isHeckeFunction.finite_support.subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, ← Function.mem_support,
      Subgroup.HeckeFunctionAlgebra.support_indicatorDoubleCoset, ← hX, QuotientGroup.out_eq']
    exact hx
  subst hXorb
  have := hfin.fintype
  let f (x : MulAction.orbit (GL (Fin n) R) x₀) : V := Ψ x.val.out
  have hf (g : GL (Fin n) R) (x : MulAction.orbit (GL (Fin n) R) x₀) :
      f (g • x) = Ψ (GeneralLinearGroup.map (algebraMap R K) g * x.val.out) := by
    rw [← hmk, ← hsmul, QuotientGroup.out_eq', ← MulAction.orbit.coe_smul]
  have key := (iwahori (Fin n) R).sum_eq_card_nsmul_of_actionSum_smul (f := f)
    (closure_iwahori_union_permutationGL_swap_eq_top (R := R) n) ?_
    (x₀ := ⟨x₀, MulAction.mem_orbit_self x₀⟩) ?_
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← hmk D]
    exact key
  · rintro g (hg | ⟨i, j, hij, rfl⟩) x
    · exact Subgroup.actionSum_smul _ f hg x
    exact actionSum_swap_smul hϖ hπ hN hK hij (hrel i j hij) hf x
  · intro g hg
    exact (hmk _).trans ((apply_map_iwahori_mul_diagonal hπ hN hK hlam hg).trans (hmk D).symm)

end HeckeRing.GLn
