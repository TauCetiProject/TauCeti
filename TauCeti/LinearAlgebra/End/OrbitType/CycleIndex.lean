/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Algebra.Rat
public import TauCeti.LinearAlgebra.End.Centralizer.Count
public import TauCeti.LinearAlgebra.End.OrbitType.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.QCalculus.Series
import Mathlib.Data.FunLike.Fintype
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.SpecialFunctions.QPochhammer.PowerSeries
import TauCeti.LinearAlgebra.End.Centralizer.HallIdentity
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly
import TauCeti.LinearAlgebra.End.OrbitType.Realization
import TauCeti.RingTheory.Polynomial.Monic.CycleIndex
import TauCeti.RingTheory.Polynomial.Monic.QPochhammer

/-!
# The cycle index of the matrix algebra over a finite field

The orbit type of an endomorphism `g` of a finite-dimensional vector space `V` over a field `K`
assigns a partition `Φ f` to each monic irreducible polynomial `f` over `K`, and it determines `g`
up to conjugation. Given weights `t f μ`, for `f` monic irreducible and `μ` a partition, the
monomial of `g` is the product `∏ f, t f (Φ f)`. The cycle index of `V` is the sum of the monomials
of all endomorphisms of `V`, divided by the order of `GL(V)`. For a finite field `K` it records how
many endomorphisms there are of each orbit type, as the cycle index of the symmetric group records
how many permutations there are of each cycle type.

Kung's cycle index theorem (`Module.End.hasProd_cycleIndex`) is about a finite field `K` and weights
that are `1` at the empty partition, `t f ∅ = 1` for all `f`. It says that the generating function
of the cycle indices `Zₙ` of the spaces `Kⁿ` is a product over the monic irreducible polynomials:

`∑ n, Zₙ * X ^ n = ∏ f, ∑ μ, t f μ / c_f(μ) * X ^ (|μ| * deg f)`,

where `c_f(μ)` is the number of automorphisms of the `K[X]`-module `⨁ m ∈ μ, K[X] ⧸ (f ^ m)`
(`TauCeti.Polynomial.MonicIrreducible.centralizerCount`). Choosing the weights gives generating
functions for the numbers of matrices of many kinds, such as the invertible, nilpotent, semisimple
or diagonalizable ones.

## Main definitions

* `Module.End.cycleMonomial`: the product of the weights of the orbit type of an endomorphism.
* `Module.End.cycleIndex`: the cycle index of a vector space.
* `Module.End.universalCycleIndex`: the cycle index with independent variables as weights.

## Main results

* `Module.End.natCard_orbitType_mul_finprod_centralizerCount`: the number of endomorphisms with
  the same orbit type `Φ` as a given one, multiplied by `∏ f, c_f(Φ f)`, is the order of `GL(V)`.
* `Module.End.cycleIndex_eq_smul_finsum_matrix`: the cycle index as a sum over matrices.
* `Module.End.cycleIndex_eq_finsum_partition`: the class form of the cycle index, a sum over the
  orbit types.
* `Module.End.hasProd_cycleIndex`: the cycle index theorem.
* `Module.End.aeval_universalCycleIndex`: every cycle index whose weights are `1` at the empty
  partition is a specialization of the universal one.
* `Module.End.hasProd_cycleIndex_pow`: the cycle index theorem for weights `t f μ = t_f ^ |μ|`
  that depend only on the size of the partition, a product of `q`-Pochhammer series.
* `Module.End.hasProd_tprod_cycleIndex_pow`: the same as a double product
  `∏ f, ∏_{r ≥ 1} (1 - q ^ (-r deg f) t_f X ^ deg f)⁻¹`, over a normed field.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, Theorem 1.10.4 and Corollary 1.10.10.
* J. P. S. Kung, *The cycle structure of a linear transformation over a finite field*, Linear
  Algebra Appl. 36 (1981), 141–155.
* J. Fulman, *Random matrix theory over finite fields*, Bull. Amer. Math. Soc. 39 (2002), 51–85,
  §2.1.
* The theorem is formalized as `hasProd_matrixCycleIndicator` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open TauCeti.Polynomial PowerSeries.WithPiTopology

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### The monomial of an endomorphism -/

section CycleMonomial

variable {M : Type*} [CommMonoid M]

/-- The **cycle monomial** of an endomorphism `g`, for weights `t f μ` indexed by the monic
irreducible polynomials `f` and the partitions `μ`: the product of the `t f (Φ f)`, where `Φ` is the
orbit type of `g`. -/
noncomputable def cycleMonomial (g : End K V)
    (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → M) : M :=
  ∏ᶠ f, t f (orbitType g f)

/-- The defining formula of `Module.End.cycleMonomial`. -/
theorem cycleMonomial_def (g : End K V) (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → M) :
    g.cycleMonomial t = ∏ᶠ f, t f (orbitType g f) :=
  (rfl)

/-- Conjugate endomorphisms have the same cycle monomial. -/
@[simp]
theorem cycleMonomial_conj {W : Type*} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (g : End K V)
    (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → M) :
    cycleMonomial (e.conj g) t = g.cycleMonomial t := by
  simp only [cycleMonomial_def, orbitType_conj]

/-- With all weights equal to `1` the cycle monomials are `1`. -/
@[simp]
theorem cycleMonomial_one (g : End K V) :
    g.cycleMonomial (fun _ _ ↦ 1 : MonicIrreducible K → (Σ m : ℕ, m.Partition) → M) = 1 :=
  finprod_one

/-- If the weights are `1` at the empty partition, then a homomorphism maps a cycle monomial to the
cycle monomial for the images of the weights. -/
theorem map_cycleMonomial [FiniteDimensional K V] {N F : Type*} [CommMonoid N] [FunLike F M N]
    [MonoidHomClass F M N] (φ : F) (g : End K V)
    {t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → M} (ht : ∀ f μ, μ.1 = 0 → t f μ = 1) :
    φ (g.cycleMonomial t) = g.cycleMonomial fun f μ ↦ φ (t f μ) :=
  map_finprod φ (g.hasFiniteMulSupport_orbitType ht)

end CycleMonomial

/-! ### The number of endomorphisms of an orbit type -/

open MulAction in
/-- **The number of endomorphisms of a given orbit type.** The endomorphisms of `V` with the same
orbit type `Φ` as `g` form a conjugacy class, and their number, multiplied by `∏ f, c_f(Φ f)`, is
the order of `GL(V)`. -/
theorem natCard_orbitType_mul_finprod_centralizerCount [FiniteDimensional K V] (g : End K V) :
    Nat.card {h : End K V // orbitType h = orbitType g} *
        ∏ᶠ f : MonicIrreducible K, f.centralizerCount (orbitType g f) =
      Nat.card (LinearMap.GeneralLinearGroup K V) := by
  obtain ⟨e⟩ := g.nonempty_linearEquiv_directSum_orbitType
  rw [← natCard_orbit_conjAct_mul_finprod g e]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun h ↦ ?_)
  rw [← orbitRel_apply, AEval'.orbitRel_iff_nonempty_linearEquiv, AEval'.nonempty_linearEquiv_iff,
    orbitType_eq_orbitType_iff]

/-! ### The cycle index -/

section CycleIndex

variable {A : Type*} [CommSemiring A] [Algebra ℚ A]

variable (K V) in
/-- The **cycle index** of a vector space `V` over `K`, for weights `t f μ` in a commutative
`ℚ`-algebra: the sum of the cycle monomials of the endomorphisms of `V`, divided by the order of
`GL(V)`. It is meant for finite `V`. For `V = Kⁿ` it is a sum over the `n × n` matrices
(`Module.End.cycleIndex_eq_smul_finsum_matrix`). -/
noncomputable def cycleIndex (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) : A :=
  (Nat.card (LinearMap.GeneralLinearGroup K V) : ℚ)⁻¹ • ∑ᶠ g : End K V, g.cycleMonomial t

variable (K V) in
/-- The defining formula of `Module.End.cycleIndex`. -/
theorem cycleIndex_def (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) :
    cycleIndex K V t =
      (Nat.card (LinearMap.GeneralLinearGroup K V) : ℚ)⁻¹ • ∑ᶠ g : End K V, g.cycleMonomial t :=
  (rfl)

/-- Isomorphic vector spaces have the same cycle index: it depends only on the dimension. -/
theorem cycleIndex_congr {W : Type*} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W)
    (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) :
    cycleIndex K V t = cycleIndex K W t := by
  rw [cycleIndex_def, cycleIndex_def,
    Nat.card_congr (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toEquiv,
    ← finsum_comp_equiv e.conj.toEquiv]
  simp

/-- **The cycle index as a sum over matrices.** The cycle index of `Kⁿ` is the sum over the square
matrices `M` of the cycle monomials of `M`, divided by the order of the general linear group. -/
theorem cycleIndex_eq_smul_finsum_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) :
    cycleIndex K (n → K) t = (Nat.card (Matrix.GeneralLinearGroup n K) : ℚ)⁻¹ •
      ∑ᶠ M : Matrix n n K, cycleMonomial (Matrix.toLin' M) t := by
  rw [cycleIndex_def, Nat.card_congr Matrix.GeneralLinearGroup.toLin.toEquiv,
    ← finsum_comp_equiv Matrix.toLin'.toEquiv]
  simp only [LinearEquiv.coe_toEquiv]

variable (K V) in
/-- With all weights equal to `1` the cycle index is the number of endomorphisms divided by the
number of automorphisms. -/
theorem cycleIndex_one :
    cycleIndex K V (fun _ _ ↦ 1 : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) =
      algebraMap ℚ A (Nat.card (End K V) / Nat.card (LinearMap.GeneralLinearGroup K V)) := by
  simp only [cycleIndex_def, cycleMonomial_one]
  rw [TauCeti.finsum_const, Algebra.algebraMap_eq_smul_one, div_eq_inv_mul, mul_smul,
    Nat.cast_smul_eq_nsmul]

variable (K) in
/-- The universal weights: independent variables `X (f, μ)`, for the monic irreducible polynomials
`f` and the nonempty partitions `μ`, and `1` for the empty partition. -/
noncomputable def universalCycleWeight (f : MonicIrreducible K) (μ : Σ m : ℕ, m.Partition) :
    MvPolynomial (MonicIrreducible K × {μ : Σ m : ℕ, m.Partition // μ.1 ≠ 0}) ℚ :=
  if h : μ.1 = 0 then 1 else .X (f, ⟨μ, h⟩)

/-- The universal weight of the empty partition is `1`. -/
@[simp]
theorem universalCycleWeight_of_eq_zero (f : MonicIrreducible K) {μ : Σ m : ℕ, m.Partition}
    (hμ : μ.1 = 0) : universalCycleWeight K f μ = 1 :=
  dite_eq_left hμ

/-- The universal weight of a nonempty partition is a variable. -/
@[simp]
theorem universalCycleWeight_of_ne_zero (f : MonicIrreducible K) {μ : Σ m : ℕ, m.Partition}
    (hμ : μ.1 ≠ 0) : universalCycleWeight K f μ = .X (f, ⟨μ, hμ⟩) :=
  dite_eq_right hμ

variable (K V) in
/-- The **universal cycle index** of a vector space `V`: the cycle index whose weights are
independent variables `X (f, μ)`, for `f` monic irreducible and `μ` a nonempty partition. It is a
polynomial with rational coefficients. -/
noncomputable def universalCycleIndex :
    MvPolynomial (MonicIrreducible K × {μ : Σ m : ℕ, m.Partition // μ.1 ≠ 0}) ℚ :=
  cycleIndex K V (universalCycleWeight K)

variable (K V) in
/-- The defining formula of `Module.End.universalCycleIndex`. -/
theorem universalCycleIndex_def :
    universalCycleIndex K V = cycleIndex K V (universalCycleWeight K) :=
  (rfl)

/-! ### The cycle index theorem -/

variable [Finite K] [FiniteDimensional K V]

/-- If the weights are `1` at the empty partition, then an algebra homomorphism maps a cycle index
to the cycle index for the images of the weights. -/
theorem map_cycleIndex {B F : Type*} [CommSemiring B] [Algebra ℚ B] [FunLike F A B]
    [AlgHomClass F ℚ A B] (φ : F) {t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A}
    (ht : ∀ f μ, μ.1 = 0 → t f μ = 1) :
    φ (cycleIndex K V t) = cycleIndex K V fun f μ ↦ φ (t f μ) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (End K V) := FunLike.finite _
  rw [cycleIndex_def, cycleIndex_def, map_smul, map_finsum φ (Set.toFinite _)]
  simp_rw [map_cycleMonomial φ _ ht]

/-- The number of endomorphisms of the orbit type of `g`, divided by the order of `GL(V)`. -/
private theorem natCard_orbitType_mul_inv_natCard_eq_inv_finprod (g : End K V) :
    (Nat.card {h : End K V // orbitType h = orbitType g} : ℚ) *
        (Nat.card (LinearMap.GeneralLinearGroup K V) : ℚ)⁻¹ =
      (∏ᶠ f : MonicIrreducible K, (f.centralizerCount (orbitType g f) : ℚ))⁻¹ := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (End K V) := FunLike.finite _
  have hGL := Nat.card_pos (α := LinearMap.GeneralLinearGroup K V)
  rw [← g.natCard_orbitType_mul_finprod_centralizerCount] at hGL ⊢
  have h : (Nat.card {h : End K V // orbitType h = orbitType g} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hGL).ne'
  rw [Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ h, Nat.cast_finprod']

/-- **The class form of the cycle index.** The endomorphisms of an orbit type `Φ` contribute
`∏ f, t f (Φ f) / c_f(Φ f)`, and the orbit types of the endomorphisms of `V` are the functions `Φ`
from the monic irreducible polynomials to partitions, nonempty at finitely many `f`, with
`∑ f, |Φ f| * deg f = dim V`. -/
theorem cycleIndex_eq_finsum_partition (t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) :
    cycleIndex K V t =
      ∑ᶠ Φ ∈ {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition |
          {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = finrank K V},
        (∏ᶠ f : MonicIrreducible K, (f.centralizerCount (Φ f) : ℚ))⁻¹ • ∏ᶠ f, t f (Φ f) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (End K V) := FunLike.finite _
  classical
  rw [cycleIndex_def, smul_finsum' _ (Set.toFinite _),
    ← TauCeti.finsum_fiberwise orbitType _ (Set.toFinite _)]
  refine finsum_congr fun Φ ↦ ?_
  have hΦ : (∃ g : End K V, orbitType g = Φ) ↔ Φ ∈ {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition |
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = finrank K V} := by
    simp only [Set.mem_ofPred_eq, exists_orbitType_eq_iff, mul_comm]
  by_cases h : ∃ g : End K V, orbitType g = Φ
  · -- All endomorphisms of orbit type `Φ` have the same monomial, so only their number matters.
    rw [finsum_eq_if, ite_eq_left (hΦ.1 h)]
    obtain ⟨g, rfl⟩ := h
    rw [finsum_congr fun h : {h : End K V // orbitType h = orbitType g} ↦ by
        rw [cycleMonomial_def, h.property], TauCeti.finsum_const, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, natCard_orbitType_mul_inv_natCard_eq_inv_finprod]
  · rw [finsum_eq_if, ite_eq_right (hΦ.not.1 h)]
    have : IsEmpty {g : End K V // orbitType g = Φ} := ⟨fun g ↦ h ⟨g, g.property⟩⟩
    exact finsum_of_isEmpty _

/-- **The cycle index theorem** (Kung). Let `K` be a finite field, and let the weights `t f μ` in a
commutative `ℚ`-algebra be `1` at the empty partition. The generating function in `n` of the cycle
indices of the spaces `Kⁿ` is the product, over the monic irreducible polynomials `f`, of the series
`∑ μ, t f μ / c_f(μ) * X ^ (|μ| * deg f)`, where `μ` runs over all partitions. The product converges
in the coefficientwise topology, for every topology on the algebra. -/
theorem hasProd_cycleIndex [TopologicalSpace A]
    {t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A} (ht : ∀ f μ, μ.1 = 0 → t f μ = 1) :
    HasProd
      (fun f : MonicIrreducible K ↦ PowerSeries.mk fun m ↦
        if f.val.natDegree ∣ m then
          ∑ μ : (m / f.val.natDegree).Partition, (f.centralizerCount ⟨_, μ⟩ : ℚ)⁻¹ • t f ⟨_, μ⟩
        else 0)
      (PowerSeries.mk fun n ↦ cycleIndex K (Fin n → K) t) := by
  simp only [cycleIndex_eq_finsum_partition, finrank_fin_fun]
  exact hasProd_monicIrreducible_mk_sum_partition_inv_smul
    (z := fun f μ ↦ (f.centralizerCount μ : ℚ))
    (fun f ⟨_, μ⟩ hμ ↦ by subst hμ; rw [f.centralizerCount_zero, Nat.cast_one]) ht

/-- **Specialization of the universal cycle index.** The cycle index for weights `t f μ` that are
`1` at the empty partition is the value of the universal cycle index at `X (f, μ) = t f μ`. -/
theorem aeval_universalCycleIndex {t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A}
    (ht : ∀ f μ, μ.1 = 0 → t f μ = 1) :
    MvPolynomial.aeval (fun x : MonicIrreducible K × {μ : Σ m : ℕ, m.Partition // μ.1 ≠ 0} ↦
      t x.1 x.2) (universalCycleIndex K V) = cycleIndex K V t := by
  rw [universalCycleIndex_def, map_cycleIndex _ fun f _ ↦ universalCycleWeight_of_eq_zero f]
  congr 1
  funext f μ
  by_cases hμ : μ.1 = 0
  · rw [universalCycleWeight_of_eq_zero f hμ, map_one, ht f μ hμ]
  · rw [universalCycleWeight_of_ne_zero f hμ, MvPolynomial.aeval_X]

/-- **The cycle index theorem for the universal cycle index**, an identity of polynomials in the
variables `X (f, μ)` in each degree. It holds for every topology on the polynomial ring. -/
theorem hasProd_universalCycleIndex [TopologicalSpace
    (MvPolynomial (MonicIrreducible K × {μ : Σ m : ℕ, m.Partition // μ.1 ≠ 0}) ℚ)] :
    HasProd
      (fun f : MonicIrreducible K ↦ PowerSeries.mk fun m ↦
        if f.val.natDegree ∣ m then
          ∑ μ : (m / f.val.natDegree).Partition,
            (f.centralizerCount ⟨_, μ⟩ : ℚ)⁻¹ • universalCycleWeight K f ⟨_, μ⟩
        else 0)
      (PowerSeries.mk fun n ↦ universalCycleIndex K (Fin n → K)) :=
  hasProd_cycleIndex fun f _ ↦ universalCycleWeight_of_eq_zero f

end CycleIndex

/-! ### Weights that depend only on the size of the partition -/

section Size

variable {A : Type*} [CommRing A] [Algebra ℚ A] [Finite K]

/-- **The cycle index for weights that depend only on the size of the partition** (Stanley,
Corollary 1.10.10). Let `K` be a finite field with `q` elements, and choose an element `t f` of a
commutative `ℚ`-algebra for each monic irreducible polynomial `f`. For the weights
`t f μ = t f ^ |μ|`, the generating function of the cycle indices of the spaces `Kⁿ` is the product,
over the monic irreducible polynomials `f` of degree `d`, of the series `U_u(u t_f Xᵈ)` with
`u = q ^ (-d)`, where `U_u = ∑ₖ Xᵏ / (u; u)ₖ` is the formal reciprocal `u`-Pochhammer series. The
product converges coefficientwise, for every topology on the algebra.

`TauCeti.hasProd_mk_finsum_finprod_pow_multiplicity_charpoly` states the same product with the
matrices weighted by `∏_f t_f ^ v_f(χ_M)`, where `v_f(χ_M)` is the multiplicity of `f` in the
characteristic polynomial; this theorem is phrased with the orbit-type `cycleIndex`. -/
theorem hasProd_cycleIndex_pow [TopologicalSpace A] (t : MonicIrreducible K → A) :
    HasProd
      (fun f : MonicIrreducible K ↦ PowerSeries.expand f.val.natDegree
        f.property.2.natDegree_pos.ne'
        (PowerSeries.rescale (algebraMap ℚ A ((Nat.card K : ℚ) ^ f.val.natDegree)⁻¹ * t f)
          (TauCeti.qPochhammerInvSeries (algebraMap ℚ A ((Nat.card K : ℚ) ^ f.val.natDegree)⁻¹))))
      (PowerSeries.mk fun n ↦ cycleIndex K (Fin n → K) fun f μ ↦ t f ^ μ.1) := by
  convert hasProd_cycleIndex (t := fun f μ ↦ t f ^ μ.1) (fun f μ hμ ↦ by rw [hμ, pow_zero])
    using 1
  funext f
  -- The factor of `f` is `∑ₖ (∑_{μ ⊢ k} 1 / c_f(μ)) t_f ^ k X ^ (d k)`, and the inner sum is
  -- `uᵏ / (u; u)ₖ`.
  have hu := TauCeti.isUnit_one_sub_inv_natCard_pow_pow K (K := ℚ) f.property.2.natDegree_pos.ne'
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand]
  split_ifs
  · dsimp only
    rw [← TauCeti.map_qPochhammerInvSeries _ hu, ← Finset.sum_smul,
      f.sum_inv_centralizerCount_eq_qPochhammer]
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, TauCeti.coeff_qPochhammerInvSeries,
      Ring.inverse_eq_inv', Algebra.smul_def, div_eq_mul_inv, map_mul, map_pow, mul_pow]
    ring
  · rfl

/-- **The cycle index for weights that depend only on the size of the partition, as a double
product** (Stanley, Corollary 1.10.10). Let `K` be a finite field with `q` elements, `𝕜` a normed
field of characteristic zero with `‖q⁻¹‖ < 1`, such as `ℝ`, and `t f ∈ 𝕜` for each monic
irreducible polynomial `f`. For the weights `t f μ = t f ^ |μ|`, the generating function of the
cycle indices of the spaces `Kⁿ` is `∏ f, ∏_{r ≥ 1} (1 - q ^ (-r d) t_f Xᵈ)⁻¹`, where `d` is the
degree of `f`; the outer product converges coefficientwise. The inner factors are indexed by
`r - 1`. The statement records only the outer product: each inner `∏'` converges coefficientwise to
`U_u(u t_f Xᵈ)` by `TauCeti.hasProd_inv_one_sub_pow_mul_C_mul_X_pow`. -/
theorem hasProd_tprod_cycleIndex_pow {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    (hq : ‖(Nat.card K : 𝕜)⁻¹‖ < 1) (t : MonicIrreducible K → 𝕜) :
    HasProd
      (fun f : MonicIrreducible K ↦ ∏' r : ℕ, (1 - PowerSeries.C
        (((Nat.card K : 𝕜) ^ f.val.natDegree)⁻¹ ^ (r + 1) * t f) *
          PowerSeries.X ^ f.val.natDegree : PowerSeries 𝕜)⁻¹)
      (PowerSeries.mk fun n ↦ cycleIndex K (Fin n → K) fun f μ ↦ t f ^ μ.1) := by
  convert hasProd_cycleIndex_pow t using 1
  funext f
  have hu : ‖((Nat.card K : 𝕜) ^ f.val.natDegree)⁻¹‖ < 1 := by
    rw [← inv_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq f.property.2.natDegree_pos.ne'
  rw [(TauCeti.hasProd_inv_one_sub_pow_mul_C_mul_X_pow hu (t f)
    f.property.2.natDegree_pos.ne').tprod_eq]
  simp only [map_inv₀, map_pow, map_natCast]

end Size

end Module.End
