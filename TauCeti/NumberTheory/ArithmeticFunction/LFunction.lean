/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# Comparing formal Euler products coefficientwise

Mathlib's `ArithmeticFunction.eulerProduct f` is the formal product of a family of arithmetic
functions, and `ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo` and
`ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries` say that, at each coefficient, the finite
partial products are eventually equal to it. This file turns that eventual equality into
coefficientwise comparisons of Euler products, each obtained from the same comparison of the
factors.

* **Domination.** If every factor of `f` is bounded by the corresponding factor of a real family
  `g`, up to a completely multiplicative weight `w`, then the Euler product of `f` is bounded by
  the Euler product of `g`, up to the same weight. This bounds the coefficients of an
  `L`-function by those of a simpler one; with `w n = √n` it is how the Hasse bound on local
  factors gives the coefficient bound of the `L`-function of an elliptic curve.
* **Ring homomorphisms.** A ring homomorphism carrying every factor of `f` to the corresponding
  factor of `g` carries the Euler product of `f` to the Euler product of `g`.

The domination theorem takes eventual equality of partial products for both families. The mapping
theorem only needs it for the source family: the mapped partial products already stabilize.

## Main results

* `ArithmeticFunction.norm_prod_apply_le`, `ArithmeticFunction.norm_eulerProduct_apply_le`:
  domination of finite and of formal Euler products.
* `ArithmeticFunction.eulerProduct_eq_of_eventually_prod_eq`: identify a coefficientwise limit.
* `ArithmeticFunction.eulerProduct_comp_equiv`: reindex an Euler product along a bijection.
* `ArithmeticFunction.eulerProduct_one`: the Euler product of the constant family `1` is `1`.
* `RingHom.map_arithmeticFunction_eulerProduct_apply`: compatibility with a ring homomorphism.
-/

public section

open Filter

namespace ArithmeticFunction

variable {ι : Type*}

/-- A power-series arithmetic function vanishes away from powers of its base. -/
theorem ofPowerSeries_apply_eq_zero_of_not_exists_pow_eq {R : Type*} [CommSemiring R]
    {q n : ℕ} (hq : 1 < q) (f : PowerSeries R) (h : ¬ ∃ k, q ^ k = n) :
    ofPowerSeries q f n = 0 := by
  rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h, Pi.zero_apply]

section Norm

variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]

/-- **Domination of finite products.** If `‖f i n‖ ≤ w n * g i n` for every factor, where the
weight `w` is completely multiplicative and `g` has real coefficients, then the same bound holds
for the Dirichlet convolution of the factors over any finite set. -/
theorem norm_prod_apply_le {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction ℝ}
    {w : ℕ → ℝ} (hw₁ : w 1 = 1) (hw : ∀ m n, w (m * n) = w m * w n)
    (hfg : ∀ i n, ‖f i n‖ ≤ w n * g i n) (s : Finset ι) (n : ℕ) :
    ‖(∏ i ∈ s, f i) n‖ ≤ w n * (∏ i ∈ s, g i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
    split_ifs with hn
    · simp [hn, hw₁]
    · simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, hw]
    calc ‖f i x.1 * (∏ i ∈ s, f i) x.2‖
        ≤ ‖f i x.1‖ * ‖(∏ i ∈ s, f i) x.2‖ := norm_mul_le _ _
      _ ≤ (w x.1 * g i x.1) * (w x.2 * (∏ i ∈ s, g i) x.2) :=
          mul_le_mul (hfg i x.1) (ih x.2) (norm_nonneg _)
            ((norm_nonneg _).trans (hfg i x.1))
      _ = w x.1 * w x.2 * (g i x.1 * (∏ i ∈ s, g i) x.2) := by ring

/-- **Domination of Euler products.** If `‖f i n‖ ≤ w n * g i n` for every factor, where the
weight `w` is completely multiplicative and `g` has real coefficients, then
`‖eulerProduct f n‖ ≤ w n * eulerProduct g n`. The hypotheses `hf` and `hg` say that the partial
products of both families eventually compute their Euler products, as
`ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries` provides for local factors. -/
theorem norm_eulerProduct_apply_le {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction ℝ}
    {w : ℕ → ℝ} (hw₁ : w 1 = 1) (hw : ∀ m n, w (m * n) = w m * w n)
    (hfg : ∀ i n, ‖f i n‖ ≤ w n * g i n)
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = eulerProduct f n)
    (hg : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, g i) n = eulerProduct g n) (n : ℕ) :
    ‖eulerProduct f n‖ ≤ w n * eulerProduct g n := by
  obtain ⟨s, hfs, hgs⟩ := ((hf n).and (hg n)).exists
  rw [← hfs, ← hgs]
  exact norm_prod_apply_le hw₁ hw hfg s n

end Norm

/-- If every coefficient of the finite partial products eventually equals that of `F`, then
`F` is the formal Euler product. Coefficientwise stabilization determines the product without a
topology on the coefficient semiring. -/
theorem eulerProduct_eq_of_eventually_prod_eq {R : Type*} [CommSemiring R]
    {f : ι → ArithmeticFunction R} {F : ArithmeticFunction R}
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = F n) : eulerProduct f = F := by
  -- Reproduce Mathlib.NumberTheory.ArithmeticFunction.LFunction's private uniformSpace:
  -- discrete coefficients and the induced uniformity on arithmetic functions. The HasProd
  -- step below relies on this instance being definitionally equal to the one used to define
  -- eulerProduct as a tprod; coefficientwise stabilization then gives its unique limit.
  let : UniformSpace R := ⊥
  let : UniformSpace (ArithmeticFunction R) :=
    .comap ((↑) : ArithmeticFunction R → (ℕ → R)) inferInstance
  have hi : Topology.IsInducing ((↑) : ArithmeticFunction R → (ℕ → R)) := ⟨rfl⟩
  have he : Topology.IsEmbedding ((↑) : ArithmeticFunction R → (ℕ → R)) :=
    ⟨hi, DFunLike.coe_injective⟩
  let : T2Space (ArithmeticFunction R) := he.t2Space
  apply HasProd.tprod_eq
  apply hi.tendsto_nhds_iff.mpr
  simpa [tendsto_pi_nhds] using hf

/-- **Euler products can be reindexed along a bijection.** The formal Euler product of a family does
not depend on how its index set is labelled: no convergence hypothesis on the factors is needed. -/
theorem eulerProduct_comp_equiv {κ R : Type*} [CommSemiring R] (e : κ ≃ ι)
    (f : ι → ArithmeticFunction R) : eulerProduct (fun k ↦ f (e k)) = eulerProduct f := by
  -- Reproduce the private uniform space of `eulerProduct`, as in
  -- `eulerProduct_eq_of_eventually_prod_eq`: both sides are `tprod`s for this instance, and a
  -- `tprod` is invariant under reindexing by a bijection.
  let : UniformSpace R := ⊥
  let : UniformSpace (ArithmeticFunction R) :=
    .comap ((↑) : ArithmeticFunction R → (ℕ → R)) inferInstance
  exact e.tprod_eq f

/-- The formal Euler product of the constant family `1` is `1`. -/
@[simp]
theorem eulerProduct_one {R : Type*} [CommSemiring R] :
    eulerProduct (fun _ : ι ↦ (1 : ArithmeticFunction R)) = 1 := by
  simp [eulerProduct]

end ArithmeticFunction

namespace RingHom

open ArithmeticFunction

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring homomorphism carrying every factor of `f` to the corresponding factor of `g` carries
each coefficient of a finite product of the `f i` to that of the `g i`. -/
theorem map_arithmeticFunction_prod_apply (φ : R →+* S)
    {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction S}
    (hfg : ∀ i n, φ (f i n) = g i n) (s : Finset ι) (n : ℕ) :
    φ ((∏ i ∈ s, f i) n) = (∏ i ∈ s, g i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, ArithmeticFunction.mul_apply, map_sum, map_mul, hfg, ih]

/-- **Euler products and ring homomorphisms.** A ring homomorphism carrying every factor of `f` to
the corresponding factor of `g` carries each coefficient of `eulerProduct f` to that of
`eulerProduct g`. Only the partial products of the source family need to be known to stabilize. -/
theorem map_arithmeticFunction_eulerProduct_apply (φ : R →+* S)
    {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction S}
    (hfg : ∀ i n, φ (f i n) = g i n)
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = eulerProduct f n) (n : ℕ) :
    φ (eulerProduct f n) = eulerProduct g n := by
  let F : ArithmeticFunction S := ⟨fun n ↦ φ (eulerProduct f n), by simp⟩
  have h : eulerProduct g = F := eulerProduct_eq_of_eventually_prod_eq fun m ↦ by
    filter_upwards [hf m] with s hs
    rw [← φ.map_arithmeticFunction_prod_apply hfg, hs]
    simp [F]
  exact (congrArg (fun F : ArithmeticFunction S ↦ F n) h).symm

end RingHom
