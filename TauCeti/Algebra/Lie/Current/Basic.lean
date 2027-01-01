/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Loop
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.HahnSeries.TensorProduct
-- Non-public: used only inside proofs.
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule
import TauCeti.Algebra.Lie.BaseChange.Perfect
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Formal currents and their order filtration

Formal currents in a Lie algebra `L` over `R` are the scalar extension
`R⸨X⸩ ⊗[R] L`, with the coefficientwise scalar action
and Mathlib's scalar-extension bracket. The order submodule
`orderSubmodule R L N` is spanned by tensors whose scalar series vanish below `N`.
The bracket of currents of orders at least `M` and `N` has order at least `M + N`; conversely,
when `L` is perfect every current of order at least `M + N` is a sum of such brackets. Hence a
linear map killing these brackets kills every current of order at least `M + N`, and formal
currents of a perfect Lie algebra are perfect.
Every current has a finite lower bound. The coefficient, order and truncation API
also applies to any coefficient module, without a Lie structure.

When `L` is projective, coefficients determine a current. For any coefficient module, membership
in an order submodule is equivalent to vanishing of all lower coefficients. These descriptions
make the filtration independent of a choice of basis. A power-series current that vanishes modulo
`Xⁿ` has order at least `n`, again for any coefficient module; for `n = 0` this gives exactly the
currents of order at least `0`. No finite-dimensionality is
needed for these statements: in infinite dimension, the tensor product still only
contains finite sums of scalar series times vectors. It need not contain every
`L`-valued Laurent series. When `L` is finite, projective or not, every coefficient family vanishing
below some order is the coefficient family of a current. The coefficients also detect the currents
`W((t))` in a submodule `W` with projective quotient `L ⧸ W`.

Polynomial currents embed through `LieAlgebra.ExtendScalars.map` and the existing
Laurent-polynomial inclusion. Their coefficients agree with Mathlib's
`LieAlgebra.LoopAlgebra.toFinsupp`. Truncation below `N` produces a polynomial
current whose difference from the original lies in `orderSubmodule R L N`, and it kills
`orderSubmodule R L N`. A linear map on polynomial currents killing all modes `t^n ⊗ x` with
`n ≥ N` therefore extends to formal currents by composing with truncation below `N`.

The polynomial currents of order below `N`, spanned by the modes `t^m ⊗ x` with `m < N`, form the
submodule `truncSubmodule R L N`. It is the range of truncation below `N` and a complement of
`orderSubmodule R L N`, over every commutative ring, and its intersection with
`orderSubmodule R L P` is spanned by the modes `t^m ⊗ x` with `P ≤ m < N`. If `L` has a basis `b`,
the modes `t^m ⊗ bᵢ` with `m < N` form a basis of `truncSubmodule R L N`. The bracket of
polynomial currents of orders below `M` and `N` has order below `M + N - 1`; for `N = 0` this
makes the negative currents `t⁻¹ L[t⁻¹]` a Lie subalgebra.

## References

* V. Kac, *Infinite-Dimensional Lie Algebras*, Chapter 7 (current algebras).

The constructions use Mathlib's `LieAlgebra.ExtendScalars` and
`TensorProduct.equivFinsuppOfBasisRight`; no additional Lie structure is imposed.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries LaurentPolynomial PowerSeries

namespace TauCeti

variable (R L : Type*) [CommRing R]

-- The coefficientwise algebra structure matches the module used by the tensor product.
-- The other Laurent-series algebra instance has a propositionally equal scalar action.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- Formal currents in a module; for a Lie algebra, equipped with the scalar-extension bracket. -/
abbrev currentAlgebra [AddCommGroup L] [Module R L] := R⸨X⸩ ⊗[R] L

namespace CurrentAlgebra

/-- Formal currents are a module over Laurent series, with the coefficientwise scalar action. -/
instance [AddCommGroup L] [Module R L] : Module R⸨X⸩ (currentAlgebra R L) :=
  TensorProduct.leftModule

section LieInstances

variable [LieRing L] [LieAlgebra R L]

/-- The scalar-extension Lie ring, using the coefficientwise scalar action on series. -/
instance : LieRing (currentAlgebra R L) :=
  LieAlgebra.ExtendScalars.instLieRing R R⸨X⸩ L

/-- Formal currents are a Lie algebra over the coefficient ring. -/
instance : LieAlgebra R (currentAlgebra R L) :=
  LieAlgebra.ExtendScalars.instBaseLieAlgebra R R⸨X⸩ L

/-- Formal currents are also a Lie algebra over the Laurent-series ring. -/
instance : LieAlgebra R⸨X⸩ (currentAlgebra R L) :=
  LieAlgebra.ExtendScalars.instLieAlgebra R R⸨X⸩ L

end LieInstances

section Module

variable [AddCommGroup L] [Module R L]

/-- The coefficient of a formal current at an integer exponent. -/
def coeff (n : ℤ) : currentAlgebra R L →ₗ[R] L :=
  (TensorProduct.lid R L).toLinearMap ∘ₗ (HahnSeries.coeff.linearMap n).rTensor L

@[simp]
theorem coeff_tmul (n : ℤ) (f : R⸨X⸩) (x : L) :
    coeff R L n (f ⊗ₜ x) = f.coeff n • x := by
  simp [coeff]

variable {R} in
/-- On formal currents, the comparison with module-valued Laurent series preserves
coefficients. -/
@[simp]
theorem _root_.HahnModule.coeff_tensorProductToHahnModule {V : Type*}
    [AddCommGroup V] [Module R V] (u : currentAlgebra R V) (n : ℤ) :
    ((HahnModule.of R).symm (HahnModule.tensorProductToHahnModule ℤ R V u)).coeff n =
      coeff R V n u := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp
  | add u v hu hv =>
    simp only [map_add, HahnModule.of_symm_add, HahnSeries.coeff_add, hu, hv]

/-- Coefficients determine a formal current over a projective coefficient module. -/
@[ext]
theorem ext [Module.Projective R L] {u v : currentAlgebra R L}
    (h : ∀ n, coeff R L n u = coeff R L n v) : u = v := by
  apply HahnModule.tensorProductToHahnModule_injective
  ext n
  simpa only [HahnModule.coeff_tensorProductToHahnModule] using h n

/-- The coefficients of the image of a formal current under a linear map of coefficient modules. -/
@[simp]
theorem coeff_baseChange {V : Type*} [AddCommGroup V] [Module R V] (f : L →ₗ[R] V)
    (u : currentAlgebra R L) (n : ℤ) :
    coeff R V n (f.baseChange R⸨X⸩ u) = f (coeff R L n u) := by
  induction u using TensorProduct.inductionOn with
  | tmul g x => simp
  | add u v hu hv => simp only [map_add, hu, hv]

variable {R L} in
/-- A formal current lies in the extension of scalars of a submodule `W` exactly when all its
coefficients lie in `W`, provided that `L ⧸ W` is projective. -/
theorem mem_baseChange_iff_forall_coeff_mem {W : Submodule R L} [Module.Projective R (L ⧸ W)]
    {u : currentAlgebra R L} : u ∈ W.baseChange R⸨X⸩ ↔ ∀ n, coeff R L n u ∈ W := by
  rw [← W.ker_mkQ, ← LinearMap.ker_baseChange_of_surjective _ _ W.mkQ_surjective,
    LinearMap.mem_ker]
  refine ⟨fun h n ↦ ?_, fun h ↦ ext R _ fun n ↦ ?_⟩
  · rw [LinearMap.mem_ker, ← coeff_baseChange, h, map_zero]
  · rw [coeff_baseChange, map_zero]
    exact h n

/-- Over a finite coefficient module, every coefficient family vanishing below some order is the
coefficient family of a formal current. Freeness is not needed. -/
theorem exists_forall_coeff_eq [Module.Finite R L] (c : ℤ → L) {a : ℤ}
    (hc : ∀ n < a, c n = 0) : ∃ u : currentAlgebra R L, ∀ n, coeff R L n u = c n := by
  have hb : BddBelow (Function.support c) :=
    ⟨a, fun n hn ↦ not_lt.1 fun h ↦ Function.mem_support.1 hn (hc n h)⟩
  obtain ⟨u, hu⟩ := HahnModule.tensorProductToHahnModule_surjective
    (HahnModule.of R (HahnSeries.ofSuppBddBelow c hb))
  refine ⟨u, fun n ↦ ?_⟩
  rw [← HahnModule.coeff_tensorProductToHahnModule, hu, Equiv.symm_apply_apply,
    HahnSeries.coeff_ofSuppBddBelow]

/-- Currents of order at least `N`, expressed without choosing a basis. -/
def orderSubmodule (N : ℤ) : Submodule R (currentAlgebra R L) :=
  Submodule.span R {u | ∃ f : R⸨X⸩, ∃ x : L, (N : WithTop ℤ) ≤ f.orderTop ∧ u = f ⊗ₜ x}

/-- The order submodule is spanned by the tensors whose scalar series have order at least `N`. -/
theorem orderSubmodule_def (N : ℤ) : orderSubmodule R L N =
    Submodule.span R {u | ∃ f : R⸨X⸩, ∃ x : L, (N : WithTop ℤ) ≤ f.orderTop ∧ u = f ⊗ₜ x} :=
  (rfl)

/-- Over a field the currents of bounded order are free. This is stated separately because instance
search does not find `Module.Free.of_divisionRing` here when `L` is only a module. -/
instance free_orderSubmodule (K L : Type*) [Field K] [AddCommGroup L] [Module K L] (N : ℤ) :
    Module.Free K (orderSubmodule K L N) :=
  .of_divisionRing K (orderSubmodule K L N)

/-- A tensor has order at least the order of its scalar series. -/
theorem tmul_mem_orderSubmodule (N : ℤ) {f : R⸨X⸩}
    (hf : (N : WithTop ℤ) ≤ f.orderTop) (x : L) :
    f ⊗ₜ[R] x ∈ orderSubmodule R L N :=
  Submodule.subset_span ⟨f, x, hf, rfl⟩

/-- A mode `r tᵐ ⊗ x` has order at least `N` whenever `N ≤ m`. -/
theorem single_tmul_mem_orderSubmodule {N m : ℤ} (h : N ≤ m) (r : R) (x : L) :
    HahnSeries.single m r ⊗ₜ[R] x ∈ orderSubmodule R L N :=
  tmul_mem_orderSubmodule R L N ((WithTop.coe_le_coe.mpr h).trans HahnSeries.orderTop_single_le) x

/-- A current of order at least `N` has zero coefficients below `N`. -/
theorem coeff_eq_zero_of_mem_orderSubmodule {N n : ℤ} {u : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L N) (hn : n < N) : coeff R L n u = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    rw [coeff_tmul, HahnSeries.le_orderTop_iff_forall.mp hf n (by exact_mod_cast hn), zero_smul]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul r u _ hu => simp [hu]

/-- Increasing the required order makes the order submodule smaller. -/
theorem orderSubmodule_antitone : Antitone (orderSubmodule R L) := by
  intro M N hMN
  apply Submodule.span_le.mpr
  rintro u ⟨f, x, hf, rfl⟩
  exact tmul_mem_orderSubmodule R L M ((WithTop.coe_le_coe.mpr hMN).trans hf) x

/-- The order filtration is separated over a projective coefficient module. -/
@[simp]
theorem iInf_orderSubmodule [Module.Projective R L] :
    ⨅ N, orderSubmodule R L N = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  apply (Submodule.mem_bot R).mpr
  apply ext R L
  intro n
  simpa using coeff_eq_zero_of_mem_orderSubmodule R L
    ((Submodule.mem_iInf _).mp hu (n + 1)) (by omega)

/-- Every formal current has a finite lower order, also in infinite dimension. -/
theorem exists_mem_orderSubmodule (u : currentAlgebra R L) :
    ∃ N : ℤ, u ∈ orderSubmodule R L N := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    refine ⟨f.order, tmul_mem_orderSubmodule R L _ ?_ x⟩
    by_cases hf : f = 0
    · simp [hf]
    · exact (HahnSeries.order_eq_orderTop_of_ne_zero hf).le
  | add u v hu hv =>
    obtain ⟨M, hM⟩ := hu
    obtain ⟨N, hN⟩ := hv
    exact ⟨min M N, (orderSubmodule R L _).add_mem
      (orderSubmodule_antitone R L (min_le_left _ _) hM)
      (orderSubmodule_antitone R L (min_le_right _ _) hN)⟩

/-- A scalar series of order at least `M` times a current of order at least `N`
has order at least `M + N`. -/
theorem smul_mem_orderSubmodule {M N : ℤ} {f : R⸨X⸩} {u : currentAlgebra R L}
    (hf : (M : WithTop ℤ) ≤ f.orderTop) (hu : u ∈ orderSubmodule R L N) :
    f • u ∈ orderSubmodule R L (M + N) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, x, hg, rfl⟩ := hu
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    apply tmul_mem_orderSubmodule
    have hMN : ((M + N : ℤ) : WithTop ℤ) ≤ f.orderTop + g.orderTop := by
      simpa using add_le_add hf hg
    exact hMN.trans HahnSeries.orderTop_add_le_mul
  | zero => simp
  | add u v _ _ hu hv => simpa only [smul_add] using Submodule.add_mem _ hu hv
  | smul r u _ hu => simpa only [smul_comm f r] using Submodule.smul_mem _ r hu

variable {R L} in
/-- The extension of scalars of a linear map of coefficient modules preserves the orders of
currents. -/
theorem baseChange_mem_orderSubmodule {V : Type*} [AddCommGroup V] [Module R V] (f : L →ₗ[R] V)
    {N : ℤ} {u : currentAlgebra R L} (hu : u ∈ orderSubmodule R L N) :
    f.baseChange R⸨X⸩ u ∈ orderSubmodule R V N := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, x, hg, rfl⟩ := hu
    rw [LinearMap.baseChange_tmul]
    exact tmul_mem_orderSubmodule R V N hg _
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
  | smul r u _ hu => simpa only [LinearMap.map_smul_of_tower] using Submodule.smul_mem _ r hu

variable {R L} in
/-- **Laurent-linear maps of currents shift orders by a bounded amount.** If the coefficient module
is finitely generated, an `R⸨X⸩`-linear map between formal currents carries the currents of order at
least `N` to currents of order at least `M + N`, for one `M` and every `N`. -/
theorem exists_forall_map_mem_orderSubmodule [Module.Finite R L] {L' : Type*} [AddCommGroup L']
    [Module R L'] (F : currentAlgebra R L →ₗ[R⸨X⸩] currentAlgebra R L') :
    ∃ M : ℤ, ∀ N : ℤ, ∀ u ∈ orderSubmodule R L N, F u ∈ orderSubmodule R L' (M + N) := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := L)
  choose m hm using fun i ↦ exists_mem_orderSubmodule R L' (F (1 ⊗ₜ s i))
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddBelow
  -- The constant currents `1 ⊗ x` have images of order at least `M`.
  have hconst (x : L) : F (1 ⊗ₜ x) ∈ orderSubmodule R L' M := by
    have hx : x ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact orderSubmodule_antitone R L' (hM ⟨i, rfl⟩) (hm i)
    | zero => simp
    | add x y _ _ hx hy => simpa only [TensorProduct.tmul_add, map_add] using add_mem hx hy
    | smul r x _ hx =>
      simpa only [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower] using
        Submodule.smul_mem _ r hx
  refine ⟨M, fun N u hu ↦ ?_⟩
  rw [orderSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    have hfx : f ⊗ₜ[R] x = f • (1 ⊗ₜ[R] x : currentAlgebra R L) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hfx, map_smul, add_comm]
    exact smul_mem_orderSubmodule R L' hf (hconst x)
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
  | smul r u _ hu => simpa only [LinearMap.map_smul_of_tower] using Submodule.smul_mem _ r hu

/-- Truncate a formal current strictly below an integer cutoff, producing a polynomial current. -/
def trunc (N : ℤ) : currentAlgebra R L →ₗ[R] R[T;T⁻¹] ⊗[R] L :=
  (_root_.LaurentSeries.trunc N).rTensor L

@[simp]
theorem trunc_tmul (N : ℤ) (f : R⸨X⸩) (x : L) :
    trunc R L N (f ⊗ₜ x) = _root_.LaurentSeries.trunc N f ⊗ₜ x := (rfl)

/-- Truncation retains exactly the coefficients strictly below its cutoff, in the standard
monomial coordinates on polynomial currents over any coefficient module. -/
@[simp]
theorem equivFinsuppOfBasisLeft_trunc (N n : ℤ) (u : currentAlgebra R L) :
    TensorProduct.equivFinsuppOfBasisLeft (AddMonoidAlgebra.basis ℤ R)
      (trunc R L N u) n = if n < N then coeff R L n u else 0 := by
  classical
  have hrepr (p : R[T;T⁻¹]) : (AddMonoidAlgebra.basis ℤ R).repr p = p.coeff := rfl
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    simp only [trunc_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      hrepr, coeff_tmul]
    by_cases hn : n < N <;> simp [hn]
  | add u v hu hv => by_cases hn : n < N <;> simp [hu, hv, hn]

/-- Including a polynomial truncation back into formal currents changes the current only in
orders at least the cutoff, for any coefficient module. -/
theorem rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule (N : ℤ) (u : currentAlgebra R L) :
    (IsScalarTower.toAlgHom R R[T;T⁻¹] R⸨X⸩).toLinearMap.rTensor L (trunc R L N u) - u ∈
      orderSubmodule R L N := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    rw [trunc_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul]
    exact tmul_mem_orderSubmodule R L N
      (_root_.LaurentSeries.le_orderTop_sub_toLaurentSeries_trunc N f) x
  | add u v hu hv =>
    simpa only [map_add, add_sub_add_comm] using (orderSubmodule R L N).add_mem hu hv

variable {R L} in
/-- **Power-series currents which vanish modulo `Xⁿ` have order at least `n`**, for any coefficient
module. -/
theorem rTensor_ofPowerSeriesAlg_mem_orderSubmodule {n : ℕ} {z : R⟦X⟧ ⊗[R] L}
    (hz : (Ideal.Quotient.mkₐ R (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n})).toLinearMap.rTensor L z =
      0) :
    (HahnSeries.ofPowerSeriesAlg ℤ R).toLinearMap.rTensor L z ∈ orderSubmodule R L n := by
  have hexact : Function.Exact
      ((Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n}).restrictScalars R).subtype
      (Ideal.Quotient.mkₐ R (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n})).toLinearMap := fun f ↦ by
    simp [Ideal.Quotient.eq_zero_iff_mem]
  -- Tensoring is right exact, so `z` is a sum of tensors `f ⊗ x` with `Xⁿ ∣ f`.
  obtain ⟨w, rfl⟩ := (rTensor_exact L hexact (Ideal.Quotient.mkₐ_surjective R _) z).1 hz
  clear hz
  induction w using TensorProduct.inductionOn with
  | tmul f x =>
    refine tmul_mem_orderSubmodule R L n (HahnSeries.le_orderTop_iff_forall.2 fun k hk ↦ ?_) x
    have hf := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 f.property)
    have hkn : k < n := WithTop.coe_lt_coe.1 hk
    simpa [PowerSeries.coeff_coe] using fun _ ↦ hf k.natAbs (by omega)
  | add u v hu hv => simpa only [map_add] using add_mem hu hv

/-- Vanishing of lower coefficients characterizes order for any coefficient module. -/
theorem mem_orderSubmodule_iff (N : ℤ) (u : currentAlgebra R L) :
    u ∈ orderSubmodule R L N ↔ ∀ n < N, coeff R L n u = 0 := by
  classical
  refine ⟨fun hu n hn ↦ coeff_eq_zero_of_mem_orderSubmodule R L hu hn, fun hu ↦ ?_⟩
  have ht : trunc R L N u = 0 :=
    (TensorProduct.equivFinsuppOfBasisLeft (AddMonoidAlgebra.basis ℤ R)).injective <| by
      ext n
      rw [equivFinsuppOfBasisLeft_trunc, map_zero, zero_apply, ite_eq_right_iff]
      exact hu n
  simpa [ht] using (orderSubmodule R L N).neg_mem
    (rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule R L N u)

/-- **The currents of order at least `0` are the power-series currents**, for any coefficient
module. -/
theorem orderSubmodule_zero :
    orderSubmodule R L 0 =
      LinearMap.range ((HahnSeries.ofPowerSeriesAlg ℤ R).toLinearMap.rTensor L) := by
  have h (f : R⸨X⸩) : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop ↔
      ∃ g, HahnSeries.ofPowerSeriesAlg ℤ R g = f := by
    rw [WithTop.coe_zero, HahnSeries.zero_le_orderTop_iff,
      ← TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff_zero_le_order, Set.mem_range,
      HahnSeries.coe_ofPowerSeriesAlg]
  rw [orderSubmodule_def, LinearMap.rTensor_def, TensorProduct.range_map_eq_span_tmul]
  congr 1
  ext u
  simp only [h, Set.mem_ofPred_eq, AlgHom.toLinearMap_apply, LinearMap.id_apply]
  aesop

variable {R L} in
/-- A current of order at least `0` with values in a submodule `W` is a power-series current with
values in `W`. -/
theorem exists_mem_baseChange_rTensor_ofPowerSeriesAlg_eq {W : Submodule R L}
    {u : currentAlgebra R L} (hu : u ∈ orderSubmodule R L 0) (hW : u ∈ W.baseChange R⸨X⸩) :
    ∃ v ∈ W.baseChange R⟦X⟧, (HahnSeries.ofPowerSeriesAlg ℤ R).toLinearMap.rTensor L v = u := by
  obtain ⟨y, rfl⟩ := hW
  have hy : y ∈ orderSubmodule R W 0 := (mem_orderSubmodule_iff R W 0 y).2 fun n hn ↦
    W.injective_subtype <| by
      rw [← coeff_baseChange, coeff_eq_zero_of_mem_orderSubmodule R L hu hn, map_zero]
  rw [orderSubmodule_zero] at hy
  obtain ⟨z, rfl⟩ := hy
  exact ⟨W.subtype.baseChange R⟦X⟧ z, ⟨z, rfl⟩,
    LinearMap.rTensor_baseChange (HahnSeries.ofPowerSeriesAlg ℤ R) z W.subtype⟩

/-- Polynomial currents of order below `N`, spanned by the modes `t^m ⊗ x` with `m < N`. For
`N = 0` these are the negative currents `t⁻¹ L[t⁻¹]`. -/
def truncSubmodule (N : ℤ) : Submodule R (currentAlgebra R L) :=
  Submodule.span R {u | ∃ m < N, ∃ x : L, u = HahnSeries.single m (1 : R) ⊗ₜ x}

/-- The polynomial currents of order below `N` are spanned by the modes `t^m ⊗ x` with `m < N`. -/
theorem truncSubmodule_def (N : ℤ) : truncSubmodule R L N =
    Submodule.span R {u | ∃ m < N, ∃ x : L, u = HahnSeries.single m (1 : R) ⊗ₜ x} :=
  (rfl)

/-- A monomial current `r t^m ⊗ x` with `m < N` has order below `N`. -/
theorem single_tmul_mem_truncSubmodule {m N : ℤ} (h : m < N) (r : R) (x : L) :
    HahnSeries.single m r ⊗ₜ[R] x ∈ truncSubmodule R L N := by
  have hr : HahnSeries.single m r = r • HahnSeries.single m (1 : R) := by
    simpa only [smul_eq_mul, mul_one] using TauCeti.hahnSeries_single_smul m r (1 : R)
  rw [hr, TensorProduct.smul_tmul]
  exact Submodule.subset_span ⟨m, h, r • x, rfl⟩

/-- Increasing the bound makes the submodule of polynomial currents of order below it larger. -/
theorem truncSubmodule_mono : Monotone (truncSubmodule R L) := by
  intro M N hMN
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, x, rfl⟩
  exact single_tmul_mem_truncSubmodule R L (hm.trans_le hMN) 1 x

variable {R L} in
/-- The monomial currents `tᵐ ⊗ bᵢ`, for a basis `b` of the coefficient module, are linearly
independent. -/
theorem linearIndependent_single_tmul {ι : Type*} (b : Module.Basis ι R L) :
    LinearIndependent R fun x : ℤ × ι ↦
      (HahnSeries.single x.1 (1 : R) ⊗ₜ[R] b x.2 : currentAlgebra R L) := by
  have : Module.Flat R L := have := Module.Free.of_basis b; inferInstance
  have hX : LinearIndependent R fun m : ℤ ↦ (HahnSeries.single m (1 : R) : R⸨X⸩) := by
    simpa [Function.comp_def] using
      (AddMonoidAlgebra.basis ℤ R).linearIndependent.map'
        (LaurentPolynomial.toLaurentSeriesAlgHom R).toLinearMap (LinearMap.ker_eq_bot.2 (by
          simpa using LaurentPolynomial.toLaurentSeries_injective))
  exact hX.tmul_of_flat_right b.linearIndependent

variable {R L} in
/-- The polynomial currents of order below `N` are spanned by the monomial currents `tᵐ ⊗ bᵢ` with
`m < N`, for a basis `b` of the coefficient module. -/
theorem truncSubmodule_eq_span_basis {ι : Type*} (b : Module.Basis ι R L) (N : ℤ) :
    truncSubmodule R L N = Submodule.span R (Set.range fun x : {x : ℤ × ι // x.1 < N} ↦
      HahnSeries.single x.val.1 (1 : R) ⊗ₜ[R] b x.val.2) := by
  rw [truncSubmodule_def]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨m, hm, x, rfl⟩
    have hx : x ∈ Submodule.span R (Set.range b) := b.span_eq ▸ Submodule.mem_top
    refine (Submodule.map_span_le (TensorProduct.mk R R⸨X⸩ L (HahnSeries.single m 1)) _ _).2 ?_
      (Submodule.mem_map_of_mem hx)
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨(m, i), hm⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x.val.1, x.property, b x.val.2, rfl⟩

variable {R L} in
/-- **The monomial basis of the polynomial currents of order below `N`**: the currents `tᵐ ⊗ bᵢ`
with `m < N`, for a basis `b` of the coefficient module. -/
def truncBasis {ι : Type*} (b : Module.Basis ι R L) (N : ℤ) :
    Module.Basis {x : ℤ × ι // x.1 < N} R (truncSubmodule R L N) :=
  (Module.Basis.span ((linearIndependent_single_tmul b).comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (truncSubmodule_eq_span_basis b N).symm)

variable {R L} in
/-- The member of index `(m, i)` of the monomial basis is `tᵐ ⊗ bᵢ`. -/
@[simp]
theorem coe_truncBasis {ι : Type*} (b : Module.Basis ι R L) (N : ℤ)
    (x : {x : ℤ × ι // x.1 < N}) :
    (truncBasis b N x : currentAlgebra R L) =
      HahnSeries.single x.val.1 (1 : R) ⊗ₜ[R] b x.val.2 := by
  simp [truncBasis, Module.Basis.span_apply]

end Module

section Lie

variable [LieRing L] [LieAlgebra R L]

/-- The bracket of currents of orders at least `M` and `N` has order at least `M + N`. -/
theorem lie_mem_orderSubmodule {M N : ℤ} {u v : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L M) (hv : v ∈ orderSubmodule R L N) :
    ⁅u, v⁆ ∈ orderSubmodule R L (M + N) := by
  -- `LieAlgebra.ad` needs a Lie ring on endomorphisms; instance search cannot find it
  -- because Mathlib registers `LieRing.ofAssociativeRing` only as a local instance.
  let : LieRing (Module.End R (currentAlgebra R L)) := LieRing.ofAssociativeRing
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (orderSubmodule R L (M + N)) _ _ (LieAlgebra.ad R (currentAlgebra R L)).toLinearMap
    ?_ u v hu hv
  rintro _ ⟨f, x, hf, rfl⟩ _ ⟨g, y, hg, rfl⟩
  rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul]
  simpa only [TensorProduct.smul_tmul', smul_eq_mul] using
    smul_mem_orderSubmodule R L hf (tmul_mem_orderSubmodule R L N hg ⁅x, y⁆)

/-- The Lie subalgebra of currents of order at least the nonnegative integer `n`. -/
def orderLieSubalgebra (n : ℕ) : LieSubalgebra R (currentAlgebra R L) where
  toSubmodule := orderSubmodule R L n
  lie_mem' {u v} hu hv := orderSubmodule_antitone R L (by omega : (n : ℤ) ≤ n + n)
    (lie_mem_orderSubmodule R L hu hv)

/-- The underlying submodule of `a_n` is the order submodule. -/
@[simp]
theorem orderLieSubalgebra_toSubmodule (n : ℕ) :
    (orderLieSubalgebra R L n).toSubmodule = orderSubmodule R L n :=
  (rfl)

/-- Membership in `a_n` is the order condition. -/
@[simp]
theorem mem_orderLieSubalgebra (n : ℕ) (u : currentAlgebra R L) :
    u ∈ orderLieSubalgebra R L n ↔ u ∈ orderSubmodule R L n :=
  (Iff.rfl)

/-- Membership in `a_0` is the condition of having order at least the integer `0`. -/
theorem mem_orderLieSubalgebra_zero (u : currentAlgebra R L) :
    u ∈ orderLieSubalgebra R L 0 ↔ u ∈ orderSubmodule R L 0 := by
  rw [mem_orderLieSubalgebra, Nat.cast_zero]

variable {R L} in
/-- The elements of `a_0` have order at least the integer `0`. -/
theorem coe_mem_orderSubmodule_zero (x : orderLieSubalgebra R L 0) :
    (x : currentAlgebra R L) ∈ orderSubmodule R L 0 :=
  (mem_orderLieSubalgebra_zero R L x).mp x.property

/-- The current Lie subalgebras decrease with the order. -/
theorem orderLieSubalgebra_antitone : Antitone (orderLieSubalgebra R L) :=
  fun m n h u hu ↦ orderSubmodule_antitone R L (by exact_mod_cast h) hu

/-- The bracket of polynomial currents of orders below `M` and `N` has order below `M + N - 1`. -/
theorem lie_mem_truncSubmodule {M N : ℤ} {u v : currentAlgebra R L}
    (hu : u ∈ truncSubmodule R L M) (hv : v ∈ truncSubmodule R L N) :
    ⁅u, v⁆ ∈ truncSubmodule R L (M + N - 1) := by
  -- `LieAlgebra.ad` needs a Lie ring on endomorphisms; see `lie_mem_orderSubmodule`.
  let : LieRing (Module.End R (currentAlgebra R L)) := LieRing.ofAssociativeRing
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (truncSubmodule R L (M + N - 1)) _ _ (LieAlgebra.ad R (currentAlgebra R L)).toLinearMap
    ?_ u v hu hv
  rintro _ ⟨m, hm, x, rfl⟩ _ ⟨n, hn, y, rfl⟩
  rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    HahnSeries.single_mul_single, mul_one]
  exact single_tmul_mem_truncSubmodule R L (by omega) 1 _

/-- **Currents of a perfect Lie algebra are sums of brackets of higher-order currents.** If `L` is
perfect, every current of order at least `M + N` is a linear combination of brackets of currents
of orders at least `M` and `N`. -/
theorem orderSubmodule_add_le_span_lie (hL : LieAlgebra.derivedSeries R L 1 = ⊤) (M N : ℤ) :
    orderSubmodule R L (M + N) ≤ Submodule.span R
      {w | ∃ u ∈ orderSubmodule R L M, ∃ v ∈ orderSubmodule R L N, ⁅u, v⁆ = w} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, x, hf, rfl⟩
  -- `f ⊗ x = (t^M · t^(-M) f) ⊗ x`, where `t^(-M) f` has order at least `N`.
  have hN : ((N : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (-M) (1 : R) * f).orderTop := by
    have h := add_le_add (HahnSeries.orderTop_single_le (a := -M) (r := (1 : R))) hf
    rw [← WithTop.coe_add, neg_add_cancel_left] at h
    exact h.trans HahnSeries.orderTop_add_le_mul
  have hx := LieAlgebra.ExtendScalars.mul_tmul_mem_span_lie (HahnSeries.single M (1 : R))
    (HahnSeries.single (-M) 1 * f) (hL ▸ LieSubmodule.mem_top x)
  simp only [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
    HahnSeries.single_zero_one, one_mul] at hx
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨y, z, rfl⟩
  exact ⟨_, tmul_mem_orderSubmodule R L M HahnSeries.orderTop_single_le y, _,
    tmul_mem_orderSubmodule R L N hN z, rfl⟩

/-- **A linear map killing brackets of high order kills currents of high order.** If `L` is
perfect and a linear map `F` on currents vanishes on every bracket of currents of orders at least
`M` and `N`, then `F` vanishes on all currents of order at least `M + N`. -/
theorem orderSubmodule_add_le_ker_of_map_lie_eq_zero {P : Type*} [AddCommGroup P] [Module R P]
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) {M N : ℤ} (F : currentAlgebra R L →ₗ[R] P)
    (hF : ∀ u ∈ orderSubmodule R L M, ∀ v ∈ orderSubmodule R L N, F ⁅u, v⁆ = 0) :
    orderSubmodule R L (M + N) ≤ LinearMap.ker F :=
  (orderSubmodule_add_le_span_lie R L hL M N).trans <| Submodule.span_le.mpr <| by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hF u hu v hv

/-- **Formal currents of a perfect Lie algebra are perfect** as a Lie algebra over the base ring:
every current is an `R`-linear combination of brackets of currents. This specializes
`TauCeti.LieAlgebra.ExtendScalars.derivedSeries_eq_top` to the `currentAlgebra` instances. -/
theorem derivedSeries_one_eq_top (hL : LieAlgebra.derivedSeries R L 1 = ⊤) :
    LieAlgebra.derivedSeries R (currentAlgebra R L) 1 = ⊤ :=
  LieAlgebra.ExtendScalars.derivedSeries_eq_top hL

/-- The inclusion of polynomial currents into formal currents. -/
def ofLoop : LieAlgebra.loopAlgebra R ℤ L →ₗ⁅R⁆ currentAlgebra R L :=
  LieAlgebra.ExtendScalars.map (IsScalarTower.toAlgHom R R[T;T⁻¹] R⸨X⸩) LieHom.id

@[simp]
theorem ofLoop_tmul (p : R[T;T⁻¹]) (x : L) :
    ofLoop R L (p ⊗ₜ x) = LaurentPolynomial.toLaurentSeries p ⊗ₜ x := (rfl)

/-- The inclusion preserves polynomial-current coefficients. -/
@[simp]
theorem coeff_ofLoop (n : ℤ) (u : LieAlgebra.loopAlgebra R ℤ L) :
    coeff R L n (ofLoop R L u) = LieAlgebra.LoopAlgebra.toFinsupp R ℤ L u n := by
  obtain ⟨v, rfl⟩ := (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).symm.surjective u
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simpa only [map_add, add_apply] using congrArg₂ (· + ·) hv hw
  | single k x =>
    rw [LieAlgebra.LoopAlgebra.toFinsupp_symm_single]
    simp only [ofLoop_tmul, coeff_tmul, LaurentPolynomial.coeff_toLaurentSeries,
      AddMonoidAlgebra.coeff_single, LieAlgebra.LoopAlgebra.toFinsupp_single_tmul]
    by_cases h : k = n <;> simp [h]

/-- Polynomial currents embed in formal currents over every commutative base ring. -/
theorem ofLoop_injective : Function.Injective (ofLoop R L) := by
  intro u v h
  apply (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).injective
  ext n
  simpa only [coeff_ofLoop] using congrArg (coeff R L n) h

/-- Truncation retains exactly the coefficients strictly below its cutoff. -/
@[simp]
theorem toFinsupp_trunc (N n : ℤ) (u : currentAlgebra R L) :
    LieAlgebra.LoopAlgebra.toFinsupp R ℤ L (trunc R L N u) n =
      if n < N then coeff R L n u else 0 := by
  -- Mathlib's polymorphic coordinate map uses classical decidable equality on its index type.
  have hdec : (fun a b : ℤ ↦ Classical.propDecidable (a = b)) = Int.instDecidableEq :=
    Subsingleton.elim _ _
  rw [LieAlgebra.LoopAlgebra.toFinsupp, hdec]
  exact equivFinsuppOfBasisLeft_trunc R L N n u

/-- The truncation error has order at least the cutoff, without a freeness assumption. -/
theorem ofLoop_trunc_sub_mem_orderSubmodule (N : ℤ) (u : currentAlgebra R L) :
    ofLoop R L (trunc R L N u) - u ∈ orderSubmodule R L N :=
  rTensor_toLaurentSeries_trunc_sub_mem_orderSubmodule R L N u

/-- A current minus its truncation has order at least the cutoff. -/
theorem sub_ofLoop_trunc_mem_orderSubmodule (N : ℤ) (u : currentAlgebra R L) :
    u - ofLoop R L (trunc R L N u) ∈ orderSubmodule R L N := by
  rw [← neg_sub]
  exact neg_mem (ofLoop_trunc_sub_mem_orderSubmodule R L N u)

/-- Truncating a current preserves every lower order bound, including when the cutoff lies
below that bound. No freeness of the coefficient module is needed. -/
theorem ofLoop_trunc_mem_orderSubmodule (P : ℤ) {M : ℤ} {u : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L M) :
    ofLoop R L (trunc R L P u) ∈ orderSubmodule R L M := by
  rw [orderSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    rw [trunc_tmul, ofLoop_tmul]
    apply tmul_mem_orderSubmodule
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    simp [HahnSeries.le_orderTop_iff_forall.mp hf n hn]
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
  | smul r u _ hu => simpa only [map_smul] using Submodule.smul_mem _ r hu

/-- The polynomial mode `t^a ⊗ x` has order at least `a`. -/
theorem ofLoop_single_tmul_mem_orderSubmodule (a : ℤ) (x : L) :
    ofLoop R L (AddMonoidAlgebra.single a 1 ⊗ₜ x) ∈ orderSubmodule R L a := by
  rw [ofLoop_tmul]
  exact tmul_mem_orderSubmodule R L a
    (by rw [LaurentPolynomial.toLaurentSeries_single]; exact HahnSeries.orderTop_single_le) x

/-- Truncation below `N` kills the currents of order at least `N`. -/
theorem trunc_eq_zero_of_mem_orderSubmodule {N : ℤ} {u : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L N) : trunc R L N u = 0 :=
  (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).injective <| by
    ext n
    rw [toFinsupp_trunc, map_zero, zero_apply, ite_eq_right_iff]
    exact coeff_eq_zero_of_mem_orderSubmodule R L hu

/-- Truncation below `N` lands in the polynomial currents of order below `N`. -/
theorem ofLoop_trunc_mem_truncSubmodule (N : ℤ) (u : currentAlgebra R L) :
    ofLoop R L (trunc R L N u) ∈ truncSubmodule R L N := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    rw [trunc_tmul, ofLoop_tmul, _root_.LaurentSeries.trunc_eq_sum_Ico, map_sum,
      TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [LaurentPolynomial.toLaurentSeries_single]
    exact single_tmul_mem_truncSubmodule R L (Finset.mem_Ico.mp hj).2 _ x
  | add u v hu hv => simpa only [map_add] using add_mem hu hv

/-- Truncation below `N` fixes the polynomial currents of order below `N`. -/
theorem ofLoop_trunc_of_mem_truncSubmodule {N : ℤ} {u : currentAlgebra R L}
    (hu : u ∈ truncSubmodule R L N) : ofLoop R L (trunc R L N u) = u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, hm, x, rfl⟩ := hu
    rw [trunc_tmul, ofLoop_tmul]
    congr 1
    ext n
    rw [LaurentPolynomial.coeff_toLaurentSeries, _root_.LaurentSeries.coeff_trunc,
      HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul r u _ hu => rw [map_smul, map_smul, hu]

/-- **The polynomial currents of order below `N` are the range of truncation below `N`:** a current
lies in `truncSubmodule R L N` exactly when truncation below `N` fixes it. -/
theorem mem_truncSubmodule_iff {N : ℤ} {u : currentAlgebra R L} :
    u ∈ truncSubmodule R L N ↔ ofLoop R L (trunc R L N u) = u :=
  ⟨ofLoop_trunc_of_mem_truncSubmodule R L, fun h ↦ h ▸ ofLoop_trunc_mem_truncSubmodule R L N u⟩

/-- **The polynomial currents of order below `N` complement the currents of order at least `N`.**
Every current is uniquely its truncation below `N` plus a current of order at least `N`, over
every commutative ring. -/
theorem isCompl_truncSubmodule_orderSubmodule (N : ℤ) :
    IsCompl (truncSubmodule R L N) (orderSubmodule R L N) := by
  refine ⟨Submodule.disjoint_def.mpr fun u hu hu' ↦ ?_, codisjoint_iff.mpr ?_⟩
  · rw [← ofLoop_trunc_of_mem_truncSubmodule R L hu, trunc_eq_zero_of_mem_orderSubmodule R L hu',
      map_zero]
  · refine eq_top_iff.mpr fun u _ ↦ ?_
    rw [← add_sub_cancel (ofLoop R L (trunc R L N u)) u]
    exact Submodule.add_mem_sup (ofLoop_trunc_mem_truncSubmodule R L N u)
      (sub_ofLoop_trunc_mem_orderSubmodule R L N u)

variable {R L} in
/-- Two linear maps from the currents modulo those of order at least `N` agree as soon as they
agree on the modes `tᵐ ⊗ x` with `m < N`. -/
theorem quotient_orderSubmodule_hom_ext {N : ℤ} {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (currentAlgebra R L ⧸ orderSubmodule R L N) →ₗ[R] M}
    (h : ∀ m < N, ∀ x : L, f ((orderSubmodule R L N).mkQ (HahnSeries.single m (1 : R) ⊗ₜ[R] x)) =
      g ((orderSubmodule R L N).mkQ (HahnSeries.single m (1 : R) ⊗ₜ[R] x))) : f = g := by
  suffices h' : LinearMap.eqLocus (f ∘ₗ (orderSubmodule R L N).mkQ)
      (g ∘ₗ (orderSubmodule R L N).mkQ) = ⊤ from
    LinearMap.ext ((orderSubmodule R L N).mkQ_surjective.forall.2
      (LinearMap.congr_fun (LinearMap.eqLocus_eq_top.1 h')))
  rw [eq_top_iff, ← (isCompl_truncSubmodule_orderSubmodule R L N).sup_eq_top, truncSubmodule_def]
  refine sup_le (Submodule.span_le.2 ?_) fun u hu ↦ ?_
  · rintro _ ⟨m, hm, x, rfl⟩
    exact h m hm x
  · simp [(Submodule.Quotient.mk_eq_zero _).2 hu]

/-- **The polynomial currents with orders in a window.** A polynomial current of order below `N`
and at least `P` is a combination of the modes `t^m ⊗ x` with `P ≤ m < N`. -/
theorem truncSubmodule_inf_orderSubmodule (N P : ℤ) :
    truncSubmodule R L N ⊓ orderSubmodule R L P =
      Submodule.span R
        {u | ∃ m, P ≤ m ∧ m < N ∧ ∃ x : L, u = HahnSeries.single m (1 : R) ⊗ₜ x} := by
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨hu, hu'⟩ := Submodule.mem_inf.mp hu
    -- Split off the modes below `P`; they form a current of order below and at least `P`.
    have hle : truncSubmodule R L N ≤ truncSubmodule R L P ⊔ Submodule.span R
        {u | ∃ m, P ≤ m ∧ m < N ∧ ∃ x : L, u = HahnSeries.single m (1 : R) ⊗ₜ x} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, hm, x, rfl⟩
      by_cases hmP : m < P
      · exact Submodule.mem_sup_left (single_tmul_mem_truncSubmodule R L hmP 1 x)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, not_lt.mp hmP, hm, x, rfl⟩)
    obtain ⟨b, hb, s, hs, rfl⟩ := Submodule.mem_sup.mp (hle hu)
    have hs' : s ∈ orderSubmodule R L P := by
      refine Submodule.span_le.mpr ?_ hs
      rintro _ ⟨m, hPm, -, x, rfl⟩
      exact single_tmul_mem_orderSubmodule R L hPm 1 x
    have hb' : b ∈ orderSubmodule R L P := by simpa using sub_mem hu' hs'
    rw [Submodule.disjoint_def.mp (isCompl_truncSubmodule_orderSubmodule R L P).disjoint b hb hb',
      zero_add]
    exact hs
  · rintro _ ⟨m, hPm, hm, x, rfl⟩
    exact Submodule.mem_inf.mpr
      ⟨single_tmul_mem_truncSubmodule R L hm 1 x, single_tmul_mem_orderSubmodule R L hPm 1 x⟩

/-- A linear map on polynomial currents which vanishes on all modes `t^n ⊗ x` with `n ≥ N` is
unchanged by first truncating polynomial currents below `N`. -/
theorem apply_trunc_ofLoop {V : Type*} [AddCommGroup V] [Module R V] {N : ℤ}
    (g : LieAlgebra.loopAlgebra R ℤ L →ₗ[R] V)
    (hg : ∀ n, N ≤ n → ∀ x, g (AddMonoidAlgebra.single n 1 ⊗ₜ x) = 0)
    (p : LieAlgebra.loopAlgebra R ℤ L) : g (trunc R L N (ofLoop R L p)) = g p := by
  -- The difference has no coefficients below `N`, so it is a sum of modes killed by `g`.
  obtain ⟨v, hv⟩ := (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).symm.surjective
    (p - trunc R L N (ofLoop R L p))
  have hvN (n : ℤ) (hn : n < N) : v n = 0 := by
    have h := congrArg (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L · n) hv
    simp only [LinearEquiv.apply_symm_apply] at h
    simp [h, hn]
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← hv, ← Finsupp.sum_single v, map_finsuppSum,
    map_finsuppSum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  dsimp only
  rw [LieAlgebra.LoopAlgebra.toFinsupp_symm_single,
    hg n (not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hn (hvN n h))]

variable {R L} in
/-- The brackets of `X⁻¹ ⊗ x` with `X ⊗ y` and of `1 ⊗ x` with `1 ⊗ y` agree. -/
lemma lie_single_neg_one_eq_lie_single_zero (x y : L) :
    ⁅(HahnSeries.single (-1) 1 ⊗ₜ x : currentAlgebra R L),
        (HahnSeries.single 1 1 ⊗ₜ y : currentAlgebra R L)⁆ =
      ⁅(HahnSeries.single 0 1 ⊗ₜ x : currentAlgebra R L),
        (HahnSeries.single 0 1 ⊗ₜ y : currentAlgebra R L)⁆ := by
  simp [_root_.LieAlgebra.ExtendScalars.bracket_tmul, HahnSeries.single_mul_single]

variable {R L} in
/-- For a central element `z` of `L`, every current `f ⊗ z` is central. -/
theorem tmul_mem_center (f : R⸨X⸩) {z : L} (hz : z ∈ _root_.LieAlgebra.center R L) :
    (f ⊗ₜ z : currentAlgebra R L) ∈ _root_.LieAlgebra.center R (currentAlgebra R L) := by
  -- Being central over `R⸨X⸩` and over `R` both say that every bracket with `f ⊗ z` vanishes.
  have h := _root_.LieModule.baseChange_maxTrivSubmodule_le R R⸨X⸩ L L
    (Submodule.tmul_mem_baseChange_of_mem f hz)
  rw [_root_.LieModule.mem_maxTrivSubmodule] at h ⊢
  exact h

end Lie

end CurrentAlgebra

end TauCeti
