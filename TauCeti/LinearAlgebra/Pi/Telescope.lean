/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic
import TauCeti.Algebra.Ring.Commute

/-!
# Weighted shifts and telescope maps of sequences

Let `a` be a sequence of elements of a commutative semiring `R` and `M` an `R`-module. The weighted
shift `TauCeti.weightedShift M a` is the endomorphism `(xₖ) ↦ (aₖ • xₖ₊₁)` of the module `ℕ → M`
of sequences in `M`; its `n`-th power multiplies `xₖ₊ₙ` by the product `aₖ ⋯ aₖ₊ₙ₋₁`
(`TauCeti.weightedShift_pow_apply`). When `M` is an additive group, the telescope map
`TauCeti.seqTelescope M a = 1 - weightedShift M a` sends `(xₖ)` to `(xₖ - aₖ • xₖ₊₁)`. It is the
shift map of the tower `M ←a₀ M ←a₁ M ← ⋯`, whose transition `Mₖ₊₁ → Mₖ` is multiplication by
`aₖ`: its kernel is the module of families with `xₖ = aₖ • xₖ₊₁` for all `k`, the limit of the
tower, and its cokernel is `lim¹` of the tower. Through the telescope presentation of a sequential
colimit `R →a₀ R →a₁ R → ⋯`, these maps compute `Hom` and `Ext` out of localizations at countably
generated multiplicative sets, such as the localization of `R[q]` at all `q ^ m - 1`.

If the telescope map is injective and every `aₖ` acts surjectively, then `M = 0`
(`TauCeti.subsingleton_of_injective_seqTelescope`): this is Nakayama's lemma for the tower.
Over a commutative ring, the telescope map of an injective module is surjective
(`TauCeti.surjective_seqTelescope_of_injective_module`): `lim¹` of the tower vanishes.

If the telescope map of a constant sequence `f` is bijective on `M`, then `1 - f • W` is bijective
for every endomorphism `W` of `M` (`Function.Bijective.bijective_one_sub_smul_of_seqTelescope`):
the telescope map sends the orbit `n ↦ Wⁿ x` to the orbit of `(1 - f • W) x`. Applied to
endomorphisms of `ℕ → M`, this shows that the elements `f` whose constant telescope map is
bijective on `M` are closed under multiples `r * f` and sums `f + g`.

## Main definitions

* `TauCeti.weightedShift M a`: the map `(xₖ) ↦ (aₖ • xₖ₊₁)` on `ℕ → M`.
* `TauCeti.seqTelescope M a`: the map `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` on `ℕ → M`.

## Main results

* `TauCeti.weightedShift_pow_apply`: the powers of a weighted shift.
* `Function.Bijective.seqTelescope_symm_compLeft`: when both telescope maps are bijective,
  their inverses commute with a termwise linear map.
* `TauCeti.bijective_seqTelescope_iff_of_linearEquiv`: bijectivity of the telescope map is
  invariant under linear equivalences.
* `TauCeti.subsingleton_of_injective_seqTelescope`: a module with injective telescope map on which
  every `aₖ` acts surjectively is zero.
* `TauCeti.surjective_seqTelescope_of_injective_module`: the telescope map of an injective module is
  surjective.
* `Function.Bijective.bijective_smul_of_dvd_add_one`: if the telescope map of `a` is bijective on
  `M`, then every divisor of all the `aₖ + 1` acts bijectively on `M`.
* `Function.Bijective.bijective_one_sub_smul_of_seqTelescope`: if the telescope map of the
  constant sequence `f` is bijective on `M`, then `1 - f • W` is bijective for every
  `W : Module.End R M`.
* `TauCeti.bijective_seqTelescope_pi`: the telescope map is bijective on a product of modules on
  each of which it is bijective.
* `Function.Bijective.seqTelescope_const_mul`, `Function.Bijective.seqTelescope_const_add`:
  bijectivity of the telescope map of the constant sequence `f` passes to `r * f`, and from `f` and
  `g` to `f + g`.

## References

* `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`
  (`New.Variety.IsCompleteTorsionFree.bijective_one_sub_smul`) in
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>,
  Apache 2.0, Copyright 2026 Anthropic, PBC. The proof of
  `Function.Bijective.bijective_one_sub_smul_of_seqTelescope` is adapted from this lemma, with the
  telescope map in place of derived completeness.
-/

public section

open Finset Function

universe v u

namespace TauCeti

variable {R : Type*} [CommSemiring R]

section WeightedShift

variable {M : Type*} [AddCommMonoid M] [Module R M]

variable (M) in
/-- The weighted shift `(xₖ) ↦ (aₖ • xₖ₊₁)` of a sequence `a` of scalars, on sequences in `M`. -/
def weightedShift (a : ℕ → R) : Module.End R (ℕ → M) :=
  LinearMap.pi fun k ↦ a k • LinearMap.proj (k + 1)

/-- The `k`-th term of the weighted shift of `x` is `aₖ • xₖ₊₁`. -/
@[simp]
theorem weightedShift_apply (a : ℕ → R) (x : ℕ → M) (k : ℕ) :
    weightedShift M a x k = a k • x (k + 1) :=
  (rfl)

/-- The `n`-th power of the weighted shift by `a` multiplies `xₖ₊ₙ` by the product of the `n`
terms of `a` from `aₖ` on. -/
theorem weightedShift_pow_apply (a : ℕ → R) (n : ℕ) (x : ℕ → M) (k : ℕ) :
    (weightedShift M a ^ n) x k = (∏ j ∈ Ico k (k + n), a j) • x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, mul_apply_eq_comp, ih, smul_smul, ← Nat.add_assoc,
      prod_Ico_succ_top (Nat.le_add_right k n)]

end WeightedShift

section SeqTelescope

variable {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

variable (M) in
/-- The telescope map `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of a sequence `a` of scalars, on sequences in `M`.
It is the shift map of the tower `M ←a₀ M ←a₁ M ← ⋯`, whose transition `Mₖ₊₁ → Mₖ` is
multiplication by `aₖ`, so its kernel and cokernel are the `lim` and `lim¹` of this tower. -/
def seqTelescope (a : ℕ → R) : (ℕ → M) →ₗ[R] (ℕ → M) :=
  LinearMap.id - weightedShift M a

/-- The `k`-th term of the telescope of `x` is `xₖ - aₖ • xₖ₊₁`. -/
@[simp]
theorem seqTelescope_apply (a : ℕ → R) (x : ℕ → M) (k : ℕ) :
    seqTelescope M a x k = x k - a k • x (k + 1) :=
  (rfl)

/-- The telescope map is one minus the weighted shift. -/
theorem seqTelescope_eq_one_sub (a : ℕ → R) : seqTelescope M a = 1 - weightedShift M a :=
  (rfl)

/-- The telescope map only depends on the action of the scalars: over an `R`-algebra `S` acting on
`M`, the telescope map of the images of the `aₖ` in `S` is the telescope map of `a`. -/
theorem coe_seqTelescope_algebraMap {S : Type*} [CommSemiring S] [Algebra R S] [Module S M]
    [IsScalarTower R S M] (a : ℕ → R) :
    ⇑(seqTelescope M fun k ↦ algebraMap R S (a k)) = seqTelescope M a := by
  ext x k
  simp

/-- The telescope map of a sequence of scalars commutes with a linear map applied termwise. -/
theorem compLeft_comp_seqTelescope (a : ℕ → R) (g : M →ₗ[R] N) :
    g.compLeft ℕ ∘ₗ seqTelescope M a = seqTelescope N a ∘ₗ g.compLeft ℕ := by
  ext x k
  simp

/-- When both sequence telescope maps are bijective, their inverses commute with a linear map
applied termwise. -/
theorem _root_.Function.Bijective.seqTelescope_symm_compLeft {a : ℕ → R}
    (hM : Bijective (seqTelescope M a)) (hN : Bijective (seqTelescope N a))
    (g : M →ₗ[R] N) (x : ℕ → M) :
    (LinearEquiv.ofBijective (seqTelescope N a) hN).symm (fun j ↦ g (x j)) =
      fun j ↦ g ((LinearEquiv.ofBijective (seqTelescope M a) hM).symm x j) := by
  have h : Function.Semiconj (g.compLeft ℕ) (seqTelescope M a) (seqTelescope N a) :=
    LinearMap.congr_fun (compLeft_comp_seqTelescope a g)
  have hi := h.inverses_right
    (fun x ↦ LinearEquiv.apply_ofBijective_symm_apply (seqTelescope M a) (h := hM) x)
    (fun x ↦ LinearEquiv.ofBijective_symm_apply_apply (seqTelescope N a) (h := hN) x)
  -- Evaluating `compLeft` on a sequence is pointwise application of the linear map.
  exact (hi x).symm

/-- The telescope map of a sequence of scalars is bijective on `M` if and only if it is bijective
on a module linearly equivalent to `M`. -/
theorem bijective_seqTelescope_iff_of_linearEquiv (e : M ≃ₗ[R] N) (a : ℕ → R) :
    Bijective (seqTelescope M a) ↔ Bijective (seqTelescope N a) := by
  have he : Bijective (e.toLinearMap.compLeft ℕ) :=
    ⟨e.injective.comp_left, e.surjective.comp_left⟩
  rw [← Bijective.of_comp_iff' he, ← LinearMap.coe_comp, compLeft_comp_seqTelescope,
    LinearMap.coe_comp, Bijective.of_comp_iff _ he]

/-- **Nakayama's lemma for telescopes.** If the telescope map of `a` is injective on `M` and every
`aₖ` acts surjectively on `M`, then `M = 0`. -/
theorem subsingleton_of_injective_seqTelescope {a : ℕ → R} (h : Injective (seqTelescope M a))
    (ha : ∀ k, Surjective fun y : M ↦ a k • y) : Subsingleton M := by
  choose s hs using ha
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  -- Lift `y` step by step along multiplication by `aₖ` to a family `(xₖ)` with `x₀ = y` and
  -- `xₖ = aₖ • xₖ₊₁`, which the telescope map sends to zero.
  let x : ℕ → M := fun k ↦ Nat.rec (motive := fun _ ↦ M) y (fun k z ↦ s k z) k
  have hx : seqTelescope M a x = seqTelescope M a 0 := by
    ext k
    simp [x, hs]
  exact congrFun (h hx) 0

/-- If the telescope map of `a` is bijective on `M` and `x` divides every `aₖ + 1`, then `x` acts
bijectively on `M`. Indeed every `aₖ` acts as `-1` on the kernel and the cokernel of `x`. -/
theorem _root_.Function.Bijective.bijective_smul_of_dvd_add_one {a : ℕ → R}
    (h : Bijective (seqTelescope M a)) {x : R} (hx : ∀ k, x ∣ a k + 1) :
    Bijective fun y : M ↦ x • y := by
  choose b hb using hx
  -- The telescope map sends the alternating sequence of `y` to a multiple of `x`.
  have halt (y : M) : seqTelescope M a (fun k ↦ (-1 : ℤ) ^ k • y) =
      x • fun k ↦ (-1 : ℤ) ^ k • b k • y := by
    ext k
    simp only [seqTelescope_apply, Pi.smul_apply, pow_succ, mul_neg_one, neg_smul, smul_neg,
      sub_neg_eq_add, smul_comm _ ((-1 : ℤ) ^ k), ← smul_add, smul_smul, ← hb]
    rw [add_smul, one_smul, add_comm]
  refine ⟨(injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom M x)).2 fun y hy ↦ ?_,
    fun y ↦ ?_⟩
  · rw [DistribSMul.toAddMonoidHom_apply] at hy
    have h0 : (fun k ↦ (-1 : ℤ) ^ k • y) = (0 : ℕ → M) := (map_eq_zero_iff _ h.1).1 <| by
      rw [halt]
      ext k
      simp [smul_comm x, hy]
    simpa using congrFun h0 0
  · obtain ⟨v, hv⟩ := h.2 fun k ↦ (-1 : ℤ) ^ k • b k • y
    have hxv : x • v = fun k ↦ (-1 : ℤ) ^ k • y := h.1 (by rw [map_smul, hv, halt])
    exact ⟨v 0, by simpa using congrFun hxv 0⟩

/-- **Neumann invertibility from a bijective telescope.** If the telescope map
`(xₖ) ↦ (xₖ - f • xₖ₊₁)` is bijective on `M`, then `1 - f • W` is bijective for every `R`-linear
endomorphism `W` of `M`. -/
theorem _root_.Function.Bijective.bijective_one_sub_smul_of_seqTelescope {f : R}
    (h : Bijective (seqTelescope M fun _ ↦ f)) (W : Module.End R M) :
    Bijective (1 - f • W : Module.End R M) := by
  -- The telescope map sends the orbit `n ↦ Wⁿ x` to the orbit of `(1 - f • W) x`.
  have horbit (x : M) : seqTelescope M (fun _ ↦ f) (fun n ↦ (W ^ n) x) =
      fun n ↦ (W ^ n) ((1 - f • W) x) := funext fun n ↦ by
    simp [pow_succ]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have h0 : (fun n ↦ (W ^ n) x) = 0 :=
      (map_eq_zero_iff _ h.1).1 <| by rw [horbit, hx]; ext; simp
    simpa using congrFun h0 0
  · -- Solve the telescope equation with right side the orbit of `y`; applying `1 - f • W`
    -- termwise to the solution gives a sequence with the same telescope as this orbit.
    obtain ⟨u, hu⟩ := h.2 fun n ↦ (W ^ n) y
    have hφu : (1 - f • W).compLeft ℕ u = fun n ↦ (W ^ n) y := h.1 <| by
      calc seqTelescope M (fun _ ↦ f) ((1 - f • W).compLeft ℕ u)
          = (1 - f • W).compLeft ℕ (seqTelescope M (fun _ ↦ f) u) :=
            (LinearMap.congr_fun (compLeft_comp_seqTelescope _ (1 - f • W)) u).symm
        _ = fun n ↦ ((1 - f • W) * W ^ n) y := by
            rw [hu]
            funext n
            simp only [LinearMap.compLeft_apply, comp_apply, mul_apply_eq_comp]
        _ = fun n ↦ (W ^ n * (1 - f • W)) y := funext fun n ↦ by
            rw [((Commute.self_pow W n).one_sub_smul_left f).eq]
        _ = _ := (horbit y).symm
    exact ⟨u 0, by
      simpa only [LinearMap.compLeft_apply, comp_apply, pow_zero, one_apply_eq_self] using
        congrFun hφu 0⟩

/-- The telescope map of `a` is bijective on a product of modules on each of which it is
bijective: up to swapping the two indices, it is the product of the telescope maps of the
factors. -/
theorem bijective_seqTelescope_pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {a : ℕ → R} (h : ∀ i, Bijective (seqTelescope (M i) a)) :
    Bijective (seqTelescope (∀ i, M i) a) := by
  have hpi : ⇑(seqTelescope (∀ i, M i) a) = Equiv.piComm (fun (_ : ι) (_ : ℕ) ↦ _) ∘
      Pi.map (fun i ↦ seqTelescope (M i) a) ∘ Equiv.piComm fun (_ : ℕ) (i : ι) ↦ M i := by
    ext x n i
    simp [Equiv.piComm, swap]
  rw [hpi]
  exact (Equiv.bijective _).comp ((Bijective.piMap h).comp (Equiv.bijective _))

/-- If the telescope map `(xₖ) ↦ (xₖ - f • xₖ₊₁)` is bijective on `M`, then so is the telescope
map `(xₖ) ↦ (xₖ - (r * f) • xₖ₊₁)` for every `r`. -/
theorem _root_.Function.Bijective.seqTelescope_const_mul {f : R}
    (h : Bijective (seqTelescope M fun _ ↦ f)) (r : R) :
    Bijective (seqTelescope M fun _ ↦ r * f) := by
  -- The telescope map of `r * f` is `1 - f • W` for the weighted shift `W = (xₖ) ↦ (r • xₖ₊₁)`.
  have hW : seqTelescope M (fun _ ↦ r * f) = 1 - f • weightedShift M (fun _ ↦ r) := by
    ext x n
    simp [smul_smul, mul_comm]
  rw [hW]
  exact (bijective_seqTelescope_pi fun _ : ℕ ↦ h).bijective_one_sub_smul_of_seqTelescope _

/-- If the telescope maps `(xₖ) ↦ (xₖ - f • xₖ₊₁)` and `(xₖ) ↦ (xₖ - g • xₖ₊₁)` are bijective on
`M`, then so is the telescope map `(xₖ) ↦ (xₖ - (f + g) • xₖ₊₁)`. -/
theorem _root_.Function.Bijective.seqTelescope_const_add {f g : R}
    (hf : Bijective (seqTelescope M fun _ ↦ f)) (hg : Bijective (seqTelescope M fun _ ↦ g)) :
    Bijective (seqTelescope M fun _ ↦ f + g) := by
  -- With `T` the telescope map of `f` and `S` the shift, the telescope map of `f + g` is
  -- `T - g • S = T (1 - g • T⁻¹ S)`.
  let T := LinearEquiv.ofBijective (seqTelescope M fun _ ↦ f) hf
  let S : Module.End R (ℕ → M) := weightedShift M fun _ ↦ 1
  have hTT : (T.toLinearMap * T.symm.toLinearMap : Module.End R (ℕ → M)) = 1 := T.comp_symm
  have hT : seqTelescope M (fun _ ↦ f + g) =
      T.toLinearMap * (1 - g • (T.symm.toLinearMap * S)) :=
    calc seqTelescope M (fun _ ↦ f + g) = T.toLinearMap - g • S := by
          ext x n
          simp [T, S, add_smul, sub_sub]
      _ = T.toLinearMap * 1 - g • (T.toLinearMap * T.symm.toLinearMap * S) := by simp [hTT]
      _ = _ := by rw [mul_sub, mul_smul_comm, mul_assoc]
  rw [hT]
  exact T.bijective.comp
    ((bijective_seqTelescope_pi fun _ : ℕ ↦ hg).bijective_one_sub_smul_of_seqTelescope _)

/-- **The telescope map is surjective on injective modules.** For an injective module `M`, every
sequence `(cₙ)` in `M` has the form `cₙ = xₙ - aₙ • xₙ₊₁`. -/
theorem surjective_seqTelescope_of_injective_module {R : Type u} [CommRing R] (a : ℕ → R)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Injective R M] :
    Surjective (seqTelescope M a) := by
  -- The partial sums of the formal solution `xₙ = cₙ + aₙ cₙ₊₁ + aₙ aₙ₊₁ cₙ₊₂ + ⋯` solve these
  -- equations in the module of germs at infinity of sequences in `M`, and the injective module `M`,
  -- embedded as the constant germs, is a retract of this module.
  intro c
  let j : M →ₗ[R] (Filter.atTop : Filter ℕ).Germ M :=
    { toFun x := (x : (Filter.atTop : Filter ℕ).Germ M)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- The constant germ `j y` is by definition the germ of the constant sequence `y`.
  have hj (y : M) : j y = ((fun _ ↦ y : ℕ → M) : (Filter.atTop : Filter ℕ).Germ M) := rfl
  obtain ⟨r, hr⟩ := Module.Injective.out j (fun _ _ h ↦ Filter.Germ.const_inj.1 h) LinearMap.id
  let x (n : ℕ) : (Filter.atTop : Filter ℕ).Germ M :=
    ↑(fun k ↦ ∑ i ∈ Ico n k, (∏ l ∈ Ico n i, a l) • c i)
  have hx (n : ℕ) : x n - a n • x (n + 1) = j (c n) := by
    rw [hj, ← Filter.Germ.coe_smul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
    have h : ∑ i ∈ Ico (n + 1) k, (∏ l ∈ Ico n i, a l) • c i =
        a n • ∑ i ∈ Ico (n + 1) k, (∏ l ∈ Ico (n + 1) i, a l) • c i := by
      rw [smul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [prod_eq_prod_Ico_succ_bot (mem_Ico.1 hi).1, mul_smul]
    simp [sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_le hk), h]
  refine ⟨fun n ↦ r (x n), funext fun n ↦ ?_⟩
  rw [seqTelescope_apply, ← map_smul, ← map_sub, hx, hr, LinearMap.id_apply]

end SeqTelescope

end TauCeti
