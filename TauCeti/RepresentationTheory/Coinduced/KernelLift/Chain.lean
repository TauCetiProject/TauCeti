/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Basic
public import TauCeti.RepresentationTheory.Coinduced.KernelLift

/-!
# Jointly invariant combinations of chains of kernel lifts at free levels

Let `k j` be kernels (`Representation.CoindKernel`) from the smooth coinduced vectors of stage `j`
to those of stage `j + 1`, with levels `K j`. A family `(L x, Φ x)_{x ∈ s}` is **jointly
invariant** if `∑ x, L x (β (⨂ Φ x))` does not change when each datum `Φ x j` is moved by
`ω (a j, a (j + 1))`, for all `a j ∈ K j` that are `1` from stage `m` on and all linear `β`.
At free levels (all stabilizers `φ(H j) ∩ g K j g⁻¹` trivial), the combination of the chains with
data `Φ x`, applied to `f` fixed by `K 0`, is then a plain sum over the tuples of classes in
`φ(H j) \ G j / K j` of products of the kernels at representatives, so a sum of
`∏_{j<m} #(φ(H j) \ G j / K j)` elements of any set containing the admissible values.

## Main definitions and results

* `Representation.CoindKernel.compUpTo_lift_ω`: equivariance of a chain of lifts.
* `Representation.CoindKernel.IsJointlyInvariant` (with `isJointlyInvariant_iff`),
  `Representation.CoindKernel.kernelProduct`, with `kernelProduct_zero`, `kernelProduct_succ` and
  `tensorChainLift_tprod_eq_kernelProduct`.
* `Representation.CoindKernel.IsJointlyInvariant.sum_compUpTo_eq_finsum`,
  `Representation.CoindKernel.IsJointlyInvariant.sum_compUpTo_mem_nsmul`.
* `Representation.CoindKernel.chainₗ`: the chain of the first `m` lifts, linear in the tensor of
  the data, with steps `Representation.CoindKernel.chainStep` (`chainStep_of_lt`), `chainₗ_apply`,
  `chainₗ_tprod` and `chainₗ_tprod_nat`. It needs levels of finite type only below stage `m`, and
  the coefficients of stage `0` only an additive monoid.

The chain is `LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ j)) m f`, that is
`TauCeti.TensorChain.lift` of the lifts on the pure tensor of the data (`lift_tprod_nat`).

## Attribution

Adapted from `New.chain`, `New.IsJointlyInvariant`, `New.kernelProduct`,
`New.IsJointlyInvariant.sum_chain_eq_sum_kernelProduct`, `New.kernelProduct_induction` and
`New.IsJointlyInvariant.sum_chain_mem_nsmul` in
[grh-lean's `New/UpperBound/Objects/LiftChains.lean` at `72fead1`][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC), there for theta kernels between algebraic modular
forms on standard definite unitary groups; here for kernels between smooth vectors of any
coinduced representations.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section
noncomputable section

open TauCeti
open scoped Pointwise TensorProduct

namespace Representation.CoindKernel

section Chain

variable {R : Type*} [CommSemiring R] {H G W S : ℕ → Type*} [∀ j, Group (H j)] [∀ j, Group (G j)]
  [∀ j, TopologicalSpace (G j)] [∀ j, SeparatelyContinuousMul (G j)] [∀ j, AddCommGroup (W j)]
  [∀ j, Module R (W j)] [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {φ : ∀ j, H j →* G j} {σ : ∀ j, Representation R (H j) (W j)}
  (k : ∀ j, CoindKernel (φ j) (φ (j + 1)) (σ j) (σ (j + 1)) (S j))
  {M : Type*} [AddCommGroup M] [Module R M]

/-- **Joint invariance** of `(L x, Φ x)_{x ∈ s}` at stage `m` for the levels `K j`: for every
tuple `a` with `a j ∈ K j`, and `a j = 1` for `j ≥ m`, and every linear map `β` from the tensors of
the first `m` data to the coefficients of stage `m`, moving each datum `Φ x j` by
`ω (a j, a (j + 1))` does not change `∑ x ∈ s, L x (β (⨂ Φ x))`. -/
def IsJointlyInvariant (K : ∀ j, Subgroup (G j)) {X : Type*} (m : ℕ) (s : Finset X)
    (L : X → W m →ₗ[R] M) (Φ : X → ∀ j, S j) : Prop :=
  ∀ a : ∀ j, G j, (∀ j, a j ∈ K j) → (∀ j, m ≤ j → a j = 1) →
    ∀ β : (⨂[R] i : Fin m, S i) →ₗ[R] W m,
      ∑ x ∈ s, L x (β (PiTensorProduct.tprod R fun i : Fin m ↦ (k i).ω (a i, a (i + 1)) (Φ x i))) =
        ∑ x ∈ s, L x (β (PiTensorProduct.tprod R fun i : Fin m ↦ Φ x i))

-- `IsJointlyInvariant` is not exposed; this `Iff.rfl` is its characteristic lemma, so that other
-- modules can introduce and eliminate it.
omit [∀ j, SeparatelyContinuousMul (G j)] in
/-- Unfolding `IsJointlyInvariant`. -/
theorem isJointlyInvariant_iff (K : ∀ j, Subgroup (G j)) {X : Type*} (m : ℕ) (s : Finset X)
    (L : X → W m →ₗ[R] M) (Φ : X → ∀ j, S j) :
    IsJointlyInvariant k K m s L Φ ↔
      ∀ a : ∀ j, G j, (∀ j, a j ∈ K j) → (∀ j, m ≤ j → a j = 1) →
        ∀ β : (⨂[R] i : Fin m, S i) →ₗ[R] W m,
          ∑ x ∈ s, L x (β (PiTensorProduct.tprod R fun i : Fin m ↦
              (k i).ω (a i, a (i + 1)) (Φ x i))) =
            ∑ x ∈ s, L x (β (PiTensorProduct.tprod R fun i : Fin m ↦ Φ x i)) :=
  Iff.rfl

/-- The **product of the first `m` kernels** at the points `g j`, applied to the value of `f` at
`g 0`: factor `j` is `toHom` of the datum `Φ j` moved by `ω (g j, g (j + 1))`. -/
def kernelProduct (Φ : ∀ j, S j) (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule)
    (g : ∀ j, G j) (m : ℕ) : W m :=
  LinearMap.compUpTo (M := W) (fun j ↦ (k j).toHom ((k j).ω (g j, g (j + 1)) (Φ j))) m
    (f.val.val (g 0))

/-- The product of no kernels is the value of `f` at `g 0`. -/
@[simp]
theorem kernelProduct_zero (Φ : ∀ j, S j) (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule)
    (g : ∀ j, G j) : kernelProduct k Φ f g 0 = f.val.val (g 0) :=
  LinearMap.compUpTo_zero_apply _ _

/-- The product of `m + 1` kernels is the last kernel applied to the product of the first `m`. -/
theorem kernelProduct_succ (Φ : ∀ j, S j) (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule)
    (g : ∀ j, G j) (m : ℕ) :
    kernelProduct k Φ f g (m + 1) =
      (k m).toHom ((k m).ω (g m, g (m + 1)) (Φ m)) (kernelProduct k Φ f g m) :=
  LinearMap.compUpTo_succ_apply _ _ _

/-- The product of the first `m` kernels at the points `g j` is linear in the tensor of the data:
it is `TauCeti.TensorChain.lift` of the kernels at the `g j` on the pure tensor of the `Φ j`. -/
theorem tensorChainLift_tprod_eq_kernelProduct (Φ : ∀ j, S j)
    (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule) (g : ∀ j, G j) (m : ℕ) :
    TensorChain.lift (fun j ↦ (k j).toHom ∘ₗ (k j).ω (g j, g (j + 1))) (f.val.val (g 0)) m
        (PiTensorProduct.tprod R fun i : Fin m ↦ Φ i) = kernelProduct k Φ f g m := by
  simp only [TensorChain.lift_tprod_nat, LinearMap.comp_apply, kernelProduct]

/-- The product of the first `m` kernels depends only on the points `g j` with `j ≤ m`. -/
theorem kernelProduct_congr {Φ : ∀ j, S j} {f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule}
    {g g' : ∀ j, G j} {m : ℕ} (h : ∀ j ≤ m, g j = g' j) :
    kernelProduct k Φ f g m = kernelProduct k Φ f g' m := by
  rw [kernelProduct, kernelProduct, h 0 m.zero_le]
  congr 1
  exact LinearMap.compUpTo_congr fun j hj ↦ by simp only [h j hj.le, h (j + 1) hj]

/-- If a property `P` of points and coefficients holds for the values of `f` and each of the first
`m` kernels carries it from stage `j` to stage `j + 1`, it holds for their product. -/
theorem kernelProduct_induction (P : ∀ j, G j → W j → Prop) {Φ : ∀ j, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : G j) (g' : G (j + 1)) (w : W j),
      P j g w → P (j + 1) g' ((k j).toHom ((k j).ω (g, g') (Φ j)) w))
    {f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule} (h_base : ∀ g, P 0 g (f.val.val g))
    (g : ∀ j, G j) : P m (g m) (kernelProduct k Φ f g m) := by
  induction m with
  | zero => simpa only [kernelProduct_zero] using h_base (g 0)
  | succ j ih =>
    rw [kernelProduct_succ]
    exact h_step j j.lt_succ_self _ _ _ (ih fun i hi ↦ h_step i (by omega))

/-- `β` on the first `j` factors, followed by the kernel `k j` at `(a, a')` on the last one. -/
private def stepLift {j : ℕ} (a : G j) (a' : G (j + 1)) (β : (⨂[R] i : Fin j, S i) →ₗ[R] W j) :
    (⨂[R] i : Fin (j + 1), S i) →ₗ[R] W (j + 1) :=
  TensorProduct.lift ((k j).toHom.compl₁₂ ((k j).ω (a, a')) β).flip ∘ₗ
    (PiTensorProduct.finSnocEquiv R fun i : Fin (j + 1) ↦ S i).symm.toLinearMap

omit [∀ j, SeparatelyContinuousMul (G j)] in
private theorem stepLift_tprod {j : ℕ} (a : G j) (a' : G (j + 1))
    (β : (⨂[R] i : Fin j, S i) →ₗ[R] W j) (ψ : ∀ i : Fin (j + 1), S i) :
    stepLift k a a' β (PiTensorProduct.tprod R ψ) =
      (k j).toHom ((k j).ω (a, a') (ψ (Fin.last j)))
        (β (PiTensorProduct.tprod R (Fin.init ψ))) := by
  simp only [stepLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.finSnocEquiv_symm_tprod, TensorProduct.lift.tmul, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply]

omit [∀ j, SeparatelyContinuousMul (G j)] in
/-- `stepLift_tprod` for the restriction to `Fin (j + 1)` of a sequence `ψ`. -/
private theorem stepLift_tprod_nat {j : ℕ} (a : G j) (a' : G (j + 1))
    (β : (⨂[R] i : Fin j, S i) →ₗ[R] W j) (ψ : ∀ i, S i) :
    stepLift k a a' β (PiTensorProduct.tprod R fun i : Fin (j + 1) ↦ ψ i) =
      (k j).toHom ((k j).ω (a, a') (ψ j)) (β (PiTensorProduct.tprod R fun i : Fin j ↦ ψ i)) := by
  simp only [stepLift_tprod, Fin.val_last, Fin.init_def, Fin.val_castSucc]

variable [∀ j, Module ℚ (W j)] [Module ℚ M] {K : ∀ j, Subgroup (G j)}
  (hK : ∀ j, HasFiniteType (φ j).range (K j))

/-- **Equivariance of a chain of lifts**: moving each datum `Φ j` by `ω (a j, a (j + 1))` and
translating `f` by `a 0` translates the chain of length `m` by `a m`. -/
theorem compUpTo_lift_ω (a : ∀ j, G j) (Φ : ∀ j, S j)
    (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule) (m : ℕ) :
    LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) ((k j).ω (a j, a (j + 1)) (Φ j))) m
        ((coind (φ 0) (σ 0)).smoothVectors.toRepresentation (a 0) f) =
      (coind (φ m) (σ m)).smoothVectors.toRepresentation (a m)
        (LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ j)) m f) := by
  induction m with
  | zero => simp only [LinearMap.compUpTo_zero_apply]
  | succ m ih => simp only [LinearMap.compUpTo_succ_apply, ih, lift_equivariant]

omit [∀ j, SeparatelyContinuousMul (G j)] [∀ j, Module ℚ (W j)] [Module ℚ M] in
/-- Absorbing the last kernel at `(a, a')` into the coefficients `L x` keeps joint invariance. -/
private theorem IsJointlyInvariant.comp_toHom {X : Type*} {j : ℕ} {s : Finset X}
    {L : X → W (j + 1) →ₗ[R] M} {Φ : X → ∀ j, S j} (h_inv : IsJointlyInvariant k K (j + 1) s L Φ)
    (a : G j) (a' : G (j + 1)) :
    IsJointlyInvariant k K j s (fun x ↦ L x ∘ₗ (k j).toHom ((k j).ω (a, a') (Φ x j))) Φ := by
  intro c hc hc1 β
  have h := h_inv c hc (fun i hi ↦ hc1 i (by omega)) (stepLift k a a' β)
  refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) (h.trans (Finset.sum_congr rfl fun x _ ↦ ?_))
  · rw [stepLift_tprod_nat k a a' β fun i ↦ (k i).ω (c i, c (i + 1)) (Φ x i), hc1 j le_rfl,
      hc1 (j + 1) (by omega), Prod.mk_one_one, map_one, one_apply_eq_self,
      LinearMap.comp_apply]
  · rw [stepLift_tprod_nat, LinearMap.comp_apply]

omit [Module ℚ M] in
/-- The summed integrand of the last lift of a jointly invariant combination of chains of length
`j + 1` is right invariant under `K j`. -/
private theorem IsJointlyInvariant.integrand_mul_right {X : Type*} {j : ℕ} {s : Finset X}
    {L : X → W (j + 1) →ₗ[R] M} {Φ : X → ∀ j, S j} (h_inv : IsJointlyInvariant k K (j + 1) s L Φ)
    {f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule}
    (hf : K 0 ≤ rightTranslationStabilizer f.val.val) (g' : G (j + 1)) {b : G j} (hb : b ∈ K j)
    (a : G j) :
    ∑ x ∈ s, L x ((k j).toHom ((k j).ω (a * b, g') (Φ x j))
        ((LinearMap.compUpTo (fun i ↦ (k i).lift (hK i) (Φ x i)) j f).val.val (a * b))) =
      ∑ x ∈ s, L x ((k j).toHom ((k j).ω (a, g') (Φ x j))
        ((LinearMap.compUpTo (fun i ↦ (k i).lift (hK i) (Φ x i)) j f).val.val a)) := by
  set c : ∀ i, G i := Pi.mulSingle j b with hc_def
  have hc (i : ℕ) : c i ∈ K i := by
    by_cases hi : i = j
    · subst hi; simpa [hc_def] using hb
    · simp [hc_def, Pi.mulSingle_eq_of_ne hi, one_mem]
  have hcj : c j = b := Pi.mulSingle_eq_same j b
  have hcj' : c (j + 1) = 1 := Pi.mulSingle_eq_of_ne (by omega) b
  -- `β` is the value at `a` of the chain of length `j`.
  let β : (⨂[R] i : Fin j, S i) →ₗ[R] W j := LinearMap.proj a ∘ₗ (coindV (φ j) (σ j)).subtype ∘ₗ
    (coind (φ j) (σ j)).smoothVectors.toSubmodule.subtype ∘ₗ
      TensorChain.lift (fun i ↦ (k i).lift (hK i)) f j
  have hβ (ψ : ∀ i, S i) : β (PiTensorProduct.tprod R fun i : Fin j ↦ ψ i) =
      (LinearMap.compUpTo (fun i ↦ (k i).lift (hK i) (ψ i)) j f).val.val a := by
    simp only [β, LinearMap.comp_apply, TensorChain.lift_tprod_nat, Submodule.subtype_apply,
      LinearMap.proj_apply]
  have he (x : X) := compUpTo_lift_ω k hK c (Φ x) f j
  have hfix : (coind (φ 0) (σ 0)).smoothVectors.toRepresentation (c 0) f = f :=
    (Representation.mem_stabilizer).1 (by
      rw [Subrepresentation.stabilizer_toRepresentation, stabilizer_coind_eq]; exact hf (hc 0))
  simp only [hfix, hcj] at he
  have h := h_inv c hc (fun i hi ↦ Pi.mulSingle_eq_of_ne (by omega) b) (stepLift k a g' β)
  refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) (h.trans (Finset.sum_congr rfl fun x _ ↦ ?_))
  · rw [stepLift_tprod_nat k a g' β fun i ↦ (k i).ω (c i, c (i + 1)) (Φ x i),
      hβ fun i ↦ (k i).ω (c i, c (i + 1)) (Φ x i), he, hcj, hcj', ω_ω, Prod.mk_mul_mk, mul_one,
      Subrepresentation.coe_toRepresentation_apply, coe_coind_apply]
  · rw [stepLift_tprod_nat, hβ]

/-- **A jointly invariant combination of chains at free levels is a plain sum over tuples of
classes.** Let `(L x, Φ x)_{x ∈ s}` be jointly invariant at stage `m`, let the levels `K j`,
`j < m`, be free and let `f` be fixed by `K 0`. Then the value at `g m` of the combination of the
chains is the sum, over the tuples `c` of classes in `φ(H j) \ G j / K j`, `j < m`, of
`∑ x, L x (kernelProduct (Φ x) f q m)`, where `q` lists representatives of the `c j` and then
the points `g j`, `j ≥ m`. -/
theorem IsJointlyInvariant.sum_compUpTo_eq_finsum {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → W m →ₗ[R] M} {Φ : X → ∀ j, S j} (h_inv : IsJointlyInvariant k K m s L Φ)
    (h_free : ∀ j < m, ∀ g : G j, mackeySubgroup g (K j) (φ j).range = ⊥)
    {f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule}
    (hf : K 0 ≤ rightTranslationStabilizer f.val.val) (g : ∀ j, G j) :
    ∑ x ∈ s, L x ((LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ x j)) m f).val.val (g m)) =
      ∑ᶠ c : ∀ j : Fin m, DoubleCoset.Quotient ((φ j).range : Set (G j)) (K j), ∑ x ∈ s,
        L x (kernelProduct k (Φ x) f (fun j ↦ if h : j < m then (c ⟨j, h⟩).out else g j) m) := by
  induction m generalizing g with
  | zero => simp [finsum_unique]
  | succ j ih =>
    have : ∀ i, Finite (DoubleCoset.Quotient ((φ i).range : Set (G i)) (K i)) :=
      fun i ↦ (hK i).finite_doubleCoset
    have : ∀ i, Fintype (DoubleCoset.Quotient ((φ i).range : Set (G i)) (K i)) :=
      fun i ↦ Fintype.ofFinite _
    -- The last lift is a plain sum over the classes `r`; each value is a shorter combination.
    simp only [LinearMap.compUpTo_succ_apply]
    rw [sum_lift_apply_eq_finsum (k j) (hK j) s L (fun x ↦ Φ x j) _ (g (j + 1))
      (h_free j j.lt_succ_self) fun b hb a ↦ h_inv.integrand_mul_right k hK hf (g (j + 1)) hb a]
    have key (r : DoubleCoset.Quotient ((φ j).range : Set (G j)) (K j)) :
        ∑ x ∈ s, L x ((k j).toHom ((k j).ω (r.out, g (j + 1)) (Φ x j))
          ((LinearMap.compUpTo (fun i ↦ (k i).lift (hK i) (Φ x i)) j f).val.val r.out)) =
        ∑ᶠ c : ∀ i : Fin j, DoubleCoset.Quotient ((φ i).range : Set (G i)) (K i), ∑ x ∈ s,
          L x ((k j).toHom ((k j).ω (r.out, g (j + 1)) (Φ x j)) (kernelProduct k (Φ x) f
            (fun i ↦ if h : i < j then (c ⟨i, h⟩).out else Function.update g j r.out i) j)) := by
      have := ih (h_inv.comp_toHom k r.out (g (j + 1))) (fun i hi ↦ h_free i (by omega))
        (Function.update g j r.out)
      rw [Function.update_self] at this
      exact this
    rw [finsum_congr key]
    simp only [finsum_eq_sum_of_fintype]
    rw [← Fintype.sum_prod_type']
    -- A tuple of `j + 1` classes is its last class and the tuple of the first `j`.
    refine (Fintype.sum_equiv (Fin.snocEquiv fun i : Fin (j + 1) ↦
      DoubleCoset.Quotient ((φ i).range : Set (G i)) (K i)).symm _ _ fun c ↦
        Finset.sum_congr rfl fun x _ ↦ ?_).symm
    have he : (Fin.snocEquiv _).symm c = (c (Fin.last j), Fin.init c) :=
      (Equiv.symm_apply_eq _).2 (by rw [Fin.snocEquiv_apply, Fin.snoc_init_self])
    rw [kernelProduct_succ, dite_eq_left (by omega : j < j + 1), dite_eq_right (lt_irrefl (j + 1)),
      he, kernelProduct_congr k (g' := fun i ↦ if h : i < j then (Fin.init c ⟨i, h⟩).out
        else Function.update g j (c (Fin.last j)).out i) fun i hi ↦ ?_]
    -- `⟨j, _⟩` and `Fin.last j` agree only definitionally (`dsimp`): a rewrite of the index is
    -- not type correct, since the type `G j` of the representative depends on it.
    · dsimp only [Fin.last]
    · by_cases hij : i < j
      · rw [dite_eq_left hij, dite_eq_left (by omega : i < j + 1)]
        dsimp only [Fin.init, Fin.castSucc_mk]
      · obtain rfl : i = j := by omega
        rw [dite_eq_right hij, dite_eq_left (by omega : i < i + 1), Function.update_self]
        dsimp only [Fin.last]

/-- **A jointly invariant combination of chains at free levels is a sum of class-many terms.**
Under the hypotheses of `IsJointlyInvariant.sum_compUpTo_eq_finsum`, let a property `P` hold for
the values of `f` and be carried by each kernel `k j` with datum `Φ x j` from stage `j` to stage
`j + 1`, and let `A` contain `∑ x, L x (β (⨂ Φ x))` for every linear `β` such that all
`β (⨂ Φ x)` satisfy `P` at `p`. Then the value at `p` of the combination of the chains is a sum of
`∏ j < m, #(φ(H j) \ G j / K j)` elements of `A`. -/
theorem IsJointlyInvariant.sum_compUpTo_mem_nsmul {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → W m →ₗ[R] M} {Φ : X → ∀ j, S j} (h_inv : IsJointlyInvariant k K m s L Φ)
    (h_free : ∀ j < m, ∀ g : G j, mackeySubgroup g (K j) (φ j).range = ⊥)
    {f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule}
    (hf : K 0 ≤ rightTranslationStabilizer f.val.val) (P : ∀ j, G j → W j → Prop)
    (h_step : ∀ x ∈ s, ∀ j < m, ∀ (g : G j) (g' : G (j + 1)) (w : W j),
      P j g w → P (j + 1) g' ((k j).toHom ((k j).ω (g, g') (Φ x j)) w))
    (h_base : ∀ g, P 0 g (f.val.val g)) {p : G m} {A : Set M}
    (hA : ∀ β : (⨂[R] i : Fin m, S i) →ₗ[R] W m,
      (∀ x ∈ s, P m p (β (PiTensorProduct.tprod R fun i : Fin m ↦ Φ x i))) →
        ∑ x ∈ s, L x (β (PiTensorProduct.tprod R fun i : Fin m ↦ Φ x i)) ∈ A) :
    ∑ x ∈ s, L x ((LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (Φ x j)) m f).val.val p) ∈
      (∏ j ∈ Finset.range m,
        Nat.card (DoubleCoset.Quotient ((φ j).range : Set (G j)) (K j))) • A := by
  have : ∀ j, Finite (DoubleCoset.Quotient ((φ j).range : Set (G j)) (K j)) :=
    fun j ↦ (hK j).finite_doubleCoset
  have : ∀ j, Fintype (DoubleCoset.Quotient ((φ j).range : Set (G j)) (K j)) :=
    fun j ↦ Fintype.ofFinite _
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j, G j, g m = p := ⟨Pi.mulSingle m p, Pi.mulSingle_eq_same m p⟩
  rw [h_inv.sum_compUpTo_eq_finsum k hK h_free hf g, finsum_eq_sum_of_fintype,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ Nat.card (DoubleCoset.Quotient
      ((φ j).range : Set (G j)) (K j))) m, ← Nat.card_pi, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Set.finsetSum_mem_finsetSum _ _ _ fun c _ ↦ ?_
  set q : ∀ j, G j := fun j ↦ if h : j < m then (c ⟨j, h⟩).out else g j
  have hqm : q m = g m := dite_eq_right (lt_irrefl m)
  -- The product of the kernels at `q` is linear in the tensor of the data.
  let β := TensorChain.lift (fun j ↦ (k j).toHom ∘ₗ (k j).ω (q j, q (j + 1))) (f.val.val (q 0)) m
  have hβ (x : X) :
      β (PiTensorProduct.tprod R fun i : Fin m ↦ Φ x i) = kernelProduct k (Φ x) f q m :=
    tensorChainLift_tprod_eq_kernelProduct k (Φ x) f q m
  simpa only [hβ] using hA β fun x hx ↦ by
    rw [hβ, ← hqm]
    exact kernelProduct_induction k P (h_step x hx) h_base q

end Chain

section ChainMap

variable {R : Type*} [CommSemiring R] {H G W S : ℕ → Type*} [∀ j, Group (H j)] [∀ j, Group (G j)]
  [∀ j, TopologicalSpace (G j)] [∀ j, SeparatelyContinuousMul (G j)] [∀ j, AddCommMonoid (W j)]
  [∀ j, Module R (W j)] [∀ j, Module ℚ (W (j + 1))] [∀ j, AddCommMonoid (S j)]
  [∀ j, Module R (S j)] {φ : ∀ j, H j →* G j} {σ : ∀ j, Representation R (H j) (W j)}
  (k : ∀ j, CoindKernel (φ j) (φ (j + 1)) (σ j) (σ (j + 1)) (S j)) {K : ∀ j, Subgroup (G j)}
  {m : ℕ} (hK : ∀ j < m, HasFiniteType (φ j).range (K j))

/-- Step `j` of the chain of the first `m` lifts: the lift `(k j).lift (hK j _)` for `j < m`
(`chainStep_of_lt`), and `0` from stage `m` on, where no level of finite type is assumed. The
coefficients of stage `j + 1` are an additive group through their `ℚ`-module structure. -/
def chainStep (j : ℕ) :
    S j →ₗ[R] (coind (φ j) (σ j)).smoothVectors.toSubmodule →ₗ[R]
      (coind (φ (j + 1)) (σ (j + 1))).smoothVectors.toSubmodule :=
  letI := Module.addCommMonoidToAddCommGroup ℚ (M := W (j + 1))
  if h : j < m then (k j).lift (hK j h) else 0

/-- Below stage `m`, step `j` of the chain is the lift by `k j` at the level `K j`. -/
theorem chainStep_of_lt {j : ℕ} (hj : j < m) :
    chainStep k hK j =
      letI := Module.addCommMonoidToAddCommGroup ℚ (M := W (j + 1))
      (k j).lift (hK j hj) :=
  dite_eq_left hj

/-- The **chain of the first `m` lifts**, linear in the tensor of the data: on `⨂ Φ` it is the
composite of the steps `chainStep k hK j (Φ j)`, that is of the lifts by the `Φ j`
(`chainₗ_tprod`, `chainStep_of_lt`). -/
def chainₗ :
    (⨂[R] i : Fin m, S i) →ₗ[R] (coind (φ 0) (σ 0)).smoothVectors.toSubmodule →ₗ[R]
      (coind (φ m) (σ m)).smoothVectors.toSubmodule :=
  (TensorChain.liftₗ (M := fun j ↦ (coind (φ j) (σ j)).smoothVectors.toSubmodule)
    (chainStep k hK) m).flip

/-- `chainₗ` at a tensor `z` and a vector `f` is the tensor-chain lift of the steps from `f`. -/
theorem chainₗ_apply (z : ⨂[R] i : Fin m, S i)
    (f : (coind (φ 0) (σ 0)).smoothVectors.toSubmodule) :
    chainₗ k hK z f =
      TensorChain.lift (M := fun j ↦ (coind (φ j) (σ j)).smoothVectors.toSubmodule)
        (chainStep k hK) f m z := by
  simp only [chainₗ, LinearMap.flip_apply, TensorChain.liftₗ_apply]

/-- On the pure tensor of a family `Φ` indexed by `Fin m`, `chainₗ` is the multilinear composite
of the steps by the `Φ i`. -/
@[simp]
theorem chainₗ_tprod (Φ : ∀ i : Fin m, S i) :
    chainₗ k hK (PiTensorProduct.tprod R Φ) =
      MultilinearMap.compUpTo (M := fun j ↦ (coind (φ j) (σ j)).smoothVectors.toSubmodule)
        (chainStep k hK) m Φ := by
  ext f
  rw [chainₗ_apply, TensorChain.lift_tprod]

/-- On the pure tensor of the first `m` terms of a sequence `Φ`, `chainₗ` is the composite of the
steps by the `Φ j`. -/
theorem chainₗ_tprod_nat (Φ : ∀ j, S j) :
    chainₗ k hK (PiTensorProduct.tprod R fun i : Fin m ↦ Φ i) =
      LinearMap.compUpTo (fun j ↦ chainStep k hK j (Φ j)) m := by
  ext f
  rw [chainₗ_apply, TensorChain.lift_tprod_nat]

end ChainMap

end Representation.CoindKernel
