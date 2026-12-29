/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.Jacobi
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.LocalizedAction
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.WeightCompletion

/-!
# P(1) compatible logarithmic reconstruction: PairedCompatibility

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- Reconstruction from the actual restricted-dual pairing at the zero logarithm. -/

public section

noncomputable section

open scoped DirectSum TensorProduct
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ] [∀ c, FiniteDimensional ℂ (Weight D c)]

abbrev PairedMap (D : A.WeakModule P) :=
  RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N)

/-- The HLZ grading restriction uses each separate integer translate of a complex weight. -/
def PairedGradingRestricted (J : PairedMap (M := M) (N := N) D) : Prop :=
  ∀ (x : M) (y : N) (g : ℂ), ∃ T : ℕ, ∀ i : ℕ, T ≤ i →
    ∀ f : Module.Dual ℂ (Weight D (g - (i : ℂ))),
      J (DirectSum.lof ℂ ℂ (fun c ↦ Module.Dual ℂ (Weight D c)) (g - (i : ℂ)) f)
        (x ⊗ₜ[ℂ] y) = 0

/-- The constant block is the actual paired projection at mode a+b−c−1. -/
def pairedZero (J : PairedMap (M := M) (N := N) D) (a b c : ℂ) :
    Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c :=
  (TensorProduct.curry (projection D c ∘ₗ fromTensorDual D J)).compl₁₂
    (Weight B a).subtype (Weight C b).subtype

theorem pairedZero_apply (J : PairedMap (M := M) (N := N) D)
    (a b c : ℂ) (x : Weight B a) (y : Weight C b) :
    pairedZero J a b c x y = fromTensorDual D J ((x : M) ⊗ₜ[ℂ] (y : N)) c := by
  rfl

/-- Grading restriction for the paired map is equivalent to the corresponding downward
vanishing of its completion, by separation on the actual output weights. -/
theorem pairedGradingRestricted_iff (J : PairedMap (M := M) (N := N) D) :
    PairedGradingRestricted J ↔
      ∀ (x : M) (y : N) (g : ℂ), ∃ T : ℕ, ∀ i : ℕ, T ≤ i →
        fromTensorDual D J (x ⊗ₜ[ℂ] y) (g - (i : ℂ)) = 0 := by
  constructor
  · intro h x y g
    obtain ⟨T, hT⟩ := h x y g
    refine ⟨T, fun i hi ↦ ?_⟩
    apply (Module.evalEquiv ℂ (Weight D (g - (i : ℂ)))).injective
    apply LinearMap.ext
    intro f
    simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply, fromTensorDual_weight,
      LinearMap.zero_apply, map_zero] using hT i hi f
  · intro h x y g
    obtain ⟨T, hT⟩ := h x y g
    refine ⟨T, fun i hi f ↦ ?_⟩
    rw [← fromTensorDual_weight, hT i hi, map_zero]

/-- The actual mode-relative L(0) defect is the three nilpotent actions on the block. -/
theorem coe_pairedZero_defect (J : PairedMap (M := M) (N := N) D)
    (a b c r : ℂ) (hr : r = a + b - c - 1) (x : Weight B a) (y : Weight C b) :
    let I := TensorProduct.curry ((Weight D c).subtype ∘ₗ projection D c ∘ₗ fromTensorDual D J)
    ((weightDefect a b c (pairedZero J a b c) x y : Weight D c) : P) =
      D.L 0 (I x y) - I (B.L 0 x) y - I x (C.L 0 y) + (r + 1) • I x y := by
  dsimp only
  rw [weightDefect, bilinearDefect_apply]
  let I := TensorProduct.curry ((Weight D c).subtype ∘ₗ projection D c ∘ₗ fromTensorDual D J)
  simp only [Submodule.coe_sub, coe_nilpotentPart_apply, pairedZero_apply]
  change D.L 0 (I x y) - c • I x y -
      I (B.L 0 x - a • (x : M)) y - I x (C.L 0 y - b • (y : N)) = _
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hr]
  module

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

private def factorialBlock {X : Type*} [AddCommGroup X] [Module ℂ X]
    (E : Module.End ℂ X) (hE : IsNilpotent E) (x : X) : ℕ →₀ X :=
  Finsupp.onFinset (Finset.range hE.choose) (fun k ↦ (k.factorial : ℂ)⁻¹ • (E ^ k) x)
    (fun k hk ↦ by
      by_contra hn
      have hle : hE.choose ≤ k := by simpa using hn
      exact hk (by rw [pow_eq_zero_of_le hle hE.choose_spec, LinearMap.zero_apply, smul_zero]))

/-- Every log coefficient is the factorial power of the actual three-slot defect. -/
def pairedLogBlocks (J : PairedMap (M := M) (N := N) D) : Blocks B C D :=
  fun a b c ↦ factorialBlock (weightDefect a b c) (isNilpotent_weightDefect a b c)
    (pairedZero J a b c)

theorem pairedLogBlocks_apply (J : PairedMap (M := M) (N := N) D)
    (a b c : ℂ) (k : ℕ) :
    pairedLogBlocks (B := B) (C := C) J a b c k =
      (k.factorial : ℂ)⁻¹ • (weightDefect a b c ^ k) (pairedZero J a b c) := by
  rw [pairedLogBlocks, factorialBlock, Finsupp.onFinset_apply]

theorem pairedLogBlocks_recurrence (J : PairedMap (M := M) (N := N) D) :
    HasWeightRecurrence (pairedLogBlocks (B := B) (C := C) J) := by
  intro a b c k
  simp only [pairedLogBlocks_apply, map_smul, smul_smul, pow_succ',
    mul_apply_eq_comp]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k), one_mul]

/-- The cutoff may be chosen for the full input weight pair and every log degree. -/
theorem pairedLogBlocks_truncated (J : PairedMap (M := M) (N := N) D)
    (h : PairedGradingRestricted J) (a b g : ℂ) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k,
      pairedLogBlocks (B := B) (C := C) J a b (g - (i : ℂ)) k = 0 := by
  let G (i : ℕ) : Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] P :=
    (pairedZero J a b (g - (i : ℂ))).compr₂ (Weight D (g - (i : ℂ))).subtype
  obtain ⟨T, hT⟩ := exists_uniform_bilinear_cutoff (fun i _ ↦ G i) (fun x y ↦ by
    obtain ⟨T, hT⟩ := (pairedGradingRestricted_iff J).mp h (x : M) (y : N) g
    refine ⟨T, fun i hi _ ↦ ?_⟩
    simp [G, pairedZero_apply, hT i hi])
  refine ⟨T, fun i hi k ↦ ?_⟩
  have hzero : pairedZero (B := B) (C := C) J a b (g - (i : ℂ)) = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact DFunLike.congr_fun (DFunLike.congr_fun (hT i hi 0) x) y
  rw [pairedLogBlocks_apply, hzero, map_zero, smul_zero]

/-- At P(1) the reconstructed polynomial evaluates to the paired completion on all inputs. -/
theorem evaluateCompleted_pairedLogBlocks (J : PairedMap (M := M) (N := N) D)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (x : M) (y : N) :
    evaluateCompleted hB hC (pairedLogBlocks J) 0 x y = fromTensorDual D J (x ⊗ₜ[ℂ] y) := by
  let I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D := TensorProduct.curry (fromTensorDual D J)
  suffices evaluateCompleted hB hC (pairedLogBlocks J) 0 = I by
    rw [this]
    rfl
  have h₁ := hB.submodule_iSup_eq_top
  have h₂ := hC.submodule_iSup_eq_top
  apply LinearMap.ext
  intro x
  have hx : x ∈ iSup (Weight B) := by rw [h₁]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    apply LinearMap.ext
    intro y
    have hy : y ∈ iSup (Weight C) := by rw [h₂]; trivial
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      funext c
      rw [evaluateCompleted_weight hB hC _ 0 a b c ⟨x, hx⟩ ⟨y, hy⟩, evaluateWeightBlock_zero,
        pairedLogBlocks_apply]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
      exact pairedZero_apply J a b c ⟨x, hx⟩ ⟨y, hy⟩
    | zero => simp
    | add y y' _ _ hy hy' => rw [map_add, map_add, hy, hy']
  | zero => simp
  | add x x' _ _ hx hx' => rw [map_add, map_add, hx, hx']

/-- Pair the genuine P(1) evaluation with the actual supported dual. -/
def tensorDualOfBlocks (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (F : Blocks B C D) : PairedMap (M := M) (N := N) D :=
  toTensorDual D (TensorProduct.lift (evaluateCompleted hB hC F 0))

omit [∀ c, FiniteDimensional ℂ (Weight D c)] [∀ a, FiniteDimensional ℂ (Weight B a)]
  [∀ b, FiniteDimensional ℂ (Weight C b)] in
@[simp] theorem tensorDualOfBlocks_apply (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (F : Blocks B C D)
    (x : M) (y : N) (f : RestrictedDual D) :
    tensorDualOfBlocks hB hC F f (x ⊗ₜ[ℂ] y) = pairing D (evaluateCompleted hB hC F 0 x y) f := by
  rw [tensorDualOfBlocks, toTensorDual_apply, TensorProduct.lift.tmul]

/-- Reconstructing and pairing returns the original map on its whole tensor domain. -/
theorem tensorDualOfBlocks_pairedLogBlocks (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (J : PairedMap (M := M) (N := N) D) :
    tensorDualOfBlocks hB hC (pairedLogBlocks J) = J := by
  apply LinearMap.ext
  intro f
  apply TensorProduct.ext'
  intro x y
  rw [tensorDualOfBlocks_apply, evaluateCompleted_pairedLogBlocks, pairing_fromTensorDual]

/-- An existing recurrent family is recovered in every log degree. -/
theorem pairedLogBlocks_tensorDualOfBlocks (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (F : Blocks B C D) (hF : HasWeightRecurrence F) :
    pairedLogBlocks (B := B) (C := C) (tensorDualOfBlocks hB hC F) = F := by
  let J := tensorDualOfBlocks hB hC F
  let G : {G : Blocks B C D // HasWeightRecurrence G} :=
    ⟨pairedLogBlocks J, pairedLogBlocks_recurrence J⟩
  let H : {G : Blocks B C D // HasWeightRecurrence G} := ⟨F, hF⟩
  suffices h : G = H from congrArg Subtype.val h
  apply evaluateCompleted_injective hB hC 0
  change evaluateCompleted hB hC (pairedLogBlocks (tensorDualOfBlocks hB hC F)) 0 =
    evaluateCompleted hB hC F 0
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [evaluateCompleted_pairedLogBlocks]
  apply pairing_injective (B := D)
  apply LinearMap.ext
  intro f
  rw [pairing_fromTensorDual, tensorDualOfBlocks_apply]

end TauCeti.VertexOperator.WeightCompletion

/- The unit-point raw coproduct coefficient on a genuinely supported dual vector. -/

public section

noncomputable section

open scoped DirectSum TensorProduct VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ]

/-- The transpose of the original native mode, restricted to a supported output weight. -/
@[expose] def transposeWeightMode {d : ℤ} {u : V} (hu : u ∈ A.grading d) (p : ℤ) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)) : RestrictedDual D :=
  let e := c - ((d - p - 1 : ℤ) : ℂ)
  DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) e
    (f.comp (weightModeAt D hu p e c (by dsimp [e]; ring)))

/-- Raw mode intertwining is tested on genuine single-weight supported functionals. -/
@[expose] def PairedCoproductIntertwines (J : PairedMap (M := M) (N := N) D) : Prop :=
  ∀ (d : ℤ) (u : V) (hu : u ∈ A.grading d) (p : ℤ) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)),
    coproductDual B C u p (J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)) =
      J (transposeWeightMode hu p c f)

variable [∀ c, FiniteDimensional ℂ (Weight D c)]

/-- Intertwining a raw mode gives precisely the dual test of the completed outside branch. -/
theorem paired_outsideMode (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (p : ℤ) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)) (x : M) (y : N) :
    let e := c - ((d - p - 1 : ℤ) : ℂ)
    f (weightModeAt D hu p e c (by dsimp [e]; ring)
      (fromTensorDual D J (x ⊗ₜ[ℂ] y) e)) =
      coproductDual B C u p (J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f))
        (x ⊗ₜ[ℂ] y) := by
  rw [hJ d u hu p c f]
  dsimp only
  unfold transposeWeightMode
  rw [← fromTensorDual_weight]
  rfl

omit [DecidableEq ℂ] in
private theorem paired_right_sign (n : ℤ) (i : ℕ) :
    (-1 : ℂ) ^ (n + (i : ℤ)) = (-1 : ℂ) ^ (n - (i : ℤ)) := by
  have hs : (n + (i : ℤ)).negOnePow = (n - (i : ℤ)).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨(i : ℤ), by omega⟩
  rw [← Int.cast_negOnePow, ← Int.cast_negOnePow, hs]

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

theorem paired_deltaTerm {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (m n : ℤ) (i : ℕ) (c : ℂ) (f : Module.Dual ℂ (Weight D c)) (x : M) (y : N) :
    let g := J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)
    f (nativeJacobiTerm hu n (pairedLogBlocks J) c m hB hC 0 1 i x y) =
      outsideTerm B C u m n g x y i - leftTerm B u m n g x y i - rightTerm C u m n g x y i := by
  dsimp only
  let p : ℤ := m + n - i
  let e : ℂ := c - ((d - p - 1 : ℤ) : ℂ)
  let I := fromTensorDual D J
  have hv : nativeJacobiTerm hu n (pairedLogBlocks J) c m hB hC 0 1 i x y =
      ((-1 : ℂ) ^ i * Ring.choose n i) •
        weightModeAt D hu p e c (by dsimp [e]; ring) (I (x ⊗ₜ[ℂ] y) e) -
      (Ring.choose m i : ℂ) • I ((((B.field u)[[n + (i : ℤ)]]) x) ⊗ₜ[ℂ] y) c -
      ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) •
        I (x ⊗ₜ[ℂ] (((C.field u)[[m + (i : ℤ)]]) y)) c := by
    apply Subtype.ext
    rw [coe_nativeJacobiTerm_apply]
    simp only [one_zpow, mul_one, TauCeti.VertexOperator.Pz.iterate_signed_choose,
      evaluateCompleted_pairedLogBlocks, Submodule.coe_sub, Submodule.coe_smul,
      coe_weightModeAt_apply, TauCeti.Ring.choose_intCast, I, p, e]
  rw [hv]
  simp only [map_sub, map_smul, smul_eq_mul, I]
  rw [paired_outsideMode J hJ hu p c f x y, fromTensorDual_weight, fromTensorDual_weight,
    paired_right_sign]
  simp only [outsideTerm, leftTerm, rightTerm, TauCeti.Ring.choose_intCast, p, mul_comm ((-1 : ℂ) ^ (n - (i : ℤ)))]

/-- The exact pointwise support condition of the logarithmic Jacobi equations. -/
theorem pairedLogBlocks_pointwise_truncated
    (J : PairedMap (M := M) (N := N) D) (hgrade : PairedGradingRestricted J)
    (a b : ℂ) (x : Weight B a) (y : Weight C b) (g : ℂ) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, pairedLogBlocks J a b (g - (i : ℂ)) k x y = 0 := by
  obtain ⟨K, hK⟩ := pairedLogBlocks_truncated (B := B) (C := C) J hgrade a b g
  exact ⟨K, fun i hi k ↦ by rw [hK i hi k, LinearMap.zero_apply, LinearMap.zero_apply]⟩

/-- Pairing the full, finite completed coefficient gives exactly the three raw sums. -/
theorem paired_nativeCoeff_dual {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
    (hgrade : PairedGradingRestricted J)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (m n : ℤ) (c : ℂ) (f : Module.Dual ℂ (Weight D c)) (x : M) (y : N)
    (ht : RhoTruncated B C u
      (J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f))) :
    let g := J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)
    f (nativeJacobiCoeff hu n (pairedLogBlocks J) c m hB hC 0 1 (pairedLogBlocks_recurrence J)
      Complex.exp_zero (pairedLogBlocks_pointwise_truncated J hgrade) x y) =
      (∑ᶠ i, outsideTerm B C u m n g x y i) - (∑ᶠ i, leftTerm B u m n g x y i) -
        (∑ᶠ i, rightTerm C u m n g x y i) := by
  dsimp only
  obtain ⟨K, hK, he⟩ := nativeJacobiCoeff_eq_finsum hu n (pairedLogBlocks J) c m hB hC 0 1
    (pairedLogBlocks_recurrence J) Complex.exp_zero (pairedLogBlocks_pointwise_truncated J hgrade) x y
  let f₀ := DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f
  let O := fun i ↦ outsideTerm B C u m n (J f₀) x y i
  let I := fun i ↦ leftTerm B u m n (J f₀) x y i
  let R := fun i ↦ rightTerm C u m n (J f₀) x y i
  have ho : O.HasFiniteSupport := outsideTerm_support B C u m n (J f₀) ht x y
  have hi : I.HasFiniteSupport := leftTerm_support B u m n (J f₀) x y
  have hr : R.HasFiniteSupport := rightTerm_support C u m n (J f₀) x y
  rw [← he]
  let E := f.toAddMonoidHom
  change E (∑ᶠ i, nativeJacobiTerm hu n (pairedLogBlocks J) c m hB hC 0 1 i x y) = _
  rw [E.map_finsum (TauCeti.hasFiniteSupport_of_forall_eq_zero K hK)]
  calc
    _ = ∑ᶠ i, (O i - I i - R i) :=
      finsum_congr fun i ↦ paired_deltaTerm hu J hJ hB hC m n i c f x y
    _ = _ := by
      have hoi : Function.HasFiniteSupport (O - I) := (ho.union hi).subset (Function.support_sub _ _)
      change (∑ᶠ i, ((O - I) i - R i)) = _
      rw [finsum_sub_distrib hoi hr]
      change (∑ᶠ i, (O i - I i)) - (∑ᶠ i, R i) = _
      rw [finsum_sub_distrib ho hi]

/-- The all-state unit-point identity follows from the actual raw formal actions. -/
theorem paired_completedJacobi
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
    (hgrade : PairedGradingRestricted J)
    (ht : ∀ f u, RhoTruncated B C u (J f))
    (hc : ∀ f, FullRhoCompatibility B C (J f))
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (m n : ℤ) (u : V) (c : ℂ) :
    stateJacobiCoeff hB hC (pairedLogBlocks J) n m 0 1 c (pairedLogBlocks_recurrence J)
      Complex.exp_zero (pairedLogBlocks_pointwise_truncated J hgrade) u = 0 := by
  apply stateJacobiCoeff_eq_zero_of_homogeneous
  intro d v hv
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv ℂ (Weight D c)).injective
  apply LinearMap.ext
  intro f
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.zero_apply, map_zero]
  rw [paired_nativeCoeff_dual hv J hJ hgrade hB hC m n c f x y (ht _ v)]
  rw [hc _ v m n x y, add_sub_cancel_left, sub_self]

/-- On a homogeneous state and a supported weight test the completed equality implies
the raw compatibility coefficient, using the existing genuine finite supports. -/
theorem paired_rawCoeff_of_completed {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
    (hgrade : PairedGradingRestricted J)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (m n : ℤ) (c : ℂ) (f : Module.Dual ℂ (Weight D c)) (x : M) (y : N)
    (ht : RhoTruncated B C u
      (J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)))
    (hzero : nativeJacobiCoeff hu n (pairedLogBlocks J) c m hB hC 0 1 (pairedLogBlocks_recurrence J)
      Complex.exp_zero (pairedLogBlocks_pointwise_truncated J hgrade) = 0) :
    let g := J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)
    (∑ᶠ i, outsideTerm B C u m n g x y i) = (∑ᶠ i, leftTerm B u m n g x y i) +
      (∑ᶠ i, rightTerm C u m n g x y i) := by
  have he := paired_nativeCoeff_dual hu J hJ hgrade hB hC m n c f x y ht
  simp only [hzero, LinearMap.zero_apply, map_zero] at he
  dsimp only at he ⊢
  linear_combination -he


end TauCeti.VertexOperator.WeightCompletion

/- The uniform raw tail from the actual target's per-coset lower bound. -/

public section

noncomputable section

open scoped DirectSum TensorProduct
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ]

/-- Each weight coset has a lower cutoff for actual generalized weights. -/
@[expose] def WeightCosetsLowerTruncated (D : A.WeakModule P) : Prop :=
  ∀ g : ℂ, ∃ K : ℕ, ∀ i : ℕ, K ≤ i → Weight D (g - (i : ℂ)) = ⊥

/-- A lower cutoff in the original module gives a uniform tail on the genuine transpose. -/
theorem transposeWeightMode_truncated (hD : WeightCosetsLowerTruncated D)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)) :
    ∃ Q : ℤ, ∀ p : ℤ, p ≤ Q → transposeWeightMode hu p c f = 0 := by
  obtain ⟨K, hK⟩ := hD (c - (d : ℂ) + 1)
  refine ⟨-(K : ℤ), fun p hp ↦ ?_⟩
  let i := (-p).toNat
  have hi : (i : ℤ) = -p := Int.toNat_of_nonneg (by omega)
  have hle : K ≤ i := by omega
  let e : ℂ := c - ((d - p - 1 : ℤ) : ℂ)
  have he : e = c - (d : ℂ) + 1 - (i : ℂ) := by
    have hic : (i : ℂ) = -(p : ℂ) := by exact_mod_cast hi
    dsimp [e]
    push_cast
    rw [hic]
    ring
  have hz : Weight D e = ⊥ := he.symm ▸ hK i hle
  have hm : f.comp (weightModeAt D hu p e c (by dsimp [e]; ring)) = 0 := by
    apply LinearMap.ext
    intro z
    have hmem : (z : P) ∈ (⊥ : Submodule ℂ P) := hz ▸ z.property
    have hz' : z = 0 := Subtype.ext (by simpa using hmem)
    rw [hz', map_zero, LinearMap.zero_apply]
  change DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) e
    (f.comp (weightModeAt D hu p e c (by dsimp [e]; ring))) = 0
  rw [hm, map_zero]

/-- Pairing transfers that cutoff to the whole tensor functional, uniformly on its inputs. -/
theorem paired_rawTruncated_lof (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)) :
    RhoTruncated B C u (J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)) := by
  obtain ⟨Q, hQ⟩ := transposeWeightMode_truncated hD hu c f
  exact ⟨Q, fun p hp ↦ by rw [hJ d u hu p c f, hQ p hp, map_zero]⟩

end TauCeti.VertexOperator.WeightCompletion

/- Recovery of the genuine raw action from the full unit-point Jacobi family. -/

public section

noncomputable section

open scoped DirectSum TensorProduct VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ] [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

private theorem paired_nativeJacobiTerm_eq
    (J : PairedMap (M := M) (N := N) D)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (p : ℤ) (c : ℂ) (x : M) (y : N) (i : ℕ) :
    let I := fromTensorDual D J
    let e : ℂ := c - ((d - p - 1 : ℤ) : ℂ)
    let T := weightModeAt D hu p e c (by dsimp [e]; ring)
    let U : M →ₗ[ℂ] Weight D c := (TensorProduct.curry (projection D c ∘ₗ I)).flip y
    let O : Weight D c := T (I (x ⊗ₜ[ℂ] y) e)
    let R : Weight D c := I (x ⊗ₜ[ℂ] ((C.field u)[[p]]) y) c
    let S (i : ℕ) : M := Ring.choose p i • ((B.field u)[[(i : ℤ)]]) x
    let Q (i : ℕ) : Weight D c := if i = 0 then O - R else 0
    nativeJacobiTerm hu 0 (pairedLogBlocks J) c p hB hC 0 1 i x y = Q i - U (S i) := by
  dsimp only
  apply Subtype.ext
  rw [coe_nativeJacobiTerm_apply]
  simp only [one_zpow, mul_one, TauCeti.VertexOperator.Pz.iterate_signed_choose,
    evaluateCompleted_pairedLogBlocks, Submodule.coe_sub, LinearMap.flip_apply,
    TensorProduct.curry_apply, LinearMap.comp_apply, projection, LinearMap.proj_apply,
    TensorProduct.smul_tmul, zero_add]
  by_cases hi : i = 0
  · subst i
    have hweight : c - ((d - (p + 0 - (0 : ℕ)) - 1 : ℤ) : ℂ) =
        c - ((d - p - 1 : ℤ) : ℂ) := by push_cast; ring
    rw [hweight]
    simp [coe_weightModeAt_apply]
    abel
  · have hz : Ring.choose (0 : ℤ) i = 0 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi), Nat.cast_zero]
    simp [hz, hi, Int.cast_smul_eq_zsmul ℂ]

private theorem paired_leading_term_eq
    (J : PairedMap (M := M) (N := N) D) (hgrade : PairedGradingRestricted J)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (p : ℤ) (c : ℂ) (x : M) (y : N)
    (hj : nativeJacobiCoeff hu 0 (pairedLogBlocks J) c p hB hC 0 1
      (pairedLogBlocks_recurrence J) Complex.exp_zero
      (pairedLogBlocks_pointwise_truncated J hgrade) = 0) :
    let I := fromTensorDual D J
    let e : ℂ := c - ((d - p - 1 : ℤ) : ℂ)
    let T := weightModeAt D hu p e c (by dsimp [e]; ring)
    let U : M →ₗ[ℂ] Weight D c := (TensorProduct.curry (projection D c ∘ₗ I)).flip y
    T (I (x ⊗ₜ[ℂ] y) e) = U (translatedMode B u p x) +
      I (x ⊗ₜ[ℂ] ((C.field u)[[p]]) y) c := by
  dsimp only
  let I := fromTensorDual D J
  let e : ℂ := c - ((d - p - 1 : ℤ) : ℂ)
  let T := weightModeAt D hu p e c (by dsimp [e]; ring)
  let U : M →ₗ[ℂ] Weight D c := (TensorProduct.curry (projection D c ∘ₗ I)).flip y
  let O : Weight D c := T (I (x ⊗ₜ[ℂ] y) e)
  let R : Weight D c := I (x ⊗ₜ[ℂ] ((C.field u)[[p]]) y) c
  let S (i : ℕ) : M := Ring.choose p i • ((B.field u)[[(i : ℤ)]]) x
  have hS : Function.HasFiniteSupport S := translatedMode_support B u p x
  have hUS : (fun i ↦ U (S i)).HasFiniteSupport :=
    hS.subset fun i hi hz ↦ hi (by change U (S i) = 0; rw [hz, map_zero])
  let Q (i : ℕ) : Weight D c := if i = 0 then O - R else 0
  have hQ : Function.HasFiniteSupport Q :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero 1 (fun i hi ↦ by simp [Q, show i ≠ 0 by omega])
  have hterm (i : ℕ) : nativeJacobiTerm hu 0 (pairedLogBlocks J) c p hB hC 0 1 i x y =
      Q i - U (S i) := by
    exact paired_nativeJacobiTerm_eq J hB hC hu p c x y i
  obtain ⟨_, _, hsum⟩ := nativeJacobiCoeff_eq_finsum hu 0 (pairedLogBlocks J) c p hB hC 0 1
    (pairedLogBlocks_recurrence J) Complex.exp_zero
    (pairedLogBlocks_pointwise_truncated J hgrade) x y
  rw [hj, LinearMap.zero_apply, LinearMap.zero_apply, finsum_congr hterm,
    finsum_sub_distrib hQ hUS] at hsum
  have hq : (∑ᶠ i, Q i) = O - R := by
    change (∑ᶠ i : ℕ, if i = 0 then O - R else 0) = _
    rw [finsum_eq_single _ 0] <;> simp_all
  have hmap : (∑ᶠ i, U (S i)) = U (translatedMode B u p x) := by
    calc
      _ = U (∑ᶠ i, S i) := (U.toAddMonoidHom.map_finsum hS).symm
      _ = U (translatedMode B u p x) := congrArg U (translatedMode_apply_finsum B u p x).symm
  rw [hq, hmap] at hsum
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hsum)

/-- The n=0 coefficient recovers the raw mode for every signed outer index. -/
theorem pairedCoproductIntertwines_of_completedJacobi
    (J : PairedMap (M := M) (N := N) D)
    (hgrade : PairedGradingRestricted J)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hjac : ∀ p u c, stateJacobiCoeff hB hC (pairedLogBlocks J) 0 p 0 1 c
      (pairedLogBlocks_recurrence J) Complex.exp_zero
      (pairedLogBlocks_pointwise_truncated J hgrade) u = 0) :
    PairedCoproductIntertwines (B := B) (C := C) J := by
  intro d u hu p c f
  apply TensorProduct.ext'
  intro x y
  let I := fromTensorDual D J
  let e : ℂ := c - ((d - p - 1 : ℤ) : ℂ)
  let T := weightModeAt D hu p e c (by dsimp [e]; ring)
  let U : M →ₗ[ℂ] Weight D c := (TensorProduct.curry (projection D c ∘ₗ I)).flip y
  let O : Weight D c := T (I (x ⊗ₜ[ℂ] y) e)
  let R : Weight D c := I (x ⊗ₜ[ℂ] ((C.field u)[[p]]) y) c
  have hj := hjac p u c
  rw [stateJacobiCoeff_of_mem hB hC (pairedLogBlocks J) 0 p 0 1 c
    (pairedLogBlocks_recurrence J) Complex.exp_zero (pairedLogBlocks_pointwise_truncated J hgrade) hu] at hj
  have heq : O = U (translatedMode B u p x) + R :=
    paired_leading_term_eq J hgrade hB hC hu p c x y hj
  rw [coproductDual_apply_tmul, ← fromTensorDual_weight, ← fromTensorDual_weight]
  unfold transposeWeightMode
  rw [← fromTensorDual_weight]
  change f (U (translatedMode B u p x)) + f R = f O
  rw [← map_add, heq]

end TauCeti.VertexOperator.WeightCompletion

/- Logarithmic identities of the compatible paired reconstruction. -/

public section

noncomputable section

open scoped DirectSum TensorProduct VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ] [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  (J : PairedMap (M := M) (N := N) D)
  (hJ : PairedCoproductIntertwines (B := B) (C := C) J)
  (hgrade : PairedGradingRestricted J)
  (ht : ∀ f u, RhoTruncated B C u (J f))
  (hc : ∀ f, FullRhoCompatibility B C (J f))
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

include hJ hgrade ht hc in
/-- Compatible action yields every complex mode and log degree of the full Jacobi family. -/
theorem paired_logJacobi (m n : ℤ) (u : V) (r : ℂ) (k : ℕ) :
    stateLogJacobiCoeff hB hC (pairedLogBlocks J) n m u r k = 0 := by
  apply (stateJacobi_eq_zero_iff hB hC (pairedLogBlocks J) n m 0 1
    (pairedLogBlocks_recurrence J) Complex.exp_zero
    (pairedLogBlocks_pointwise_truncated J hgrade)).mp ?_ u r k
  exact paired_completedJacobi J hJ hgrade ht hc hB hC m n

include hJ hgrade ht hc hB hC in
/-- The same fully compatible actions give the coupled derivative in every log degree. -/
theorem paired_logDerivative (a b c : ℂ) (k : ℕ) :
    let F := pairedLogBlocks (B := B) (C := C) J
    let T := weightMode B A.conformalVector_mem_grading_two 0 a
    (F (a + ((2 - 0 - 1 : ℤ) : ℂ)) b c k).comp T =
      (-(a + b - c)) • F a b c k + ((k : ℂ) + 1) • F a b c (k + 1) := by
  exact logarithmicDerivative_of_jacobi hB hC (pairedLogBlocks J) (pairedLogBlocks_recurrence J)
    (pairedLogBlocks_pointwise_truncated J hgrade) a b c k
    (paired_logJacobi J hJ hgrade ht hc hB hC 1 0)

end TauCeti.VertexOperator.WeightCompletion
