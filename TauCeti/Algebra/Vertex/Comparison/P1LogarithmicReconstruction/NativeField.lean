/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.RestrictedBidual
public import TauCeti.Algebra.Vertex.Module.IntertwiningOperator
import TauCeti.RingTheory.Binomial

/-!
# P(1) compatible logarithmic reconstruction: NativeField

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- Actual all-input coefficients from the recurrent weight blocks. -/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

/-- Extract the coefficient at arbitrary complex mode from the actual two internal sums. -/
def nativeReconstructedCoefficient (F : Blocks B C D) (r : ℂ) (k : ℕ) :
    M →ₗ[ℂ] N →ₗ[ℂ] P :=
  fromWeightBlocks hB hC fun a b ↦
    let c := a + b - r - 1
    (F a b c k).compr₂ (Weight D c).subtype

/-- A pure input pair reads its unique actual output weight at the declared complex mode. -/
theorem nativeReconstructedCoefficient_weight (F : Blocks B C D) (r : ℂ) (k : ℕ)
    (a b : ℂ) (x : Weight B a) (y : Weight C b) :
    nativeReconstructedCoefficient hB hC F r k (x : M) (y : N) =
      (F a b (a + b - r - 1) k x y : P) := by
  rw [nativeReconstructedCoefficient, fromWeightBlocks_weight]
  rfl

/-- The support in the logarithmic degree is finite on arbitrary inputs. -/
theorem nativeReconstructedCoefficient_logSupport (F : Blocks B C D) (r : ℂ) (x : M) (y : N) :
    (Function.support (fun k ↦ nativeReconstructedCoefficient hB hC F r k x y)).Finite := by
  have hx : x ∈ ⨆ a, Weight B a := by rw [hB.submodule_iSup_eq_top]; trivial
  have hy : y ∈ ⨆ b, Weight C b := by rw [hC.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ hx hx' =>
    simpa only [map_add, LinearMap.add_apply, Pi.add_apply] using
      (hx.union hx').subset (Function.support_add _ _)
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add y y' _ _ hy hy' =>
      simpa only [map_add, Pi.add_apply] using
        (hy.union hy').subset (Function.support_add _ _)
    | mem b y hy =>
      let x' : Weight B a := ⟨x, hx⟩
      let y' : Weight C b := ⟨y, hy⟩
      let c := a + b - r - 1
      refine (F a b c).support.finite_toSet.subset fun k hk ↦ ?_
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro hz
      apply hk
      change nativeReconstructedCoefficient hB hC F r k (x' : M) (y' : N) = 0
      rw [nativeReconstructedCoefficient_weight, hz, LinearMap.zero_apply, LinearMap.zero_apply,
        Submodule.coe_zero]

omit [DecidableEq ℂ] in
/-- A weight below the target coset cutoff is zero in every logarithmic degree. -/
theorem weightBlock_apply_truncated (hD : WeightCosetsLowerTruncated D) (F : Blocks B C D)
    (a b g : ℂ) (x : Weight B a) (y : Weight C b) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0 := by
  obtain ⟨T, hT⟩ := hD g
  refine ⟨T, fun i hi k ↦ Subtype.ext ?_⟩
  let z : P := F a b (g - (i : ℂ)) k x y
  have hz : z ∈ Weight D (g - (i : ℂ)) := (F a b (g - (i : ℂ)) k x y).property
  have h : z ∈ (⊥ : Submodule ℂ P) := hT i hi ▸ hz
  change z = (0 : P)
  simpa only [Submodule.mem_bot, Submodule.coe_zero] using h

/-- A common bound controls all log degrees at each input pair and translated complex mode. -/
theorem nativeReconstructedCoefficient_truncated (hD : WeightCosetsLowerTruncated D)
    (F : Blocks B C D) (r : ℂ) (x : M) (y : N) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, nativeReconstructedCoefficient hB hC F (r + i) k x y = 0 := by
  have hx : x ∈ ⨆ a, Weight B a := by rw [hB.submodule_iSup_eq_top]; trivial
  have hy : y ∈ ⨆ b, Weight C b := by rw [hC.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => exact ⟨0, fun i _ k ↦ by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨S, hS⟩ := hx'
    exact ⟨max T S, fun i hi k ↦ by
      simp only [map_add, LinearMap.add_apply, hT i ((le_max_left _ _).trans hi) k,
        hS i ((le_max_right _ _).trans hi) k, add_zero]⟩
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | zero => exact ⟨0, fun i _ k ↦ by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨T, hT⟩ := hy
      obtain ⟨S, hS⟩ := hy'
      exact ⟨max T S, fun i hi k ↦ by
        simp only [map_add, hT i ((le_max_left _ _).trans hi) k,
          hS i ((le_max_right _ _).trans hi) k, add_zero]⟩
    | mem b y hy =>
      let x' : Weight B a := ⟨x, hx⟩
      let y' : Weight C b := ⟨y, hy⟩
      obtain ⟨T, hT⟩ := weightBlock_apply_truncated hD F a b (a + b - r - 1) x' y'
      refine ⟨T, fun i hi k ↦ ?_⟩
      change nativeReconstructedCoefficient hB hC F (r + i) k (x' : M) (y' : N) = 0
      have he : a + b - (r + (i : ℂ)) - 1 = a + b - r - 1 - i := by ring
      rw [nativeReconstructedCoefficient_weight, he, hT i hi k, Submodule.coe_zero]

variable [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

private theorem nativeReconstructedCoefficient_derivative_weight
    (hD : WeightCosetsLowerTruncated D) (F : Blocks B C D)
    (hF : P1LogBlockLaws hB hC F) (r : ℂ) (k : ℕ) (a b : ℂ)
    (x : Weight B a) (y : Weight C b) :
    nativeReconstructedCoefficient hB hC F r k (B.L (-1) (x : M)) (y : N) =
      (-r) • nativeReconstructedCoefficient hB hC F (r - 1) k (x : M) (y : N) +
      ((k : ℂ) + 1) • nativeReconstructedCoefficient hB hC F (r - 1) (k + 1)
        (x : M) (y : N) := by
  let c := a + b - r
  let a' := a + ((2 - 0 - 1 : ℤ) : ℂ)
  let u : Weight B a' := weightMode B A.conformalVector_mem_grading_two 0 a x
  have hL : (u : M) = B.L (-1) (x : M) := by
    dsimp only [u]
    rw [coe_weightMode_apply, TauCeti.FormalVertexAxioms.WeakModule.L_def]
    rfl
  have h₁ : a' + b - r - 1 = c := by dsimp [a', c]; norm_num; ring
  have h₂ : a + b - (r - 1) - 1 = c := by dsimp [c]; ring
  have h₃ : a + b - c = r := by dsimp [c]; ring
  rw [← hL, nativeReconstructedCoefficient_weight, nativeReconstructedCoefficient_weight,
    nativeReconstructedCoefficient_weight, h₁, h₂]
  have eq := congrArg (fun L : Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c ↦
    (L x y : P)) (hF.derivative hB hC hD a b c k)
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, h₃, u, a'] using eq

/-- The native L(−1) action satisfies the coupled derivative on arbitrary input vectors. -/
theorem nativeReconstructedCoefficient_derivative (hD : WeightCosetsLowerTruncated D)
    (F : Blocks B C D) (hF : P1LogBlockLaws hB hC F) (r : ℂ) (k : ℕ) (x : M) (y : N) :
    nativeReconstructedCoefficient hB hC F r k (B.L (-1) x) y =
      (-r) • nativeReconstructedCoefficient hB hC F (r - 1) k x y +
      ((k : ℂ) + 1) • nativeReconstructedCoefficient hB hC F (r - 1) (k + 1) x y := by
  have hx : x ∈ ⨆ a, Weight B a := by rw [hB.submodule_iSup_eq_top]; trivial
  have hy : y ∈ ⨆ b, Weight C b := by rw [hC.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
    abel
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add y y' _ _ hy hy' =>
      simp only [map_add, hy, hy', smul_add]
      abel
    | mem b y hy =>
      let x' : Weight B a := ⟨x, hx⟩
      let y' : Weight C b := ⟨y, hy⟩
      change nativeReconstructedCoefficient hB hC F r k (B.L (-1) (x' : M)) (y' : N) =
        (-r) • nativeReconstructedCoefficient hB hC F (r - 1) k (x' : M) (y' : N) +
        ((k : ℂ) + 1) • nativeReconstructedCoefficient hB hC F (r - 1) (k + 1) (x' : M) (y' : N)
      exact nativeReconstructedCoefficient_derivative_weight hB hC hD F hF r k a b x' y'

end TauCeti.VertexOperator.WeightCompletion

/- Prototype for the carrier in HLZ II, Definition 3.10, equations (3.23)–(3.25).
The ordinary and logarithmic mode interfaces are adapted from the maintained Lean_VOA,
building on Fedor K. Popov and Leonardo Rastelli's work (Apache-2.0). -/

public section

noncomputable section

namespace TauCeti.VertexOperator.LogCoefficientBridge

variable (M N P : Type*) [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

/-- The polynomial of log powers is finite at each separately indexed complex mode. -/
abbrev Fields := M →ₗ[ℂ] N →ₗ[ℂ] (ℂ → (ℕ →₀ P))

/-- The coefficient families whose log supports are pointwise finite. -/
def finiteCoefficients : Submodule ℂ (ℂ → ℕ → M →ₗ[ℂ] N →ₗ[ℂ] P) where
  carrier := {F | ∀ n x y, (Function.support (fun k ↦ F n k x y)).Finite}
  zero_mem' := by simp
  add_mem' {F G} hF hG := by
    intro n x y
    refine ((hF n x y).union (hG n x y)).subset ?_
    intro k hk
    change F n k x y + G n k x y ≠ 0 at hk
    by_cases h : F n k x y = 0
    · exact Or.inr (fun hz ↦ hk (by rw [h, show G n k x y = 0 from hz, add_zero]))
    · exact Or.inl h
  smul_mem' c F hF := by
    intro n x y
    refine (hF n x y).subset ?_
    intro k hk hz
    change c • F n k x y ≠ 0 at hk
    exact hk (by rw [show F n k x y = 0 from hz, smul_zero])

theorem mem_finiteCoefficients_iff (F : ℂ → ℕ → M →ₗ[ℂ] N →ₗ[ℂ] P) :
    F ∈ finiteCoefficients M N P ↔
      ∀ n x y, (Function.support (fun k ↦ F n k x y)).Finite := Iff.rfl

variable {M N P}

private def extractMode (F : Fields M N P) (n : ℂ) (k : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] P :=
  F.compr₂ ((FunLike.evalLinearMap ℂ (ℕ →₀ P) k).comp (LinearMap.proj n))

private def extract : Fields M N P →ₗ[ℂ] finiteCoefficients M N P where
  toFun F := ⟨extractMode F, fun n x y ↦ by
    classical
    exact ((F x y n).support.finite_toSet).subset fun k hk ↦ Finsupp.mem_support_iff.mpr hk⟩
  map_add' F G := by
    apply Subtype.ext
    funext n k
    ext x y
    rfl
  map_smul' c F := by
    apply Subtype.ext
    funext n k
    ext x y
    rfl

private def packPair (C : finiteCoefficients M N P) (x : M) (y : N) (n : ℂ) : ℕ →₀ P :=
  Finsupp.ofSupportFinite (fun k ↦ C.val n k x y) (C.property n x y)

@[simp] private theorem packPair_apply (C : finiteCoefficients M N P) (x : M) (y : N)
    (n : ℂ) (k : ℕ) : packPair C x y n k = C.val n k x y := rfl

private def packRight (C : finiteCoefficients M N P) (x : M) :
    N →ₗ[ℂ] (ℂ → (ℕ →₀ P)) where
  toFun y := packPair C x y
  map_add' y z := by
    funext n
    apply Finsupp.ext
    intro k
    simp
  map_smul' c y := by
    funext n
    apply Finsupp.ext
    intro k
    simp

private def pack (C : finiteCoefficients M N P) : Fields M N P where
  toFun x := packRight C x
  map_add' x z := by
    apply LinearMap.ext
    intro y
    funext n
    apply Finsupp.ext
    intro k
    change packPair C (x + z) y n k = packPair C x y n k + packPair C z y n k
    simp
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    funext n
    apply Finsupp.ext
    intro k
    change packPair C (c • x) y n k = c • packPair C x y n k
    simp

private def packLinear : finiteCoefficients M N P →ₗ[ℂ] Fields M N P where
  toFun := pack
  map_add' C D := by
    ext x y n k
    rfl
  map_smul' c C := by
    ext x y n k
    rfl

private theorem extract_comp_packLinear :
    extract.comp (packLinear (M := M) (N := N) (P := P)) = LinearMap.id := by
  ext C n k x y
  rfl

private theorem packLinear_comp_extract :
    (packLinear (M := M) (N := N) (P := P)).comp extract = LinearMap.id := by
  ext F x y n k
  rfl

/-- Coefficient extraction and reconstruction are mutually inverse linear maps. -/
def coefficientEquiv : Fields M N P ≃ₗ[ℂ] finiteCoefficients M N P :=
  LinearEquiv.ofLinearMap extract packLinear extract_comp_packLinear packLinear_comp_extract

/-- Extraction evaluates the genuine log polynomial at its stated coefficient. -/
@[simp] theorem coefficientEquiv_apply (F : Fields M N P) (n : ℂ) (k : ℕ) (x : M) (y : N) :
    (coefficientEquiv F).val n k x y = F x y n k := by
  unfold coefficientEquiv
  rfl

/-- Reconstruction keeps the fixed exponent and log degree. -/
@[simp] theorem coefficientEquiv_symm_apply (C : finiteCoefficients M N P)
    (x : M) (y : N) (n : ℂ) (k : ℕ) :
    coefficientEquiv.symm C x y n k = C.val n k x y := by
  unfold coefficientEquiv
  rfl

/-- A common vanishing bound in the translated mode is equivalent in both presentations. -/
theorem uniformModeTruncation_iff (F : Fields M N P) (x : M) (y : N) (n : ℂ) :
    (∃ bound : ℕ, ∀ m : ℕ, bound ≤ m → F x y (n + m) = 0) ↔
      ∃ bound : ℕ, ∀ m : ℕ, bound ≤ m → ∀ k : ℕ,
        (coefficientEquiv F).val (n + m) k x y = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun m hm k ↦ by simp [hb m hm]⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun m hm ↦ Finsupp.ext (hb m hm)⟩

/-- The contribution from differentiating the formal log variable. -/
private def lowerLog (p : ℕ →₀ P) : ℕ →₀ P :=
  Finsupp.ofSupportFinite (fun k ↦ ((k : ℂ) + 1) • p (k + 1)) (by
    classical
    refine (p.support.image (fun j ↦ j - 1)).finite_toSet.subset ?_
    intro k hk
    apply Finset.mem_image.mpr
    refine ⟨k + 1, Finsupp.mem_support_iff.mpr ?_, by omega⟩
    intro h
    exact hk (by simp [h]))

/-- Formal derivative of the field at complex mode `n`, as a finite log polynomial. -/
def derivativeAt (F : Fields M N P) (x : M) (y : N) (n : ℂ) : ℕ →₀ P :=
  (-n) • F x y (n - 1) + lowerLog (F x y (n - 1))

/-- The derivative includes the coupled successor log coefficient. -/
theorem derivativeAt_apply (F : Fields M N P) (x : M) (y : N) (n : ℂ) (k : ℕ) :
    derivativeAt F x y n k =
      (-n) • F x y (n - 1) k + ((k : ℂ) + 1) • F x y (n - 1) (k + 1) := by
  unfold derivativeAt lowerLog
  rfl

/-- Derivative transport for an actual operator on the first input, such as `L(-1)`. -/
theorem derivative_iff (F : Fields M N P) (D : Module.End ℂ M) :
    (∀ x y n, F (D x) y n = derivativeAt F x y n) ↔
      ∀ x y n k, (coefficientEquiv F).val n k (D x) y =
        (-n) • (coefficientEquiv F).val (n - 1) k x y +
          ((k : ℂ) + 1) • (coefficientEquiv F).val (n - 1) (k + 1) x y := by
  simp only [coefficientEquiv_apply, ← derivativeAt_apply]
  exact ⟨fun h x y n k ↦ DFunLike.congr_fun (h x y n) k,
    fun h x y n ↦ Finsupp.ext (h x y n)⟩

/-- Regard an ordinary mode family as a field supported only in log degree zero. -/
def ordinaryFields (C : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) : Fields M N P :=
  coefficientEquiv.symm ⟨fun n k ↦ if k = 0 then C n else 0, by
    intro n x y
    refine (Set.finite_singleton 0).subset ?_
    intro k hk
    by_contra hn
    exact hk (by simp [show k ≠ 0 from hn])⟩

/-- The log-zero inclusion preserves the ordinary coefficient. -/
@[simp] theorem ordinaryFields_apply_zero (C : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (x : M) (y : N) (n : ℂ) : ordinaryFields C x y n 0 = C n x y := by
  simp [ordinaryFields]

/-- All strictly positive log coefficients of an ordinary family vanish. -/
@[simp] theorem ordinaryFields_apply_succ (C : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (x : M) (y : N) (n : ℂ) (k : ℕ) : ordinaryFields C x y n (k + 1) = 0 := by
  simp [ordinaryFields]

section Naturality

variable {M' N' P' : Type*} [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [AddCommGroup P'] [Module ℂ P']

/-- Precompose the two inputs and apply the output map to each polynomial coefficient. -/
def mapFields (f : M' →ₗ[ℂ] M) (g : N' →ₗ[ℂ] N) (h : P →ₗ[ℂ] P')
    (F : Fields M N P) : Fields M' N' P' :=
  ((F.comp f).compl₂ g).compr₂
    (LinearMap.pi fun n ↦ (Finsupp.mapRange.linearMap h).comp (LinearMap.proj n))

/-- Extraction commutes with the maps on all three slots, coefficient by coefficient. -/
theorem coefficientEquiv_mapFields (f : M' →ₗ[ℂ] M) (g : N' →ₗ[ℂ] N) (h : P →ₗ[ℂ] P')
    (F : Fields M N P) (n : ℂ) (k : ℕ) (x : M') (y : N') :
    (coefficientEquiv (mapFields f g h F)).val n k x y =
      h ((coefficientEquiv F).val n k (f x) (g y)) := by
  simp only [coefficientEquiv_apply]
  unfold mapFields
  rfl

end Naturality

end TauCeti.VertexOperator.LogCoefficientBridge

/- The logarithmic Jacobi sums have common finite support before reading the log degree.
The normalization follows HLZ II, (3.26), and the corresponding
LogTensorIntertwining of the maintained Popov–Rastelli Lean_VOA (Apache-2.0). -/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.VertexOperator.LogCoefficientBridge

variable {M N P : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

/-- The iterate side of the normalized Jacobi equation at the specified three modes. -/
def iterateTerm (F : VertexOperator ℂ M) (Y : Fields M N P) (x : M) (y : N)
    (m n : ℤ) (r : ℂ) (i : ℕ) : ℕ →₀ P :=
  Ring.choose m i • Y ((F[[n + i]]) x) y (m + r - i)

/-- The two composed terms, with the output module field acting coefficientwise. -/
def composeTerm (G : VertexOperator ℂ N) (H : VertexOperator ℂ P) (Y : Fields M N P)
    (x : M) (y : N) (m n : ℤ) (r : ℂ) (i : ℕ) : ℕ →₀ P :=
  ((-1 : ℤ) ^ i * Ring.choose n i) •
    (Finsupp.mapRange.linearMap (H[[m + n - i]]) (Y x y (r + i)) -
      (n.negOnePow : ℤ) • Y x ((G[[m + i]]) y) (n + r - i))

theorem iterateTerm_finite (F : VertexOperator ℂ M) (Y : Fields M N P)
    (x : M) (y : N) (m n : ℤ) (r : ℂ) :
    Function.HasFiniteSupport (iterateTerm F Y x y m n r) := by
  obtain ⟨d, hd⟩ := F.exists_forall_ncoeff_add_apply_eq_zero x n
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero d fun i hi ↦ by simp [iterateTerm, hd i hi]

theorem composeTerm_finite (G : VertexOperator ℂ N) (H : VertexOperator ℂ P) (Y : Fields M N P)
    (x : M) (y : N) (m n : ℤ) (r : ℂ)
    (hY : ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y x y (r + i) = 0) :
    Function.HasFiniteSupport (composeTerm G H Y x y m n r) := by
  obtain ⟨d, hd⟩ := hY
  obtain ⟨e, he⟩ := G.exists_forall_ncoeff_add_apply_eq_zero y m
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero (max d e) fun i hi ↦ by
    simp [composeTerm, hd i (le_of_max_le_left hi), he i (le_of_max_le_right hi)]

private theorem iterateTerm_apply (F : VertexOperator ℂ M) (Y : Fields M N P)
    (x : M) (y : N) (m n : ℤ) (r : ℂ) (i k : ℕ) :
    iterateTerm F Y x y m n r i k =
      Ring.choose m i • (coefficientEquiv Y).val (m + r - i) k ((F[[n + i]]) x) y := by
  simp [iterateTerm]

private theorem composeTerm_apply (G : VertexOperator ℂ N) (H : VertexOperator ℂ P)
    (Y : Fields M N P) (x : M) (y : N) (m n : ℤ) (r : ℂ) (i k : ℕ) :
    composeTerm G H Y x y m n r i k =
      ((-1 : ℤ) ^ i * Ring.choose n i) •
        ((H[[m + n - i]]) ((coefficientEquiv Y).val (r + i) k x y) -
          (n.negOnePow : ℤ) • (coefficientEquiv Y).val (n + r - i) k x ((G[[m + i]]) y)) := by
  simp [composeTerm]

/-- The polynomial Jacobi identity is equivalent to Jacobi in every log degree with the
same finite mode support. The module operators act on the original three carriers. -/
theorem jacobi_iff_coefficients (F : VertexOperator ℂ M) (G : VertexOperator ℂ N)
    (H : VertexOperator ℂ P) (Y : Fields M N P) (x : M) (y : N)
    (m n : ℤ) (r : ℂ) (hY : ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y x y (r + i) = 0) :
    (∑ᶠ i, iterateTerm F Y x y m n r i) = (∑ᶠ i, composeTerm G H Y x y m n r i) ↔
      ∀ k : ℕ,
        (∑ᶠ i : ℕ, Ring.choose m i • (coefficientEquiv Y).val (m + r - i) k ((F[[n + i]]) x) y) =
          ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
            ((H[[m + n - i]]) ((coefficientEquiv Y).val (r + i) k x y) -
              (n.negOnePow : ℤ) • (coefficientEquiv Y).val (n + r - i) k x ((G[[m + i]]) y)) := by
  let ev (k : ℕ) := FunLike.evalLinearMap ℂ (ℕ →₀ P) k
  have hl k := map_finsum (ev k) (iterateTerm_finite F Y x y m n r)
  have hr k := map_finsum (ev k) (composeTerm_finite G H Y x y m n r hY)
  have hcoeff k :
      (∑ᶠ i, iterateTerm F Y x y m n r i) k = (∑ᶠ i, composeTerm G H Y x y m n r i) k ↔
        (∑ᶠ i : ℕ, Ring.choose m i • (coefficientEquiv Y).val (m + r - i) k ((F[[n + i]]) x) y) =
          ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
            ((H[[m + n - i]]) ((coefficientEquiv Y).val (r + i) k x y) -
              (n.negOnePow : ℤ) • (coefficientEquiv Y).val (n + r - i) k x ((G[[m + i]]) y)) := by
    change ev k (∑ᶠ i, iterateTerm F Y x y m n r i) =
      ev k (∑ᶠ i, composeTerm G H Y x y m n r i) ↔ _
    rw [hl k, hr k]
    simp only [ev, FunLike.evalLinearMap_apply, iterateTerm_apply, composeTerm_apply]
  exact ⟨fun h k ↦ (hcoeff k).mp (congrArg (fun p : ℕ →₀ P ↦ p k) h),
    fun h ↦ Finsupp.ext fun k ↦ (hcoeff k).mpr (h k)⟩

section Conformal

open TauCeti.FormalVertexAxioms.WeakModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- The conformal weight bracket follows from Jacobi at the conformal vector and the
coupled derivative, giving the successor-log term of HLZ II (3.41). -/
theorem L_zero_logCoefficient (Y : Fields M N P) (x : M) (y : N) (r : ℂ) (k : ℕ)
    (htr : ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y x y (r + i) = 0)
    (hJ : (∑ᶠ i, iterateTerm (B.field A.conformalVector) Y x y 1 0 r i) =
      (∑ᶠ i, composeTerm (C.field A.conformalVector) (D.field A.conformalVector) Y x y 1 0 r i))
    (hd : ∀ x y n, Y (B.L (-1) x) y n = derivativeAt Y x y n) :
    D.L 0 (Y x y r k) =
      Y (B.L 0 x) y r k + Y x (C.L 0 y) r k -
        (r + 1) • Y x y r k + ((k : ℂ) + 1) • Y x y r (k + 1) := by
  have h := (jacobi_iff_coefficients _ _ _ Y x y 1 0 r htr).mp hJ k
  simp only [coefficientEquiv_apply] at h
  rw [TauCeti.Ring.finsum_choose_zero_mul_smul] at h
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 2) (fun i hi ↦ by
    simp [TauCeti.Ring.choose_one_of_two_le ℤ hi])] at h
  have hx := (derivative_iff Y (B.L (-1))).mp hd x y (1 + r) k
  simp only [coefficientEquiv_apply, L_def, neg_add_cancel,
    add_sub_cancel_left, neg_smul] at hx
  simp only [L_def, zero_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
    Ring.choose_one_right, one_smul, zero_add, Int.cast_one, Int.cast_zero, Nat.cast_zero,
    Nat.cast_one, sub_zero, add_sub_cancel_left, Int.negOnePow_zero, hx] at h
  rw [add_comm 1 r] at h
  simp at h
  rw [sub_eq_iff_eq_add.mp h.symm, sub_eq_add_neg]
  abel

end Conformal

end TauCeti.VertexOperator.LogCoefficientBridge

/- The logarithmic field and coefficient axioms of HLZ II Definition 3.10, in the
normalization of the maintained Popov–Rastelli Lean_VOA (Apache-2.0). -/

public section

noncomputable section

open scoped VertexOperator
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.LogCoefficientBridge

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N) (D : A.WeakModule P)

/-- Complete logarithmic intertwining laws for a field on three conformal weak modules. -/
structure FieldLaws (Y : Fields M N P) : Prop where
  /-- One truncation bound controls all log degrees at a fixed complex mode and pair of inputs. -/
  truncation : ∀ x y r, ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y x y (r + i) = 0
  /-- The complete Jacobi identity on the three actual module fields. -/
  jacobi : ∀ (u : V) (x : M) (y : N) (m n : ℤ) (r : ℂ),
    (∑ᶠ i, iterateTerm (B.field u) Y x y m n r i) =
      (∑ᶠ i, composeTerm (C.field u) (D.field u) Y x y m n r i)
  /-- Formal translation differentiates the complex power and the log polynomial. -/
  derivative : ∀ x y r, Y (B.L (-1) x) y r = derivativeAt Y x y r

/-- Complete logarithmic intertwining laws in the pointwise finite coefficient presentation. -/
structure CoefficientLaws (F : finiteCoefficients M N P) : Prop where
  /-- The same translated mode bound works simultaneously in all log degrees. -/
  truncation : ∀ x y r, ∃ d : ℕ, ∀ i : ℕ, d ≤ i → ∀ k : ℕ, F.val (r + i) k x y = 0
  /-- Jacobi in every state and each log degree. -/
  jacobi : ∀ (u : V) (x : M) (y : N) (m n : ℤ) (r : ℂ) (k : ℕ),
    (∑ᶠ i : ℕ, Ring.choose m i • F.val (m + r - i) k (((B.field u)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field u)[[m + n - i]]) (F.val (r + i) k x y) -
          (n.negOnePow : ℤ) • F.val (n + r - i) k x (((C.field u)[[m + i]]) y))
  /-- The two derivative contributions include the successor log coefficient. -/
  derivative : ∀ x y r (k : ℕ), F.val r k (B.L (-1) x) y =
    (-r) • F.val (r - 1) k x y + ((k : ℂ) + 1) • F.val (r - 1) (k + 1) x y

/-- On the same three actual modules, extraction preserves and reflects all field laws. -/
theorem fieldLaws_iff_coefficientLaws (Y : Fields M N P) :
    FieldLaws B C D Y ↔ CoefficientLaws B C D (coefficientEquiv Y) := by
  constructor
  · intro h
    exact ⟨fun x y r ↦ (uniformModeTruncation_iff Y x y r).mp (h.truncation x y r),
      fun u x y m n r ↦ (jacobi_iff_coefficients _ _ _ Y x y m n r (h.truncation x y r)).mp
        (h.jacobi u x y m n r),
      (derivative_iff Y (B.L (-1))).mp h.derivative⟩
  · intro h
    have ht x y r := (uniformModeTruncation_iff Y x y r).mpr (h.truncation x y r)
    exact ⟨ht, fun u x y m n r ↦ (jacobi_iff_coefficients _ _ _ Y x y m n r (ht x y r)).mpr
      (h.jacobi u x y m n r), (derivative_iff Y (B.L (-1))).mpr h.derivative⟩

/-- Exact restriction of coefficient extraction and polynomial reconstruction to the full laws. -/
def intertwiningEquiv :
    {Y : Fields M N P // FieldLaws B C D Y} ≃
      {F : finiteCoefficients M N P // CoefficientLaws B C D F} where
  toFun Y := ⟨coefficientEquiv Y.val, (fieldLaws_iff_coefficientLaws B C D _).mp Y.property⟩
  invFun F := ⟨coefficientEquiv.symm F.val, (fieldLaws_iff_coefficientLaws B C D _).mpr
    (by simpa using F.property)⟩
  left_inv Y := Subtype.ext (coefficientEquiv.symm_apply_apply Y.val)
  right_inv F := Subtype.ext (coefficientEquiv.apply_symm_apply F.val)

/-- The bundled equivalence extracts the actual coefficient at every mode, log degree and input. -/
@[simp] theorem intertwiningEquiv_apply
    (Y : {Y : Fields M N P // FieldLaws B C D Y}) (r : ℂ) (k : ℕ) (x : M) (y : N) :
    (intertwiningEquiv B C D Y).val.val r k x y = Y.val x y r k :=
  coefficientEquiv_apply _ _ _ _ _

/-- The log-zero extension of a native ordinary intertwiner satisfies all polynomial laws. -/
theorem FieldLaws.ofIntertwiningOperator (I : IntertwiningOperator B C D) :
    FieldLaws B C D (ordinaryFields I.mode) := by
  have ht (x : M) (y : N) (r : ℂ) :
      ∃ d : ℕ, ∀ i : ℕ, d ≤ i → ordinaryFields I.mode x y (r + i) = 0 :=
    (uniformModeTruncation_iff _ x y r).mpr (by
      obtain ⟨d, hd⟩ := I.exists_forall_mode_add_eq_zero x y r
      refine ⟨d, fun i hi k ↦ ?_⟩
      cases k with
      | zero => simpa using hd i hi
      | succ k => simp)
  refine ⟨ht, fun u x y m n r ↦ ?_, fun x y r ↦ ?_⟩
  · apply (jacobi_iff_coefficients (B.field u) (C.field u) (D.field u) _ x y m n r
      (ht x y r)).mpr
    intro k
    cases k with
    | zero => simpa only [coefficientEquiv_apply, ordinaryFields_apply_zero] using I.jacobi u x y m n r
    | succ k => simp
  · apply Finsupp.ext
    intro k
    rw [derivativeAt_apply]
    cases k with
    | zero => simpa using I.mode_L_neg_one r x y
    | succ k => simp

/-- The logarithmic state field on an arbitrary genuine native weak module. -/
def stateIntertwiningField (B : A.WeakModule M) [HasUniqueDiv V] :
    {Y : Fields V M M // FieldLaws A.adjointWeakModule B B Y} :=
  ⟨ordinaryFields B.toIntertwiningOperator.mode, FieldLaws.ofIntertwiningOperator _ _ _ _⟩

/-- On integer modes at log degree zero, the state field is the native module action. -/
theorem stateIntertwiningField_intCast (B : A.WeakModule M) [HasUniqueDiv V]
    (r : ℤ) (x : V) (y : M) :
    (stateIntertwiningField B).val x y (r : ℂ) 0 = ((B.field x)[[r]]) y := by
  simp [stateIntertwiningField]

/-- The state field vanishes in every log degree off the integer modes. -/
theorem stateIntertwiningField_nonintegral (B : A.WeakModule M) [HasUniqueDiv V]
    {r : ℂ} (hr : ¬ ∃ n : ℤ, (n : ℂ) = r) (x : V) (y : M) (k : ℕ) :
    (stateIntertwiningField B).val x y r k = 0 := by
  cases k with
  | zero => simp [stateIntertwiningField, B.toIntertwiningOperator_mode_eq_zero hr]
  | succ k => simp [stateIntertwiningField]

/-- The state field vanishes at every positive log degree. -/
theorem stateIntertwiningField_log_succ (B : A.WeakModule M) [HasUniqueDiv V]
    (r : ℂ) (x : V) (y : M) (k : ℕ) :
    (stateIntertwiningField B).val x y r (k + 1) = 0 := by
  simp [stateIntertwiningField]

end TauCeti.VertexOperator.LogCoefficientBridge

/- The actual polynomial-valued field associated to the all-input coefficients. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.VertexOperator.LogCoefficientBridge

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

/-- The all-input coefficients have pointwise finite support in log degree. -/
def nativeReconstructedFiniteCoefficients (F : Blocks B C D) : finiteCoefficients M N P :=
  ⟨nativeReconstructedCoefficient hB hC F,
    (mem_finiteCoefficients_iff M N P _).mpr (nativeReconstructedCoefficient_logSupport hB hC F)⟩

/-- Pack the actual log polynomial for every complex mode and both full inputs. -/
def nativeReconstructedField (F : Blocks B C D) : Fields M N P :=
  coefficientEquiv.symm (nativeReconstructedFiniteCoefficients hB hC F)

theorem coefficientEquiv_nativeReconstructedField (F : Blocks B C D) :
    coefficientEquiv (nativeReconstructedField hB hC F) =
      nativeReconstructedFiniteCoefficients hB hC F :=
  coefficientEquiv.apply_symm_apply _

theorem nativeReconstructedFiniteCoefficients_apply (F : Blocks B C D) (r : ℂ) (k : ℕ)
    (x : M) (y : N) :
    (nativeReconstructedFiniteCoefficients hB hC F).val r k x y =
      nativeReconstructedCoefficient hB hC F r k x y := by
  unfold nativeReconstructedFiniteCoefficients
  rfl

/-- Packing preserves exactly the coefficient on arbitrary original input vectors. -/
theorem nativeReconstructedField_apply (F : Blocks B C D) (r : ℂ) (k : ℕ)
    (x : M) (y : N) :
    nativeReconstructedField hB hC F x y r k =
      nativeReconstructedCoefficient hB hC F r k x y := by
  have h := congrArg (fun G : finiteCoefficients M N P ↦ G.val r k x y)
    (coefficientEquiv.apply_symm_apply (nativeReconstructedFiniteCoefficients hB hC F))
  rw [coefficientEquiv_apply] at h
  exact h

end TauCeti.VertexOperator.WeightCompletion

/- The logarithmic block residual agrees with the native all-input Jacobi residual. -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.VertexOperator.LogCoefficientBridge

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D)

/-- The three native output, iterate, and second-input terms at a fixed coefficient. -/
def nativeReconstructedJacobiTerm (u : V) (n m : ℤ) (r : ℂ) (k i : ℕ) :
    M →ₗ[ℂ] N →ₗ[ℂ] P :=
  (((-1 : ℂ) ^ i * Ring.choose n i) •
    (nativeReconstructedCoefficient hB hC F (r + i) k).compr₂ ((D.field u)[[m + n - i]])) -
  (Ring.choose m i : ℂ) •
    (nativeReconstructedCoefficient hB hC F (m + r - i) k).comp ((B.field u)[[n + i]]) -
  (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) •
    (nativeReconstructedCoefficient hB hC F (n + r - i) k).compl₂ ((C.field u)[[m + i]]))

theorem nativeReconstructedJacobiTerm_apply (u : V) (n m : ℤ) (r : ℂ) (k i : ℕ)
    (x : M) (y : N) :
    nativeReconstructedJacobiTerm hB hC F u n m r k i x y =
      ((-1 : ℂ) ^ i * Ring.choose n i) •
        ((D.field u)[[m + n - i]]) (nativeReconstructedCoefficient hB hC F (r + i) k x y) -
      (Ring.choose m i : ℂ) • nativeReconstructedCoefficient hB hC F (m + r - i) k
        (((B.field u)[[n + i]]) x) y -
      ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) •
        nativeReconstructedCoefficient hB hC F (n + r - i) k x (((C.field u)[[m + i]]) y) := by
  simp only [nativeReconstructedJacobiTerm, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply]

/-- Each of the three native terms vanishes past a common bound on fixed actual inputs. -/
theorem nativeReconstructedJacobiTerm_eventually_zero (hD : WeightCosetsLowerTruncated D)
    (u : V) (n m : ℤ) (r : ℂ) (x : M) (y : N) :
    ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ k, nativeReconstructedJacobiTerm hB hC F u n m r k i x y = 0 := by
  obtain ⟨K, hK⟩ := nativeReconstructedCoefficient_truncated hB hC hD F r x y
  obtain ⟨L, hL⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero x n
  obtain ⟨T, hT⟩ := (C.field u).exists_forall_ncoeff_add_apply_eq_zero y m
  refine ⟨max K (max L T), fun i hi k ↦ ?_⟩
  have hLT := le_of_max_le_right hi
  rw [nativeReconstructedJacobiTerm_apply, hK i (le_of_max_le_left hi) k,
    hL i (le_of_max_le_left hLT), hT i (le_of_max_le_right hLT)]
  simp

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

theorem nativeJacobi_homogeneousPair (hD : WeightCosetsLowerTruncated D)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n m : ℤ) (r : ℂ) (k : ℕ) (a b : ℂ) (x : Weight B a) (y : Weight C b) :
    (∑ᶠ i, nativeReconstructedJacobiTerm hB hC F u n m r k i (x : M) (y : N)) =
      nativeLogJacobiCoeff d u hu F n m hB hC r k (x : M) (y : N) := by
  let c : ℂ := d + a + b - m - n - r - 2
  rw [nativeLogJacobiCoeff_weight, coe_logJacobiCoeff_apply hu n F a b c m x y
    (fun x y g ↦ weightBlock_apply_truncated hD F a b g x y) k]
  apply finsum_congr
  intro i
  rw [nativeReconstructedJacobiTerm_apply]
  let p : ℤ := m + n - i
  let q : ℤ := n + i
  let s : ℤ := m + i
  let x' := weightMode B hu q a x
  let y' := weightMode C hu s b y
  have ex : (x' : M) = ((B.field u)[[q]]) x := coe_weightMode_apply B hu q a x
  have ey : (y' : N) = ((C.field u)[[s]]) y := coe_weightMode_apply C hu s b y
  rw [← ex, ← ey, nativeReconstructedCoefficient_weight,
    nativeReconstructedCoefficient_weight, nativeReconstructedCoefficient_weight]
  have ep : a + b - (r + (i : ℂ)) - 1 = c - ((d - p - 1 : ℤ) : ℂ) := by
    dsimp [c, p]
    push_cast
    ring
  have eq : a + ((d - q - 1 : ℤ) : ℂ) + b - (m + r - i) - 1 = c := by
    dsimp [c, q]
    push_cast
    ring
  have es : a + (b + ((d - s - 1 : ℤ) : ℂ)) - (n + r - i) - 1 = c := by
    dsimp [c, s]
    push_cast
    ring
  rw [ep, eq, es]

end TauCeti.VertexOperator.WeightCompletion
