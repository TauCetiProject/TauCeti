/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Nilpotent
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic

/-!
# P(1) compatible logarithmic reconstruction: WeightCompletion

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- The algebraic weight completion and restricted-dual pairing of HLZ I, Definition 2.18.
The actual weight spaces are the maximal generalized eigenspaces of the native zero mode. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}

variable (B : A.WeakModule M)

/-- The actual generalized eigenspace of the native conformal zero mode. -/
abbrev Weight (c : ℂ) := (B.L 0).maxGenEigenspace c

/-- Algebraic completion is the full product of the genuine weights. -/
abbrev Completion := ∀ c : ℂ, Weight B c

/-- The restricted dual consists of finitely supported families of dual vectors. -/
abbrev RestrictedDual := ⨁ c : ℂ, Module.Dual ℂ (Weight B c)

/-- Projection to the indicated generalized eigenspace. -/
abbrev projection (c : ℂ) : Completion B →ₗ[ℂ] Weight B c := LinearMap.proj c

variable {B} {C : A.WeakModule N} {D : A.WeakModule P}

/-- Restrict an all-mode linear map to the indicated actual maximal generalized eigenspace. -/
def weightMap (f : Hom B C) (c : ℂ) : Weight B c →ₗ[ℂ] Weight C c :=
  f.toLinearMap.restrict (f.mapsTo_genEigenspace_L_zero c ⊤)

@[simp] theorem weightMap_coe (f : Hom B C) (c : ℂ) (x : Weight B c) :
    ((weightMap f c x : Weight C c) : N) = f (x : M) := by
  unfold weightMap
  rfl

/-- The induced map on the actual algebraic completion. -/
def completionMap (f : Hom B C) : Completion B →ₗ[ℂ] Completion C :=
  LinearMap.pi fun c ↦ (weightMap f c).comp (projection B c)

@[simp] theorem completionMap_apply (f : Hom B C) (q : Completion B) (c : ℂ) :
    completionMap f q c = weightMap f c (q c) := by
  unfold completionMap
  rfl

/-- The weight projection commutes with the completion map. -/
theorem projection_completionMap (f : Hom B C) (c : ℂ) :
    (projection C c).comp (completionMap f) = (weightMap f c).comp (projection B c) :=
  LinearMap.ext fun q ↦ completionMap_apply f q c

/-- Identity acts pointwise as identity. -/
theorem completionMap_id : completionMap (Hom.id B) = LinearMap.id := by
  ext q c
  simp

/-- Composition acts pointwise on the same actual weights. -/
theorem completionMap_comp (g : Hom C D) (f : Hom B C) :
    completionMap (g.comp f) = (completionMap g).comp (completionMap f) := by
  ext q c
  simp [Hom.comp_apply]

section Sum

variable [DecidableEq ℂ]

/-- Recombine the finite internal weight decomposition of the module. -/
def weightSumEquiv (hB : DirectSum.IsInternal (Weight B)) :
    (⨁ c : ℂ, Weight B c) ≃ₗ[ℂ] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (Weight B)) hB

/-- Embed the actual module into its completion through its finite decomposition. -/
def toCompletion (hB : DirectSum.IsInternal (Weight B)) : M →ₗ[ℂ] Completion B :=
  (LinearMap.pi fun c ↦ DirectSum.component ℂ ℂ (fun c ↦ Weight B c) c).comp
    (weightSumEquiv hB).symm.toLinearMap

theorem toCompletion_apply (hB : DirectSum.IsInternal (Weight B)) (x : M) (c : ℂ) :
    toCompletion hB x c = (weightSumEquiv hB).symm x c := by
  unfold toCompletion
  rfl

/-- The original module embeds injectively into the product. -/
theorem toCompletion_injective (hB : DirectSum.IsInternal (Weight B)) :
    Function.Injective (toCompletion hB) := by
  intro x y h
  apply (weightSumEquiv hB).symm.injective
  ext c
  exact congrArg Subtype.val (congrFun h c)

/-- An actual homogeneous vector decomposes as its single summand. -/
theorem weightSumEquiv_symm_weight (hB : DirectSum.IsInternal (Weight B))
    (c : ℂ) (x : Weight B c) : (weightSumEquiv hB).symm (x : M) = DFinsupp.single c x := by
  apply (weightSumEquiv hB).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DirectSum.coeLinearMap_lof (Weight B) c x).symm

/-- On a homogeneous vector, the original module embedding is a single product coordinate. -/
theorem toCompletion_weight (hB : DirectSum.IsInternal (Weight B)) (c : ℂ) (x : Weight B c) :
    toCompletion hB (x : M) = Pi.single c x := by
  funext b
  rw [toCompletion_apply, weightSumEquiv_symm_weight]
  rfl

/-- Completion sends the canonical embedded module map to the original all-mode map. -/
theorem completionMap_toCompletion (f : Hom B C)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C)) (x : M) :
    completionMap f (toCompletion hB x) = toCompletion hC (f x) := by
  have hx : x ∈ ⨆ c, Weight B c := by rw [hB.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem c x hx =>
    let u : Weight B c := ⟨x, hx⟩
    change completionMap f (toCompletion hB (u : M)) =
      toCompletion hC (weightMap f c u : N)
    rw [toCompletion_weight hB c u, toCompletion_weight hC c (weightMap f c u)]
    funext b
    by_cases h : b = c
    · subst b
      simp
    · simp [Pi.single_eq_of_ne h]
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]

/-- Pair a completed vector against a restricted functional via its finite direct sum. -/
def pairing (B : A.WeakModule M) : Completion B →ₗ[ℂ] Module.Dual ℂ (RestrictedDual B) :=
  (DFinsupp.lsum ℂ).toLinearMap.comp
    (LinearMap.pi fun c ↦ (Module.Dual.eval ℂ (Weight B c)).comp (projection B c))

/-- Pairing with a single restricted functional evaluates exactly its cluster weight. -/
@[simp] theorem pairing_lof (q : Completion B) (c : ℂ) (g : Module.Dual ℂ (Weight B c)) :
    pairing B q (DirectSum.lof ℂ ℂ (fun c ↦ Module.Dual ℂ (Weight B c)) c g) = g (q c) := by
  change (DFinsupp.lsum ℂ (fun c ↦ Module.Dual.eval ℂ (Weight B c) (q c)))
    (DFinsupp.single c g) = _
  rw [DFinsupp.lsum_single, Module.Dual.eval_apply]

open scoped Classical in
/-- The pairing is literally the sum over the support of the restricted functional. -/
theorem pairing_eq_sum (q : Completion B) (g : RestrictedDual B) :
    pairing B q g = ∑ c ∈ g.support, g c (q c) := by
  change (DFinsupp.lsum ℂ (fun c ↦ Module.Dual.eval ℂ (Weight B c) (q c))) g = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  rfl

/-- On the actual finite-dimensional weights the pairing identifies the product with the
algebraic dual of the restricted sum. -/
def pairingEquiv (B : A.WeakModule M) [∀ c, FiniteDimensional ℂ (Weight B c)] :
    Completion B ≃ₗ[ℂ] Module.Dual ℂ (RestrictedDual B) :=
  (LinearEquiv.piCongrRight fun c ↦ Module.evalEquiv ℂ (Weight B c)).trans (DFinsupp.lsum ℂ)

@[simp] theorem pairingEquiv_apply [∀ c, FiniteDimensional ℂ (Weight B c)]
    (q : Completion B) : pairingEquiv B q = pairing B q := by
  change DFinsupp.lsum ℂ (fun c ↦ Module.evalEquiv ℂ (Weight B c) (q c)) =
    DFinsupp.lsum ℂ (fun c ↦ Module.Dual.eval ℂ (Weight B c) (q c))
  simp only [Module.evalEquiv_apply]

/-- Distinct completed vectors induce distinct functionals on the restricted sum. -/
theorem pairing_injective [∀ c, FiniteDimensional ℂ (Weight B c)] :
    Function.Injective (pairing B) := by
  intro x y h
  apply (pairingEquiv B).injective
  simpa only [pairingEquiv_apply] using h

/-- Restricted functionals are separated by the completion pairing. -/
theorem restrictedDual_eq_zero [∀ c, FiniteDimensional ℂ (Weight B c)]
    (g : RestrictedDual B) (h : ∀ q : Completion B, pairing B q g = 0) : g = 0 := by
  apply DFinsupp.ext
  intro c
  apply (Module.evalEquiv ℂ (Module.Dual ℂ (Weight B c))).injective
  ext φ
  rw [Module.evalEquiv_apply, Module.evalEquiv_apply, Module.Dual.eval_apply, Module.Dual.eval_apply]
  let F : Module.Dual ℂ (RestrictedDual B) := φ.comp
    (DirectSum.component ℂ ℂ (fun c ↦ Module.Dual ℂ (Weight B c)) c)
  obtain ⟨q, hq⟩ := (pairingEquiv B).surjective F
  change F g = φ ((0 : RestrictedDual B) c)
  rw [← hq, pairingEquiv_apply, h q]
  simp

/-- Restricted-dual transport precomposes each finite-supported functional in its own weight. -/
def restrictedDualMap (f : Hom B C) : RestrictedDual C →ₗ[ℂ] RestrictedDual B :=
  DFinsupp.mapRange.linearMap fun c ↦ (weightMap f c).dualMap

@[simp] theorem restrictedDualMap_lof (f : Hom B C) (c : ℂ)
    (g : Module.Dual ℂ (Weight C c)) :
    restrictedDualMap f (DirectSum.lof ℂ ℂ (fun c ↦ Module.Dual ℂ (Weight C c)) c g) =
      DirectSum.lof ℂ ℂ (fun c ↦ Module.Dual ℂ (Weight B c)) c ((weightMap f c).dualMap g) := by
  change DFinsupp.mapRange.linearMap (fun c ↦ (weightMap f c).dualMap)
    (DFinsupp.single c g) = DFinsupp.single c _
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]

/-- Completion transport and restricted dual transport are adjoint under the finite pairing. -/
theorem pairing_completionMap (f : Hom B C) (q : Completion B) (g : RestrictedDual C) :
    pairing C (completionMap f q) g = pairing B q (restrictedDualMap f g) := by
  have h : pairing C (completionMap f q) = (pairing B q).comp (restrictedDualMap f) := by
    apply DirectSum.linearMap_ext ℂ
    intro c
    ext a
    simp [LinearMap.dualMap_apply]
  exact DFunLike.congr_fun h g

end Sum

end TauCeti.VertexOperator.WeightCompletion

/- Finite completed evaluation at a specified logarithm, following HLZ III (4.15)
and the maintained Popov–Rastelli Lean_VOA LogTensorPzPointEvaluation (Apache-2.0). -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup X] [Module ℂ X]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable [DecidableEq ℂ]

/-- Extend bilinear blocks along the genuine finite internal decompositions of both inputs. -/
def fromWeightBlocks (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (F : ∀ a b : ℂ, Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] X) : M →ₗ[ℂ] N →ₗ[ℂ] X :=
  ((DFinsupp.lsum ℂ fun a ↦
    (DFinsupp.lsum ℂ (M := fun b ↦ Weight C b) (N := X)).toLinearMap ∘ₗ
      LinearMap.pi (F a)) ∘ₗ (weightSumEquiv hB).symm.toLinearMap).compl₂
    (weightSumEquiv hC).symm.toLinearMap

/-- A pure input weight inserts exactly its own block, with no choice of weights. -/
theorem fromWeightBlocks_weight (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C))
    (F : ∀ a b : ℂ, Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] X)
    (a b : ℂ) (x : Weight B a) (y : Weight C b) :
    fromWeightBlocks hB hC F (x : M) (y : N) = F a b x y := by
  simp only [fromWeightBlocks, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, weightSumEquiv_symm_weight, DFinsupp.lsum_single, LinearMap.pi_apply]

/-- Finite log polynomials on each input and output generalized-weight triple. -/
abbrev Blocks (B : A.WeakModule M) (C : A.WeakModule N) (D : A.WeakModule P) :=
  ∀ a b c : ℂ, ℕ →₀ (Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c)

/-- The specified logarithm evaluates a block, including the complex-power factor. -/
def evaluateWeightBlock (F : Blocks B C D) (ℓ a b c : ℂ) :
    Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c :=
  Complex.exp (ℓ * (c - a - b)) • (F a b c).sum fun k u ↦ ℓ ^ k • u

omit [DecidableEq ℂ] in
/-- A cutoff containing the actual polynomial support gives the exact evaluation. -/
theorem evaluateWeightBlock_eq_sum (F : Blocks B C D) (ℓ a b c : ℂ)
    (K : ℕ) (hK : ∀ k, K ≤ k → F a b c k = 0) :
    evaluateWeightBlock F ℓ a b c =
      Complex.exp (ℓ * (c - a - b)) • ∑ k ∈ Finset.range K, ℓ ^ k • F a b c k := by
  rw [evaluateWeightBlock, Finsupp.sum_of_support_subset _ (s := Finset.range K) ?_ _ (by simp)]
  intro k hk
  exact Finset.mem_range.mpr (lt_of_not_ge fun h ↦ Finsupp.mem_support_iff.mp hk (hK k h))

omit [DecidableEq ℂ] in
/-- At the zero logarithm, evaluation is exactly the zeroth log coefficient. -/
theorem evaluateWeightBlock_zero (F : Blocks B C D) (a b c : ℂ) :
    evaluateWeightBlock F 0 a b c = F a b c 0 := by
  classical
  let K := (F a b c).support.sup id + 1
  have hK (k : ℕ) (hk : K ≤ k) : F a b c k = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    have h' : k ≤ (F a b c).support.sup id := Finset.le_sup (f := id) h
    omega
  rw [evaluateWeightBlock_eq_sum F 0 a b c K hK]
  simp only [zero_mul, Complex.exp_zero, one_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact (h (Finset.mem_range.mpr (by dsimp [K]; omega))).elim

/-- Chosen-log evaluation naturally takes values in the full weight product. -/
def evaluateCompleted (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (F : Blocks B C D) (ℓ : ℂ) : M →ₗ[ℂ] N →ₗ[ℂ] Completion D :=
  fromWeightBlocks hB hC fun a b ↦ LinearMap.mk₂ ℂ
    (fun x y c ↦ evaluateWeightBlock F ℓ a b c x y)
    (fun x x' y ↦ by funext c; simp)
    (fun s x y ↦ by funext c; simp)
    (fun x y y' ↦ by funext c; simp)
    (fun s x y ↦ by funext c; simp)

/-- On homogeneous inputs, the projection is precisely the actual finite branch evaluation. -/
theorem evaluateCompleted_weight (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (F : Blocks B C D) (ℓ a b c : ℂ)
    (x : Weight B a) (y : Weight C b) :
    evaluateCompleted hB hC F ℓ (x : M) (y : N) c = evaluateWeightBlock F ℓ a b c x y := by
  rw [evaluateCompleted, fromWeightBlocks_weight]
  rfl

section Natural

variable {M' N' P' : Type*} [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [AddCommGroup P'] [Module ℂ P']
  {B' : A.WeakModule M'} {C' : A.WeakModule N'} {D' : A.WeakModule P'}

omit [DecidableEq ℂ] in
/-- Genuine all-mode maps commute with the finite block evaluations whenever they commute with
the original log coefficients. The same branch is used on each side. -/
theorem evaluateWeightBlock_natural (F : Blocks B C D) (G : Blocks B' C' D')
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D')
    (a b c ℓ : ℂ) (x : Weight B' a) (y : Weight C' b)
    (hn : ∀ k, G a b c k x y = weightMap h c (F a b c k (weightMap f a x) (weightMap g b y))) :
    evaluateWeightBlock G ℓ a b c x y =
      weightMap h c (evaluateWeightBlock F ℓ a b c (weightMap f a x) (weightMap g b y)) := by
  classical
  let K := ((F a b c).support ∪ (G a b c).support).sup id + 1
  have hK (k : ℕ) (hk : K ≤ k) : k ∉ (F a b c).support ∪ (G a b c).support := by
    intro hm
    have h' : k ≤ ((F a b c).support ∪ (G a b c).support).sup id := Finset.le_sup (f := id) hm
    omega
  rw [evaluateWeightBlock_eq_sum F ℓ a b c K (fun k hk ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ hK k hk (Finset.mem_union_left _ hm)),
      evaluateWeightBlock_eq_sum G ℓ a b c K (fun k hk ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ hK k hk (Finset.mem_union_right _ hm))]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hn]

/-- The completed bilinear evaluation is natural for native all-mode maps in all three slots. -/
theorem evaluateCompleted_natural
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hB' : DirectSum.IsInternal (Weight B')) (hC' : DirectSum.IsInternal (Weight C'))
    (F : Blocks B C D) (G : Blocks B' C' D') (f : Hom B' B) (g : Hom C' C) (h : Hom D D')
    (hn : ∀ a b c k (x : Weight B' a) (y : Weight C' b),
      G a b c k x y = weightMap h c (F a b c k (weightMap f a x) (weightMap g b y)))
    (ℓ : ℂ) (x : M') (y : N') :
    evaluateCompleted hB' hC' G ℓ x y =
      completionMap h (evaluateCompleted hB hC F ℓ (f x) (g y)) := by
  have hx : x ∈ ⨆ a, Weight B' a := by rw [hB'.submodule_iSup_eq_top]; trivial
  have hy : y ∈ ⨆ b, Weight C' b := by rw [hC'.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      let x' : Weight B' a := ⟨x, hx⟩
      let y' : Weight C' b := ⟨y, hy⟩
      funext c
      have hf : f x = (weightMap f a x' : M) := by simp [x']
      have hg : g y = (weightMap g b y' : N) := by simp [y']
      rw [hf, hg]
      change evaluateCompleted hB' hC' G ℓ (x' : M') (y' : N') c =
        completionMap h (evaluateCompleted hB hC F ℓ
          (weightMap f a x' : M) (weightMap g b y' : N)) c
      rw [evaluateCompleted_weight, completionMap_apply, evaluateCompleted_weight]
      exact evaluateWeightBlock_natural F G f g h a b c ℓ x' y' (fun k ↦ hn a b c k x' y')
    | zero => simp
    | add y z _ _ ihy ihz => simp [map_add, ihy, ihz]
  | zero => simp
  | add x z _ _ ihx ihz => simp [map_add, ihx, ihz]

end Natural

end TauCeti.VertexOperator.WeightCompletion

/- The restricted-dual pairing in HLZ IV, Remark 5.18 and (5.127). -/

public section

noncomputable section

open scoped DirectSum TensorProduct
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (D : A.WeakModule P) [DecidableEq ℂ]

/-- Pair a tensor-to-completion map with the actual restricted dual of the output. -/
def toTensorDual (I : M ⊗[ℂ] N →ₗ[ℂ] Completion D) :
    RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N) :=
  (pairing D ∘ₗ I).flip

@[simp] theorem toTensorDual_apply (I : M ⊗[ℂ] N →ₗ[ℂ] Completion D)
    (f : RestrictedDual D) (t : M ⊗[ℂ] N) :
    toTensorDual D I f t = pairing D (I t) f := by
  rfl

variable [∀ c, FiniteDimensional ℂ (Weight D c)]

/-- Transpose a map on the restricted dual to the actual weight completion. -/
def fromTensorDual (J : RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N)) :
    M ⊗[ℂ] N →ₗ[ℂ] Completion D :=
  (pairingEquiv D).symm.toLinearMap ∘ₗ J.flip

@[simp] theorem pairing_fromTensorDual
    (J : RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N)) (t : M ⊗[ℂ] N)
    (f : RestrictedDual D) :
    pairing D (fromTensorDual D J t) f = J f t := by
  rw [← pairingEquiv_apply]
  change (pairingEquiv D) ((pairingEquiv D).symm (J.flip t)) f = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The paired maps form a linear equivalence on the ungraded algebraic carriers. -/
def tensorDualEquiv :
    (RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N)) ≃ₗ[ℂ]
      (M ⊗[ℂ] N →ₗ[ℂ] Completion D) where
  toFun := fromTensorDual D
  invFun := toTensorDual D
  left_inv J := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro t
    exact pairing_fromTensorDual D J t f
  right_inv I := by
    apply LinearMap.ext
    intro t
    apply pairing_injective (B := D)
    apply LinearMap.ext
    intro f
    exact pairing_fromTensorDual D (toTensorDual D I) t f
  map_add' J K := by
    apply LinearMap.ext
    intro t
    apply pairing_injective (B := D)
    apply LinearMap.ext
    intro f
    simp [LinearMap.add_apply, map_add]
  map_smul' q J := by
    apply LinearMap.ext
    intro t
    apply pairing_injective (B := D)
    apply LinearMap.ext
    intro f
    simp [LinearMap.smul_apply, map_smul]


/-- A supported dual test in weight c reads exactly that component. -/
theorem fromTensorDual_weight
    (J : RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N)) (t : M ⊗[ℂ] N)
    (c : ℂ) (f : Module.Dual ℂ (Weight D c)) :
    f (fromTensorDual D J t c) =
      J (DirectSum.lof ℂ ℂ (fun c ↦ Module.Dual ℂ (Weight D c)) c f) t := by
  rw [← pairing_lof, pairing_fromTensorDual]

variable {M' N' P' : Type*} [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']
  [AddCommGroup P'] [Module ℂ P']
  {E : A.WeakModule P'} [∀ c, FiniteDimensional ℂ (Weight E c)]

/-- Transporting the inputs and output commutes with restricted-dual reconstruction. -/
theorem fromTensorDual_natural
    (J : RestrictedDual D →ₗ[ℂ] Module.Dual ℂ (M ⊗[ℂ] N))
    (l : M' →ₗ[ℂ] M) (r : N' →ₗ[ℂ] N) (f : Hom D E)
    (J' : RestrictedDual E →ₗ[ℂ] Module.Dual ℂ (M' ⊗[ℂ] N'))
    (h : ∀ p t, J' p t = J (restrictedDualMap f p) (TensorProduct.map l r t))
    (t : M' ⊗[ℂ] N') :
    fromTensorDual E J' t = completionMap f (fromTensorDual D J (TensorProduct.map l r t)) := by
  apply pairing_injective (B := E)
  apply LinearMap.ext
  intro p
  rw [pairing_completionMap, pairing_fromTensorDual, pairing_fromTensorDual]
  exact h p t

end TauCeti.VertexOperator.WeightCompletion

/- Actual conformal exponentials on genuine finite generalized weight spaces,
following HLZ II (3.55) and the maintained Popov–Rastelli Lean_VOA (Apache-2.0). -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule
open LinearMap

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M)

local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℚ X :=
  Module.restrictScalars ℚ ℂ X

local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℚ ℂ X :=
  IsScalarTower.restrictScalars ℚ ℂ X

/-- The actual zero mode stabilizes every genuine generalized weight space. -/
theorem zeroMode_mapsTo_weight (c : ℂ) : Set.MapsTo (B.L 0) (Weight B c) (Weight B c) :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) c

/-- The nilpotent part on a single actual generalized weight block. -/
def nilpotentPart (c : ℂ) : Module.End ℂ (Weight B c) :=
  (B.L 0).restrict (zeroMode_mapsTo_weight B c) - c • 1

/-- The restricted nilpotent part acts as the ambient shifted zero mode. -/
@[simp] theorem coe_nilpotentPart_apply (c : ℂ) (x : Weight B c) :
    (↑(nilpotentPart B c x) : M) = B.L 0 x - c • (x : M) := by
  unfold nilpotentPart
  rfl

/-- Finite dimensionality of this weight alone gives an actual nilpotent operator. -/
theorem isNilpotent_nilpotentPart (c : ℂ) [FiniteDimensional ℂ (Weight B c)] :
    IsNilpotent (nilpotentPart B c) := by
  unfold nilpotentPart
  exact Module.End.isNilpotent_iff_of_finite.2 fun x ↦ Module.End.mem_genEigenspace_top.1
    (((B.L 0).genEigenspace_restrict (Weight B c) ⊤ c (zeroMode_mapsTo_weight B c)).ge x.property)

/-- The genuine scalar and Jordan factors of the conformal exponential on each weight. -/
def exponentialWeight (s c : ℂ) : Module.End ℂ (Weight B c) :=
  Complex.exp (s * c) • IsNilpotent.exp (s • nilpotentPart B c)

/-- On a single weight the scalar and nilpotent factors act on the original vector. -/
theorem exponentialWeight_apply (s c : ℂ) (x : Weight B c) :
    exponentialWeight B s c x =
      Complex.exp (s * c) • (IsNilpotent.exp (s • nilpotentPart B c)) x := by
  unfold exponentialWeight
  rfl

/-- The weight exponential at parameter zero is the identity. -/
theorem exponentialWeight_zero (c : ℂ) : exponentialWeight B 0 c = 1 := by
  simp [exponentialWeight]

/-- The weightwise conformal exponentials obey the additive group law. -/
theorem exponentialWeight_add (s t c : ℂ) [FiniteDimensional ℂ (Weight B c)] :
    exponentialWeight B (s + t) c = exponentialWeight B s c * exponentialWeight B t c := by
  let N := nilpotentPart B c
  have hN : IsNilpotent N := isNilpotent_nilpotentPart B c
  have he := IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left s).smul_right t)
    (hN.smul s) (hN.smul t)
  simp only [exponentialWeight, add_mul, Complex.exp_add, add_smul, smul_mul_smul_comm]
  exact congrArg (fun E : Module.End ℂ (Weight B c) ↦ (Complex.exp (s*c) * Complex.exp (t*c)) • E) he

/-- The conformal exponential on the entire completed product is coordinatewise. -/
def exponentialCompletion (s : ℂ) : Module.End ℂ (Completion B) :=
  LinearMap.pi fun c ↦ (exponentialWeight B s c).comp (projection B c)

@[simp] theorem exponentialCompletion_apply (s : ℂ) (q : Completion B) (c : ℂ) :
    exponentialCompletion B s q c = exponentialWeight B s c (q c) := by
  unfold exponentialCompletion
  rfl

theorem exponentialCompletion_add [∀ c, FiniteDimensional ℂ (Weight B c)] (s t : ℂ) :
    exponentialCompletion B (s + t) = exponentialCompletion B s * exponentialCompletion B t := by
  apply LinearMap.ext
  intro q
  funext c
  change exponentialCompletion B (s + t) q c =
    exponentialCompletion B s (exponentialCompletion B t q) c
  simp only [exponentialCompletion_apply, exponentialWeight_add]
  rfl

variable [DecidableEq ℂ]

/-- The genuine module exponential acts by the finite internal decomposition. -/
def exponentialModule (hB : DirectSum.IsInternal (Weight B)) (s : ℂ) : Module.End ℂ M :=
  (weightSumEquiv hB).toLinearMap ∘ₗ
    (DFinsupp.mapRange.linearMap fun c ↦ exponentialWeight B s c) ∘ₗ
      (weightSumEquiv hB).symm.toLinearMap

/-- The genuine finite internal sum stays inside the completion under exponential transport. -/
theorem toCompletion_exponentialModule (hB : DirectSum.IsInternal (Weight B))
    (s : ℂ) (x : M) :
    toCompletion hB (exponentialModule B hB s x) = exponentialCompletion B s (toCompletion hB x) := by
  funext c
  rw [toCompletion_apply, exponentialCompletion_apply, toCompletion_apply]
  simp only [exponentialModule, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rw [DFinsupp.mapRange.linearMap_apply]
  rfl

/-- The module conformal exponential obeys the additive group law. -/
theorem exponentialModule_add [∀ c, FiniteDimensional ℂ (Weight B c)]
    (hB : DirectSum.IsInternal (Weight B)) (s t : ℂ) :
    exponentialModule B hB (s + t) = exponentialModule B hB s * exponentialModule B hB t := by
  ext x
  apply toCompletion_injective hB
  change toCompletion hB (exponentialModule B hB (s + t) x) =
    toCompletion hB (exponentialModule B hB s (exponentialModule B hB t x))
  rw [toCompletion_exponentialModule, toCompletion_exponentialModule,
    toCompletion_exponentialModule, exponentialCompletion_add]
  rfl

end TauCeti.VertexOperator.WeightCompletion
