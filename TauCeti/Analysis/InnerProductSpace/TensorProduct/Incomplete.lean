/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CompletedTensorPower
public import TauCeti.Analysis.InnerProductSpace.DirectLimit
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.DirectedSystem

/-!
# Reference-vector incomplete Hilbert tensor products

For a sequence of inner product spaces `H n` with specified unit vectors `ξ n`, the incomplete
Hilbert tensor product is the Hilbert direct limit of finite prefixes under `v ↦ v ⊗ ξ n`.
Each prefix embeds isometrically, their images have dense union, and their compatible reference
vectors define a unit vector in the limit. The construction allows different spaces at every
site and uses the native inner product on algebraic tensors and its uniform completion.

`IncompleteTensorProduct.Prefix` builds the finite prefixes recursively, following the bundled
recursion of `TauCeti.CompletedTensorPower`. Its zero prefix is canonically the scalar field;
its successor prefix is the completed tensor product of the preceding prefix with `H n`.
The reference vectors enter the connecting maps, and hence the infinite product itself.

The universal isometry `IncompleteTensorProduct.lift` extends any compatible family of prefix
isometries into a complete space. This is the extension principle for isometries initially
defined on finite-excitation vectors.

## References

* J. von Neumann, [*On infinite direct products*](https://www.numdam.org/item/CM_1939__6__1_0/),
  Compositio Mathematica **6** (1939), 1–77, §4.1, for incomplete tensor products.
* A. Guichardet, [*Symmetric Hilbert Spaces and Related Topics*](https://doi.org/10.1007/BFb0070306),
  Lecture Notes in Mathematics **261**, Springer, 1972, Appendix A, §A.1, pp. 148–149,
  for the construction as the Hilbert inductive limit of finite tensor products with
  reference-vector connecting maps.
-/

public section

noncomputable section

open scoped TensorProduct InnerProductSpace
open UniformSpace

namespace TauCeti

universe u v

namespace IncompleteTensorProduct

attribute [local instance] BundledHilbert.normedAddCommGroup BundledHilbert.innerProductSpace
  BundledHilbert.completeSpace

variable (𝕜 : Type u) [RCLike 𝕜] (H : ℕ → Type v)
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)]

private def prefixAux : ℕ → BundledHilbert.{u, v} 𝕜
  | 0 => ⟨CompletedTensorPower 𝕜 (H 0) 0⟩
  | n + 1 => ⟨Completion ((prefixAux n).carrier ⊗[𝕜] H n)⟩

/-- The completed Hilbert tensor product of the first `n` factors, with scalar zero prefix. -/
def Prefix (n : ℕ) : Type (max u v) := (prefixAux 𝕜 H n).carrier

@[no_expose]
instance (n : ℕ) : NormedAddCommGroup (Prefix 𝕜 H n) := (prefixAux 𝕜 H n).normedAddCommGroup

@[no_expose]
instance (n : ℕ) : InnerProductSpace 𝕜 (Prefix 𝕜 H n) := (prefixAux 𝕜 H n).innerProductSpace

instance (n : ℕ) : CompleteSpace (Prefix 𝕜 H n) := (prefixAux 𝕜 H n).completeSpace

namespace Prefix

/-- The empty tensor prefix is canonically the scalar field. -/
def zeroEquiv : Prefix 𝕜 H 0 ≃ₗᵢ[𝕜] 𝕜 :=
  CompletedTensorPower.zeroEquiv 𝕜 (H 0)

/-- The successor tensor prefix is the completed tensor of the preceding prefix and next factor. -/
def succEquiv (n : ℕ) : Prefix 𝕜 H (n + 1) ≃ₗᵢ[𝕜] Completion (Prefix 𝕜 H n ⊗[𝕜] H n) :=
  LinearIsometryEquiv.refl 𝕜 _

/-- Append one vector to a finite tensor prefix. -/
def tensor (n : ℕ) (x : Prefix 𝕜 H n) (y : H n) : Prefix 𝕜 H (n + 1) :=
  (succEquiv 𝕜 H n).symm (TensorProduct.tmulCLM 𝕜 (Prefix 𝕜 H n) (H n) x y)

@[simp]
theorem tensor_add_left (n : ℕ) (x x' : Prefix 𝕜 H n) (y : H n) :
    tensor 𝕜 H n (x + x') y = tensor 𝕜 H n x y + tensor 𝕜 H n x' y := by
  simp [tensor]

@[simp]
theorem tensor_add_right (n : ℕ) (x : Prefix 𝕜 H n) (y y' : H n) :
    tensor 𝕜 H n x (y + y') = tensor 𝕜 H n x y + tensor 𝕜 H n x y' := by
  simp only [tensor, map_add]

@[simp]
theorem tensor_smul_left (n : ℕ) (c : 𝕜) (x : Prefix 𝕜 H n) (y : H n) :
    tensor 𝕜 H n (c • x) y = c • tensor 𝕜 H n x y := by
  simp [tensor]

@[simp]
theorem tensor_smul_right (n : ℕ) (c : 𝕜) (x : Prefix 𝕜 H n) (y : H n) :
    tensor 𝕜 H n x (c • y) = c • tensor 𝕜 H n x y := by
  simp [tensor]

@[simp]
theorem tensor_zero_left (n : ℕ) (y : H n) : tensor 𝕜 H n 0 y = 0 := by
  simp [tensor]

@[simp]
theorem tensor_zero_right (n : ℕ) (x : Prefix 𝕜 H n) : tensor 𝕜 H n x 0 = 0 := by
  simp [tensor]

@[simp]
theorem succEquiv_tensor (n : ℕ) (x : Prefix 𝕜 H n) (y : H n) :
    succEquiv 𝕜 H n (tensor 𝕜 H n x y) =
      ((x ⊗ₜ[𝕜] y : Prefix 𝕜 H n ⊗[𝕜] H n) : Completion _) := by
  simp [tensor, TensorProduct.tmulCLM_apply]

@[simp]
theorem norm_tensor (n : ℕ) (x : Prefix 𝕜 H n) (y : H n) :
    ‖tensor 𝕜 H n x y‖ = ‖x‖ * ‖y‖ := by
  simp [tensor, TensorProduct.tmulCLM_apply]

/-- The inner product of two tensor prefixes factors into the two inner products. -/
@[simp]
theorem inner_tensor (n : ℕ) (x x' : Prefix 𝕜 H n) (y y' : H n) :
    inner 𝕜 (tensor 𝕜 H n x y) (tensor 𝕜 H n x' y') = inner 𝕜 x x' * inner 𝕜 y y' := by
  rw [← (succEquiv 𝕜 H n).inner_map_map]
  simp

/-- The pure prefix tensor of a family of vectors, using its first `n` coordinates. -/
def pure (x : ∀ n, H n) : ∀ n, Prefix 𝕜 H n
  | 0 => (zeroEquiv 𝕜 H).symm 1
  | n + 1 => tensor 𝕜 H n (pure x n) (x n)

@[simp]
theorem pure_zero (x : ∀ n, H n) : pure 𝕜 H x 0 = (zeroEquiv 𝕜 H).symm 1 := (rfl)

@[simp]
theorem pure_succ (x : ∀ n, H n) (n : ℕ) :
    pure 𝕜 H x (n + 1) = tensor 𝕜 H n (pure 𝕜 H x n) (x n) := (rfl)

/-- Inner products of pure prefixes are finite products of their coordinate inner products. -/
@[simp]
theorem inner_pure (x y : ∀ n, H n) (n : ℕ) :
    inner 𝕜 (pure 𝕜 H x n) (pure 𝕜 H y n) =
      ∏ i ∈ Finset.range n, inner 𝕜 (x i) (y i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Finset.prod_range_succ]

/-- Norms of pure prefixes are finite products of the coordinate norms. -/
@[simp]
theorem norm_pure (x : ∀ n, H n) (n : ℕ) :
    ‖pure 𝕜 H x n‖ = ∏ i ∈ Finset.range n, ‖x i‖ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Finset.prod_range_succ]

variable (ξ : ∀ n, Metric.sphere (0 : H n) 1)

/-- Tensoring with the next reference vector is a linear isometry of consecutive prefixes. -/
def step (n : ℕ) : Prefix 𝕜 H n →ₗᵢ[𝕜] Prefix 𝕜 H (n + 1) :=
  (succEquiv 𝕜 H n).symm.toLinearIsometry.comp
    { ((TensorProduct.tmulCLM 𝕜 (Prefix 𝕜 H n) (H n)).flip (ξ n)).toLinearMap with
      norm_map' x := by
        simp [TensorProduct.tmulCLM_apply, mem_sphere_zero_iff_norm.mp (ξ n).property] }

@[simp]
theorem step_apply (n : ℕ) (x : Prefix 𝕜 H n) : step 𝕜 H ξ n x = tensor 𝕜 H n x (ξ n) := (rfl)

/-- The isometric transition map between any two ordered finite prefixes. -/
def transition {m n : ℕ} (h : m ≤ n) : Prefix 𝕜 H m →ₗᵢ[𝕜] Prefix 𝕜 H n :=
  seqTransIsometry (step 𝕜 H ξ) h

instance directedSystem_transition :
    DirectedSystem (Prefix 𝕜 H) (fun _ _ h ↦ ⇑(transition 𝕜 H ξ h)) :=
  directedSystem_seqTransIsometry _

@[simp]
theorem transition_self (n : ℕ) : transition 𝕜 H ξ (le_refl n) = LinearIsometry.id :=
  seqTransIsometry_self _ _

@[simp]
theorem transition_le_succ (n : ℕ) : transition 𝕜 H ξ (Nat.le_succ n) = step 𝕜 H ξ n :=
  seqTransIsometry_le_succ _ _

/-- Append the next reference-vector step to a prefix transition. -/
theorem transition_succ_apply {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) (x : Prefix 𝕜 H m) :
    transition 𝕜 H ξ h' x = step 𝕜 H ξ n (transition 𝕜 H ξ h x) :=
  seqTransIsometry_succ_apply _ h h' x

/-- Prefix transitions compose along increasing stages. -/
@[simp]
theorem transition_transition {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) (x : Prefix 𝕜 H m) :
    transition 𝕜 H ξ hnk (transition 𝕜 H ξ hmn x) = transition 𝕜 H ξ (hmn.trans hnk) x :=
  seqTransIsometry_comp_apply _ hmn hnk x

/-- The reference tensor in a finite prefix. -/
def reference (n : ℕ) : Prefix 𝕜 H n := pure 𝕜 H (fun i ↦ ξ i) n

@[simp]
theorem reference_zero : reference 𝕜 H ξ 0 = (zeroEquiv 𝕜 H).symm 1 := by
  simp [reference]

@[simp]
theorem reference_succ (n : ℕ) :
    reference 𝕜 H ξ (n + 1) = step 𝕜 H ξ n (reference 𝕜 H ξ n) := by
  simp [reference]

/-- Every finite reference tensor is a unit vector. -/
@[simp]
theorem norm_reference (n : ℕ) : ‖reference 𝕜 H ξ n‖ = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [reference_succ, LinearIsometry.norm_map] using ih

/-- Prefix transitions carry each reference tensor to the reference tensor at the target stage. -/
@[simp]
theorem transition_reference {m n : ℕ} (h : m ≤ n) :
    transition 𝕜 H ξ h (reference 𝕜 H ξ m) = reference 𝕜 H ξ n :=
  seqTransIsometry_apply_eq _ (fun n ↦ (reference_succ 𝕜 H ξ n).symm) h

end Prefix

end IncompleteTensorProduct

/-- The incomplete Hilbert tensor product relative to the specified unit reference vectors.
It is the completion of the algebraic direct limit of its finite tensor prefixes. -/
def IncompleteTensorProduct (𝕜 : Type u) [RCLike 𝕜] (H : ℕ → Type v)
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)]
    (ξ : ∀ n, Metric.sphere (0 : H n) 1) :=
  HilbertDirectLimit (IncompleteTensorProduct.Prefix 𝕜 H)
    (fun _ _ h ↦ IncompleteTensorProduct.Prefix.transition 𝕜 H ξ h)

namespace IncompleteTensorProduct

variable (𝕜 : Type u) [RCLike 𝕜] (H : ℕ → Type v)
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)]
  (ξ : ∀ n, Metric.sphere (0 : H n) 1)

/-- The norm and additive group inherited from the Hilbert direct limit of prefixes. -/
@[no_expose]
instance : NormedAddCommGroup (IncompleteTensorProduct 𝕜 H ξ) :=
  inferInstanceAs (NormedAddCommGroup (HilbertDirectLimit (Prefix 𝕜 H)
    (fun _ _ h ↦ Prefix.transition 𝕜 H ξ h)))

/-- The inner product inherited from the Hilbert direct limit of prefixes. -/
@[no_expose]
instance : InnerProductSpace 𝕜 (IncompleteTensorProduct 𝕜 H ξ) :=
  inferInstanceAs (InnerProductSpace 𝕜 (HilbertDirectLimit (Prefix 𝕜 H)
    (fun _ _ h ↦ Prefix.transition 𝕜 H ξ h)))

/-- The incomplete tensor product is complete by construction. -/
instance : CompleteSpace (IncompleteTensorProduct 𝕜 H ξ) :=
  inferInstanceAs (CompleteSpace (HilbertDirectLimit (Prefix 𝕜 H)
    (fun _ _ h ↦ Prefix.transition 𝕜 H ξ h)))

/-- The canonical isometry of a finite prefix into the incomplete tensor product. -/
def ofPrefix (n : ℕ) : Prefix 𝕜 H n →ₗᵢ[𝕜] IncompleteTensorProduct 𝕜 H ξ :=
  HilbertDirectLimit.of _ _ n

/-- Appending reference vectors does not change the represented infinite tensor. -/
@[simp]
theorem ofPrefix_transition {m n : ℕ} (h : m ≤ n) (x : Prefix 𝕜 H m) :
    ofPrefix 𝕜 H ξ n (Prefix.transition 𝕜 H ξ h x) = ofPrefix 𝕜 H ξ m x :=
  HilbertDirectLimit.of_f _ _ h x

@[simp]
theorem ofPrefix_tensor_reference (n : ℕ) (x : Prefix 𝕜 H n) :
    ofPrefix 𝕜 H ξ (n + 1) (Prefix.tensor 𝕜 H n x (ξ n)) = ofPrefix 𝕜 H ξ n x := by
  rw [← Prefix.step_apply, ← Prefix.transition_le_succ]
  exact ofPrefix_transition 𝕜 H ξ (Nat.le_succ n) x

/-- The finite prefixes have dense union in the reference component. -/
theorem dense_iUnion_range_ofPrefix : Dense (⋃ n, Set.range (ofPrefix 𝕜 H ξ n)) :=
  HilbertDirectLimit.dense_iUnion_range _ _

/-- Continuous maps out of the incomplete tensor product agree if they agree on every prefix. -/
theorem continuous_ext {F : Type*} [TopologicalSpace F] [T2Space F]
    {u v : IncompleteTensorProduct 𝕜 H ξ → F} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ n x, u (ofPrefix 𝕜 H ξ n x) = v (ofPrefix 𝕜 H ξ n x)) : u = v :=
  HilbertDirectLimit.continuous_ext (Prefix 𝕜 H)
    (fun _ _ h ↦ Prefix.transition 𝕜 H ξ h) hu hv h

/-- The infinite tensor of the reference vectors. -/
def reference : IncompleteTensorProduct 𝕜 H ξ := ofPrefix 𝕜 H ξ 0 (Prefix.reference 𝕜 H ξ 0)

/-- Every finite reference prefix represents the infinite reference tensor. -/
@[simp]
theorem ofPrefix_reference (n : ℕ) :
    ofPrefix 𝕜 H ξ n (Prefix.reference 𝕜 H ξ n) = reference 𝕜 H ξ := by
  rw [← Prefix.transition_reference 𝕜 H ξ (Nat.zero_le n), ofPrefix_transition, reference]

/-- The infinite reference tensor is a unit vector. -/
@[simp]
theorem norm_reference : ‖reference 𝕜 H ξ‖ = 1 := by
  simp [reference]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  (g : ∀ n, Prefix 𝕜 H n →ₗᵢ[𝕜] K)
  (hg : ∀ n x, g (n + 1) (Prefix.step 𝕜 H ξ n x) = g n x)

/-- Extend a compatible family of prefix isometries to the incomplete Hilbert tensor product. -/
def lift : IncompleteTensorProduct 𝕜 H ξ →ₗᵢ[𝕜] K :=
  HilbertDirectLimit.lift _ _ g (fun _ _ h x ↦
    comp_seqTransIsometry_apply_of_comp_eq (Prefix.step 𝕜 H ξ)
      (fun n ↦ LinearIsometry.ext (hg n)) h x)

@[simp]
theorem lift_ofPrefix (n : ℕ) (x : Prefix 𝕜 H n) :
    lift 𝕜 H ξ g hg (ofPrefix 𝕜 H ξ n x) = g n x :=
  HilbertDirectLimit.lift_of _ _ _ _ n x

/-- The isometric extension is uniquely determined by its values on finite prefixes. -/
theorem lift_unique {u : IncompleteTensorProduct 𝕜 H ξ → K} (hu : Continuous u)
    (h : ∀ n x, u (ofPrefix 𝕜 H ξ n x) = g n x) : u = lift 𝕜 H ξ g hg :=
  HilbertDirectLimit.lift_unique _ _ _ _ hu h

end IncompleteTensorProduct

end TauCeti
