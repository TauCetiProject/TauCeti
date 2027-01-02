/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.LabelDerivation

/-!
# Restricting a polynomial pair to a submodule of labels

We use the image of the tensor map. The construction therefore does not need
flatness of the two factors or injectivity of exterior or symmetric powers.
The differential and normalized homotopy restrict to this subalgebra.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V

/-- The subalgebra using only labels in `P` in both factors. -/
def pairSubalgebra (P : Submodule R V) : Subalgebra R T :=
  (tensorMap P.subtype).range

variable {P Q : Submodule R V}

/-- A polynomial uses only labels in `P` iff it comes from the algebra built on `P`. -/
theorem mem_pairSubalgebra_iff {x : T} :
    x ∈ pairSubalgebra P ↔ ∃ y, tensorMap P.subtype y = x :=
  Iff.rfl

theorem symmetric_mem_pairSubalgebra {x : V} (hx : x ∈ P) :
    SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 ∈ pairSubalgebra P :=
  ⟨SymmetricAlgebra.ι R P ⟨x, hx⟩ ⊗ₜ[R] 1, by simp⟩

theorem exterior_mem_pairSubalgebra {x : V} (hx : x ∈ P) :
    1 ⊗ₜ[R] ExteriorAlgebra.ι R x ∈ pairSubalgebra P :=
  ⟨1 ⊗ₜ[R] ExteriorAlgebra.ι R (⟨x, hx⟩ : P), by simp⟩

/-- Enlarging the allowed submodule of labels enlarges the pair subalgebra. -/
theorem pairSubalgebra_mono (h : P ≤ Q) : pairSubalgebra P ≤ pairSubalgebra Q := by
  intro x hx
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range (tensorMap P.subtype)).mp hx
  refine (AlgHom.mem_range (tensorMap Q.subtype)).mpr ⟨tensorMap (Submodule.inclusion h) a, ?_⟩
  rw [tensorMap_tensorMap, Submodule.subtype_comp_inclusion]

/-- Induction on polynomials with labels in a chosen submodule. -/
@[elab_as_elim]
theorem pairSubalgebra_induction {C : T → Prop}
    (coeff : ∀ r, C (algebraMap R T r))
    (symm : ∀ x ∈ P, C (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1))
    (ext : ∀ x ∈ P, C (1 ⊗ₜ[R] ExteriorAlgebra.ι R x))
    (mul : ∀ a b, C a → C b → C (a * b)) (add : ∀ a b, C a → C b → C (a + b))
    {a : T} (ha : a ∈ pairSubalgebra P) : C a := by
  let l := (tensorMap P.subtype).comp Algebra.TensorProduct.includeLeft
  let r := (tensorMap P.subtype).comp Algebra.TensorProduct.includeRight
  have hl (x : SymmetricAlgebra R P) : C (l x) := by
    induction x using SymmetricAlgebra.induction with
    | algebraMap t => rw [AlgHom.commutes]; exact coeff t
    | ι v => simpa [l] using symm v.val v.property
    | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  have hr (y : ExteriorAlgebra R P) : C (r y) := by
    induction y using ExteriorAlgebra.induction with
    | algebraMap t => rw [AlgHom.commutes]; exact coeff t
    | ι v => simpa [r] using ext v.val v.property
    | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range (tensorMap P.subtype)).mp ha
  clear ha
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
    simpa only [l, r, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one] using mul _ _ (hl x) (hr y)
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- Only the action on the allowed labels matters on a restricted subalgebra. -/
theorem tensorMap_eq_of_eqOn {W : Type*} [AddCommGroup W] [Module R W]
    {f g : V →ₗ[R] W} (h : Set.EqOn f g P) {a : T} (ha : a ∈ pairSubalgebra P) :
    tensorMap f a = tensorMap g a := by
  have he : f.comp P.subtype = g.comp P.subtype := LinearMap.ext fun x ↦ h x.property
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range (tensorMap P.subtype)).mp ha
  rw [tensorMap_tensorMap, tensorMap_tensorMap, he]

/-- A symmetric generator lies in `pairSubalgebra P` exactly when its label lies in `P`. -/
@[simp] theorem symmetric_mem_pairSubalgebra_iff (x : V) :
    SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 ∈ pairSubalgebra P ↔ x ∈ P := by
  refine ⟨fun hx ↦ ?_, symmetric_mem_pairSubalgebra⟩
  -- Pass to the quotient of the labels and augment the exterior factor.
  have he := tensorMap_eq_of_eqOn (f := P.mkQ) (g := 0)
    (fun _ h ↦ (Submodule.Quotient.mk_eq_zero P).mpr h) hx
  let π := (TensorProduct.rid R (SymmetricAlgebra R (V ⧸ P))).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra R (V ⧸ P) →ₐ[R] R).toLinearMap
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply SymmetricAlgebra.ι_injective R (V ⧸ P)
  simpa [π] using congrArg π he

/-- An exterior generator lies in `pairSubalgebra P` exactly when its label lies in `P`. -/
@[simp] theorem exterior_mem_pairSubalgebra_iff (x : V) :
    1 ⊗ₜ[R] ExteriorAlgebra.ι R x ∈ pairSubalgebra P ↔ x ∈ P := by
  refine ⟨fun hx ↦ ?_, exterior_mem_pairSubalgebra⟩
  -- Pass to the quotient of the labels and augment the symmetric factor.
  have he := tensorMap_eq_of_eqOn (f := P.mkQ) (g := 0)
    (fun _ h ↦ (Submodule.Quotient.mk_eq_zero P).mpr h) hx
  let π := (TensorProduct.lid R (ExteriorAlgebra R (V ⧸ P))).toLinearMap ∘ₗ
    TensorProduct.map
      (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R (V ⧸ P) →ₐ[R] R).toLinearMap
      LinearMap.id
  simpa [π] using congrArg π he

@[simp] theorem pairSubalgebra_bot : pairSubalgebra (⊥ : Submodule R V) = ⊥ := by
  refine bot_unique fun x hx ↦ pairSubalgebra_induction (C := fun a ↦ a ∈ (⊥ : Subalgebra R T))
    (fun r ↦ Subalgebra.algebraMap_mem _ r) ?_ ?_
    (fun _ _ ↦ mul_mem) (fun _ _ ↦ add_mem) hx
  · intro x hx
    simp [(Submodule.mem_bot R).mp hx]
  · intro x hx
    simp [(Submodule.mem_bot R).mp hx]

variable [Invertible (2 : R)]

/-- The tensor differential preserves polynomials supported on labels in `P`. -/
theorem tensorDifferential_mem_pairSubalgebra {a : T} (ha : a ∈ pairSubalgebra P) :
    tensorDifferential R V a ∈ pairSubalgebra P := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨_, (tensorDifferential_tensorMap P.subtype x).symm⟩

/-- The normalized homotopy preserves polynomials supported on labels in `P`. -/
theorem tensorHomotopy_mem_pairSubalgebra [Algebra ℚ R] {a : T} (ha : a ∈ pairSubalgebra P) :
    tensorHomotopy R V a ∈ pairSubalgebra P := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨_, (tensorHomotopy_tensorMap P.subtype x).symm⟩

/-- If `P ≤ Q` and `f` sends `P` into `Q`, the label derivation sends polynomials
supported on labels in `P` into the pair subalgebra for `Q`. -/
theorem labelDerivation_mem_pairSubalgebra (h : P ≤ Q) {f : Module.End R V}
    (hf : ∀ x ∈ P, f x ∈ Q) {a : T} (ha : a ∈ pairSubalgebra P) :
    labelDerivation f a ∈ pairSubalgebra Q := by
  refine (pairSubalgebra_induction
    (C := fun x ↦ x ∈ pairSubalgebra Q ∧ labelDerivation f x ∈ pairSubalgebra Q)
    ?_ ?_ ?_ ?_ ?_ ha).2
  · intro r
    exact ⟨Subalgebra.algebraMap_mem _ r, by rw [labelDerivation_algebraMap]; exact zero_mem _⟩
  · intro x hx
    rw [labelDerivation_symmetric]
    exact ⟨symmetric_mem_pairSubalgebra (h hx), symmetric_mem_pairSubalgebra (hf x hx)⟩
  · intro x hx
    rw [labelDerivation_exterior]
    exact ⟨exterior_mem_pairSubalgebra (h hx), exterior_mem_pairSubalgebra (hf x hx)⟩
  · intro x y hx hy
    rw [labelDerivation_mul]
    exact ⟨mul_mem hx.1 hy.1, add_mem (mul_mem hx.2 hy.1) (mul_mem hx.1 hy.2)⟩
  · intro x y hx hy
    rw [map_add]
    exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩

end TauCeti.KoszulTate
