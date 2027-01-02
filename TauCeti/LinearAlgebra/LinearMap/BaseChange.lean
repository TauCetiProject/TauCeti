/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of linear maps and Hom spaces

The canonical map from `A ⊗[R] Hom_R(M,N)` to `Hom_A(A ⊗[R] M, A ⊗[R] N)` sends
`a ⊗ f` to `a • f.baseChange A`. It is an equivalence when `M` is finite projective
(`LinearMap.isBaseChange_baseChangeHom` in `TauCeti.LinearAlgebra.TensorProduct.Hom`);
no finiteness condition is needed on `N` or on the commutative value algebra `A`.
This comparison allows a scalar-extended Hom representation to act on scalar-extended vectors.

The `A`-linear extension `A ⊗[R] M → N` of a surjective `R`-linear map from `M` to an `A`-module
`N` is surjective (`LinearMap.liftBaseChange_surjective`). For `R → A → B` and a `B`-module `N`, it
is the restriction to `A ⊗[R] M` of the `B`-linear extension
(`LinearMap.liftBaseChange_rTensor_algebraLinearMap`). For the identity of `N` it describes the map
`P ⊗[A] (A ⊗[R] N) ≃ P ⊗[R] N → P ⊗[B] N`
(`TensorProduct.AlgebraTensorModule.mapOfCompatibleSMul_cancelBaseChange_tmul`).

The algebra homomorphism `Module.End.baseChangeHom` is given by `LinearMap.baseChange`
(`Module.End.baseChangeHom_apply`).

If the composites of linear maps in two sets `s` and `t` lie in `u`, the same holds for the spans
over `A` of their extensions of scalars (`LinearMap.comp_mem_span_image_baseChangeHom`).

If the canonical map `N → A ⊗[R] N` is injective, extension of scalars is injective on `R`-linear
maps into `N` (`LinearMap.baseChange_injective_of_injective`); in particular such a map vanishes if
and only if its extension of scalars to `A` vanishes
(`LinearMap.baseChange_eq_zero_iff_of_injective`).

When the coefficient algebra is faithfully flat, this applies to every `N`, so extension of scalars
is injective on linear maps (`LinearMap.baseChange_injective`). Faithful flatness therefore permits
checking equality of linear maps after extension of scalars; in particular only the identity extends
to the identity (`LinearEquiv.baseChange_eq_one_iff`).

For a finitely generated projective `R`-module `V` and a finitely generated projective `A`-module
`E`, an `R`-linear map `c : V → End_A E` extends `A`-linearly to `A ⊗[R] V`, and the finite
Hom/tensor identifications `dualTensorHomEquiv` turn that extension into a tensor in
`(A ⊗[R] V)* ⊗[A] (E* ⊗[A] E)` (`TauCeti.endValuedTensorEquiv`). The pure tensor
`φ ⊗ (ψ ⊗ e)` corresponds to the map `v ↦ (x ↦ φ (1 ⊗ v) • ψ x • e)`
(`TauCeti.endValuedTensorEquiv_symm_tmul_apply_apply`).
-/

public section

open scoped TensorProduct

namespace LinearMap

universe u v w x

variable {R : Type u} {A : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Scalar extension of a rank-one map evaluates by the scalar-extended dual pairing.
The tensor comparison assembles the scalar-extended functional and target vector. -/
@[simp↓]
theorem tensorProduct_distribBaseChange_symm_tmul
    (ξ : A ⊗[R] Module.Dual R M) (η : A ⊗[R] N) (z : A ⊗[R] M) :
    tensorProduct R A M N
        ((dualTensorHom R M N).baseChange A
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R A (Module.Dual R M) N).symm
            (ξ ⊗ₜ[A] η))) z =
      TauCeti.Module.Dual.baseChangeEvaluation ξ z • η := by
  induction ξ using TensorProduct.inductionOn with
  | add ξ ξ' h h' =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h, h', add_smul]
  | tmul a φ =>
      induction η using TensorProduct.inductionOn with
      | add η η' h h' =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h, h', smul_add]
      | tmul b n =>
          induction z using TensorProduct.inductionOn with
          | add z z' h h' => simp only [map_add, h, h', add_smul]
          | tmul c m =>
              simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, mul_left_comm,
                mul_assoc]

variable (A) in
/-- The `A`-linear extension `A ⊗[R] M → N` of a surjective `R`-linear map `M → N` is surjective. -/
theorem liftBaseChange_surjective [Module A N] [IsScalarTower R A N] {l : M →ₗ[R] N}
    (hl : Function.Surjective l) : Function.Surjective (l.liftBaseChange A) := fun n ↦ by
  obtain ⟨m, rfl⟩ := hl n
  exact ⟨1 ⊗ₜ m, liftBaseChange_one_tmul A l m⟩

/-- For algebras `R → A → B`, the `B`-linear extension `B ⊗[R] M → N` of an `R`-linear map
`l : M → N` into a `B`-module restricts to the `A`-linear extension along `A ⊗[R] M → B ⊗[R] M`. -/
theorem liftBaseChange_rTensor_algebraLinearMap (B : Type*) [CommSemiring B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Module A N] [Module B N] [IsScalarTower R A N]
    [IsScalarTower R B N] [IsScalarTower A B N] (l : M →ₗ[R] N) (x : A ⊗[R] M) :
    l.liftBaseChange B
        (TensorProduct.AlgebraTensorModule.rTensor R M (Algebra.linearMap A B) x) =
      l.liftBaseChange A x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m => simp

/-- If every composite `f ∘ g` with `f ∈ s` and `g ∈ t` lies in `u`, the same holds for the spans
over an algebra `A` of the extensions of scalars of the maps in `s`, `t` and `u`. -/
theorem comp_mem_span_image_baseChangeHom {P : Type*} [AddCommMonoid P] [Module R P]
    {s : Set (N →ₗ[R] P)} {t : Set (M →ₗ[R] N)} {u : Set (M →ₗ[R] P)}
    (h : ∀ f ∈ s, ∀ g ∈ t, f ∘ₗ g ∈ u) {f : A ⊗[R] N →ₗ[A] A ⊗[R] P}
    (hf : f ∈ Submodule.span A (baseChangeHom R A N P '' s)) {g : A ⊗[R] M →ₗ[A] A ⊗[R] N}
    (hg : g ∈ Submodule.span A (baseChangeHom R A M N '' t)) :
    f ∘ₗ g ∈ Submodule.span A (baseChangeHom R A M P '' u) := by
  refine BilinMap.apply_apply_mem_of_mem_span _ _ _
    (llcomp A (A ⊗[R] M) (A ⊗[R] N) (A ⊗[R] P)) ?_ f g hf hg
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact Submodule.subset_span ⟨f ∘ₗ g, h f hf g hg, baseChange_comp ..⟩

end LinearMap

/-- Mathlib's `Module.End.baseChangeHom` is `LinearMap.baseChange`. The generated lemma
`Module.End.baseChangeHom_apply_apply` unfolds its values on vectors to `TensorProduct.liftAux`. -/
@[simp]
theorem Module.End.baseChangeHom_apply {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (f : Module.End R M) :
    Module.End.baseChangeHom R A M f = f.baseChange A :=
  rfl

namespace TensorProduct.AlgebraTensorModule

/-- Let `N` and `P` be modules over `R`-algebras `A → B`. Under the maps
`P ⊗[A] (A ⊗[R] N) ≃ P ⊗[R] N → P ⊗[B] N`, the element `p ⊗ (a ⊗ n)` goes to `p ⊗ a n`. -/
@[simp]
theorem mapOfCompatibleSMul_cancelBaseChange_tmul {R A B N P : Type*} [CommSemiring R]
    [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B] [Algebra A B]
    [AddCommMonoid N] [Module R N] [Module A N] [Module B N] [IsScalarTower R A N]
    [IsScalarTower R B N] [IsScalarTower A B N] [AddCommMonoid P] [Module R P] [Module A P]
    [Module B P] [IsScalarTower R A P] [IsScalarTower R B P] [IsScalarTower A B P] (p : P)
    (y : A ⊗[R] N) :
    mapOfCompatibleSMul B R B P N (cancelBaseChange R A A P N (p ⊗ₜ y)) =
      p ⊗ₜ (LinearMap.id : N →ₗ[R] N).liftBaseChange A y := by
  induction y with
  | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | tmul a n =>
    rw [cancelBaseChange_tmul, mapOfCompatibleSMul_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.id_apply, ← algebraMap_smul B a p, ← algebraMap_smul B a n, smul_tmul]

end TensorProduct.AlgebraTensorModule

public section

open TensorProduct

namespace LinearMap

universe u v w x

variable {R : Type u} {A : Type v} {M : Type w} {N : Type x}

/-- Extension of scalars is injective on linear maps into `N`, provided the canonical map
`n ↦ 1 ⊗ₜ n` is injective on `N`. -/
theorem baseChange_injective_of_injective [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (hinj : Function.Injective (TensorProduct.mk R A N 1)) :
    Function.Injective (baseChange A : (M →ₗ[R] N) → A ⊗[R] M →ₗ[A] A ⊗[R] N) :=
  fun _ _ h ↦ LinearMap.ext fun m ↦ hinj (by simpa using LinearMap.congr_fun h (1 ⊗ₜ[R] m))

/-- A linear map vanishes after extension of scalars if and only if it vanishes, provided
the canonical map `n ↦ 1 ⊗ₜ n` is injective on the target module. -/
theorem baseChange_eq_zero_iff_of_injective [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}
    (hinj : Function.Injective (TensorProduct.mk R A N 1)) :
    f.baseChange A = 0 ↔ f = 0 := by
  rw [← baseChange_zero, (baseChange_injective_of_injective hinj).eq_iff]

variable [CommRing R] [Ring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [Module.FaithfullyFlat R A]

/-- Over a faithfully flat coefficient algebra, extension of scalars loses no information about a
linear map: two maps agreeing after extension of scalars are equal.

Mathlib's `LinearMap.baseChangeHom_injective` proves injectivity under the incomparable hypotheses
that `A` is merely faithful over `R` and that the *target* module `N` is flat over `R`; faithful
flatness of the coefficient algebra asks nothing of `N`. -/
theorem baseChange_injective :
    Function.Injective (baseChange A : (M →ₗ[R] N) → A ⊗[R] M →ₗ[A] A ⊗[R] N) := by
  -- A module over a ring is an additive group, so differences in `N` are available.
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  refine baseChange_injective_of_injective ((injective_iff_map_eq_zero _).2 fun n hn ↦ ?_)
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R N n).1 hn

end LinearMap

namespace LinearEquiv

variable {R : Type*} {A : Type*} {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R A]

/-- A faithfully flat extension of scalars, for instance a field extension, sends only the
identity to the identity. -/
@[simp]
theorem baseChange_eq_one_iff {e : M ≃ₗ[R] M} : e.baseChange R A M M = 1 ↔ e = 1 := by
  rw [← baseChange_one R A M, ← toLinearMap_inj, ← toLinearMap_inj, coe_baseChange,
    coe_baseChange]
  exact LinearMap.baseChange_injective.eq_iff

end LinearEquiv

public section

open TensorProduct

namespace TauCeti

noncomputable section

variable (R A V E : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [Module.Finite R V] [Module.Projective R V]
  [AddCommMonoid E] [Module A E] [Module.Finite A E] [Module.Projective A E]
  [Module R E] [IsScalarTower R A E]

/-- **An endomorphism-valued linear map as a tensor.** An `R`-linear map `c : V → End_A E`
corresponds to its `A`-linear extension `A ⊗[R] V → End_A E`, and hence, `A ⊗[R] V` and `E`
being finitely generated and projective, to a tensor in `(A ⊗[R] V)* ⊗[A] (E* ⊗[A] E)`. -/
def endValuedTensorEquiv :
    (V →ₗ[R] Module.End A E) ≃ₗ[A] Module.Dual A (A ⊗[R] V) ⊗[A] (Module.Dual A E ⊗[A] E) :=
  (LinearMap.liftBaseChangeEquiv A).trans
    ((TensorProduct.congr (LinearEquiv.refl A _) (dualTensorHomEquiv A E E)).trans
      (dualTensorHomEquiv A (A ⊗[R] V) (Module.End A E))).symm

variable {R A V E}

/-- The endomorphism-valued map attached to a pure tensor `φ ⊗ (ψ ⊗ e)` sends `v` to the
rank-one endomorphism `x ↦ φ (1 ⊗ v) • ψ x • e`. -/
@[simp]
theorem endValuedTensorEquiv_symm_tmul_apply_apply (φ : Module.Dual A (A ⊗[R] V))
    (ψ : Module.Dual A E) (e : E) (v : V) (x : E) :
    (endValuedTensorEquiv R A V E).symm (φ ⊗ₜ (ψ ⊗ₜ e)) v x = φ (1 ⊗ₜ v) • ψ x • e := by
  simp [endValuedTensorEquiv]

end

end TauCeti
