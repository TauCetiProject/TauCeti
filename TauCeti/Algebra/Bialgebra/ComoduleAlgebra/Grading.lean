/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Homogeneous

/-!
# Comodule algebras over an additive monoid algebra are graded algebras

Let `ι` be an additive monoid and `R[ι] = AddMonoidAlgebra R ι` its monoid algebra, a bialgebra in
which every `single i 1` is group-like. A right `R[ι]`-comodule is the same as an `ι`-graded
module (`TauCeti.Comodule.addMonoidAlgebraEquiv`). This file adds the multiplicative structure:

* a coaction of `R[ι]` on an `R`-algebra `A` is multiplicative and unital exactly when its weight
  submodules form a graded monoid, so comodule algebra structures on `A` over `R[ι]` are the
  gradings of `A` as an `R`-algebra (`TauCeti.ComoduleAlgebra.addMonoidAlgebraEquiv`);
* given such a comodule algebra, an `A`-module `M` with a coaction of `R[ι]` is a relative Hopf
  module exactly when the weight submodules of `M` are compatible with those of `A`
  (`TauCeti.Comodule.isRelativeHopfModule_iff_gradedSMul`), so relative Hopf module structures
  on `M` over a graded algebra `(A, 𝒜)` are the gradings of `M` compatible with `𝒜`
  (`TauCeti.GradedAlgebra.relativeHopfModuleEquiv`).

For `ι = ℤ`, `R[ℤ]` is the Laurent polynomial ring `R[T;T⁻¹]`, the coordinate Hopf algebra of the
multiplicative group `𝔾_m`. For the action on `Spec A`, see
`TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Grading`.
`TauCeti.ComoduleAlgebra.gradingEquivSpecModObj` identifies gradings with actions, and
`TauCeti.GradedAlgebra.apply_eq_mul_of_map_eq_smul_map` gives `a(t · x) = tᵈ a(x)` for
a function `a` of degree `d`. The interpretation of relative Hopf modules as equivariant
quasi-coherent sheaves on `Spec A` is not formalized here. The results here are the algebraic
statements: comodule algebras are gradings, and
relative Hopf modules are compatible gradings. The consequence for `M` free of rank one over a
connected spectrum is in `TauCeti.Algebra.Category.RelativeHopfModuleCat.Picard.Grading`.

## Main definitions

* `TauCeti.GradedAlgebra.comoduleAlgebra 𝒜`: the comodule algebra structure of a graded algebra,
  in which `a ∈ 𝒜 i` coacts as `a ↦ a ⊗ single i 1`.
* `TauCeti.ComoduleAlgebra.gradedAlgebra`: the grading of a comodule algebra over `R[ι]` by its
  weight submodules.
* `TauCeti.ComoduleAlgebra.addMonoidAlgebraEquiv`: comodule algebra structures on `A` over
  `R[ι]` are the internal gradings of `A` making it a graded monoid.
* `TauCeti.GradedAlgebra.relativeHopfModuleEquiv`: relative Hopf module structures on `M` over
  `(A, comoduleAlgebra 𝒜)` are the internal gradings of `M` compatible with `𝒜`.

## Main results

* `TauCeti.Comodule.isRightComoduleAlgebra_iff_gradedMonoid`: a coaction of `R[ι]` on `A` is
  multiplicative and unital iff its weight submodules form a graded monoid.
* `TauCeti.Comodule.isRelativeHopfModule_iff_gradedSMul`: an `A`-module with a coaction of
  `R[ι]` is a relative Hopf module iff its weight submodules are compatible with those of `A`.
* `TauCeti.GradedAlgebra.coactAlgHom_comp_eq_iff`: a homomorphism of graded algebras is colinear
  iff it preserves the degrees.
* `TauCeti.GradedAlgebra.coactComponent_comoduleAlgebra`: the coefficients of the coaction of a
  graded algebra are the homogeneous components.
* `TauCeti.GradedAlgebra.mem_coinvariants_comoduleAlgebra`: the coinvariants of a graded algebra are
  the elements of degree zero.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §4.1 and §8.5.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R ι A : Type*} [CommSemiring R] [AddMonoid ι] [Semiring A] [Algebra R A]

namespace Comodule

omit [AddMonoid ι] in
/-- To prove a property of every element of a comodule over `R[ι]` that is preserved by sums,
it suffices to prove it on the weight submodules. -/
private theorem addWeightSpace_induction {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R (AddMonoidAlgebra R ι) V] {P : V → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (mem : ∀ i, ∀ v ∈ addWeightSpace R ι V i, P v) (v : V) :
    P v :=
  Submodule.iSup_induction (addWeightSpace R ι V) (motive := P)
    (by simp [iSup_addWeightSpace_eq_top]) mem zero add

/-- The product of two weight vectors: in `A ⊗ R[ι]`, `(a ⊗ single i 1) (b ⊗ single j 1)` is
`a b ⊗ single (i + j) 1`. -/
private theorem tmul_single_mul_tmul_single (a b : A) (i j : ι) :
    (a ⊗ₜ[R] AddMonoidAlgebra.single i (1 : R)) * (b ⊗ₜ[R] AddMonoidAlgebra.single j (1 : R)) =
      (a * b) ⊗ₜ[R] AddMonoidAlgebra.single (i + j) (1 : R) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single]

/-- **A coaction of `R[ι]` on an algebra is multiplicative and unital exactly when its weight
submodules form a graded monoid.** -/
theorem isRightComoduleAlgebra_iff_gradedMonoid (ρ : Comodule R (AddMonoidAlgebra R ι) A) :
    IsRightComoduleAlgebra ρ ↔ (letI := ρ; SetLike.GradedMonoid (addWeightSpace R ι A)) := by
  let := ρ
  refine ⟨fun h ↦ { one_mem := ?_, mul_mem := fun i j a b ha hb ↦ ?_ },
    fun h ↦ ⟨?_, fun a b ↦ ?_⟩⟩
  · rw [mem_addWeightSpace, h.coact_one, Algebra.TensorProduct.one_def,
      AddMonoidAlgebra.one_def]
  · rw [mem_addWeightSpace, h.coact_mul, mem_addWeightSpace.mp ha, mem_addWeightSpace.mp hb,
      tmul_single_mul_tmul_single]
  · rw [mem_addWeightSpace.mp SetLike.GradedOne.one_mem, Algebra.TensorProduct.one_def,
      AddMonoidAlgebra.one_def]
  · -- Both sides are biadditive, and they agree on weight vectors.
    let ρ' := coact (R := R) (C := AddMonoidAlgebra R ι) (M := A)
    refine addWeightSpace_induction (R := R) (ι := ι) (P := fun a ↦ ∀ b, ρ' (a * b) = ρ' a * ρ' b)
      (by simp) (fun x y hx hy b ↦ by rw [add_mul, map_add, hx, hy, map_add, add_mul])
      (fun i a ha b ↦ ?_) a b
    refine addWeightSpace_induction (R := R) (ι := ι) (P := fun b ↦ ρ' (a * b) = ρ' a * ρ' b)
      (by simp) (fun x y hx hy ↦ by rw [mul_add, map_add, hx, hy, map_add, mul_add])
      (fun j b hb ↦ ?_) b
    rw [mem_addWeightSpace.mp (SetLike.GradedMul.mul_mem ha hb), mem_addWeightSpace.mp ha,
      mem_addWeightSpace.mp hb, tmul_single_mul_tmul_single]

variable {M : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- **An `A`-module with a coaction of `R[ι]` is a relative Hopf module exactly when its weight
submodules are compatible with those of `A`**: `a ∈ A_i` and `m ∈ M_j` give `a • m ∈ M_{i+j}`. -/
theorem isRelativeHopfModule_iff_gradedSMul [ComoduleAlgebra R (AddMonoidAlgebra R ι) A]
    [Comodule R (AddMonoidAlgebra R ι) M] :
    IsRelativeHopfModule R (AddMonoidAlgebra R ι) A M ↔
      SetLike.GradedSMul (addWeightSpace R ι A) (addWeightSpace R ι M) := by
  -- The right-hand side of the defining identity of a relative Hopf module.
  let σ (a : A) (m : M) : M ⊗[R] AddMonoidAlgebra R ι :=
    (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap).rTensor (AddMonoidAlgebra R ι)
      (tensorCoact (R := R) (C := AddMonoidAlgebra R ι) (a ⊗ₜ[R] m))
  have key : ∀ (a : A) (m : M) (i j : ι), a ∈ addWeightSpace R ι A i →
      m ∈ addWeightSpace R ι M j →
      σ a m = (a • m) ⊗ₜ[R] AddMonoidAlgebra.single (i + j) (1 : R) := by
    intro a m i j ha hm
    simp [σ, mem_addWeightSpace.mp ha, mem_addWeightSpace.mp hm,
      AddMonoidAlgebra.single_mul_single]
  refine ⟨fun h ↦ ⟨fun i j a m ha hm ↦ ?_⟩, fun h ↦ ⟨fun a m ↦ ?_⟩⟩
  · rw [vadd_eq_add, mem_addWeightSpace, IsRelativeHopfModule.coact_smul]
    exact key a m i j ha hm
  · -- Both sides are biadditive, and they agree on weight vectors.
    let ρ' := coact (R := R) (C := AddMonoidAlgebra R ι) (M := M)
    refine addWeightSpace_induction (R := R) (ι := ι) (P := fun a ↦ ∀ m, ρ' (a • m) = σ a m)
      (by simp [σ]) (fun x y hx hy m ↦ by
        simp only [σ, add_smul, map_add, TensorProduct.add_tmul] at hx hy ⊢
        rw [hx, hy])
      (fun i a ha m ↦ ?_) a m
    refine addWeightSpace_induction (R := R) (ι := ι) (P := fun m ↦ ρ' (a • m) = σ a m)
      (by simp [σ]) (fun x y hx hy ↦ by
        simp only [σ, smul_add, map_add, TensorProduct.tmul_add] at hx hy ⊢
        rw [hx, hy])
      (fun j m hm ↦ ?_) m
    rw [key a m i j ha hm]
    exact mem_addWeightSpace.mp (h.smul_mem ha hm)

end Comodule

namespace ComoduleAlgebra

/-- The weight submodules of a comodule algebra over `R[ι]` form a graded monoid. -/
instance gradedMonoid_addWeightSpace [ComoduleAlgebra R (AddMonoidAlgebra R ι) A] :
    SetLike.GradedMonoid (Comodule.addWeightSpace R ι A) :=
  (Comodule.isRightComoduleAlgebra_iff_gradedMonoid _).mp isRightComoduleAlgebra

/-- The weight submodules of a relative Hopf module over `R[ι]` are compatible with those of the
comodule algebra. -/
instance gradedSMul_addWeightSpace {M : Type*} [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] [ComoduleAlgebra R (AddMonoidAlgebra R ι) A]
    [Comodule R (AddMonoidAlgebra R ι) M] [IsRelativeHopfModule R (AddMonoidAlgebra R ι) A M] :
    SetLike.GradedSMul (Comodule.addWeightSpace R ι A) (Comodule.addWeightSpace R ι M) :=
  Comodule.isRelativeHopfModule_iff_gradedSMul.mp inferInstance

variable [DecidableEq ι]

/-- **A comodule algebra over `R[ι]` is graded by its weight submodules.** For `ι = ℤ`, an action
of `𝔾_m` on `Spec A` makes `A` a `ℤ`-graded algebra. -/
@[instance_reducible]
noncomputable def gradedAlgebra [ComoduleAlgebra R (AddMonoidAlgebra R ι) A] :
    GradedAlgebra (Comodule.addWeightSpace R ι A) :=
  { (Comodule.isInternal_addWeightSpace R ι A).chooseDecomposition with }

variable (R ι A) in
/-- **Comodule algebras over `R[ι]` are `ι`-graded algebras.** Comodule algebra structures on
`A` over `R[ι]` correspond, by taking weight submodules, to the internal decompositions of `A`
indexed by `ι` that make it a graded monoid. For `ι = ℤ`, actions of `𝔾_m` on `Spec A` are
`ℤ`-gradings of `A`. -/
noncomputable def addMonoidAlgebraEquiv :
    ComoduleAlgebra R (AddMonoidAlgebra R ι) A ≃
      {𝒜 : ι → Submodule R A // DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜} :=
  (toComoduleEquiv R (AddMonoidAlgebra R ι) A).trans <|
    ((Comodule.addMonoidAlgebraEquiv R ι A).subtypeEquiv fun ρ ↦ by
      rw [Comodule.isRightComoduleAlgebra_iff_gradedMonoid,
        Comodule.coe_addMonoidAlgebraEquiv_apply]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

/-- The grading attached to a comodule algebra is its family of weight submodules. -/
@[simp]
theorem coe_addMonoidAlgebraEquiv_apply (c : ComoduleAlgebra R (AddMonoidAlgebra R ι) A) :
    (addMonoidAlgebraEquiv R ι A c : ι → Submodule R A) =
      letI := c; Comodule.addWeightSpace R ι A := by
  simp [addMonoidAlgebraEquiv]

/-- The comodule underlying the comodule algebra attached to a grading is the comodule of the
grading. -/
@[simp]
theorem toComodule_addMonoidAlgebraEquiv_symm_apply
    (𝒜 : {𝒜 : ι → Submodule R A // DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜}) :
    ((addMonoidAlgebraEquiv R ι A).symm 𝒜).toComodule = 𝒜.property.1.addMonoidAlgebraComodule := by
  rw [addMonoidAlgebraEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    ComoduleAlgebra.toComoduleEquiv_symm_apply, IsRightComoduleAlgebra.toComoduleAlgebra_toComodule]
  simp [Equiv.subtypeEquiv_symm]

end ComoduleAlgebra

namespace GradedAlgebra

variable [DecidableEq ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- **The comodule algebra structure of a graded algebra**: `a ∈ 𝒜 i` coacts as
`a ↦ a ⊗ single i 1`. For `ι = ℤ`, this is the action of `𝔾_m` on `Spec A` in which `t` acts on
the functions of degree `d` by `tᵈ`. -/
@[instance_reducible]
noncomputable def comoduleAlgebra : ComoduleAlgebra R (AddMonoidAlgebra R ι) A :=
  IsRightComoduleAlgebra.toComoduleAlgebra
    (ρ := (DirectSum.Decomposition.isInternal 𝒜).addMonoidAlgebraComodule) <|
    (Comodule.isRightComoduleAlgebra_iff_gradedMonoid _).mpr <| by
      let := (DirectSum.Decomposition.isInternal 𝒜).addMonoidAlgebraComodule
      rw [funext (DirectSum.Decomposition.isInternal 𝒜).addWeightSpace_addMonoidAlgebraComodule]
      infer_instance

/-- The comodule underlying the comodule algebra of a graded algebra is the comodule of its
decomposition. -/
theorem toComodule_comoduleAlgebra :
    (comoduleAlgebra 𝒜).toComodule =
      (DirectSum.Decomposition.isInternal 𝒜).addMonoidAlgebraComodule :=
  IsRightComoduleAlgebra.toComoduleAlgebra_toComodule _

/-- The comodule algebra attached to the grading of a graded algebra by
`TauCeti.ComoduleAlgebra.addMonoidAlgebraEquiv` is `TauCeti.GradedAlgebra.comoduleAlgebra`. -/
theorem addMonoidAlgebraEquiv_symm_eq_comoduleAlgebra :
    (ComoduleAlgebra.addMonoidAlgebraEquiv R ι A).symm
        ⟨𝒜, DirectSum.Decomposition.isInternal 𝒜, inferInstance⟩ = comoduleAlgebra 𝒜 :=
  ComoduleAlgebra.ext <| by
    rw [ComoduleAlgebra.toComodule_addMonoidAlgebraEquiv_symm_apply, toComodule_comoduleAlgebra]

/-- The coaction of a homogeneous element of degree `i` is `a ↦ a ⊗ single i 1`.
Supply the degree explicitly when rewriting: the coaction of zero does not determine it. -/
theorem coact_comoduleAlgebra_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    letI := comoduleAlgebra 𝒜
    Comodule.coact (R := R) (C := AddMonoidAlgebra R ι) a =
      a ⊗ₜ[R] AddMonoidAlgebra.single i 1 := by
  rw [toComodule_comoduleAlgebra]
  exact (DirectSum.Decomposition.isInternal 𝒜).coact_addMonoidAlgebraComodule_of_mem ha

/-- The coefficient at `i` of the coaction of an element is its component of degree `i`. -/
theorem coactComponent_comoduleAlgebra (i : ι) (a : A) :
    letI := comoduleAlgebra 𝒜
    Comodule.coactComponent (Comodule.addMonoidCoeff R ι i) a = DirectSum.decompose 𝒜 a i := by
  rw [toComodule_comoduleAlgebra]
  exact Comodule.coactComponent_addMonoidCoeff 𝒜 i a

/-- The weight submodules of the comodule algebra of a graded algebra are its homogeneous
components. -/
theorem addWeightSpace_comoduleAlgebra (i : ι) :
    letI := comoduleAlgebra 𝒜
    Comodule.addWeightSpace R ι A i = 𝒜 i := by
  rw [toComodule_comoduleAlgebra]
  exact (DirectSum.Decomposition.isInternal 𝒜).addWeightSpace_addMonoidAlgebraComodule i

/-- **Colinear algebra homomorphisms are graded homomorphisms.** A homomorphism `f` between graded
algebras commutes with the coactions of `R[ι]` exactly when it maps elements of degree `i` to
elements of degree `i`. -/
theorem coactAlgHom_comp_eq_iff {B : Type*} [Semiring B] [Algebra R B] (ℬ : ι → Submodule R B)
    [GradedAlgebra ℬ] (f : A →ₐ[R] B) :
    letI := comoduleAlgebra 𝒜
    letI := comoduleAlgebra ℬ
    (ComoduleAlgebra.coactAlgHom R (AddMonoidAlgebra R ι) B).comp f =
        (Algebra.TensorProduct.map f (AlgHom.id R (AddMonoidAlgebra R ι))).comp
          (ComoduleAlgebra.coactAlgHom R (AddMonoidAlgebra R ι) A) ↔
      ∀ i, ∀ a ∈ 𝒜 i, f a ∈ ℬ i := by
  let := comoduleAlgebra 𝒜
  let := comoduleAlgebra ℬ
  have h := LinearMap.map_id_comp_coact_eq_iff_forall_mem_addWeightSpace (ι := ι) f.toLinearMap
  simp only [addWeightSpace_comoduleAlgebra, AlgHom.toLinearMap_apply] at h
  rw [← h, eq_comm, ← AlgHom.toLinearMap_injective.eq_iff]
  simp only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
    TensorProduct.AlgebraTensorModule.map_eq, ComoduleAlgebra.toLinearMap_coactAlgHom]

/-- **The coinvariants of a graded algebra are its elements of degree zero.** -/
theorem mem_coinvariants_comoduleAlgebra {a : A} :
    letI := comoduleAlgebra 𝒜
    a ∈ ComoduleAlgebra.coinvariants R (AddMonoidAlgebra R ι) A ↔ a ∈ 𝒜 0 := by
  let := comoduleAlgebra 𝒜
  rw [ComoduleAlgebra.mem_coinvariants, ← addWeightSpace_comoduleAlgebra 𝒜 0,
    Comodule.mem_addWeightSpace, AddMonoidAlgebra.one_def]

variable (M : Type*) [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- **Relative Hopf modules over a graded algebra are compatibly graded modules.** Over the
comodule algebra of a graded algebra `(A, 𝒜)`, relative Hopf module structures on the `A`-module
`M` correspond, by taking weight submodules, to the internal gradings `ℳ` of `M` with
`𝒜 i • ℳ j ⊆ ℳ (i + j)`. For `ι = ℤ` and `M = A`, the relative Hopf module structures on `A`
(the algebraic counterpart of `𝔾_m`-equivariant structures on the structure sheaf of `Spec A`)
are the gradings of the `A`-module `A` compatible with `𝒜`. -/
noncomputable def relativeHopfModuleEquiv :
    {c : Comodule R (AddMonoidAlgebra R ι) M //
      letI := comoduleAlgebra 𝒜; letI := c; IsRelativeHopfModule R (AddMonoidAlgebra R ι) A M} ≃
      {ℳ : ι → Submodule R M // DirectSum.IsInternal ℳ ∧ SetLike.GradedSMul 𝒜 ℳ} :=
  ((Comodule.addMonoidAlgebraEquiv R ι M).subtypeEquiv fun c ↦ by
    let := comoduleAlgebra 𝒜
    let := c
    rw [Comodule.isRelativeHopfModule_iff_gradedSMul, Comodule.coe_addMonoidAlgebraEquiv_apply,
      funext (addWeightSpace_comoduleAlgebra 𝒜)]).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

/-- The grading attached to a relative Hopf module is its family of weight submodules. -/
@[simp]
theorem coe_relativeHopfModuleEquiv_apply (c : {c : Comodule R (AddMonoidAlgebra R ι) M //
      letI := comoduleAlgebra 𝒜; letI := c; IsRelativeHopfModule R (AddMonoidAlgebra R ι) A M}) :
    (relativeHopfModuleEquiv 𝒜 M c : ι → Submodule R M) =
      letI := c.val; Comodule.addWeightSpace R ι M := by
  simp [relativeHopfModuleEquiv]

/-- The relative Hopf module attached to a compatible grading has the comodule of the grading. -/
@[simp]
theorem coe_relativeHopfModuleEquiv_symm_apply
    (ℳ : {ℳ : ι → Submodule R M // DirectSum.IsInternal ℳ ∧ SetLike.GradedSMul 𝒜 ℳ}) :
    ((relativeHopfModuleEquiv 𝒜 M).symm ℳ : Comodule R (AddMonoidAlgebra R ι) M) =
      ℳ.property.1.addMonoidAlgebraComodule := by
  simp [relativeHopfModuleEquiv]

end GradedAlgebra

end TauCeti
