/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The tensor algebra of a comodule

Let `H` be a bialgebra over a commutative semiring `R` and `M` a right `H`-comodule.
The tensor algebra `TensorAlgebra R M` is again a right `H`-comodule, with the coaction
determined multiplicatively by that of `M`: in Sweedler notation `m ↦ m₍₀₎ ⊗ m₍₁₎`,

`ι m₁ * ⋯ * ι mₙ ↦ ∏ᵢ (ι mᵢ₍₀₎ ⊗ mᵢ₍₁₎)`.

By the universal property of the tensor algebra, the coaction of `M` extends to an algebra
homomorphism `tensorAlgebraCoact : TensorAlgebra R M →ₐ[R] TensorAlgebra R M ⊗[R] H`, and the
comodule laws hold because they hold on generators. Since the tensor algebra imposes no relation
on its generators, `H` need not be commutative, unlike for the symmetric and exterior algebras.
This coaction preserves the grading, so every homogeneous piece, the image of `⨂[R]^n M`, is a
subcomodule. The points of `H` act on the scalar extension of the tensor algebra by algebra
endomorphisms, compatibly with their action on `M` through the comodule morphism
`Hom.tensorAlgebraι`.

For an affine group `G = Spec H` with a representation `M`, this is the representation of `G` on
all tensors built from `M`. Taking `M = V × Vᵛ` for a representation `V` and its dual gives the
mixed tensors of `V`, the representations in which a reductive group is cut out as the stabilizer
of finitely many tensors.

Following `Comodule.tensor`, `Comodule.tensorAlgebra` is not a global instance.

## Main declarations

* `TauCeti.Comodule.tensorAlgebraCoact`: the coaction of the tensor algebra, as an algebra
  homomorphism.
* `TauCeti.Comodule.tensorAlgebra`: the right `H`-comodule structure on `TensorAlgebra R M`.
* `TauCeti.Comodule.Hom.tensorAlgebraι` and `TauCeti.Comodule.Hom.tensorAlgebraMap`: the
  inclusion of generators and the functoriality of the tensor algebra, as comodule morphisms.
* `TauCeti.Comodule.tensorAlgebraCoact_mem_decomposeTensor`: the coaction preserves degrees.
* `TauCeti.Comodule.tensorPowerSubcomodule`: the degree-`n` piece of the tensor algebra as a
  subcomodule.
* `TauCeti.Comodule.tensorAlgebraEndOfPoint`: the action of a point on the scalar extension of the
  tensor algebra, as an algebra homomorphism.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* P. Deligne, *Hodge cycles on abelian varieties*, §3, pp. 22–23,
  <https://jmilne.org/math/Documents/Deligne82.pdf>, for mixed tensors.

The construction and proof organization adapt
`TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Basic` and
`TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic`; the tensor algebra uses Mathlib's
`TensorAlgebra.lift`, with no relation to check.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Comodule

-- Normalize the algebra-tensor maps to the ordinary linear tensor maps used by comodules.
attribute [local simp] TensorProduct.AlgebraTensorModule.map_eq
  TensorProduct.AlgebraTensorModule.assoc_eq

variable {R H M N P : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]
  [AddCommMonoid N] [Module R N] [Comodule R H N]
  [AddCommMonoid P] [Module R P] [Comodule R H P]

variable (R H M) in
/-- The coaction of the tensor algebra of a comodule, as an algebra homomorphism: it sends a
generator `ι m` to `ι m₍₀₎ ⊗ m₍₁₎`, the coaction of `m` followed by the inclusion of generators. -/
noncomputable def tensorAlgebraCoact : TensorAlgebra R M →ₐ[R] TensorAlgebra R M ⊗[R] H :=
  TensorAlgebra.lift R ((TensorAlgebra.ι R).rTensor H ∘ₗ coact (R := R) (C := H) (M := M))

@[simp]
theorem tensorAlgebraCoact_ι (m : M) :
    tensorAlgebraCoact R H M (TensorAlgebra.ι R m) =
      (TensorAlgebra.ι R).rTensor H (coact (R := R) (C := H) m) :=
  TensorAlgebra.lift_ι_apply _ _

/-- Coassociativity of `tensorAlgebraCoact`, as an equality of algebra homomorphisms. -/
private theorem tensorAlgebraCoact_coassoc_algHom :
    (Algebra.TensorProduct.assoc R R R (TensorAlgebra R M) H H).toAlgHom.comp
        ((Algebra.TensorProduct.map (tensorAlgebraCoact R H M) (AlgHom.id R H)).comp
          (tensorAlgebraCoact R H M)) =
      (Algebra.TensorProduct.map (AlgHom.id R (TensorAlgebra R M))
        (Bialgebra.comulAlgHom R H)).comp (tensorAlgebraCoact R H M) := by
  apply TensorAlgebra.hom_ext
  ext m
  have hassoc (z : M ⊗[R] H) :
      Algebra.TensorProduct.assoc R R R (TensorAlgebra R M) H H
          (Algebra.TensorProduct.map (tensorAlgebraCoact R H M) (AlgHom.id R H)
            ((TensorAlgebra.ι R).rTensor H z)) =
        (TensorAlgebra.ι R).rTensor (H ⊗[R] H)
          (TensorProduct.assoc R M H H ((coact (R := R) (C := H) (M := M)).rTensor H z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul m h =>
      simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, tensorAlgebraCoact_ι,
        AlgHom.coe_id, id_eq]
      induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul n k => simp
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, tensorAlgebraCoact_ι, hassoc, coassoc_apply,
    Algebra.TensorProduct.map_rTensor_eq_rTensor_lTensor (AlgHom.id R _), AlgHom.toLinearMap_id,
    LinearMap.id_comp, Bialgebra.toLinearMap_comulAlgHom]

/-- Coassociativity of the coaction of the tensor algebra. -/
theorem tensorAlgebraCoact_coassoc :
    TensorProduct.assoc R (TensorAlgebra R M) H H ∘ₗ
        (tensorAlgebraCoact R H M).toLinearMap.rTensor H ∘ₗ
          (tensorAlgebraCoact R H M).toLinearMap =
      Coalgebra.comul.lTensor (TensorAlgebra R M) ∘ₗ
        (tensorAlgebraCoact R H M).toLinearMap := by
  simpa [LinearMap.rTensor_def, LinearMap.lTensor_def,
    Algebra.TensorProduct.assoc_toLinearEquiv] using
    congrArg AlgHom.toLinearMap (tensorAlgebraCoact_coassoc_algHom (R := R) (H := H) (M := M))

/-- The counit law for the coaction of the tensor algebra. -/
theorem tensorAlgebraCoact_counit :
    Coalgebra.counit.lTensor (TensorAlgebra R M) ∘ₗ (tensorAlgebraCoact R H M).toLinearMap =
      (TensorProduct.mk R (TensorAlgebra R M) R).flip 1 := by
  have h : (Algebra.TensorProduct.map (AlgHom.id R (TensorAlgebra R M))
      (Bialgebra.counitAlgHom R H)).comp (tensorAlgebraCoact R H M) =
      Algebra.TensorProduct.includeLeft := by
    apply TensorAlgebra.hom_ext
    ext m
    simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, tensorAlgebraCoact_ι,
      Algebra.TensorProduct.map_rTensor_eq_rTensor_lTensor, AlgHom.toLinearMap_id,
      LinearMap.id_comp, Bialgebra.toLinearMap_counitAlgHom, lTensor_counit_coact,
      LinearMap.rTensor_tmul, Algebra.TensorProduct.includeLeft_apply]
  have h' : Coalgebra.counit.lTensor (TensorAlgebra R M) ∘ₗ
      (tensorAlgebraCoact R H M).toLinearMap =
      (Algebra.TensorProduct.includeLeft (R := R) (A := TensorAlgebra R M)
        (B := R)).toLinearMap := by
    simpa [LinearMap.lTensor_def] using congrArg AlgHom.toLinearMap h
  rw [h']
  ext x
  simp

variable (R H M) in
/-- The tensor algebra of a right comodule over a bialgebra, with the multiplicative coaction
`tensorAlgebraCoact`.

Following `Comodule.tensor`, this is deliberately *not* a global instance. Select it explicitly,
or register it as a local instance. -/
@[expose, implicit_reducible]
noncomputable def tensorAlgebra : Comodule R H (TensorAlgebra R M) where
  coact := (tensorAlgebraCoact R H M).toLinearMap
  coassoc := tensorAlgebraCoact_coassoc
  lTensor_counit_comp_coact := tensorAlgebraCoact_counit

attribute [local instance] tensorAlgebra

/-- The coaction of the tensor-algebra comodule is `tensorAlgebraCoact`. -/
@[simp]
theorem tensorAlgebra_coact :
    coact (R := R) (C := H) (M := TensorAlgebra R M) = (tensorAlgebraCoact R H M).toLinearMap :=
  rfl

namespace Hom

variable (R H M) in
/-- The inclusion `ι : M → TensorAlgebra R M` of generators, as a comodule morphism. -/
noncomputable def tensorAlgebraι : Hom R H M (TensorAlgebra R M) where
  toLinearMap := TensorAlgebra.ι R
  map_coact := by
    ext m
    simp [LinearMap.rTensor_def]

@[simp]
theorem tensorAlgebraι_toLinearMap :
    (tensorAlgebraι R H M).toLinearMap = TensorAlgebra.ι R :=
  (rfl)

@[simp]
theorem tensorAlgebraι_apply (m : M) :
    tensorAlgebraι R H M m = TensorAlgebra.ι R m :=
  (rfl)

/-- The algebra homomorphism of tensor algebras induced by a comodule morphism commutes with the
coactions. -/
private theorem tensorAlgebraCoact_comp_lift (f : Hom R H M N) :
    (Algebra.TensorProduct.map (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap))
        (AlgHom.id R H)).comp (tensorAlgebraCoact R H M) =
      (tensorAlgebraCoact R H N).comp
        (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap)) := by
  apply TensorAlgebra.hom_ext
  ext m
  have hmap (z : M ⊗[R] H) :
      Algebra.TensorProduct.map (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap))
          (AlgHom.id R H) ((TensorAlgebra.ι R).rTensor H z) =
        (TensorAlgebra.ι R).rTensor H (TensorProduct.map f.toLinearMap LinearMap.id z) := by
    induction z using TensorProduct.inductionOn with
    | tmul m h => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, tensorAlgebraCoact_ι, hmap, Hom.map_coact_apply,
    TensorAlgebra.lift_ι_apply, Hom.coe_toLinearMap]

/-- The map of tensor algebras induced by a comodule morphism, as a comodule morphism. Its
underlying map is the algebra homomorphism `TensorAlgebra.lift R (ι R ∘ₗ f)`. -/
noncomputable def tensorAlgebraMap (f : Hom R H M N) :
    Hom R H (TensorAlgebra R M) (TensorAlgebra R N) where
  toLinearMap := (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap)).toLinearMap
  map_coact := by
    simpa using congrArg AlgHom.toLinearMap (tensorAlgebraCoact_comp_lift f)

@[simp]
theorem tensorAlgebraMap_toLinearMap (f : Hom R H M N) :
    (tensorAlgebraMap f).toLinearMap =
      (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap)).toLinearMap :=
  (rfl)

@[simp]
theorem tensorAlgebraMap_apply (f : Hom R H M N) (x : TensorAlgebra R M) :
    tensorAlgebraMap f x = TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap) x :=
  (rfl)

/-- The tensor-algebra functor on comodules is compatible with the inclusion of generators. -/
@[simp]
theorem tensorAlgebraMap_comp_tensorAlgebraι (f : Hom R H M N) :
    (tensorAlgebraMap f).comp (tensorAlgebraι R H M) = (tensorAlgebraι R H N).comp f := by
  ext m
  simp

/-- The tensor-algebra functor on comodules preserves identities. -/
theorem tensorAlgebraMap_id : tensorAlgebraMap (id R H M) = id R H (TensorAlgebra R M) := by
  ext x
  have h : TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ (id R H M).toLinearMap) =
      AlgHom.id R (TensorAlgebra R M) := by
    ext m
    simp
  simp only [tensorAlgebraMap_apply, h, AlgHom.id_apply, Hom.id_apply]

/-- The tensor-algebra functor on comodules preserves composition. -/
theorem tensorAlgebraMap_comp (g : Hom R H N P) (f : Hom R H M N) :
    tensorAlgebraMap (g.comp f) = (tensorAlgebraMap g).comp (tensorAlgebraMap f) := by
  ext x
  have h : TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ (g.comp f).toLinearMap) =
      (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ g.toLinearMap)).comp
        (TensorAlgebra.lift R (TensorAlgebra.ι R ∘ₗ f.toLinearMap)) := by
    ext m
    simp
  simp only [tensorAlgebraMap_apply, h, AlgHom.comp_apply, Hom.comp_apply]

end Hom

section TensorPower

/-- The coaction of the tensor algebra preserves the grading: it maps the degree-`n` piece
`(range ι) ^ n` into the image of `(range ι) ^ n ⊗[R] H`. -/
theorem tensorAlgebraCoact_mem_decomposeTensor {n : ℕ} {x : TensorAlgebra R M}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n) :
    tensorAlgebraCoact R H M x ∈
      DirectSum.decomposeTensor
        (fun i : ℕ ↦ LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ i) H n := by
  have hι (z : M ⊗[R] H) : (TensorAlgebra.ι R).rTensor H z ∈
      DirectSum.decomposeTensor
        (fun i : ℕ ↦ LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ i) H 1 := by
    induction z using TensorProduct.inductionOn with
    | tmul m h =>
      exact DirectSum.tmul_mem_decomposeTensor
        (by simpa only [pow_one] using LinearMap.mem_range_self (TensorAlgebra.ι R) m) h
    | add x y hx hy => exact map_add (TensorAlgebra.ι R |>.rTensor H) x y ▸ add_mem hx hy
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (SetLike.one_mem_graded _)
  | add x y i _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, tensorAlgebraCoact_ι, Nat.succ_eq_one_add]
    exact SetLike.mul_mem_graded (hι _) hx

variable (R H M) in
/-- The degree-`n` piece `(range ι) ^ n` of the tensor algebra, the image of `⨂[R]^n M`, as a
subcomodule. -/
noncomputable def tensorPowerSubcomodule (n : ℕ) : Subcomodule R H (TensorAlgebra R M) :=
  Subcomodule.ofSubmodule (LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n)
    fun _ hx ↦ by
      rw [tensorAlgebra_coact, AlgHom.toLinearMap_apply, ← LinearMap.rTensor_def,
        ← DirectSum.decomposeTensor_apply]
      exact tensorAlgebraCoact_mem_decomposeTensor hx

@[simp]
theorem tensorPowerSubcomodule_toSubmodule (n : ℕ) :
    (tensorPowerSubcomodule R H M n).toSubmodule =
      LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n :=
  (rfl)

@[simp]
theorem mem_tensorPowerSubcomodule {n : ℕ} {x : TensorAlgebra R M} :
    x ∈ tensorPowerSubcomodule R H M n ↔
      x ∈ LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n :=
  Iff.rfl

end TensorPower

section Points

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- The action of an `A`-point `g` of `H` on the scalar extension `A ⊗[R] TensorAlgebra R M`, as
an `A`-algebra homomorphism. Its underlying linear map is `endOfPoint`
(`tensorAlgebraEndOfPoint_toLinearMap`), so points act on the tensor algebra multiplicatively. -/
noncomputable def tensorAlgebraEndOfPoint (g : H →ₐ[R] A) :
    A ⊗[R] TensorAlgebra R M →ₐ[A] A ⊗[R] TensorAlgebra R M :=
  Algebra.TensorProduct.lift (Algebra.ofId A _)
    ((Algebra.TensorProduct.comm R (TensorAlgebra R M) A).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R (TensorAlgebra R M)) g).comp
        (tensorAlgebraCoact R H M)))
    fun a _ ↦ by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left a _

/-- The algebra homomorphism `tensorAlgebraEndOfPoint g` is the action `endOfPoint` of the point
`g` on the tensor-algebra comodule. -/
theorem tensorAlgebraEndOfPoint_toLinearMap (g : H →ₐ[R] A) :
    (tensorAlgebraEndOfPoint (M := M) g).toLinearMap = endOfPoint (TensorAlgebra R M) g := by
  apply LinearMap.restrictScalars_injective R
  refine TensorProduct.ext' fun a x ↦ ?_
  have hcomm (z : TensorAlgebra R M ⊗[R] H) :
      Algebra.TensorProduct.comm R (TensorAlgebra R M) A
          (Algebra.TensorProduct.map (AlgHom.id R (TensorAlgebra R M)) g z) =
        TensorProduct.comm R (TensorAlgebra R M) A (g.toLinearMap.lTensor _ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul y h => simp
    | add z w hz hw => simp only [map_add, hz, hw]
  simp only [LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, tensorAlgebraEndOfPoint,
    Algebra.TensorProduct.lift_tmul, endOfPoint_tmul, tensorAlgebra_coact, Algebra.ofId_apply,
    ← Algebra.smul_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hcomm]

@[simp]
theorem tensorAlgebraEndOfPoint_apply (g : H →ₐ[R] A) (x : A ⊗[R] TensorAlgebra R M) :
    tensorAlgebraEndOfPoint g x = endOfPoint (TensorAlgebra R M) g x := by
  rw [← AlgHom.toLinearMap_apply, tensorAlgebraEndOfPoint_toLinearMap]

/-- Points fix the unit of the scalar extension of the tensor algebra. -/
theorem endOfPoint_tensorAlgebra_one (g : H →ₐ[R] A) :
    endOfPoint (TensorAlgebra R M) g 1 = 1 := by
  rw [← tensorAlgebraEndOfPoint_apply, map_one]

/-- Points act on the scalar extension of the tensor algebra multiplicatively. -/
theorem endOfPoint_tensorAlgebra_mul (g : H →ₐ[R] A) (x y : A ⊗[R] TensorAlgebra R M) :
    endOfPoint (TensorAlgebra R M) g (x * y) =
      endOfPoint (TensorAlgebra R M) g x * endOfPoint (TensorAlgebra R M) g y := by
  simp only [← tensorAlgebraEndOfPoint_apply, map_mul]

end Points

end Comodule

end TauCeti
