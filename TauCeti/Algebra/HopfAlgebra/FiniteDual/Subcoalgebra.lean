/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Dual
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Flat.Basic

/-!
# Subcoalgebras of the finite dual of an algebra

Let `A` be an algebra over a commutative semiring `R`. Transposing the multiplication of `A`
sends a functional `c` on `A` to the functional `x ⊗ y ↦ c (x * y)` on `A ⊗ A`. When `A` is
infinite-dimensional this does not make the full linear dual of `A` a coalgebra, since the dual
of `A ⊗ A` is larger than the tensor square of the dual. Sweedler's finite dual `A°` consists of
the functionals whose transposed product does lie in the tensor square; the matrix coefficients of
finite-dimensional `A`-modules are the basic examples. This file describes the subspaces of `A°`
which are coalgebras in their own right.

A submodule `C` of the convolution dual `TauCeti.ConvolutionDual R A` is a *subcoalgebra of the
finite dual* (`TauCeti.ConvolutionDual.IsSubcoalgebra`) when the transposed product of every
`c ∈ C` is the image of a tensor of `C ⊗ C` under the pairing
`(f ⊗ g)(x ⊗ y) = f x * g y` (`TauCeti.ConvolutionDual.tensorPairing`). Sums of such submodules
are again subcoalgebras (`TauCeti.ConvolutionDual.IsSubcoalgebra.iSup`).

Over a field `K` the pairing of `C ⊗ C` with `A ⊗ A` is injective, by the injectivity of tensor
duality `TensorProduct.dualDistrib_injective`. A subcoalgebra `C` of the finite dual is then a
coalgebra (`TauCeti.ConvolutionDual.IsSubcoalgebra.coalgebra`): the comultiplication of `c` is
the unique tensor `∑ cᵢ' ⊗ cᵢ''` of `C ⊗ C` with `c (x * y) = ∑ cᵢ' x * cᵢ'' y`, and the counit is
evaluation at `1`. Coassociativity and the counit laws are transposed from the associativity and
unit laws of `A`. An inclusion of subcoalgebras is a coalgebra homomorphism
(`TauCeti.ConvolutionDual.IsSubcoalgebra.inclusionCoalgHom`).

No coalgebra structure on `A` is used, and no finite-dimensionality of `A` is assumed. This
provides the coalgebra of representative functions of an infinite-dimensional algebra, such as a
quantized enveloping algebra, spanned by the matrix coefficients of a family of
finite-dimensional modules.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter VI.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Lemma 7.10 and §7.11.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConvolutionDual

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The pairing of `C ⊗ C` with `A ⊗ A`, for a submodule `C` of the dual of `A`, given on pure
tensors by `(f ⊗ g)(x ⊗ y) = f x * g y`. -/
noncomputable def tensorPairing (C : Submodule R (ConvolutionDual R A)) :
    C ⊗[R] C →ₗ[R] Module.Dual R (A ⊗[R] A) :=
  TensorProduct.dualDistrib R A A ∘ₗ
    TensorProduct.map ((WithConv.linearEquiv R _).toLinearMap ∘ₗ C.subtype)
      ((WithConv.linearEquiv R _).toLinearMap ∘ₗ C.subtype)

@[simp]
theorem tensorPairing_tmul (C : Submodule R (ConvolutionDual R A)) (f g : C) :
    tensorPairing C (f ⊗ₜ g) =
      TensorProduct.dualDistrib R A A
        ((f : ConvolutionDual R A).ofConv ⊗ₜ (g : ConvolutionDual R A).ofConv) :=
  (rfl)

/-- Pairing a tensor of `C ⊗ C` through a larger submodule `D` does not change it. -/
theorem tensorPairing_comp_map_inclusion {C D : Submodule R (ConvolutionDual R A)} (h : C ≤ D) :
    tensorPairing D ∘ₗ TensorProduct.map (Submodule.inclusion h) (Submodule.inclusion h) =
      tensorPairing C :=
  TensorProduct.ext' fun _ _ => (rfl)

/-- A submodule `C` of the dual of `A` is a *subcoalgebra of the finite dual* of `A` when the
transposed product `x ⊗ y ↦ c (x * y)` of every `c ∈ C` is the pairing of a tensor of `C ⊗ C`
with `A ⊗ A`. -/
def IsSubcoalgebra (C : Submodule R (ConvolutionDual R A)) : Prop :=
  ∀ c ∈ C, c.ofConv ∘ₗ LinearMap.mul' R A ∈ LinearMap.range (tensorPairing C)

/-- `C` is a subcoalgebra of the finite dual iff the transposed product of every `c ∈ C` is the
pairing of some tensor of `C ⊗ C`. -/
theorem isSubcoalgebra_iff {C : Submodule R (ConvolutionDual R A)} :
    IsSubcoalgebra C ↔
      ∀ c ∈ C, ∃ t : C ⊗[R] C, tensorPairing C t = c.ofConv ∘ₗ LinearMap.mul' R A := by
  simp only [IsSubcoalgebra, LinearMap.mem_range]

/-- In a subcoalgebra `C` of the finite dual, the transposed product of each `c ∈ C` is the
pairing of some tensor of `C ⊗ C`. -/
theorem IsSubcoalgebra.exists_tensorPairing_eq {C : Submodule R (ConvolutionDual R A)}
    (hC : IsSubcoalgebra C) {c : ConvolutionDual R A} (hc : c ∈ C) :
    ∃ t : C ⊗[R] C, tensorPairing C t = c.ofConv ∘ₗ LinearMap.mul' R A :=
  isSubcoalgebra_iff.mp hC c hc

/-- `C` is a subcoalgebra of the finite dual iff it is contained in the preimage of the range of
its own pairing under the transposed multiplication. -/
theorem isSubcoalgebra_iff_le_comap {C : Submodule R (ConvolutionDual R A)} :
    IsSubcoalgebra C ↔ C ≤ (LinearMap.range (tensorPairing C)).comap
      ((LinearMap.mul' R A).dualMap ∘ₗ (WithConv.linearEquiv R _).toLinearMap) := by
  simp [IsSubcoalgebra, le_iff_mem_imp_mem, LinearMap.dualMap_apply']

/-- The sum of a family of subcoalgebras of the finite dual is a subcoalgebra. -/
theorem IsSubcoalgebra.iSup {ι : Sort*} {C : ι → Submodule R (ConvolutionDual R A)}
    (hC : ∀ i, IsSubcoalgebra (C i)) : IsSubcoalgebra (⨆ i, C i) := by
  rw [isSubcoalgebra_iff_le_comap]
  refine iSup_le fun i =>
    (isSubcoalgebra_iff_le_comap.mp (hC i)).trans (Submodule.comap_mono ?_)
  rw [← tensorPairing_comp_map_inclusion (le_iSup C i)]
  exact LinearMap.range_comp_le_range _ _

/-- The sum of two subcoalgebras of the finite dual is a subcoalgebra. -/
theorem IsSubcoalgebra.sup {C D : Submodule R (ConvolutionDual R A)} (hC : IsSubcoalgebra C)
    (hD : IsSubcoalgebra D) : IsSubcoalgebra (C ⊔ D) := by
  rw [sup_eq_iSup]
  exact IsSubcoalgebra.iSup fun b => by cases b <;> assumption

end Semiring

section Field

variable {K A : Type*} [Field K] [Semiring A] [Algebra K A]
  {C D : Submodule K (ConvolutionDual K A)}

/-- Over a field, the pairing of `C ⊗ C` with `A ⊗ A` is injective. -/
theorem tensorPairing_injective (C : Submodule K (ConvolutionDual K A)) :
    Function.Injective (tensorPairing C) :=
  -- Instance search does not derive `Module.Flat K C` unaided here, so the freeness of `C`
  -- (`Module.Free.of_divisionRing`) is supplied by hand.
  have : Module.Free K C := .of_divisionRing K C
  TensorProduct.dualDistrib_injective.comp <|
    TensorProduct.map_injective_of_flat_flat _ _
      ((WithConv.linearEquiv K _).injective.comp Subtype.val_injective)
      ((WithConv.linearEquiv K _).injective.comp Subtype.val_injective)

/-- Evaluation at `1` on a submodule of the dual of `A`, the counit of a subcoalgebra of the finite
dual. -/
private noncomputable def evalOne (C : Submodule K (ConvolutionDual K A)) : C →ₗ[K] K :=
  Module.Dual.eval K A 1 ∘ₗ (WithConv.linearEquiv K _).toLinearMap ∘ₗ C.subtype

@[simp]
private theorem evalOne_apply (c : C) : evalOne C c = (c : ConvolutionDual K A) 1 := (rfl)

private theorem lid_rTensor_evalOne_apply (s : C ⊗[K] C) (x : A) :
    ((TensorProduct.lid K C ((evalOne C).rTensor C s) : C) : ConvolutionDual K A) x =
      tensorPairing C s (1 ⊗ₜ x) := by
  induction s using TensorProduct.inductionOn with
  | tmul f g => simp
  | add s t hs ht => simp_all

private theorem rid_lTensor_evalOne_apply (s : C ⊗[K] C) (x : A) :
    ((TensorProduct.rid K C ((evalOne C).lTensor C s) : C) : ConvolutionDual K A) x =
      tensorPairing C s (x ⊗ₜ 1) := by
  induction s using TensorProduct.inductionOn with
  | tmul f g => simp [mul_comm]
  | add s t hs ht => simp_all

/-- The pairing of `C ⊗ (C ⊗ C)` with `A ⊗ (A ⊗ A)`, used to check coassociativity. -/
private noncomputable def tripleTensorPairing (C : Submodule K (ConvolutionDual K A)) :
    C ⊗[K] (C ⊗[K] C) →ₗ[K] Module.Dual K (A ⊗[K] (A ⊗[K] A)) :=
  TensorProduct.dualDistrib K A (A ⊗[K] A) ∘ₗ
    TensorProduct.map ((WithConv.linearEquiv K _).toLinearMap ∘ₗ C.subtype) (tensorPairing C)

private theorem tripleTensorPairing_injective : Function.Injective (tripleTensorPairing C) :=
  -- As in `tensorPairing_injective`, the freeness of `C` is supplied by hand.
  have : Module.Free K C := .of_divisionRing K C
  TensorProduct.dualDistrib_injective.comp <|
    TensorProduct.map_injective_of_flat_flat _ _
      ((WithConv.linearEquiv K _).injective.comp Subtype.val_injective)
      (tensorPairing_injective C)

private theorem tripleTensorPairing_assoc_tmul (s : C ⊗[K] C) (g : C) (x y z : A) :
    tripleTensorPairing C (TensorProduct.assoc K C C C (s ⊗ₜ g)) (x ⊗ₜ (y ⊗ₜ z)) =
      tensorPairing C s (x ⊗ₜ y) * (g : ConvolutionDual K A) z := by
  induction s using TensorProduct.inductionOn with
  | tmul a b => simp [tripleTensorPairing, mul_assoc]
  | add s t hs ht => simp [TensorProduct.add_tmul, hs, ht, add_mul]

namespace IsSubcoalgebra

variable (hC : IsSubcoalgebra C)
include hC

/-- The comultiplication of a subcoalgebra `C` of the finite dual over a field: `c` is sent to the
unique tensor of `C ⊗ C` whose pairing with `x ⊗ y` is `c (x * y)`. -/
noncomputable def comul : C →ₗ[K] C ⊗[K] C :=
  (LinearEquiv.ofInjective (tensorPairing C) (tensorPairing_injective C)).symm.toLinearMap ∘ₗ
    (((LinearMap.mul' K A).dualMap ∘ₗ (WithConv.linearEquiv K _).toLinearMap) ∘ₗ
      C.subtype).codRestrict _ fun c => isSubcoalgebra_iff_le_comap.mp hC c.property

/-- The comultiplication of `c` pairs with `A ⊗ A` as the transposed product of `c`. -/
@[simp]
theorem tensorPairing_comul (c : C) :
    tensorPairing C (hC.comul c) = (c : ConvolutionDual K A).ofConv ∘ₗ LinearMap.mul' K A := by
  calc tensorPairing C (hC.comul c)
      = (LinearMap.mul' K A).dualMap (WithConv.linearEquiv K _ (c : ConvolutionDual K A)) :=
        congrArg Subtype.val
          ((LinearEquiv.ofInjective _ (tensorPairing_injective C)).apply_symm_apply _)
    _ = _ := by rw [WithConv.linearEquiv_apply, LinearMap.dualMap_apply']

/-- The comultiplication of `c` paired with `x ⊗ y` is `c (x * y)`. -/
theorem tensorPairing_comul_apply_tmul (c : C) (x y : A) :
    tensorPairing C (hC.comul c) (x ⊗ₜ y) = (c : ConvolutionDual K A) (x * y) := by
  simp

/-- The comultiplication is characterized by its pairing with `A ⊗ A`. -/
theorem comul_eq_iff {c : C} {t : C ⊗[K] C} :
    hC.comul c = t ↔
      tensorPairing C t = (c : ConvolutionDual K A).ofConv ∘ₗ LinearMap.mul' K A :=
  ⟨fun h => h ▸ hC.tensorPairing_comul c, fun h =>
    tensorPairing_injective C <| (hC.tensorPairing_comul c).trans h.symm⟩

private theorem tripleTensorPairing_lTensor_comul (t : C ⊗[K] C) (x y z : A) :
    tripleTensorPairing C (hC.comul.lTensor C t) (x ⊗ₜ (y ⊗ₜ z)) =
      tensorPairing C t (x ⊗ₜ (y * z)) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g => simp [tripleTensorPairing]
  | add s t hs ht => simp [hs, ht]

private theorem tripleTensorPairing_assoc_rTensor_comul (t : C ⊗[K] C) (x y z : A) :
    tripleTensorPairing C (TensorProduct.assoc K C C C (hC.comul.rTensor C t))
        (x ⊗ₜ (y ⊗ₜ z)) =
      tensorPairing C t ((x * y) ⊗ₜ z) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g => simp [tripleTensorPairing_assoc_tmul]
  | add s t hs ht => simp [hs, ht]

private theorem coassoc :
    TensorProduct.assoc K C C C ∘ₗ hC.comul.rTensor C ∘ₗ hC.comul =
      hC.comul.lTensor C ∘ₗ hC.comul := by
  ext c
  apply tripleTensorPairing_injective
  refine TensorProduct.ext_threefold' fun x y z => ?_
  simp [tripleTensorPairing_assoc_rTensor_comul, tripleTensorPairing_lTensor_comul, mul_assoc]

private theorem rTensor_evalOne_comp_comul :
    (evalOne C).rTensor C ∘ₗ hC.comul = TensorProduct.mk K K C 1 := by
  ext c
  apply (TensorProduct.lid K C).injective
  refine Subtype.ext <| WithConv.ofConv_injective <| LinearMap.ext fun x => ?_
  simpa using lid_rTensor_evalOne_apply (hC.comul c) x

private theorem lTensor_evalOne_comp_comul :
    (evalOne C).lTensor C ∘ₗ hC.comul = (TensorProduct.mk K C K).flip 1 := by
  ext c
  apply (TensorProduct.rid K C).injective
  refine Subtype.ext <| WithConv.ofConv_injective <| LinearMap.ext fun x => ?_
  simpa using rid_lTensor_evalOne_apply (hC.comul c) x

/-- Over a field, a subcoalgebra `C` of the finite dual of `A` is a coalgebra: the
comultiplication `TauCeti.ConvolutionDual.IsSubcoalgebra.comul` is transposed from the
multiplication of `A`, and the counit is evaluation at `1`. This is a definition rather than an
instance, since it depends on the proof `hC`. -/
@[instance_reducible]
noncomputable def coalgebra : Coalgebra K C where
  comul := hC.comul
  counit := evalOne C
  coassoc := hC.coassoc
  rTensor_counit_comp_comul := hC.rTensor_evalOne_comp_comul
  lTensor_counit_comp_comul := hC.lTensor_evalOne_comp_comul

/-- The comultiplication of the coalgebra `hC.coalgebra` is `hC.comul`. -/
@[simp]
theorem coalgebra_comul_apply (c : C) :
    letI := hC.coalgebra
    Coalgebra.comul (R := K) c = hC.comul c :=
  (rfl)

/-- The counit of the coalgebra `hC.coalgebra` is evaluation at `1`. -/
@[simp]
theorem coalgebra_counit_apply (c : C) :
    letI := hC.coalgebra
    Coalgebra.counit (R := K) c = (c : ConvolutionDual K A) 1 :=
  (rfl)

/-- The comultiplication commutes with an inclusion of subcoalgebras of the finite dual. -/
theorem map_inclusion_comul (hD : IsSubcoalgebra D) (h : C ≤ D) (c : C) :
    TensorProduct.map (Submodule.inclusion h) (Submodule.inclusion h) (hC.comul c) =
      hD.comul (Submodule.inclusion h c) := by
  refine (hD.comul_eq_iff.mpr ?_).symm
  rw [← LinearMap.comp_apply, tensorPairing_comp_map_inclusion, tensorPairing_comul,
    Submodule.coe_inclusion]

/-- An inclusion `C ≤ D` of subcoalgebras of the finite dual, as a coalgebra homomorphism. -/
noncomputable def inclusionCoalgHom (hD : IsSubcoalgebra D) (h : C ≤ D) :
    letI := hC.coalgebra
    letI := hD.coalgebra
    C →ₗc[K] D :=
  letI := hC.coalgebra
  letI := hD.coalgebra
  { Submodule.inclusion h with
    counit_comp := (rfl)
    map_comp_comul := LinearMap.ext (hC.map_inclusion_comul hD h) }

@[simp]
theorem inclusionCoalgHom_apply (hD : IsSubcoalgebra D) (h : C ≤ D) (c : C) :
    hC.inclusionCoalgHom hD h c = Submodule.inclusion h c :=
  (rfl)

end IsSubcoalgebra

end Field

end TauCeti.ConvolutionDual
