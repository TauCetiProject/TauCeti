/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Subcoalgebra
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Hopf algebras of representative functions in the convolution dual

Let `H` be a bialgebra over a field `K`. The full linear dual of `H` is an algebra under
convolution, `TauCeti.ConvolutionDual K H`, but when `H` is infinite-dimensional, transposing the
multiplication of `H` need not give it a coalgebra structure: the transpose of `c` need not lie in
the image of the tensor square of the dual. A subalgebra `C` of the convolution dual which is also
a subcoalgebra of the finite dual (`TauCeti.ConvolutionDual.IsSubcoalgebra`) is a bialgebra in
its own right (`TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra`): its comultiplication sends `c`
to the unique tensor `∑ cᵢ' ⊗ cᵢ''` of `C ⊗ C` with `c (x * y) = ∑ cᵢ' x * cᵢ'' y`, and its
counit is evaluation at `1`. The comultiplication is multiplicative because the multiplication of
`H` is a coalgebra map, so precomposing with it is multiplicative for convolution, and because
pairing `C ⊗ C` with `H ⊗ H` is the exterior convolution product `WithConv.mulTensorAlgHom`, an
algebra map.

If `H` is a Hopf algebra and `C` is stable under precomposition with the antipode `S` of `H`, then
`C` is a Hopf algebra (`TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`) with antipode
`c ↦ c ∘ S`. Both antipode identities are transposed from those of `H`: for `c ∈ C` with
`Δ c = ∑ cᵢ' ⊗ cᵢ''`, `∑ (cᵢ' ∘ S) * cᵢ''` evaluated at `x` is `c (∑ S(x₁) x₂) = ε(x) c(1)`.

The main source of such subalgebras is the span of the matrix coefficients
`c_{φ,m}(a) = φ (a • m)` of a family of finite-dimensional `H`-modules closed under the trivial
module, coproduct tensor products and contragredients:
`TauCeti.ConvolutionDual.matrixCoefficientSubalgebra`, which satisfies the hypotheses here by
`TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubalgebra` and
`TauCeti.ConvolutionDual.comp_antipode_mem_matrixCoefficientSubalgebra`. It is the Hopf algebra of
representative functions of the family. Applied to the finite-dimensional type 1 modules of a
quantized enveloping algebra, this constructs the quantized coordinate algebra inside the full
dual, without any finite-dimensionality of the quantized enveloping algebra.

The antipode construction follows that of the Hopf algebra of distributions,
`TauCeti.Bialgebra.instHopfAlgebraDistributionAlgebra` in
`TauCeti.Algebra.AlgebraicGroup.Distribution.HopfAlgebra`, whose evaluation of tensors after
precomposition is shared with it as `WithConv.ofConv_mul'_map_apply`.

## Main definitions and results

* `TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra`: a subalgebra of the convolution dual which
  is a subcoalgebra of the finite dual is a bialgebra.
* `TauCeti.ConvolutionDual.compAntipode` and
  `TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`: if it is also stable under precomposition
  with the antipode, it is a Hopf algebra whose antipode is this precomposition.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter VI.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §9.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Lemma 7.10 and §7.11.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConvolutionDual

open WithConv

section Coalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Coalgebra R H]
  {C : Subalgebra R (ConvolutionDual R H)}

/-- For a subalgebra `C` of the convolution dual, pairing `C ⊗ C` with `H ⊗ H` is the exterior
convolution product of the two factors. -/
theorem _root_.TensorProduct.toConv_tensorPairing_toSubmodule (t : C ⊗[R] C) :
    toConv (tensorPairing (Subalgebra.toSubmodule C) t) =
      mulTensorAlgHom (Algebra.TensorProduct.map C.val C.val t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
    rw [Algebra.TensorProduct.map_tmul, mulTensorAlgHom_apply_tmul, mulTensor_apply_tmul,
      ofConv_toConv]
    -- The tensor `f ⊗ₜ g` lives in `C ⊗ C`, whose carrier is that of
    -- `Subalgebra.toSubmodule C ⊗ Subalgebra.toSubmodule C`; `tensorPairing_tmul` is stated there.
    exact (congrArg (· (x ⊗ₜ[R] y)) (tensorPairing_tmul (Subalgebra.toSubmodule C) f g)).trans
      (TensorProduct.dualDistrib_apply _ _ _ _)
  | add s t hs ht => simp only [map_add, toConv_add, hs, ht]

end Coalgebra

section Field

variable {K H : Type*} [Field K] [Semiring H] [Algebra K H] [Coalgebra K H]

/-- Over a field, pairing `C ⊗ C` with `H ⊗ H` is an injective algebra map from `C ⊗ C` to the
convolution dual of the tensor coalgebra `H ⊗ H`. -/
theorem mulTensorAlgHom_comp_map_val_injective {C : Subalgebra K (ConvolutionDual K H)} :
    Function.Injective (mulTensorAlgHom.comp (Algebra.TensorProduct.map C.val C.val)) :=
  fun s t h => tensorPairing_injective (Subalgebra.toSubmodule C) <| toConv_injective <| by
    rw [TensorProduct.toConv_tensorPairing_toSubmodule,
      TensorProduct.toConv_tensorPairing_toSubmodule]
    exact h

end Field

section Bialgebra

variable {K H : Type*} [Field K] [Semiring H] [Bialgebra K H]
  {C : Subalgebra K (ConvolutionDual K H)}

namespace IsSubcoalgebra

variable (hC : IsSubcoalgebra (Subalgebra.toSubmodule C))
include hC

/-- The comultiplication of `c ∈ C`, paired with `H ⊗ H`, is `c` precomposed with the
multiplication of `H`. -/
private theorem mulTensorAlgHom_map_comul (c : C) :
    letI : Coalgebra K C := hC.coalgebra
    mulTensorAlgHom (Algebra.TensorProduct.map C.val C.val (Coalgebra.comul (R := K) c)) =
      (Bialgebra.mulCoalgHom K H).convPrecomp (c : ConvolutionDual K H) := by
  refine ofConv_injective ?_
  simp [← TensorProduct.toConv_tensorPairing_toSubmodule, hC.coalgebra_comul_apply c]

/-- Over a field, a subalgebra `C` of the convolution dual of a bialgebra `H` which is a
subcoalgebra of the finite dual is a bialgebra. Its multiplication is convolution, its
comultiplication `TauCeti.ConvolutionDual.IsSubcoalgebra.comul` is transposed from the
multiplication of `H`, and its counit is evaluation at `1`, the algebra map
`IsGroupLikeElem.evalConv` at the group-like element `1`. This is a definition rather than an
instance, since it depends on the proof `hC`. -/
@[expose, instance_reducible]
noncomputable def bialgebra : Bialgebra K C :=
  letI : Coalgebra K C := hC.coalgebra
  Bialgebra.mk' K C
    (by simp [hC.coalgebra_counit_apply])
    (fun {c d} => by
      have h := map_mul ((IsGroupLikeElem.one (R := K) (A := H)).evalConv.comp C.val) c d
      simpa [hC.coalgebra_counit_apply] using h)
    (mulTensorAlgHom_comp_map_val_injective <| by
      simp only [AlgHom.comp_apply, hC.mulTensorAlgHom_map_comul, Subalgebra.coe_one, map_one])
    (fun {c d} => mulTensorAlgHom_comp_map_val_injective <| by
      simp only [AlgHom.comp_apply, map_mul, hC.mulTensorAlgHom_map_comul, Subalgebra.coe_mul])

/-- The counit of the bialgebra `hC.bialgebra` is evaluation at `1`. -/
@[simp]
theorem bialgebra_counit_apply (c : C) :
    letI : Bialgebra K C := hC.bialgebra
    Coalgebra.counit (R := K) c = (c : ConvolutionDual K H) 1 :=
  hC.coalgebra_counit_apply c

/-- The comultiplication of the bialgebra `hC.bialgebra` is characterized by its pairing with
`H ⊗ H`: it sends `c` to the unique `t ∈ C ⊗ C` with `t (x ⊗ y) = c (x * y)`. -/
theorem bialgebra_comul_eq_iff (c : C) (t : C ⊗[K] C) :
    letI : Bialgebra K C := hC.bialgebra
    Coalgebra.comul (R := K) c = t ↔
      (mulTensorAlgHom (Algebra.TensorProduct.map C.val C.val t)).ofConv =
        (c : ConvolutionDual K H).ofConv ∘ₗ LinearMap.mul' K H := by
  rw [← TensorProduct.toConv_tensorPairing_toSubmodule, ofConv_toConv, hC.coalgebra_comul_apply c]
  exact hC.comul_eq_iff

/-- For the bialgebra `hC.bialgebra`, pairing the comultiplication of `c` with `x ⊗ y` gives
`c (x * y)`. -/
@[simp]
theorem bialgebra_comul_apply_tmul (c : C) (x y : H) :
    letI : Bialgebra K C := hC.bialgebra
    (mulTensorAlgHom (Algebra.TensorProduct.map C.val C.val (Coalgebra.comul (R := K) c))).ofConv
      (x ⊗ₜ[K] y) = (c : ConvolutionDual K H) (x * y) := by
  rw [← TensorProduct.toConv_tensorPairing_toSubmodule, ofConv_toConv, hC.coalgebra_comul_apply c]
  exact hC.tensorPairing_comul_apply_tmul c x y

end IsSubcoalgebra

end Bialgebra

section HopfAlgebraStruct

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebraStruct R H]
  {C : Subalgebra R (ConvolutionDual R H)}

/-- Precomposition with the antipode of `H`, the transpose of the antipode, on a subalgebra `C`
of the convolution dual stable under it. -/
noncomputable def compAntipode (hS : ∀ c ∈ C, toConv (c.ofConv ∘ₗ HopfAlgebra.antipode R) ∈ C) :
    C →ₗ[R] C :=
  ((WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ (HopfAlgebra.antipode R (A := H)).dualMap ∘ₗ
    (WithConv.linearEquiv R _).toLinearMap).restrict
      (p := Subalgebra.toSubmodule C) (q := Subalgebra.toSubmodule C) hS

/-- `TauCeti.ConvolutionDual.compAntipode` precomposes with the antipode of `H`. -/
@[simp]
theorem coe_compAntipode_apply (hS : ∀ c ∈ C, toConv (c.ofConv ∘ₗ HopfAlgebra.antipode R) ∈ C)
    (c : C) :
    ((compAntipode hS c : C) : ConvolutionDual R H) =
      toConv ((c : ConvolutionDual R H).ofConv ∘ₗ HopfAlgebra.antipode R) :=
  (rfl)

end HopfAlgebraStruct

section HopfAlgebra

variable {K H : Type*} [Field K] [Semiring H] [HopfAlgebra K H]
  {C : Subalgebra K (ConvolutionDual K H)}

namespace IsSubcoalgebra

variable (hC : IsSubcoalgebra (Subalgebra.toSubmodule C))
  (hS : ∀ c ∈ C, toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈ C)
include hC

/-- The first antipode identity for precomposition with the antipode on `C`: for
`Δ c = ∑ cᵢ' ⊗ cᵢ''`, `∑ (cᵢ' ∘ S) * cᵢ''` evaluated at `x` is `c (∑ S(x₁) x₂) = ε(x) c(1)`. -/
theorem mul_antipode_rTensor_comul_apply (c : C) :
    letI : Bialgebra K C := hC.bialgebra
    LinearMap.mul' K C ((compAntipode hS).rTensor C (Coalgebra.comul (R := K) c)) =
      algebraMap K C (Coalgebra.counit (R := K) c) := by
  let : Bialgebra K C := hC.bialgebra
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun x => ?_))
  rw [LinearMap.rTensor_def, ofConv_mul'_map_apply (g₁ := HopfAlgebra.antipode K)
      (g₂ := LinearMap.id) (fun _ => rfl) (fun _ => rfl),
    ← LinearMap.rTensor_def, (hC.bialgebra_comul_eq_iff c _).mp rfl]
  simp [Algebra.algebraMap_eq_smul_one, HopfAlgebra.mul_antipode_rTensor_comul_apply, mul_comm]

/-- The second antipode identity for precomposition with the antipode on `C`: for
`Δ c = ∑ cᵢ' ⊗ cᵢ''`, `∑ cᵢ' * (cᵢ'' ∘ S)` evaluated at `x` is `c (∑ x₁ S(x₂)) = ε(x) c(1)`. -/
theorem mul_antipode_lTensor_comul_apply (c : C) :
    letI : Bialgebra K C := hC.bialgebra
    LinearMap.mul' K C ((compAntipode hS).lTensor C (Coalgebra.comul (R := K) c)) =
      algebraMap K C (Coalgebra.counit (R := K) c) := by
  let : Bialgebra K C := hC.bialgebra
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun x => ?_))
  rw [LinearMap.lTensor_def, ofConv_mul'_map_apply (g₁ := LinearMap.id)
      (g₂ := HopfAlgebra.antipode K) (fun _ => rfl) (fun _ => rfl),
    ← LinearMap.lTensor_def, (hC.bialgebra_comul_eq_iff c _).mp rfl]
  simp [Algebra.algebraMap_eq_smul_one, HopfAlgebra.mul_antipode_lTensor_comul_apply, mul_comm]

/-- Over a field, a subalgebra `C` of the convolution dual of a Hopf algebra `H` which is a
subcoalgebra of the finite dual and is stable under precomposition with the antipode `S` of `H`
is a Hopf algebra, with antipode `c ↦ c ∘ S`. This is a definition rather than an instance, since
it depends on the proofs `hC` and `hS`. -/
@[expose, instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra K C :=
  letI : Bialgebra K C := hC.bialgebra
  { antipode := compAntipode hS
    mul_antipode_rTensor_comul := LinearMap.ext (hC.mul_antipode_rTensor_comul_apply hS)
    mul_antipode_lTensor_comul := LinearMap.ext (hC.mul_antipode_lTensor_comul_apply hS) }

/-- The antipode of the Hopf algebra `hC.hopfAlgebra hS` is precomposition with the antipode of
`H`. -/
@[simp]
theorem hopfAlgebra_antipode_apply (c : C) :
    letI : HopfAlgebra K C := hC.hopfAlgebra hS
    ((HopfAlgebra.antipode K c : C) : ConvolutionDual K H) =
      toConv ((c : ConvolutionDual K H).ofConv ∘ₗ HopfAlgebra.antipode K) :=
  (rfl)

end IsSubcoalgebra

end HopfAlgebra

end TauCeti.ConvolutionDual
