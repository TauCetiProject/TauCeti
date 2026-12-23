/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Subcoalgebra
public import TauCeti.Algebra.HopfAlgebra.Module.MatrixCoefficient
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Hopf algebras of representative functions in the convolution dual

Let `H` be a bialgebra over a field `K`. The full linear dual of `H` is an algebra under
convolution, `TauCeti.ConvolutionDual K H`, but when `H` is infinite-dimensional it carries no
coalgebra structure. A subalgebra `C` of the convolution dual which is also a subcoalgebra of the
finite dual (`TauCeti.ConvolutionDual.IsSubcoalgebra`) is a bialgebra in its own right
(`TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra`): its comultiplication sends `c` to the unique
tensor `∑ cᵢ' ⊗ cᵢ''` of `C ⊗ C` with `c (x * y) = ∑ cᵢ' x * cᵢ'' y`, and its counit is evaluation
at `1`. The comultiplication is multiplicative because the multiplication of `H` is a coalgebra
map, so precomposing with it is multiplicative for convolution, and because pairing `C ⊗ C` with
`H ⊗ H` is the exterior convolution product `WithConv.mulTensorAlgHom`, an algebra map.

If `H` is a Hopf algebra and `C` is stable under precomposition with the antipode `S` of `H`, then
`C` is a Hopf algebra (`TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`) with antipode
`c ↦ c ∘ S`. Both antipode identities are transposed from those of `H`: for `c ∈ C` with
`Δ c = ∑ cᵢ' ⊗ cᵢ''`, `∑ (cᵢ' ∘ S) * cᵢ''` evaluated at `x` is `c (∑ S(x₁) x₂) = ε(x) c(1)`.

The main source of such subalgebras is the span of the matrix coefficients
`c_{φ,m}(a) = φ (a • m)` of a family `M` of `H`-modules
(`TauCeti.ConvolutionDual.matrixCoefficientSubmodule`). If the trivial module embeds into a member
of the family, and every coproduct tensor product of two members embeds into a member, the span is
a subalgebra (`TauCeti.ConvolutionDual.matrixCoefficientSubalgebra`). If the members are
finite-dimensional, it is a subcoalgebra of the finite dual
(`TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubalgebra`), hence a bialgebra. If
moreover `H` is a Hopf algebra and every contragredient of a member embeds into a member, it is
stable under precomposition with the antipode
(`TauCeti.ConvolutionDual.comp_antipode_mem_matrixCoefficientSubalgebra`), hence a Hopf algebra:
the algebra of representative functions of the family. Applied to the finite-dimensional type 1
modules of a quantized enveloping algebra, this constructs the quantized coordinate algebra inside
the full dual, without any finite-dimensionality of the quantized enveloping algebra.

## Main definitions and results

* `TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra`: a subalgebra of the convolution dual which
  is a subcoalgebra of the finite dual is a bialgebra.
* `TauCeti.ConvolutionDual.compAntipode` and
  `TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`: if it is also stable under precomposition
  with the antipode, it is a Hopf algebra whose antipode is this precomposition.
* `TauCeti.ConvolutionDual.matrixCoefficientSubalgebra`: the span of the matrix coefficients of a
  family of modules closed under tensor products and containing the trivial module, as a
  subalgebra of the convolution dual.
* `TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubalgebra` and
  `TauCeti.ConvolutionDual.comp_antipode_mem_matrixCoefficientSubalgebra`: the hypotheses of
  `IsSubcoalgebra.hopfAlgebra` for a family of finite-dimensional modules also closed under
  contragredients.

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

open WithConv BialgebraModule

section Coalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Coalgebra R H]
  {C : Subalgebra R (ConvolutionDual R H)}

/-- For a subalgebra `C` of the convolution dual, pairing `C ⊗ C` with `H ⊗ H` is the exterior
convolution product of the two factors. -/
theorem toConv_tensorPairing_toSubmodule (t : C ⊗[R] C) :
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

/-- Multiplying the legs of a tensor of `C ⊗ C` after precomposing them with linear maps `g₁` and
`g₂` of `H` evaluates at `x` as the pairing of the tensor with `(g₁ ⊗ g₂) (Δ x)`. -/
private theorem mul'_map_apply {f₁ f₂ : C →ₗ[R] C} {g₁ g₂ : H →ₗ[R] H}
    (hf₁ : ∀ c : C, ((f₁ c : C) : ConvolutionDual R H) =
      toConv ((c : ConvolutionDual R H).ofConv ∘ₗ g₁))
    (hf₂ : ∀ c : C, ((f₂ c : C) : ConvolutionDual R H) =
      toConv ((c : ConvolutionDual R H).ofConv ∘ₗ g₂))
    (t : C ⊗[R] C) (x : H) :
    ((LinearMap.mul' R C (TensorProduct.map f₁ f₂ t) : C) : ConvolutionDual R H) x =
      (mulTensorAlgHom (Algebra.TensorProduct.map C.val C.val t)).ofConv
        (TensorProduct.map g₁ g₂ (Coalgebra.comul x)) := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Subalgebra.coe_mul, LinearMap.convMul_apply,
      hf₁, hf₂, Algebra.TensorProduct.map_tmul, mulTensorAlgHom_apply_tmul]
    induction (Coalgebra.comul x : H ⊗[R] H) using TensorProduct.inductionOn with
    | tmul y z => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  | add s t hs ht =>
    simp only [map_add, Subalgebra.coe_add, ofConv_add, LinearMap.add_apply] at hs ht ⊢
    rw [hs, ht]

/-- The identity of `C` is precomposition with the identity of `H`. -/
private theorem coe_id_apply (c : C) :
    (((LinearMap.id : C →ₗ[R] C) c : C) : ConvolutionDual R H) =
      toConv ((c : ConvolutionDual R H).ofConv ∘ₗ LinearMap.id) :=
  (rfl)

end Coalgebra

section Field

variable {K H : Type*} [Field K] [Semiring H] [Algebra K H] [Coalgebra K H]

/-- Over a field, pairing `C ⊗ C` with `H ⊗ H` is an injective algebra map from `C ⊗ C` to the
convolution dual of the tensor coalgebra `H ⊗ H`. -/
theorem mulTensorAlgHom_comp_map_val_injective {C : Subalgebra K (ConvolutionDual K H)} :
    Function.Injective (mulTensorAlgHom.comp (Algebra.TensorProduct.map C.val C.val)) :=
  fun s t h => tensorPairing_injective (Subalgebra.toSubmodule C) <| toConv_injective <| by
    rw [toConv_tensorPairing_toSubmodule, toConv_tensorPairing_toSubmodule]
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
  rw [← toConv_tensorPairing_toSubmodule, hC.coalgebra_comul_apply c, ofConv_toConv,
    hC.tensorPairing_comul, CoalgHom.convPrecomp_apply_ofConv, Bialgebra.toLinearMap_mulCoalgHom]

/-- Over a field, a subalgebra `C` of the convolution dual of a bialgebra `H` which is a
subcoalgebra of the finite dual is a bialgebra. Its multiplication is convolution, its
comultiplication `TauCeti.ConvolutionDual.IsSubcoalgebra.comul` is transposed from the
multiplication of `H`, and its counit is evaluation at `1`. This is a definition rather than an
instance, since it depends on the proof `hC`. -/
@[expose, instance_reducible]
noncomputable def bialgebra : Bialgebra K C :=
  letI : Coalgebra K C := hC.coalgebra
  Bialgebra.mk' K C
    (by simp [hC.coalgebra_counit_apply])
    (fun {c d} => by
      simp [hC.coalgebra_counit_apply, LinearMap.convMul_apply, Algebra.TensorProduct.one_def])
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
  let : Bialgebra K C := hC.bialgebra
  rw [← mulTensorAlgHom_comp_map_val_injective.eq_iff, AlgHom.comp_apply,
    hC.mulTensorAlgHom_map_comul, eq_comm, ← ofConv_injective.eq_iff,
    CoalgHom.convPrecomp_apply_ofConv, Bialgebra.toLinearMap_mulCoalgHom, AlgHom.comp_apply]

/-- For the bialgebra `hC.bialgebra`, pairing the comultiplication of `c` with `x ⊗ y` gives
`c (x * y)`. -/
@[simp]
theorem bialgebra_comul_apply_tmul (c : C) (x y : H) :
    letI : Bialgebra K C := hC.bialgebra
    (mulTensorAlgHom (Algebra.TensorProduct.map C.val C.val (Coalgebra.comul (R := K) c))).ofConv
      (x ⊗ₜ[K] y) = (c : ConvolutionDual K H) (x * y) := by
  let : Bialgebra K C := hC.bialgebra
  rw [(hC.bialgebra_comul_eq_iff c _).mp rfl, LinearMap.comp_apply, LinearMap.mul'_apply]

end IsSubcoalgebra

end Bialgebra

section HopfAlgebra

variable {K H : Type*} [Field K] [Semiring H] [HopfAlgebra K H]
  {C : Subalgebra K (ConvolutionDual K H)}

/-- Precomposition with the antipode of `H`, on a subalgebra `C` of the convolution dual stable
under it. -/
noncomputable def compAntipode (hS : ∀ c ∈ C, toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈ C) :
    C →ₗ[K] C where
  toFun c := ⟨toConv ((c : ConvolutionDual K H).ofConv ∘ₗ HopfAlgebra.antipode K), hS c c.property⟩
  map_add' _ _ := Subtype.ext (ofConv_injective (LinearMap.add_comp _ _ _))
  map_smul' _ _ := Subtype.ext (ofConv_injective (LinearMap.smul_comp _ _ _))

@[simp]
theorem coe_compAntipode_apply (hS : ∀ c ∈ C, toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈ C)
    (c : C) :
    ((compAntipode hS c : C) : ConvolutionDual K H) =
      toConv ((c : ConvolutionDual K H).ofConv ∘ₗ HopfAlgebra.antipode K) :=
  (rfl)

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
  rw [LinearMap.rTensor_def, mul'_map_apply (coe_compAntipode_apply hS) coe_id_apply,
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
  rw [LinearMap.lTensor_def, mul'_map_apply coe_id_apply (coe_compAntipode_apply hS),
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

section MatrixCoefficient

variable {K H ι : Type*} [Field K] [Semiring H] [Bialgebra K H] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module H (M i)]
  [∀ i, IsScalarTower K H (M i)]

/-- If the trivial module embeds into a member of the family `M`, the unit of the convolution
dual, the counit of `H`, is a matrix coefficient of the family. -/
theorem one_mem_iSup_matrixCoefficientSubmodule
    (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f) :
    (1 : ConvolutionDual K H) ∈ ⨆ i, matrixCoefficientSubmodule K H (M i) := by
  obtain ⟨i, f, hf⟩ := hunit
  exact (le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) i)
    (matrixCoefficientSubmodule_le_of_injective H f hf
      (Submodule.one_le.mp (one_le_matrixCoefficientSubmodule_trivial H)))

/-- If the coproduct tensor product of any two members of the family `M` embeds into a member,
the span of the matrix coefficients of the family is closed under convolution. -/
theorem mul_mem_iSup_matrixCoefficientSubmodule
    (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f)
    {c d : ConvolutionDual K H} (hc : c ∈ ⨆ i, matrixCoefficientSubmodule K H (M i))
    (hd : d ∈ ⨆ i, matrixCoefficientSubmodule K H (M i)) :
    c * d ∈ ⨆ i, matrixCoefficientSubmodule K H (M i) := by
  suffices h : (⨆ i, matrixCoefficientSubmodule K H (M i)) *
      (⨆ i, matrixCoefficientSubmodule K H (M i)) ≤ ⨆ i, matrixCoefficientSubmodule K H (M i) from
    h (Submodule.mul_mem_mul hc hd)
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  obtain ⟨k, f, hf⟩ := htensor i j
  exact (matrixCoefficientSubmodule_mul_le H).trans <|
    (matrixCoefficientSubmodule_le_of_injective H f hf).trans <|
      le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) k

/-- The span of the matrix coefficients of a family `M` of modules, as a subalgebra of the
convolution dual, when the trivial module and the coproduct tensor product of any two members of
the family embed into members of the family. -/
noncomputable def matrixCoefficientSubalgebra
    (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f)
    (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f) :
    Subalgebra K (ConvolutionDual K H) :=
  (⨆ i, matrixCoefficientSubmodule K H (M i)).toSubalgebra
    (one_mem_iSup_matrixCoefficientSubmodule hunit)
    fun _ _ => mul_mem_iSup_matrixCoefficientSubmodule htensor

variable (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f)
  (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f)

@[simp]
theorem toSubmodule_matrixCoefficientSubalgebra :
    Subalgebra.toSubmodule (matrixCoefficientSubalgebra hunit htensor) =
      ⨆ i, matrixCoefficientSubmodule K H (M i) :=
  Submodule.toSubalgebra_toSubmodule _ _ _

@[simp]
theorem mem_matrixCoefficientSubalgebra {c : ConvolutionDual K H} :
    c ∈ matrixCoefficientSubalgebra hunit htensor ↔
      c ∈ ⨆ i, matrixCoefficientSubmodule K H (M i) :=
  Submodule.mem_toSubalgebra

/-- Every matrix coefficient of a member of the family belongs to the subalgebra it spans. -/
theorem matrixCoefficient_mem_matrixCoefficientSubalgebra (i : ι) (φ : Module.Dual K (M i))
    (m : M i) : matrixCoefficient H φ m ∈ matrixCoefficientSubalgebra hunit htensor :=
  (mem_matrixCoefficientSubalgebra hunit htensor).mpr <|
    (le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) i)
      (matrixCoefficient_mem_submodule H φ m)

/-- The span of the matrix coefficients of a family of finite-dimensional modules closed under the
trivial module and tensor products is a subcoalgebra of the finite dual, hence a bialgebra by
`TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra`. -/
theorem isSubcoalgebra_matrixCoefficientSubalgebra [∀ i, FiniteDimensional K (M i)] :
    IsSubcoalgebra (Subalgebra.toSubmodule (matrixCoefficientSubalgebra hunit htensor)) := by
  rw [toSubmodule_matrixCoefficientSubalgebra]
  exact IsSubcoalgebra.iSup fun _ => isSubcoalgebra_matrixCoefficientSubmodule H

end MatrixCoefficient

section MatrixCoefficientHopf

variable {K H ι : Type*} [Field K] [Semiring H] [HopfAlgebra K H] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module H (M i)]
  [∀ i, IsScalarTower K H (M i)]
  (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f)
  (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f)

/-- If the contragredient of every member of the family `M` embeds into a member, the span of
the matrix coefficients of the family is stable under precomposition with the antipode. With
`TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubalgebra`, this makes it a Hopf
algebra by `TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`: the Hopf algebra of
representative functions of the family. -/
theorem comp_antipode_mem_matrixCoefficientSubalgebra
    (hdual : ∀ i, ∃ j, ∃ f : Dual K H (M i) →ₗ[H] M j, Function.Injective f)
    (c : ConvolutionDual K H) (hc : c ∈ matrixCoefficientSubalgebra hunit htensor) :
    toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈ matrixCoefficientSubalgebra hunit htensor := by
  rw [mem_matrixCoefficientSubalgebra] at hc ⊢
  induction hc using Submodule.iSup_induction' with
  | mem i c hc =>
    obtain ⟨j, f, hf⟩ := hdual i
    exact (le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) j)
      (matrixCoefficientSubmodule_le_of_injective H f hf
        (comp_antipode_mem_matrixCoefficientSubmodule_dual H hc))
  | zero => simp
  | add c d _ _ hc hd => simpa [LinearMap.add_comp] using Submodule.add_mem _ hc hd

end MatrixCoefficientHopf

end TauCeti.ConvolutionDual
