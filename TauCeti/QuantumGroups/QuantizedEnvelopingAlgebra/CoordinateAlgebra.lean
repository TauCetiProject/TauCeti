/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Representative
public import TauCeti.Algebra.HopfAlgebra.Module.MatrixCoefficient
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TypeOne

/-!
# The quantized coordinate algebra

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`, at any parameter `q`. The quantized
coordinate algebra `O_q = coordinateAlgebra D q` is the span, in the full linear dual of `U`, of the
matrix coefficients `c_{φ,m}(x) = φ (x • m)` of the finite-dimensional type-1 weight modules `M`
of `U`. It is a subalgebra of the convolution dual `TauCeti.ConvolutionDual K U`, since
`c_{φ,m} c_{ψ,n} = c_{φ⊗ψ,m⊗n}` and the unit is a matrix coefficient of the trivial module. It is
also a Hopf algebra in its own right, although the dual of the infinite-dimensional algebra `U` is
not a coalgebra: its comultiplication is
`Δ(c_{φ,m}) = ∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}` for any basis `b` of `M`, its counit is evaluation at `1`,
and its antipode is precomposition with the antipode of `U`, which sends `c_{φ,m}` to a matrix
coefficient of the contragredient of `M`.

Everything here is an instance of the general construction of Hopf algebras of representative
functions, `TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`, for the family of
finite-dimensional type-1 weight modules: it contains the trivial module and is closed under
tensor products and contragredients (`TauCeti.FiniteHopfModuleCat.isTypeOneWeightModule`). It is
also closed under products, so every element of `O_q` is a single matrix coefficient
`c_{φ,m}` of a finite-dimensional type-1 weight module (`mem_coordinateAlgebra_iff`).

The members of the family have their carriers in the universe of `K`, but the matrix coefficients
of finite-dimensional type-1 weight modules in any universe lie in `O_q`
(`matrixCoefficient_mem_coordinateAlgebra`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.coordinateAlgebra`: the quantized coordinate algebra `O_q`,
  as a subalgebra of the convolution dual of `U`, with its instance of `HopfAlgebra`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.matrixCoefficient_mem_coordinateAlgebra`,
  `TauCeti.QuantizedEnvelopingAlgebra.mem_coordinateAlgebra_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.coordinateAlgebra_le_iff`: `O_q` consists of the matrix
  coefficients of the finite-dimensional type-1 weight modules, and is the smallest subalgebra
  containing them.
* `TauCeti.QuantizedEnvelopingAlgebra.coordinateAlgebra_comul_matrixCoefficient`: the
  comultiplication of `O_q` on matrix coefficients. The counit and the antipode are computed by the
  simp lemmas `TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra_counit_apply` and
  `TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra_antipode_apply` of the general construction.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Lemma 7.10 and §7.11.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Definition 5.8.5.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

open ConvolutionDual BialgebraModule

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  {K : Type u} [Field K] (q : K)

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "𝒯" =>
  ObjectProperty.FullSubcategory (FiniteHopfModuleCat.isTypeOneWeightModule D q)

/-! The members of the family below are bundled with `FiniteHopfModuleCat.of`, whose carrier is the
bundled module itself, so the identity is the required embedding. -/

/-- The trivial module is a finite-dimensional type-1 weight module. -/
private theorem exists_trivial_injective :
    ∃ V : 𝒯, ∃ f : Trivial K U →ₗ[U] V.obj, Function.Injective f :=
  ⟨⟨FiniteHopfModuleCat.of (Trivial K U), isTypeOneWeightModule_trivial D q⟩, LinearMap.id,
    Function.injective_id⟩

/-- Finite-dimensional type-1 weight modules are closed under tensor products. -/
private theorem exists_tensor_injective (V W : 𝒯) :
    ∃ T : 𝒯, ∃ f : Tensor K U V.obj W.obj →ₗ[U] T.obj, Function.Injective f :=
  ⟨⟨FiniteHopfModuleCat.of (Tensor K U V.obj W.obj), V.property.tensor W.property⟩, LinearMap.id,
    Function.injective_id⟩

/-- Finite-dimensional type-1 weight modules are closed under contragredients. -/
private theorem exists_dual_injective (V : 𝒯) :
    ∃ W : 𝒯, ∃ f : Dual K U V.obj →ₗ[U] W.obj, Function.Injective f :=
  ⟨⟨FiniteHopfModuleCat.of (Dual K U V.obj), V.property.dual_of_finite⟩, LinearMap.id,
    Function.injective_id⟩

/-- Finite-dimensional type-1 weight modules are closed under products. -/
private theorem exists_prod_injective (V W : 𝒯) :
    ∃ P : 𝒯, ∃ f : V.obj × W.obj →ₗ[U] P.obj, Function.Injective f :=
  ⟨⟨FiniteHopfModuleCat.of (V.obj × W.obj), V.property.prod W.property⟩, LinearMap.id,
    Function.injective_id⟩

/-- The **quantized coordinate algebra** `O_q`: the span of the matrix coefficients
`c_{φ,m}(x) = φ (x • m)` of the finite-dimensional type-1 weight modules of
`QuantizedEnvelopingAlgebra D q`, a subalgebra of the convolution dual. Its Hopf algebra structure
is the instance `instHopfAlgebraCoordinateAlgebra`. -/
noncomputable def coordinateAlgebra : Subalgebra K (ConvolutionDual K U) :=
  matrixCoefficientSubalgebra (M := fun V : 𝒯 => V.obj) (exists_trivial_injective D q)
    (exists_tensor_injective D q)

/-- As a submodule, `O_q` is the sum of the spans of the matrix coefficients of the
finite-dimensional type-1 weight modules. -/
theorem toSubmodule_coordinateAlgebra :
    Subalgebra.toSubmodule (coordinateAlgebra D q) =
      ⨆ V : 𝒯, matrixCoefficientSubmodule K U V.obj :=
  toSubmodule_matrixCoefficientSubalgebra _ _

/-- The matrix coefficients of a finite-dimensional type-1 weight module, in any universe, belong
to `O_q`. -/
@[simp]
theorem matrixCoefficient_mem_coordinateAlgebra {V : Type*} [AddCommGroup V] [Module K V]
    [Module U V] [IsScalarTower K U V] [Module.Finite K V] (hV : IsTypeOneWeightModule D q V)
    (φ : Module.Dual K V) (v : V) : matrixCoefficient U φ v ∈ coordinateAlgebra D q := by
  let e := FiniteHopfModuleCat.ofShrinkEquiv K U V
  have h := matrixCoefficient_comp U e.toLinearMap φ (e.symm v)
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
  rw [← h]
  exact matrixCoefficient_mem_matrixCoefficientSubalgebra _ _
    (⟨FiniteHopfModuleCat.ofShrink K U V, (isTypeOneWeightModule_congr e).mpr hV⟩ : 𝒯) _ _

/-- **Elements of `O_q` are matrix coefficients.** An element of the convolution dual lies in `O_q`
iff it is a single matrix coefficient `c_{φ,m}` of a finite-dimensional type-1 weight module: a sum
of matrix coefficients of several such modules is a matrix coefficient of their product. -/
theorem mem_coordinateAlgebra_iff {c : ConvolutionDual K U} :
    c ∈ coordinateAlgebra D q ↔ ∃ V : FiniteHopfModuleCat K U, IsTypeOneWeightModule D q V ∧
      ∃ (φ : Module.Dual K V) (m : V), matrixCoefficient U φ m = c := by
  refine ⟨fun hc => ?_, fun ⟨V, hV, φ, m, h⟩ =>
    h ▸ matrixCoefficient_mem_coordinateAlgebra D q hV φ m⟩
  have : Nonempty 𝒯 := ⟨(exists_trivial_injective D q).choose⟩
  have hc' : c ∈ Subalgebra.toSubmodule (coordinateAlgebra D q) := hc
  rw [toSubmodule_coordinateAlgebra] at hc'
  obtain ⟨V, φ, m, h⟩ := exists_matrixCoefficient_eq_of_mem_iSup U (exists_prod_injective D q) hc'
  exact ⟨V.obj, V.property, φ, m, h⟩

/-- `O_q` lies in a subalgebra `S` of the convolution dual iff `S` contains every matrix coefficient
of every finite-dimensional type-1 weight module. -/
theorem coordinateAlgebra_le_iff {S : Subalgebra K (ConvolutionDual K U)} :
    coordinateAlgebra D q ≤ S ↔ ∀ V : FiniteHopfModuleCat K U, IsTypeOneWeightModule D q V →
      ∀ (φ : Module.Dual K V) (m : V), matrixCoefficient U φ m ∈ S := by
  refine ⟨fun h V hV φ m => h (matrixCoefficient_mem_coordinateAlgebra D q hV φ m),
    fun h c hc => ?_⟩
  obtain ⟨V, hV, φ, m, rfl⟩ := (mem_coordinateAlgebra_iff D q).mp hc
  exact h V hV φ m

/-- `O_q` is a subcoalgebra of the finite dual of `U`: the transposed product of each of its
elements is the pairing of a tensor in `O_q ⊗ O_q`. -/
theorem isSubcoalgebra_coordinateAlgebra :
    IsSubcoalgebra (Subalgebra.toSubmodule (coordinateAlgebra D q)) :=
  isSubcoalgebra_matrixCoefficientSubalgebra (M := fun V : 𝒯 => V.obj) _ _

/-- `O_q` is stable under precomposition with the antipode of `U`. -/
theorem comp_antipode_mem_coordinateAlgebra (c : ConvolutionDual K U)
    (hc : c ∈ coordinateAlgebra D q) :
    WithConv.toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈ coordinateAlgebra D q :=
  comp_antipode_mem_matrixCoefficientSubalgebra (M := fun V : 𝒯 => V.obj) _ _
    (exists_dual_injective D q) c hc

/-- The Hopf algebra structure of the quantized coordinate algebra `O_q`: its comultiplication is
transposed from the multiplication of `U`, its counit is evaluation at `1`, and its antipode is
precomposition with the antipode of `U`. -/
noncomputable instance instHopfAlgebraCoordinateAlgebra : HopfAlgebra K (coordinateAlgebra D q) :=
  (isSubcoalgebra_coordinateAlgebra D q).hopfAlgebra (comp_antipode_mem_coordinateAlgebra D q)

/-- **The comultiplication of `O_q`**: `Δ(c_{φ,m}) = ∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}` for a matrix
coefficient of a finite-dimensional type-1 weight module `V` and any finite basis `b` of `V`. -/
theorem coordinateAlgebra_comul_matrixCoefficient {V : Type*} [AddCommGroup V] [Module K V]
    [Module U V] [IsScalarTower K U V] [Module.Finite K V] (hV : IsTypeOneWeightModule D q V)
    {κ : Type*} [Fintype κ] (b : Module.Basis κ K V) (φ : Module.Dual K V) (m : V) :
    Coalgebra.comul (R := K)
        (⟨matrixCoefficient U φ m, matrixCoefficient_mem_coordinateAlgebra D q hV φ m⟩ :
          coordinateAlgebra D q) =
      ∑ i, (⟨matrixCoefficient U φ (b i), matrixCoefficient_mem_coordinateAlgebra D q hV φ (b i)⟩ :
          coordinateAlgebra D q) ⊗ₜ
        (⟨matrixCoefficient U (b.coord i) m,
          matrixCoefficient_mem_coordinateAlgebra D q hV (b.coord i) m⟩ : coordinateAlgebra D q) :=
  ((isSubcoalgebra_coordinateAlgebra D q).coalgebra_comul_apply _).trans <|
    (isSubcoalgebra_coordinateAlgebra D q).comul_matrixCoefficient U
    (matrixCoefficientSubmodule_le U fun φ m => matrixCoefficient_mem_coordinateAlgebra D q hV φ m)
    b φ m

end TauCeti.QuantizedEnvelopingAlgebra
