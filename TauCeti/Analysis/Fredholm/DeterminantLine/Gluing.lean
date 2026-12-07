/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.DirectSum
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.LinearAlgebra.Determinant.DirectSum.Comm
import TauCeti.LinearAlgebra.Determinant.Segment
import TauCeti.LinearAlgebra.Determinant.ShortExactProd
import TauCeti.LinearAlgebra.Ray

/-!
# The determinant-line isomorphism of stabilized linear gluing

Linear gluing compares an operator `D` with two pieces `D₁` and `D₂` through finite
stabilizations. Let `ι₁ : S₁ → F₁` and `ι₂ : S₂ → F₂` be finite-dimensional stabilizers making
`D₁.coprod ι₁` and `D₂.coprod ι₂` onto, with stabilized kernels `K₁ = ker (D₁.coprod ι₁)` and
`K₂ = ker (D₂.coprod ι₂)`, and let `j : S₁ × S₂ → F` be a stabilizer of `D` by the product of the
two stabilizing spaces, with `D.coprod j` onto and stabilized kernel `K = ker (D.coprod j)`. The
analytic gluing construction supplies a linear isomorphism `g : K₁ × K₂ ≃ K` of stabilized
kernels. Through the normalized stabilization isomorphisms
`ContinuousLinearMap.detLineStabilizationEquiv`, the determinant lines of the three operators are

`det D₁ ≃ det K₁ ⊗ (det S₁)^*`, `det D₂ ≃ det K₂ ⊗ (det S₂)^*`, `det D ≃ det K ⊗ (det (S₁ × S₂))^*`,

and gathering the factors of the pieces (`TauCeti.detLineTensorDualProdEquiv`) and transporting
the kernel factor along `g` gives the **ordered gluing isomorphism**

`det D₁ ⊗ det D₂ ≃ det D`

(`ContinuousLinearMap.detLineGluingEquiv`). The order `D₁`, `D₂` and `S₁`, `S₂` is part of the
data, and the isomorphism carries the Koszul sign `(-1) ^ (dim S₁ * (dim K₂ + dim S₂))`; its value
on the stabilization isomorphisms of the pieces is
`ContinuousLinearMap.detLineGluingEquiv_detLineStabilizationEquiv_tmul`.

The sign is the one for which gluing with no analytic content is the direct sum. If `D` is the
direct sum `D₁ ⊕ D₂`, stabilized by `ι₁ ⊕ ι₂`, and `g` is the identification of its stabilized
kernel with `K₁ × K₂` (`ContinuousLinearMap.kerCoprodProdMapEquiv`), the gluing isomorphism is the
inverse of the normalized direct sum isomorphism
`(-1) ^ (dim coker D₁ * dim coker D₂) • LinearMap.detLineProdMapEquiv`
(`ContinuousLinearMap.detLineGluingEquiv_kerCoprodProdMapEquiv`), which depends neither on the
stabilizers nor on the sign conventions of the stabilizations. The construction also depends on
the kernel isomorphism `g` only through the determinant of a change of `g`: replacing `g` by
`g'` multiplies it by `det (g⁻¹ ∘ g')` (`ContinuousLinearMap.detLineGluingEquiv_apply_eq_det_smul`).
Over `ℝ`, if the segment between `g` and `g'` consists of isomorphisms, this determinant is
positive (`ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul`), so the transported
orientation does not change. This applies to kernel isomorphisms given by a family of maps affine
in a right inverse `Q` of `D.coprod j` and bijective along the segment between two right inverses,
as the gluing maps of analytic gluing are between right inverses of norm at most `C`: the two
right inverses give the same orientation
(`ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul_of_rightInverse`). Through
`g`, the stabilization sequence of `D` becomes an exact sequence
`0 → ker D → K₁ × K₂ → S₁ × S₂ → coker D → 0`, and the gluing isomorphism is its four-term
isomorphism up to sign
(`ContinuousLinearMap.detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv`).

The isomorphism does not depend on the stabilizers. Enlarge `S₁` and `S₂` along injective maps
`κᵢ : Sᵢ → Sᵢ'` compatible with the stabilizers, and let `g' : K₁' × K₂' ≃ K'` be a kernel
isomorphism for the larger stabilizers which extends `g` along the inclusions of stabilized
kernels and preserves stabilizer components modulo the smaller stabilizers. Then `g` and `g'`
give the same gluing isomorphism
(`ContinuousLinearMap.detLineGluingEquiv_eq_of_kerCoprodMap`). No sign appears: the Koszul sign
`(-1) ^ (dim S₁ * (dim K₂ + dim S₂))` of the definition changes under the enlargement exactly by
the sign of moving the new directions of `S₁'` past those of the second piece. The compatible
`g'` is not constructed in this abstract setting. For the glued operator on a cylinder, where `g`
is the gluing map of a right inverse `Q`, the enlarged right inverse `(id × (κ₁ × κ₂)) ∘ Q`
supplies it (`TauCeti.StripSobolev.gluingDetLineEquiv_rightInverse_prodMap_comp`).

Gluing in the opposite order is the same up to the exchange of the factors and the sign of
exchanging the summands of a direct sum. If `D` is stabilized by `j'` on `S₂ × S₁` with
`j' (s₂, s₁) = j (s₁, s₂)`, and `g' : K₂ × K₁ ≃ K'` agrees with `g` up to the swap and the
reparametrization of the stabilized kernels of `D`, then gluing `D₂` to `D₁` along `g'` sends
`t₂ ⊗ t₁` to `(-1) ^ ((dim ker D₁ + dim coker D₁) * (dim ker D₂ + dim coker D₂))` times the image
of `t₁ ⊗ t₂` under gluing `D₁` to `D₂` along `g`
(`ContinuousLinearMap.detLineGluingEquiv_comm`). The sign is `(-1) ^ (ind D₁ * ind D₂)` and does
not depend on the stabilizers, although the Koszul signs of the two gluing isomorphisms do; the
exchange law of the gathering isomorphism
(`TauCeti.rTensor_detLineCongr_detLineTensorDualProdEquiv_comm`) accounts for the difference.

The isomorphism is compatible with parameters. Over `ℝ`, let `D₁ x`, `D₂ x` and `D x` be
continuous families of operators with fixed stabilizers, and let the kernel isomorphisms `g x` be
restrictions of a continuous family of operators `(E₁ × S₁) × (E₂ × S₂) → E × (S₁ × S₂)`, as the
gluing maps of analytic gluing are. Read in kernel charts with the gluing stabilizers, the gluing
isomorphism is the gathering of the readings of the pieces, transported along the coordinate form
of `g x` and multiplied by a Koszul sign depending only on the charts
(`ContinuousLinearMap.detLineChartEquiv_detLineGluingEquiv_tmul`). The coordinate form depends
continuously on `x`, so gluing carries coherent families of elements of the determinant lines of
the pieces, that is continuous orientations, to a coherent family for `D`
(`TauCeti.IsDetLineCoherentOn.detLineGluingEquiv`), and orientation transport along paths commutes
with gluing (`TauCeti.detLineOrientationTransport_detLineGluingEquiv`).

## Main definitions

* `ContinuousLinearMap.detLineGluingEquiv`: the ordered isomorphism `det D₁ ⊗ det D₂ ≃ det D`
  induced by an isomorphism `K₁ × K₂ ≃ K` of stabilized kernels.

## Main results

* `ContinuousLinearMap.detLineGluingEquiv_detLineStabilizationEquiv_tmul`: its value on the
  stabilization isomorphisms of the pieces.
* `ContinuousLinearMap.detLineGluingEquiv_apply_eq_det_smul`: changing the kernel isomorphism
  multiplies it by the determinant of the change.
* `ContinuousLinearMap.detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv`:
  it is the four-term isomorphism of the exact sequence
  `0 → ker D → K₁ × K₂ → S₁ × S₂ → coker D → 0` defined by `g`, up to sign.
* `ContinuousLinearMap.detLineGluingEquiv_kerCoprodProdMapEquiv`: for the direct sum and its
  tautological kernel identification it is the inverse of the normalized direct sum isomorphism.
* `ContinuousLinearMap.detLineGluingEquiv_eq_of_kerCoprodMap`: enlarging the stabilizers, with a
  compatible kernel isomorphism, does not change it.
* `ContinuousLinearMap.detLineGluingEquiv_comm`: gluing in the opposite order changes it by the
  exchange of the factors and the sign `(-1) ^ (ind D₁ * ind D₂)`.
* `ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul`: over `ℝ`, kernel
  isomorphisms joined by a segment of isomorphisms give gluing isomorphisms differing by a
  positive factor.
* `ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul_of_rightInverse`: over `ℝ`,
  kernel isomorphisms affine in a right inverse and bijective along a segment of right inverses
  give gluing isomorphisms differing by a positive factor.
* `ContinuousLinearMap.detLineChartEquiv_detLineGluingEquiv_tmul`: read in kernel charts with the
  gluing stabilizers, it is the gathering of the readings of the pieces transported along the
  coordinate form `G₁ × G₂ ≃ G` of `g`, up to a Koszul sign depending only on the charts.
* `TauCeti.IsDetLineCoherentOn.detLineGluingEquiv`: gluing coherent families along kernel
  isomorphisms which restrict a continuous family of ambient maps gives a coherent family.
* `TauCeti.detLineOrientationTransport_detLineGluingEquiv`: orientation transport commutes with
  gluing.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles and stabilization).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368.
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {𝕜 E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*} [Field 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup S₁] [Module 𝕜 S₁] [TopologicalSpace S₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup S₂] [Module 𝕜 S₂] [TopologicalSpace S₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E₁ →L[𝕜] F₁} {ι₁ : S₁ →L[𝕜] F₁} {D₂ : E₂ →L[𝕜] F₂} {ι₂ : S₂ →L[𝕜] F₂}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 S₁]
  [FiniteDimensional 𝕜 D₂.ker] [FiniteDimensional 𝕜 S₂]

section Gluing

variable {D : E →L[𝕜] F} {j : S₁ × S₂ →L[𝕜] F}

/-- **The ordered determinant-line isomorphism of stabilized linear gluing.** Let `D₁.coprod ι₁`
and `D₂.coprod ι₂` be onto, with finite-dimensional stabilizing spaces `S₁` and `S₂` and
stabilized kernels `K₁ = ker (D₁.coprod ι₁)` and `K₂ = ker (D₂.coprod ι₂)`, and let `D.coprod j`
be onto for a stabilizer `j` of `D` by `S₁ × S₂`. An isomorphism `g : K₁ × K₂ ≃ K` onto the
stabilized kernel `K = ker (D.coprod j)` of `D` induces

`det D₁ ⊗ det D₂ ≃ det D`:

read `det Dᵢ` as `det Kᵢ ⊗ (det Sᵢ)^*` by the normalized stabilization isomorphisms
(`ContinuousLinearMap.detLineStabilizationEquiv`), gather the two factors into
`det (K₁ × K₂) ⊗ (det (S₁ × S₂))^*` (`TauCeti.detLineTensorDualProdEquiv`), transport the kernel
factor along `g`, read the result as `det D`, and multiply by the Koszul sign
`(-1) ^ (dim S₁ * (dim K₂ + dim S₂))`. The sign makes the direct sum with its tautological kernel
identification glue to the normalized direct sum isomorphism
(`ContinuousLinearMap.detLineGluingEquiv_kerCoprodProdMapEquiv`). The kernel of `D` is
finite-dimensional, since `g` makes the stabilized kernel of `D` finite-dimensional. -/
noncomputable def detLineGluingEquiv (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker) :
    (D₁ : E₁ →ₗ[𝕜] F₁).detLine ⊗[𝕜] (D₂ : E₂ →ₗ[𝕜] F₂).detLine ≃ₗ[𝕜]
      (D : E →ₗ[𝕜] F).detLine :=
  haveI : FiniteDimensional 𝕜 (D.coprod j).ker := g.finiteDimensional
  haveI := finiteDimensional_ker_of_finiteDimensional_ker_coprod D j
  TensorProduct.congr (detLineStabilizationEquiv D₁ ι₁ h₁).symm
      (detLineStabilizationEquiv D₂ ι₂ h₂).symm ≪≫ₗ
    TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ ≪≫ₗ
    LinearEquiv.rTensor _ g.detLineCongr ≪≫ₗ
    detLineStabilizationEquiv D j h ≪≫ₗ
    LinearEquiv.smulOfUnit ((-1) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂)))

/-- `ContinuousLinearMap.detLineGluingEquiv` is the composite of the inverse stabilization
isomorphisms of the pieces, the gathering isomorphism `TauCeti.detLineTensorDualProdEquiv`, the
transport along `g`, the stabilization isomorphism of `D` and the Koszul sign. -/
theorem detLineGluingEquiv_def [FiniteDimensional 𝕜 D.ker] (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker) :
    detLineGluingEquiv h₁ h₂ h g =
      TensorProduct.congr (detLineStabilizationEquiv D₁ ι₁ h₁).symm
          (detLineStabilizationEquiv D₂ ι₂ h₂).symm ≪≫ₗ
        TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ ≪≫ₗ
        LinearEquiv.rTensor _ g.detLineCongr ≪≫ₗ
        detLineStabilizationEquiv D j h ≪≫ₗ
        LinearEquiv.smulOfUnit
          ((-1) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂))) :=
  (rfl)

/-- **The gluing isomorphism on stabilizations of the pieces.** For `x₁` in
`det K₁ ⊗ (det S₁)^*` and `x₂` in `det K₂ ⊗ (det S₂)^*`, the gluing isomorphism sends the tensor
product of their images in `det D₁` and `det D₂` to the image in `det D` of their product
(`TauCeti.detLineTensorDualProdEquiv`) transported along `g`, times
`(-1) ^ (dim S₁ * (dim K₂ + dim S₂))`. -/
theorem detLineGluingEquiv_detLineStabilizationEquiv_tmul [FiniteDimensional 𝕜 D.ker]
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (x₁ : TauCeti.detLine 𝕜 (D₁.coprod ι₁).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 S₁))
    (x₂ : TauCeti.detLine 𝕜 (D₂.coprod ι₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 S₂)) :
    detLineGluingEquiv h₁ h₂ h g
        (detLineStabilizationEquiv D₁ ι₁ h₁ x₁ ⊗ₜ detLineStabilizationEquiv D₂ ι₂ h₂ x₂) =
      (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂)) •
        detLineStabilizationEquiv D j h (LinearEquiv.rTensor _ g.detLineCongr
          (TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ (x₁ ⊗ₜ x₂))) := by
  simp [detLineGluingEquiv_def, LinearEquiv.smulOfUnit, Units.smul_def]

/-- **Changing the kernel isomorphism.** Replacing the isomorphism `g : K₁ × K₂ ≃ K` of stabilized
kernels by `g'` multiplies the gluing isomorphism by the determinant of the automorphism
`g⁻¹ ∘ g'` of `K₁ × K₂`. Over `ℝ`, two kernel isomorphisms therefore induce the same orientation
transport exactly when this determinant is positive. -/
theorem detLineGluingEquiv_apply_eq_det_smul (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (g g' : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (t : (D₁ : E₁ →ₗ[𝕜] F₁).detLine ⊗[𝕜] (D₂ : E₂ →ₗ[𝕜] F₂).detLine) :
    detLineGluingEquiv h₁ h₂ h g' t =
      LinearMap.det (g'.trans g.symm).toLinearMap •
        detLineGluingEquiv h₁ h₂ h g t := by
  have : FiniteDimensional 𝕜 (D.coprod j).ker := g.finiteDimensional
  have := finiteDimensional_ker_of_finiteDimensional_ker_coprod D j
  -- On the determinant line of `K₁ × K₂`, transport along `g'` is transport along the
  -- automorphism `g⁻¹ ∘ g'`, which is multiplication by its determinant, followed by `g`.
  have hg := LinearEquiv.rTensor_detLineCongr_apply_eq_det_smul (X := Dual 𝕜
    (TauCeti.detLine 𝕜 (S₁ × S₂))) g g'
  simp only [detLineGluingEquiv_def, LinearEquiv.trans_apply, hg, map_smul]

/-- **The gluing isomorphism and the exact sequence of gluing.** Let `fK : ker D → K₁ × K₂` and
`b : K₁ × K₂ → S₁ × S₂` be the maps through which `g` identifies the stabilization sequence
`0 → ker D → K → S₁ × S₂ → coker D → 0` of `D` with an exact sequence

`0 → ker D → K₁ × K₂ → S₁ × S₂ → coker D → 0`:

`g ∘ fK` is the inclusion of `ker D` and `b` is the stabilizer component of `g`. Then the gluing
isomorphism, on the stabilization isomorphisms of the pieces, is the four-term isomorphism
(`TauCeti.detLineFourTermEquiv`) of this sequence applied to the product of `x₁` and `x₂`, times
the sign `(-1) ^ (dim S₁ * (dim K₂ + dim S₂) + dim coker D * dim (S₁ × S₂))`. -/
theorem detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv
    [FiniteDimensional 𝕜 D.ker] (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    {fK : D.ker →ₗ[𝕜] (D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker}
    {b : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) →ₗ[𝕜] S₁ × S₂}
    (hfK : ∀ v, g (fK v) = kerCoprodHom D j v) (hb : ∀ k, b k = parameterProj D j (g k))
    (hf : Function.Injective fK) (hfb : Function.Exact fK b)
    (hbc : Function.Exact b (parameterToCoker D j))
    (x₁ : TauCeti.detLine 𝕜 (D₁.coprod ι₁).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 S₁))
    (x₂ : TauCeti.detLine 𝕜 (D₂.coprod ι₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 S₂)) :
    detLineGluingEquiv h₁ h₂ h g
        (detLineStabilizationEquiv D₁ ι₁ h₁ x₁ ⊗ₜ detLineStabilizationEquiv D₂ ι₂ h₂ x₂) =
      (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂) +
          finrank 𝕜 (F ⧸ D.range) * finrank 𝕜 (S₁ × S₂)) •
        TauCeti.detLineFourTermEquiv hf hfb hbc
          ((parameterToCoker_surjective_iff_coprod_surjective D j).2 h)
          (TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ (x₁ ⊗ₜ x₂)) := by
  -- `g` is an isomorphism from the given sequence to the stabilization sequence of `D`.
  have hcongr := TauCeti.detLineFourTermEquiv_congr hf hfb hbc
    ((parameterToCoker_surjective_iff_coprod_surjective D j).2 h)
    (kerCoprodHom_injective D j) (exact_kerCoprodHom_parameterProj D j)
    (exact_parameterProj_parameterToCoker D j)
    ((parameterToCoker_surjective_iff_coprod_surjective D j).2 h)
    (LinearEquiv.refl 𝕜 _) g (LinearEquiv.refl 𝕜 _) (LinearEquiv.refl 𝕜 _)
    (LinearMap.ext fun v ↦ (hfK v).symm) (LinearMap.ext fun k ↦ (hb k).symm) rfl
    (TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ (x₁ ⊗ₜ x₂))
  simp only [LinearEquiv.detLineCongr_refl, LinearEquiv.refl_symm, LinearEquiv.dualMap_refl,
    TensorProduct.congr_refl_refl, LinearEquiv.refl_apply] at hcongr
  -- `LinearEquiv.rTensor` is by definition `TensorProduct.congr` with the identity on the right.
  have hr : TensorProduct.congr g.detLineCongr (LinearEquiv.refl 𝕜 _) =
      LinearEquiv.rTensor (Dual 𝕜 (TauCeti.detLine 𝕜 (S₁ × S₂))) g.detLineCongr := rfl
  rw [hr] at hcongr
  rw [detLineGluingEquiv_detLineStabilizationEquiv_tmul, detLineStabilizationEquiv_apply,
    detLineCoprodEquiv_def, smul_smul, ← pow_add, hcongr]

section ChangeOfStabilizer

/-! ### Changing the stabilizers -/

/-- The sign bookkeeping of a change of stabilizers: with `dim Sᵢ' = sᵢ + qᵢ` and
`dim K₂' = k₂ + q₂`, the Koszul and four-term signs of the larger stabilizers are those of the
smaller ones times the signs of the cancellations, since the exponents differ by
`2 * q₂ * (s₁ + q₁)`. -/
private theorem neg_one_pow_stabilizerChange {R : Type*} [Monoid R] [HasDistribNeg R]
    (s₁ q₁ k₂ s₂ q₂ c : ℕ) :
    (-1 : R) ^ ((s₁ + q₁) * (k₂ + q₂ + (s₂ + q₂)) + c * (s₁ + q₁ + (s₂ + q₂))) =
      (-1) ^ (s₁ * (k₂ + s₂) + c * (s₁ + s₂)) *
        ((-1) ^ ((k₂ + s₂) * q₁) * (-1) ^ (c * (q₁ + q₂))) := by
  rw [← pow_add, ← pow_add, show (s₁ + q₁) * (k₂ + q₂ + (s₂ + q₂)) + c * (s₁ + q₁ + (s₂ + q₂)) =
    s₁ * (k₂ + s₂) + c * (s₁ + s₂) + ((k₂ + s₂) * q₁ + c * (q₁ + q₂)) + 2 * (q₂ * (s₁ + q₁)) by
    ring, pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

variable {S₁' S₂' : Type*} [AddCommGroup S₁'] [Module 𝕜 S₁'] [TopologicalSpace S₁']
  [AddCommGroup S₂'] [Module 𝕜 S₂'] [TopologicalSpace S₂'] [FiniteDimensional 𝕜 S₁']
  [FiniteDimensional 𝕜 S₂'] {ι₁' : S₁' →L[𝕜] F₁} {ι₂' : S₂' →L[𝕜] F₂}
  {κ₁ : S₁ →ₗ[𝕜] S₁'} {κ₂ : S₂ →ₗ[𝕜] S₂'} {j' : S₁' × S₂' →L[𝕜] F}

omit [TopologicalSpace S₁] [ContinuousAdd F] [TopologicalSpace S₁'] in
/-- The signs of a change of stabilizers, in terms of the dimensions of `Sᵢ`, `Sᵢ'`, `K₂`, `K₂'`
and `coker D`: since `dim Sᵢ' = dim Sᵢ + dim Qᵢ` and `dim K₂' = dim K₂ + dim Q₂` for
`Qᵢ = Sᵢ' ⧸ range κᵢ`, this is `neg_one_pow_stabilizerChange`. -/
private theorem neg_one_pow_finrank_stabilizerChange (h₂ : Function.Surjective (D₂.coprod ι₂))
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) (hκ₁' : Function.Injective κ₁)
    (hκ₂' : Function.Injective κ₂) :
    (-1 : 𝕜) ^ (finrank 𝕜 S₁' * (finrank 𝕜 (D₂.coprod ι₂').ker + finrank 𝕜 S₂') +
        finrank 𝕜 (F ⧸ D.range) * finrank 𝕜 (S₁' × S₂')) =
      (-1) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂) +
          finrank 𝕜 (F ⧸ D.range) * finrank 𝕜 (S₁ × S₂)) *
        ((-1) ^ ((finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂) *
            finrank 𝕜 (S₁' ⧸ LinearMap.range κ₁)) *
          (-1) ^ (finrank 𝕜 (F ⧸ D.range) *
            finrank 𝕜 ((S₁' ⧸ LinearMap.range κ₁) × (S₂' ⧸ LinearMap.range κ₂)))) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    (LinearMap.exact_map_mkQ_range κ₁).finrank_eq_add hκ₁' (Submodule.mkQ_surjective _),
    (LinearMap.exact_map_mkQ_range κ₂).finrank_eq_add hκ₂' (Submodule.mkQ_surjective _),
    (exact_kerCoprodMap hκ₂).finrank_eq_add (kerCoprodMap_injective hκ₂ hκ₂')
      (surjective_mkQ_comp_parameterProj hκ₂ h₂)]
  exact neg_one_pow_stabilizerChange _ _ _ _ _ _

/-- The four-term isomorphisms of the gluing sequences
`0 → ker D → K₁ × K₂ → S₁ × S₂ → coker D → 0` and `0 → ker D → K₁' × K₂' → S₁' × S₂' → coker D → 0`
of a stabilizer change, evaluated on the gathered stabilized data of the pieces, agree up to the
signs of cancelling `Q₁ = S₁' ⧸ range κ₁` and `Q₂ = S₂' ⧸ range κ₂`: the gathered change of
stabilizer of the pieces is the cancellation of `Q₁ × Q₂`
(`TauCeti.detLineShortExactCancelEquiv_prodMap`), which relates the two four-term isomorphisms
(`TauCeti.detLineFourTermEquiv_detLineShortExactCancelEquiv`). -/
private theorem detLineFourTermEquiv_detLineCoprodMapEquiv_tmul [FiniteDimensional 𝕜 D.ker]
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j)) (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) (hκ : ∀ l, j' (κ₁.prodMap κ₂ l) = j l)
    (hκ₁' : Function.Injective κ₁) (hκ₂' : Function.Injective κ₂)
    {fK : D.ker →ₗ[𝕜] (D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker}
    {b : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) →ₗ[𝕜] S₁ × S₂}
    {fK' : D.ker →ₗ[𝕜] (D₁.coprod ι₁').ker × (D₂.coprod ι₂').ker}
    {b' : ((D₁.coprod ι₁').ker × (D₂.coprod ι₂').ker) →ₗ[𝕜] S₁' × S₂'}
    (hf : Function.Injective fK) (hfb : Function.Exact fK b)
    (hbc : Function.Exact b (parameterToCoker D j)) (hf' : Function.Injective fK')
    (hfb' : Function.Exact fK' b') (hbc' : Function.Exact b' (parameterToCoker D j'))
    (hJf : (kerCoprodMap D₁ hκ₁).prodMap (kerCoprodMap D₂ hκ₂) ∘ₗ fK = fK')
    (hbJ : b' ∘ₗ (kerCoprodMap D₁ hκ₁).prodMap (kerCoprodMap D₂ hκ₂) = κ₁.prodMap κ₂ ∘ₗ b)
    (hb₁ : ∀ k, (b' k).1 - parameterProj D₁ ι₁' k.1 ∈ LinearMap.range κ₁)
    (hb₂ : ∀ k, (b' k).2 - parameterProj D₂ ι₂' k.2 ∈ LinearMap.range κ₂)
    (y₁ : TauCeti.detLine 𝕜 (D₁.coprod ι₁').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 S₁'))
    (y₂ : TauCeti.detLine 𝕜 (D₂.coprod ι₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 S₂')) :
    TauCeti.detLineFourTermEquiv hf hfb hbc
        ((parameterToCoker_surjective_iff_coprod_surjective D j).2 h)
        (TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _
          (detLineCoprodMapEquiv D₁ hκ₁ hκ₁' h₁ y₁ ⊗ₜ detLineCoprodMapEquiv D₂ hκ₂ hκ₂' h₂ y₂)) =
      ((-1 : 𝕜) ^ ((finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂) *
          finrank 𝕜 (S₁' ⧸ LinearMap.range κ₁)) *
        (-1) ^ (finrank 𝕜 (F ⧸ D.range) *
          finrank 𝕜 ((S₁' ⧸ LinearMap.range κ₁) × (S₂' ⧸ LinearMap.range κ₂)))) •
        TauCeti.detLineFourTermEquiv hf' hfb' hbc'
          ((parameterToCoker_surjective_iff_coprod_surjective D j').2
            (surjective_coprod_of_comp hκ h))
          (TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ (y₁ ⊗ₜ y₂)) := by
  -- The exact sequences `0 → K₁ × K₂ → K₁' × K₂' → Q₁ × Q₂ → 0` and
  -- `0 → S₁ × S₂ → S₁' × S₂' → Q₁ × Q₂ → 0`, products of those of the two pieces.
  set J := (kerCoprodMap D₁ hκ₁).prodMap (kerCoprodMap D₂ hκ₂)
  set P := ((LinearMap.range κ₁).mkQ ∘ₗ
      (parameterProj D₁ ι₁' : (D₁.coprod ι₁').ker →ₗ[𝕜] S₁')).prodMap
    ((LinearMap.range κ₂).mkQ ∘ₗ (parameterProj D₂ ι₂' : (D₂.coprod ι₂').ker →ₗ[𝕜] S₂'))
  set π := (LinearMap.range κ₁).mkQ.prodMap (LinearMap.range κ₂).mkQ
  have hJ : Function.Injective J :=
    (kerCoprodMap_injective hκ₁ hκ₁').prodMap (kerCoprodMap_injective hκ₂ hκ₂')
  have hJP : Function.Exact J P := (exact_kerCoprodMap hκ₁).prodMap (exact_kerCoprodMap hκ₂)
  have hP : Function.Surjective P := (surjective_mkQ_comp_parameterProj hκ₁ h₁).prodMap
    (surjective_mkQ_comp_parameterProj hκ₂ h₂)
  have hκι : Function.Injective (κ₁.prodMap κ₂) := hκ₁'.prodMap hκ₂'
  have hκπ : Function.Exact (κ₁.prodMap κ₂) π :=
    (LinearMap.exact_map_mkQ_range κ₁).prodMap (LinearMap.exact_map_mkQ_range κ₂)
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)
  have hπb : π ∘ₗ b' = P := LinearMap.ext fun k ↦
    Prod.ext ((Submodule.Quotient.eq _).2 (hb₁ k)) ((Submodule.Quotient.eq _).2 (hb₂ k))
  have hjπ : Function.Exact J (π ∘ₗ b') := hπb ▸ hJP
  have hπb' : Function.Surjective (π ∘ₗ b') := hπb ▸ hP
  -- Cancelling `Q₁ × Q₂` depends on the quotient map `π ∘ b'` only through the map `P`.
  have hcancel : ∀ G, G = P → ∀ (h₁ : Function.Exact J G) (h₂ : Function.Surjective G),
      TauCeti.detLineShortExactCancelEquiv hJ h₁ h₂ hκι hκπ hπ =
        TauCeti.detLineShortExactCancelEquiv hJ hJP hP hκι hκπ hπ := by
    rintro _ rfl _ _
    rfl
  -- The gathered changes of stabilizer of the pieces are the cancellation of `Q₁ × Q₂`.
  have hprod := TauCeti.detLineShortExactCancelEquiv_prodMap (kerCoprodMap_injective hκ₁ hκ₁')
    (exact_kerCoprodMap hκ₁) (surjective_mkQ_comp_parameterProj hκ₁ h₁)
    (kerCoprodMap_injective hκ₂ hκ₂') (exact_kerCoprodMap hκ₂)
    (surjective_mkQ_comp_parameterProj hκ₂ h₂) hκ₁' (LinearMap.exact_map_mkQ_range κ₁)
    (Submodule.mkQ_surjective _) hκ₂' (LinearMap.exact_map_mkQ_range κ₂)
    (Submodule.mkQ_surjective _) y₁ y₂
  rw [← detLineCoprodMapEquiv_def hκ₁ hκ₁' h₁, ← detLineCoprodMapEquiv_def hκ₂ hκ₂' h₂] at hprod
  -- Cancelling `Q₁ × Q₂` relates the two four-term isomorphisms. The rewriting is by `simp`:
  -- `rw` here spends its time checking the motive.
  have hmid := TauCeti.detLineFourTermEquiv_detLineShortExactCancelEquiv hf hfb hbc
    ((parameterToCoker_surjective_iff_coprod_surjective D j).2 h) hf' hfb' hbc'
    ((parameterToCoker_surjective_iff_coprod_surjective D j').2 (surjective_coprod_of_comp hκ h))
    hJ hjπ hπb' hκι hκπ hπ hJf hbJ (LinearMap.ext fun l ↦ by
      rw [LinearMap.comp_apply, parameterToCoker_apply, parameterToCoker_apply, hκ])
    (TauCeti.detLineTensorDualProdEquiv 𝕜 (D₁.coprod ι₁').ker S₁' (D₂.coprod ι₂').ker S₂'
      (y₁ ⊗ₜ y₂))
  simp only [hcancel (π ∘ₗ b') hπb hjπ hπb', hprod, LinearEquiv.map_smul] at hmid
  have hmid' := congrArg (fun x ↦ (-1 : 𝕜) ^ ((finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂) *
      finrank 𝕜 (S₁' ⧸ LinearMap.range κ₁)) • x) hmid
  simpa only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] using hmid'

/-- **The gluing isomorphism does not depend on the stabilizers.** Enlarge the stabilizers along
injective maps `κ₁ : S₁ → S₁'` and `κ₂ : S₂ → S₂'` with `ι₁' ∘ κ₁ = ι₁`, `ι₂' ∘ κ₂ = ι₂` and
`j' ∘ (κ₁ × κ₂) = j`, so that the stabilized kernels `K₁ × K₂` and `K` embed in `K₁' × K₂'` and
`K'` by `(x, l) ↦ (x, κ l)` (`ContinuousLinearMap.kerCoprodMap`). Let `g' : K₁' × K₂' ≃ K'` be a
kernel isomorphism extending `g` along these inclusions whose stabilizer components agree with
those of its argument modulo the smaller stabilizers. Then `g'` and `g` induce the same gluing
isomorphism `det D₁ ⊗ det D₂ ≃ det D`. -/
theorem detLineGluingEquiv_eq_of_kerCoprodMap (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    (hκ : ∀ l, j' (κ₁.prodMap κ₂ l) = j l) (hκ₁' : Function.Injective κ₁)
    (hκ₂' : Function.Injective κ₂)
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (g' : ((D₁.coprod ι₁').ker × (D₂.coprod ι₂').ker) ≃ₗ[𝕜] (D.coprod j').ker)
    (hg : ∀ k₁ k₂, g' (kerCoprodMap D₁ hκ₁ k₁, kerCoprodMap D₂ hκ₂ k₂) =
      kerCoprodMap D hκ (g (k₁, k₂)))
    (hg₁ : ∀ k, (parameterProj D j' (g' k)).1 - parameterProj D₁ ι₁' k.1 ∈ LinearMap.range κ₁)
    (hg₂ : ∀ k, (parameterProj D j' (g' k)).2 - parameterProj D₂ ι₂' k.2 ∈ LinearMap.range κ₂) :
    detLineGluingEquiv (surjective_coprod_of_comp hκ₁ h₁) (surjective_coprod_of_comp hκ₂ h₂)
        (surjective_coprod_of_comp hκ h) g' = detLineGluingEquiv h₁ h₂ h g := by
  have : FiniteDimensional 𝕜 (D.coprod j).ker := g.finiteDimensional
  have := finiteDimensional_ker_of_finiteDimensional_ker_coprod D j
  -- Through `g` and `g'`, the stabilization sequences of `D` become the four-term exact sequences
  -- `0 → ker D → K₁ × K₂ → S₁ × S₂ → coker D → 0` and its analogue for the larger stabilizers,
  -- and the inclusions of stabilized kernels and stabilizers map the first to the second.
  set fK := g.symm.toLinearMap ∘ₗ (kerCoprodHom D j : D.ker →ₗ[𝕜] (D.coprod j).ker)
  set b := (parameterProj D j : (D.coprod j).ker →ₗ[𝕜] S₁ × S₂) ∘ₗ g.toLinearMap
  set fK' := g'.symm.toLinearMap ∘ₗ (kerCoprodHom D j' : D.ker →ₗ[𝕜] (D.coprod j').ker)
  set b' := (parameterProj D j' : (D.coprod j').ker →ₗ[𝕜] S₁' × S₂') ∘ₗ g'.toLinearMap
  have hf := injective_symm_comp_kerCoprodHom D j g
  have hfb := exact_symm_comp_kerCoprodHom_parameterProj_comp D j g
  have hbc := exact_parameterProj_comp_parameterToCoker D j g.surjective
  have hf' := injective_symm_comp_kerCoprodHom D j' g'
  have hfb' := exact_symm_comp_kerCoprodHom_parameterProj_comp D j' g'
  have hbc' := exact_parameterProj_comp_parameterToCoker D j' g'.surjective
  have hJf : (kerCoprodMap D₁ hκ₁).prodMap (kerCoprodMap D₂ hκ₂) ∘ₗ fK = fK' := by
    refine LinearMap.ext fun v ↦ g'.injective ?_
    have hv := hg (g.symm (kerCoprodHom D j v)).1 (g.symm (kerCoprodHom D j v)).2
    rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at hv
    simp only [fK, fK', LinearMap.comp_apply, LinearMap.prodMap_apply, LinearEquiv.coe_toLinearMap,
      coe_coe, LinearEquiv.apply_symm_apply]
    rw [hv]
    exact Subtype.ext (by simp [coe_kerCoprodMap, kerCoprodHom_apply])
  have hbJ : b' ∘ₗ (kerCoprodMap D₁ hκ₁).prodMap (kerCoprodMap D₂ hκ₂) = κ₁.prodMap κ₂ ∘ₗ b := by
    refine LinearMap.ext fun k ↦ ?_
    simp only [b, b', LinearMap.comp_apply, LinearMap.prodMap_apply, LinearEquiv.coe_toLinearMap,
      hg k.1 k.2]
    simp [parameterProj_apply, coe_kerCoprodMap]
  -- Both gluing isomorphisms are four-term isomorphisms of these sequences, up to sign, and the
  -- stabilization isomorphisms of the pieces are compatible with the changes of stabilizer.
  refine LinearEquiv.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']
  | tmul a₁ a₂ =>
  obtain ⟨y₁, rfl⟩ :=
    (detLineStabilizationEquiv D₁ ι₁' (surjective_coprod_of_comp hκ₁ h₁)).surjective a₁
  obtain ⟨y₂, rfl⟩ :=
    (detLineStabilizationEquiv D₂ ι₂' (surjective_coprod_of_comp hκ₂ h₂)).surjective a₂
  have hR := detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv h₁ h₂ h
    g (fK := fK) (b := b) (fun v ↦ by simp [fK]) (fun _ ↦ rfl) hf hfb hbc
    (detLineCoprodMapEquiv D₁ hκ₁ hκ₁' h₁ y₁) (detLineCoprodMapEquiv D₂ hκ₂ hκ₂' h₂ y₂)
  rw [detLineStabilizationEquiv_detLineCoprodMapEquiv,
    detLineStabilizationEquiv_detLineCoprodMapEquiv] at hR
  rw [detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv
    (surjective_coprod_of_comp hκ₁ h₁) (surjective_coprod_of_comp hκ₂ h₂)
    (surjective_coprod_of_comp hκ h) g' (fK := fK') (b := b') (fun v ↦ by simp [fK'])
    (fun _ ↦ rfl) hf' hfb' hbc', hR, detLineFourTermEquiv_detLineCoprodMapEquiv_tmul h₁ h₂ h hκ₁
    hκ₂ hκ hκ₁' hκ₂' hf hfb hbc hf' hfb' hbc' hJf hbJ hg₁ hg₂, smul_smul]
  exact congrArg (· • _) (neg_one_pow_finrank_stabilizerChange h₂ hκ₂ hκ₁' hκ₂')

end ChangeOfStabilizer

section Comm

/-- The parity of `dim K + dim S` for a surjective stabilization `D.coprod ι` with stabilized
kernel `K` is that of `dim ker D + dim coker D`, since `dim K + dim coker D = dim ker D + dim S`. -/
private theorem even_finrank_ker_coprod_add_iff {E' S' F' : Type*} [AddCommGroup E']
    [Module 𝕜 E'] [TopologicalSpace E'] [AddCommGroup S'] [Module 𝕜 S'] [TopologicalSpace S']
    [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [ContinuousAdd F'] {T : E' →L[𝕜] F'}
    {ι : S' →L[𝕜] F'} [FiniteDimensional 𝕜 T.ker] [FiniteDimensional 𝕜 S']
    (h : Function.Surjective (T.coprod ι)) :
    Even (finrank 𝕜 (T.coprod ι).ker + finrank 𝕜 S') ↔
      Even (finrank 𝕜 T.ker + finrank 𝕜 (F' ⧸ T.range)) := by
  have hK := finrank_ker_coprod_add_finrank_range_parameterToCoker T ι
  rw [LinearMap.range_eq_top.mpr ((parameterToCoker_surjective_iff_coprod_surjective T ι).2 h),
    finrank_top] at hK
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- The signs of gluing in the two orders: with `kᵢ = dim Kᵢ` and `sᵢ = dim Sᵢ`, the exponents
`s₂ (k₁ + s₁) + k₁ k₂ + s₁ s₂` and `(k₁ + s₁) (k₂ + s₂) + s₁ (k₂ + s₂)` differ by `2 s₁ k₂`, and
`kᵢ + sᵢ` has the parity of `nᵢ = dim ker Dᵢ + dim coker Dᵢ`. -/
private theorem neg_one_pow_glue_comm {k₁ k₂ s₁ s₂ n₁ n₂ : ℕ} (e₁ : Even (k₁ + s₁) ↔ Even n₁)
    (e₂ : Even (k₂ + s₂) ↔ Even n₂) :
    (-1 : 𝕜) ^ (s₂ * (k₁ + s₁)) * (-1) ^ (k₁ * k₂ + s₁ * s₂) =
      (-1) ^ (n₁ * n₂) * (-1) ^ (s₁ * (k₂ + s₂)) := by
  rw [← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul] at e₁ e₂ ⊢
  tauto

/-- **Commutativity of the gluing isomorphism.** Glue `D₁` to `D₂` along `g : K₁ × K₂ ≃ K`, with
`D` stabilized by `j` on `S₁ × S₂`, or glue `D₂` to `D₁` along `g' : K₂ × K₁ ≃ K'`, with `D`
stabilized by `j'` on `S₂ × S₁`. If the stabilizers agree up to the swap,
`j' (s₂, s₁) = j (s₁, s₂)`, and the kernel isomorphisms are compatible, `g' (k₂, k₁)` being the
reparametrization (`ContinuousLinearMap.kerCoprodMap`) of `g (k₁, k₂)`, then the two isomorphisms
`det D₁ ⊗ det D₂ ≃ det D` and `det D₂ ⊗ det D₁ ≃ det D` differ by the exchange of the factors and
the sign `(-1) ^ (ind D₁ * ind D₂)`, written as
`(-1) ^ ((dim ker D₁ + dim coker D₁) * (dim ker D₂ + dim coker D₂))`. This is the sign of
exchanging the summands of a direct sum
(`LinearMap.detLineProdMapEquiv_detLineCongr_prodComm`); it does not depend on the stabilizers. -/
theorem detLineGluingEquiv_comm {j' : S₂ × S₁ →L[𝕜] F}
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j))
    (hj : ∀ l, j' ((LinearEquiv.prodComm 𝕜 S₁ S₂).toLinearMap l) = j l)
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (g' : ((D₂.coprod ι₂).ker × (D₁.coprod ι₁).ker) ≃ₗ[𝕜] (D.coprod j').ker)
    (hg : ∀ k₁ k₂, g' (k₂, k₁) = kerCoprodMap D hj (g (k₁, k₂)))
    (t₁ : (D₁ : E₁ →ₗ[𝕜] F₁).detLine) (t₂ : (D₂ : E₂ →ₗ[𝕜] F₂).detLine) :
    detLineGluingEquiv h₂ h₁ (surjective_coprod_of_comp hj h) g' (t₂ ⊗ₜ t₁) =
      (-1 : 𝕜) ^ ((finrank 𝕜 D₁.ker + finrank 𝕜 (F₁ ⧸ D₁.range)) *
          (finrank 𝕜 D₂.ker + finrank 𝕜 (F₂ ⧸ D₂.range))) •
        detLineGluingEquiv h₁ h₂ h g (t₁ ⊗ₜ t₂) := by
  have : FiniteDimensional 𝕜 (D.coprod j).ker := g.finiteDimensional
  have := finiteDimensional_ker_of_finiteDimensional_ker_coprod D j
  have h' := surjective_coprod_of_comp hj h
  -- The reparametrization `ContinuousLinearMap.kerCoprodMap` of the stabilized kernels of `D`, as
  -- an isomorphism: through `g` and `g'` it is the swap of `K₁ × K₂`.
  let eS : (D.coprod j).ker ≃ₗ[𝕜] (D.coprod j').ker :=
    g.symm ≪≫ₗ LinearEquiv.prodComm 𝕜 _ _ ≪≫ₗ g'
  have heS (v : (D.coprod j).ker) : eS v = kerCoprodMap D hj v := by
    obtain ⟨⟨k₁, k₂⟩, rfl⟩ := g.surjective v
    simp [eS, hg]
  obtain ⟨x₁, rfl⟩ := (detLineStabilizationEquiv D₁ ι₁ h₁).surjective t₁
  obtain ⟨x₂, rfl⟩ := (detLineStabilizationEquiv D₂ ι₂ h₂).surjective t₂
  -- Through `eS` and the swap of `S₁ × S₂`, the stabilization isomorphisms of `D` for `j'` and
  -- for `j` agree, so both sides are signed multiples of the same element of `det D`.
  have hst := detLineStabilizationEquiv_congrKerCoker (LinearEquiv.refl 𝕜 _) eS
    (LinearEquiv.refl 𝕜 _) (eΛ := LinearEquiv.prodComm 𝕜 S₁ S₂)
    (fun u ↦ Subtype.ext (by simp [heS])) (fun y ↦ by simp [heS])
    (fun l ↦ by simp [parameterToCoker_apply, ← hj]) h h'
  rw [detLineGluingEquiv_detLineStabilizationEquiv_tmul h₂ h₁ h' g',
    detLineGluingEquiv_detLineStabilizationEquiv_tmul h₁ h₂ h g,
    TauCeti.rTensor_detLineCongr_detLineTensorDualProdEquiv_comm g g' eS
      (fun k₁ k₂ ↦ (hg k₁ k₂).trans (heS _).symm),
    map_smul, hst, LinearMap.detLineCongrKerCoker_refl, LinearEquiv.refl_apply, smul_smul,
    smul_smul]
  congr 1
  exact neg_one_pow_glue_comm (even_finrank_ker_coprod_add_iff h₁)
    (even_finrank_ker_coprod_add_iff h₂)

end Comm

section Chart

/-! ### The gluing isomorphism in kernel charts -/

variable {G₁ G₂ G : Type*} [AddCommGroup G₁] [Module 𝕜 G₁] [TopologicalSpace G₁]
  [AddCommGroup G₂] [Module 𝕜 G₂] [TopologicalSpace G₂] [AddCommGroup G] [Module 𝕜 G]
  [TopologicalSpace G] [FiniteDimensional 𝕜 G₁] [FiniteDimensional 𝕜 G₂] [FiniteDimensional 𝕜 G]
  {q₁ : E₁ × S₁ →L[𝕜] G₁} {q₂ : E₂ × S₂ →L[𝕜] G₂} {q : E × (S₁ × S₂) →L[𝕜] G}

/-- **The gluing isomorphism in kernel charts.** Let `(ι₁, q₁)`, `(ι₂, q₂)` and `(j, q)` be kernel
charts of `D₁`, `D₂` and `D` whose stabilizers are those of the gluing, so that `qᵢ` identifies
the stabilized kernel `Kᵢ` with `Gᵢ` and `q` identifies `K` with `G`. Read in these charts, the
gluing isomorphism along `g : K₁ × K₂ ≃ K` sends the readings of `v₁` and `v₂` to the reading of
their glued element: it gathers them into `det (G₁ × G₂) ⊗ (det (S₁ × S₂))^*`
(`TauCeti.detLineTensorDualProdEquiv`), transports the first factor along the isomorphism
`G₁ × G₂ ≃ K₁ × K₂ ≃ K ≃ G` induced by `g` and the coordinates, and multiplies by the Koszul sign
`(-1) ^ (dim S₁ * (dim G₂ + dim S₂))`. The sign only involves the chart spaces, since
`dim K₂ = dim G₂`. -/
theorem detLineChartEquiv_detLineGluingEquiv_tmul (h₁ : ((D₁.coprod ι₁).prod q₁).IsInvertible)
    (h₂ : ((D₂.coprod ι₂).prod q₂).IsInvertible) (h : ((D.coprod j).prod q).IsInvertible)
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (v₁ : (D₁ : E₁ →ₗ[𝕜] F₁).detLine) (v₂ : (D₂ : E₂ →ₗ[𝕜] F₂).detLine) :
    detLineChartEquiv D j q h (detLineGluingEquiv (surjective_of_isInvertible_prod h₁)
        (surjective_of_isInvertible_prod h₂) (surjective_of_isInvertible_prod h) g (v₁ ⊗ₜ v₂)) =
      (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 G₂ + finrank 𝕜 S₂)) •
        LinearEquiv.rTensor _ ((((kerEquivOfProd _ q₁ h₁).toLinearEquiv.prodCongr
            (kerEquivOfProd _ q₂ h₂).toLinearEquiv).trans g).trans
              (kerEquivOfProd _ q h).toLinearEquiv.symm).detLineCongr
          (TauCeti.detLineTensorDualProdEquiv 𝕜 G₁ S₁ G₂ S₂
            (detLineChartEquiv D₁ ι₁ q₁ h₁ v₁ ⊗ₜ detLineChartEquiv D₂ ι₂ q₂ h₂ v₂)) := by
  have := finiteDimensional_ker_of_isInvertible_prod_coprod h
  -- Write `vᵢ` as the stabilization isomorphism of `xᵢ`; the chart reads it as `xᵢ` read by `qᵢ`.
  obtain ⟨x₁, rfl⟩ :=
    (detLineStabilizationEquiv D₁ ι₁ (surjective_of_isInvertible_prod h₁)).surjective v₁
  obtain ⟨x₂, rfl⟩ :=
    (detLineStabilizationEquiv D₂ ι₂ (surjective_of_isInvertible_prod h₂)).surjective v₂
  have hsign : (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂)) =
      (-1) ^ (finrank 𝕜 S₁ * (finrank 𝕜 G₂ + finrank 𝕜 S₂)) := by
    rw [(kerEquivOfProd _ q₂ h₂).toLinearEquiv.finrank_eq]
  rw [detLineGluingEquiv_detLineStabilizationEquiv_tmul, map_smul,
    detLineChartEquiv_detLineStabilizationEquiv, detLineChartEquiv_detLineStabilizationEquiv,
    detLineChartEquiv_detLineStabilizationEquiv, hsign,
    ← TensorProduct.congr_tmul, ← TauCeti.rTensor_detLineCongr_prodCongr_detLineTensorDualProdEquiv]
  congr 1
  -- Both sides transport the gathered element along the same isomorphism `K₁ × K₂ ≃ G`.
  generalize TauCeti.detLineTensorDualProdEquiv 𝕜 _ _ _ _ (x₁ ⊗ₜ x₂) = y
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [LinearEquiv.map_add, hy, hy']
  | tmul a φ =>
    simp only [LinearEquiv.rTensor_tmul]
    rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans,
      ← LinearEquiv.detLineCongr_trans]
    congr 3
    refine LinearEquiv.ext fun k ↦ ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.apply_symm_apply]

end Chart

end Gluing

section Real

variable {E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*}
  [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [AddCommGroup S₁] [Module ℝ S₁] [TopologicalSpace S₁]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
  [AddCommGroup S₂] [Module ℝ S₂] [TopologicalSpace S₂]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E₁ →L[ℝ] F₁} {ι₁ : S₁ →L[ℝ] F₁} {D₂ : E₂ →L[ℝ] F₂} {ι₂ : S₂ →L[ℝ] F₂}
  {D : E →L[ℝ] F} {j : S₁ × S₂ →L[ℝ] F}
  [FiniteDimensional ℝ D₁.ker] [FiniteDimensional ℝ S₁]
  [FiniteDimensional ℝ D₂.ker] [FiniteDimensional ℝ S₂]

/-- **Kernel isomorphisms joined by a segment of isomorphisms glue to the same orientation.** If
every point `(1 - s) • g + s • g'`, `s ∈ [0, 1]`, of the segment between two isomorphisms
`g g' : K₁ × K₂ ≃ K` of stabilized kernels is bijective, the gluing isomorphisms along `g` and
`g'` differ by a positive factor, so they carry orientations of `det D₁ ⊗ det D₂` to the same
orientation of `det D`. -/
theorem exists_pos_detLineGluingEquiv_apply_eq_smul (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (g g' : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[ℝ] (D.coprod j).ker)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Bijective
      ((1 - s) • g.toLinearMap + s • g'.toLinearMap :
        ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) →ₗ[ℝ] (D.coprod j).ker)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, detLineGluingEquiv h₁ h₂ h g' t = c • detLineGluingEquiv h₁ h₂ h g t :=
  ⟨_, LinearEquiv.det_trans_symm_pos_of_forall_bijective g g' hg,
    detLineGluingEquiv_apply_eq_det_smul h₁ h₂ h g g'⟩

/-- **Gluing maps affine in the right inverse glue to the same orientation.** Let `Φ` assign to
every right inverse `Q` of `D.coprod j` a continuous linear map `K₁ × K₂ → K` of stabilized
kernels, affine in `Q`: the right inverse `a Q + b Q'` with `a + b = 1`
(`ContinuousLinearMap.rightInverse_smul_add_smul`) is sent to `a Φ Q + b Φ Q'`. If `Φ` is
bijective along the segment of right inverses `(1 - s) Q + s Q'`, `s ∈ [0, 1]`, as it is when
`Φ` is bijective on a convex set of right inverses, such as a ball, containing `Q` and `Q'`, then
the gluing isomorphisms along `Φ Q` and `Φ Q'` differ by a positive factor: the segment between
`Φ Q` and `Φ Q'` consists of isomorphisms
(`ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul`). The gluing maps of analytic
gluing, which correct a pregluing along the range of `Q`, are such a family. -/
theorem exists_pos_detLineGluingEquiv_apply_eq_smul_of_rightInverse
    [ContinuousAdd E] [ContinuousConstSMul ℝ E] [ContinuousAdd S₁] [ContinuousConstSMul ℝ S₁]
    [ContinuousAdd S₂] [ContinuousConstSMul ℝ S₂]
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (Φ : ∀ Q : F →L[ℝ] E × (S₁ × S₂), Function.RightInverse Q (D.coprod j) →
      ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) →L[ℝ] (D.coprod j).ker)
    (hΦ : ∀ (Q Q' : F →L[ℝ] E × (S₁ × S₂)) (hQ : Function.RightInverse Q (D.coprod j))
      (hQ' : Function.RightInverse Q' (D.coprod j)) {a b : ℝ} (hab : a + b = 1),
      (Φ (a • Q + b • Q') (rightInverse_smul_add_smul hQ hQ' hab)).toLinearMap =
        a • (Φ Q hQ).toLinearMap + b • (Φ Q' hQ').toLinearMap)
    {Q Q' : F →L[ℝ] E × (S₁ × S₂)} (hQ : Function.RightInverse Q (D.coprod j))
    (hQ' : Function.RightInverse Q' (D.coprod j)) (hΦQ : Function.Bijective (Φ Q hQ))
    (hΦQ' : Function.Bijective (Φ Q' hQ'))
    (hΦs : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Bijective
      (Φ ((1 - s) • Q + s • Q') (rightInverse_smul_add_smul hQ hQ' (sub_add_cancel 1 s)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ t,
      detLineGluingEquiv h₁ h₂ hQ'.surjective (LinearEquiv.ofBijective (Φ Q' hQ').toLinearMap hΦQ')
          t =
        c • detLineGluingEquiv h₁ h₂ hQ.surjective
          (LinearEquiv.ofBijective (Φ Q hQ).toLinearMap hΦQ) t := by
  refine exists_pos_detLineGluingEquiv_apply_eq_smul h₁ h₂ hQ.surjective _ _ fun s hs ↦ ?_
  convert hΦs s hs using 1
  exact (congrArg DFunLike.coe (hΦ Q Q' hQ hQ' (sub_add_cancel 1 s))).symm

end Real

section DirectSum

variable [FiniteDimensional 𝕜 (F₁ ⧸ D₁.range)] [FiniteDimensional 𝕜 (F₂ ⧸ D₂.range)]

/-- **Gluing a direct sum.** Stabilize the direct sum `D₁ ⊕ D₂` by `ι₁ ⊕ ι₂`, and identify its
stabilized kernel with `K₁ × K₂` tautologically (`ContinuousLinearMap.kerCoprodProdMapEquiv`).
Then the gluing isomorphism is the inverse of the normalized direct sum isomorphism
`(-1) ^ (dim coker D₁ * dim coker D₂) • LinearMap.detLineProdMapEquiv`, which does not depend on
the stabilizers. -/
theorem detLineGluingEquiv_kerCoprodProdMapEquiv (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂))
    (t : (D₁ : E₁ →ₗ[𝕜] F₁).detLine ⊗[𝕜] (D₂ : E₂ →ₗ[𝕜] F₂).detLine) :
    detLineGluingEquiv h₁ h₂ (surjective_coprod_prodMap h₁ h₂)
        (kerCoprodProdMapEquiv D₁ ι₁ D₂ ι₂) t =
      (-1 : 𝕜) ^ (finrank 𝕜 (F₁ ⧸ D₁.range) * finrank 𝕜 (F₂ ⧸ D₂.range)) •
        (LinearMap.detLineProdMapEquiv (D₁ : E₁ →ₗ[𝕜] F₁) (D₂ : E₂ →ₗ[𝕜] F₂)).symm t := by
  -- The Koszul sign of the gluing isomorphism agrees with the stabilizer-dependent part of the
  -- sign in `ContinuousLinearMap.detLineStabilizationEquiv_prodMap`: the two exponents differ by
  -- `2 * dim S₁ * dim (range p)` for the parameter projection `p` of `D₂.coprod ι₂`.
  have hsign : (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂)) =
      (-1 : 𝕜) ^ (finrank 𝕜 S₁ * (finrank 𝕜 D₂.ker + finrank 𝕜 (F₂ ⧸ D₂.range))) := by
    have hk := finrank_ker_add_finrank_range_parameterProj D₂ ι₂
    have hc := finrank_range_parameterProj_add_finrank_quotient_range D₂ ι₂ h₂
    have hdim : finrank 𝕜 (D₂.coprod ι₂).ker + finrank 𝕜 S₂ = finrank 𝕜 D₂.ker +
        finrank 𝕜 (F₂ ⧸ D₂.range) + 2 * finrank 𝕜 (parameterProj D₂ ι₂).range := by
      omega
    exact neg_one_pow_congr (by simp [hdim, parity_simps])
  -- Both cases end in `rfl`: the two sides live in the determinant lines of the coerced direct sum
  -- `↑(D₁.prodMap D₂)` and of `(↑D₁).prodMap ↑D₂`, which agree by definition but not reducibly.
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht, smul_add]; rfl
  | tmul a b =>
    obtain ⟨x₁, rfl⟩ := (detLineStabilizationEquiv D₁ ι₁ h₁).surjective a
    obtain ⟨x₂, rfl⟩ := (detLineStabilizationEquiv D₂ ι₂ h₂).surjective b
    rw [detLineGluingEquiv_detLineStabilizationEquiv_tmul,
      detLineStabilizationEquiv_prodMap h₁ h₂ x₁ x₂, hsign]
    refine (smul_smul _ _ _).trans ?_
    rw [← pow_add, neg_one_pow_congr (n := finrank 𝕜 (F₁ ⧸ D₁.range) * finrank 𝕜 (F₂ ⧸ D₂.range))
      (by simp only [Nat.even_add]; tauto)]
    rfl

end DirectSum

end ContinuousLinearMap

namespace TauCeti

open Filter Set Topology ContinuousLinearMap TensorProduct Module

section Coherent

/-! ### Coherence of the gluing isomorphism along families -/

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {X E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D₁ : X → E₁ →L[ℝ] F₁} {D₂ : X → E₂ →L[ℝ] F₂} {D : X → E →L[ℝ] F}
  {ι₁ : S₁ →L[ℝ] F₁} {ι₂ : S₂ →L[ℝ] F₂} {j : S₁ × S₂ →L[ℝ] F}
  {v₁ : ∀ x, (D₁ x : E₁ →ₗ[ℝ] F₁).detLine} {v₂ : ∀ x, (D₂ x : E₂ →ₗ[ℝ] F₂).detLine}
  {w : ∀ x, (D x : E →ₗ[ℝ] F).detLine} {s : Set X}

variable {G₁ G₂ G : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {q₁ : E₁ × S₁ →L[ℝ] G₁} {q₂ : E₂ × S₂ →L[ℝ] G₂} {q : E × (S₁ × S₂) →L[ℝ] G} {x₀ : X}
  {Γ : X → (E₁ × S₁) × (E₂ × S₂) →L[ℝ] E × (S₁ × S₂)}

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace E] [FiniteDimensional ℝ G₁]
  [FiniteDimensional ℝ G₂] in
/-- Read in kernel charts `(ι₁, q₁)`, `(ι₂, q₂)` valid at `x₀` and in a coordinate `q`, a family of
ambient maps `Γ x` continuous within `s` at `x₀` has the coordinate form
`u ↦ q (Γ x (kerSection u.1, kerSection u.2))` on `G₁ × G₂`. Relative to an isomorphism `M₀` equal
to the coordinate form at `x₀`, its determinant is positive near `x₀`. -/
private theorem eventually_pos_det_symm_comp_gluingCoord (hD₁ : ContinuousWithinAt D₁ s x₀)
    (hD₂ : ContinuousWithinAt D₂ s x₀) (hΓ : ContinuousWithinAt Γ s x₀)
    (hq₁ : (((D₁ x₀).coprod ι₁).prod q₁).IsInvertible)
    (hq₂ : (((D₂ x₀).coprod ι₂).prod q₂).IsInvertible) (M₀ : (G₁ × G₂) ≃ₗ[ℝ] G)
    (hM₀ : ∀ u, M₀ u = q (Γ x₀ (((D₁ x₀).coprod ι₁).kerSection q₁ u.1,
      ((D₂ x₀).coprod ι₂).kerSection q₂ u.2))) :
    ∀ᶠ x in 𝓝[s] x₀, 0 < LinearMap.det (M₀.symm.toLinearMap ∘ₗ
      (q ∘L (Γ x ∘L (((D₁ x).coprod ι₁).kerSection q₁).prodMap
        (((D₂ x).coprod ι₂).kerSection q₂)) : G₁ × G₂ →ₗ[ℝ] G)) := by
  set P : X → (G₁ × G₂) →L[ℝ] G₁ × G₂ := fun x ↦
    LinearMap.toContinuousLinearMap M₀.symm.toLinearMap ∘L (q ∘L (Γ x ∘L
      (((D₁ x).coprod ι₁).kerSection q₁).prodMap (((D₂ x).coprod ι₂).kerSection q₂)))
  -- The kernel sections, hence `P`, are continuous within `s` at `x₀`, and `P x₀` is the identity.
  have hσ₁ : ContinuousWithinAt (fun x ↦ ((D₁ x).coprod ι₁).kerSection q₁) s x₀ :=
    (contDiffAt_kerSection (n := 0) hq₁).continuousAt.comp_continuousWithinAt
      (f := fun x ↦ ((D₁ x).coprod ι₁, q₁))
      ((hD₁.continuousLinearMapCoprod continuousWithinAt_const).prodMk continuousWithinAt_const)
  have hσ₂ : ContinuousWithinAt (fun x ↦ ((D₂ x).coprod ι₂).kerSection q₂) s x₀ :=
    (contDiffAt_kerSection (n := 0) hq₂).continuousAt.comp_continuousWithinAt
      (f := fun x ↦ ((D₂ x).coprod ι₂, q₂))
      ((hD₂.continuousLinearMapCoprod continuousWithinAt_const).prodMk continuousWithinAt_const)
  have hdet : ContinuousWithinAt (fun x ↦ (P x).det) s x₀ :=
    continuous_det.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.clm_comp
      (continuousWithinAt_const.clm_comp (hΓ.clm_comp
        ((prodMapL ℝ _ _ _ _).continuous.continuousAt.comp_continuousWithinAt
          (hσ₁.prodMk hσ₂)))))
  have hdet₀ : (P x₀).det = 1 := by
    have : P x₀ = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun u ↦
      (congrArg M₀.symm (hM₀ u).symm).trans (M₀.symm_apply_apply u)
    rw [this, ContinuousLinearMap.det, coe_id, LinearMap.det_id]
  exact hdet.tendsto.eventually (lt_mem_nhds (hdet₀ ▸ one_pos : (0 : ℝ) < (P x₀).det))

omit [CompleteSpace F₁] [CompleteSpace F₂] in
/-- The step of `TauCeti.IsDetLineCoherentOn.detLineGluingEquiv` at one parameter `x₀`, in kernel
charts `(ι₁, q₁)`, `(ι₂, q₂)` and `(j, q)` valid at `x₀`. -/
private theorem isDetLineCoherentWithinAt_detLineGluingEquiv (hx₀ : x₀ ∈ s)
    (hD₁ : ContinuousOn D₁ s) (hD₂ : ContinuousOn D₂ s) (hD : ContinuousOn D s)
    (h₁ : ∀ x ∈ s, Function.Surjective ((D₁ x).coprod ι₁))
    (h₂ : ∀ x ∈ s, Function.Surjective ((D₂ x).coprod ι₂))
    (h : ∀ x ∈ s, Function.Surjective ((D x).coprod j)) (hΓ : ContinuousOn Γ s)
    (g : ∀ x, (((D₁ x).coprod ι₁).ker × ((D₂ x).coprod ι₂).ker) ≃ₗ[ℝ] ((D x).coprod j).ker)
    (hg : ∀ x ∈ s, ∀ k, (g x k : E × (S₁ × S₂)) = Γ x ((k.1 : E₁ × S₁), (k.2 : E₂ × S₂)))
    (hv₁ : IsDetLineCoherentOn D₁ v₁ s) (hv₂ : IsDetLineCoherentOn D₂ v₂ s)
    (hw : ∀ x (hx : x ∈ s), ∀ [FiniteDimensional ℝ (D₁ x).ker] [FiniteDimensional ℝ (D₂ x).ker],
      w x = ContinuousLinearMap.detLineGluingEquiv (h₁ x hx) (h₂ x hx) (h x hx) (g x)
        (v₁ x ⊗ₜ v₂ x))
    (hq₁ : (((D₁ x₀).coprod ι₁).prod q₁).IsInvertible)
    (hq₂ : (((D₂ x₀).coprod ι₂).prod q₂).IsInvertible)
    (hq : (((D x₀).coprod j).prod q).IsInvertible) :
    IsDetLineCoherentWithinAt D w s x₀ := by
  -- The coordinate form `G₁ × G₂ ≃ K₁ x × K₂ x ≃ K x ≃ G` of `g x` is given by `Γ x`.
  have hM {x : X} (hx : x ∈ s) (h1 : (((D₁ x).coprod ι₁).prod q₁).IsInvertible)
      (h2 : (((D₂ x).coprod ι₂).prod q₂).IsInvertible)
      (h3 : (((D x).coprod j).prod q).IsInvertible) (u : G₁ × G₂) :
      ((((kerEquivOfProd _ q₁ h1).toLinearEquiv.prodCongr
        (kerEquivOfProd _ q₂ h2).toLinearEquiv).trans (g x)).trans
          (kerEquivOfProd _ q h3).toLinearEquiv.symm) u =
        q (Γ x (((D₁ x).coprod ι₁).kerSection q₁ u.1, ((D₂ x).coprod ι₂).kerSection q₂ u.2)) := by
    simp [hg x hx]
  set M₀ := (((kerEquivOfProd _ q₁ hq₁).toLinearEquiv.prodCongr
    (kerEquivOfProd _ q₂ hq₂).toLinearEquiv).trans (g x₀)).trans
      (kerEquivOfProd _ q hq).toLinearEquiv.symm
  -- In these charts the glued family is read as a fixed linear map `L` of the readings of the
  -- pieces, times the determinant of the coordinate form of `g x` relative to that of `g x₀`.
  set L := (-1 : ℝ) ^ (finrank ℝ S₁ * (finrank ℝ G₂ + finrank ℝ S₂)) •
    ((LinearEquiv.rTensor _ M₀.detLineCongr).toLinearMap ∘ₗ
      (detLineTensorDualProdEquiv ℝ G₁ S₁ G₂ S₂).toLinearMap)
  have hread {x : X} (hx : x ∈ s) (h1 : (((D₁ x).coprod ι₁).prod q₁).IsInvertible)
      (h2 : (((D₂ x).coprod ι₂).prod q₂).IsInvertible)
      (h3 : (((D x).coprod j).prod q).IsInvertible) :
      detLineChartEquiv (D x) j q h3 (w x) = LinearMap.det (M₀.symm.toLinearMap ∘ₗ
        (q ∘L (Γ x ∘L (((D₁ x).coprod ι₁).kerSection q₁).prodMap
          (((D₂ x).coprod ι₂).kerSection q₂)) : G₁ × G₂ →ₗ[ℝ] G)) • L
        (detLineChartEquiv (D₁ x) ι₁ q₁ h1 (v₁ x) ⊗ₜ detLineChartEquiv (D₂ x) ι₂ q₂ h2 (v₂ x)) := by
    have := finiteDimensional_ker_of_isInvertible_prod_coprod h1
    have := finiteDimensional_ker_of_isInvertible_prod_coprod h2
    rw [hw x hx, detLineChartEquiv_detLineGluingEquiv_tmul h1 h2 h3,
      LinearEquiv.rTensor_detLineCongr_apply_eq_det_smul M₀, smul_comm]
    congr 2
    exact LinearMap.ext fun u ↦ congrArg M₀.symm ((hM hx h1 h2 h3 u).trans (by simp))
  have := finiteDimensional_ker_of_isInvertible_prod_coprod hq₁
  have := finiteDimensional_ker_of_isInvertible_prod_coprod hq₂
  have hne : w x₀ ≠ 0 := by
    rw [hw x₀ hx₀]
    exact (LinearEquiv.map_ne_zero_iff _).2 (tmul_ne_zero (hv₁.ne_zero hx₀) (hv₂.ne_zero hx₀))
  refine isDetLineCoherentWithinAt_of_eventually_sameRay (hD x₀ hx₀)
    (IsFredholm.of_surjective_coprod (D x₀) j (h x₀ hx₀) (finite_ker_of_isInvertible_prod hq)) hne
    hq ?_
  have evdet := eventually_pos_det_symm_comp_gluingCoord (hD₁ x₀ hx₀) (hD₂ x₀ hx₀) (hΓ x₀ hx₀)
    hq₁ hq₂ M₀ (hM hx₀ hq₁ hq₂ hq)
  filter_upwards [(isDetLineCoherentOn_iff.1 hv₁ x₀ hx₀).eventually_sameRay (hD₁ x₀ hx₀) hq₁,
    (isDetLineCoherentOn_iff.1 hv₂ x₀ hx₀).eventually_sameRay (hD₂ x₀ hx₀) hq₂,
    eventually_detLineChartEquiv_eq_smul (D₂ := fun _ ↦ j) (q := fun _ ↦ q) (hD x₀ hx₀)
      continuousWithinAt_const continuousWithinAt_const hq, evdet,
    self_mem_nhdsWithin] with x ⟨h1, hr₁⟩ ⟨h2, hr₂⟩ ⟨h3, _⟩ hdet hx
  refine ⟨h3, ?_⟩
  rw [hread hx h1 h2 h3, hread hx₀ hq₁ hq₂ hq]
  exact (((hr₁.tmul hr₂).map L).pos_smul_left hdet).pos_smul_right
    (evdet.self_of_nhdsWithin hx₀)

/-- **The gluing isomorphism carries coherent families to a coherent family.** Let `D₁`, `D₂` and
`D` be continuous families of operators on `s`, stabilized by fixed finite-dimensional
stabilizers `ι₁ : S₁ → F₁`, `ι₂ : S₂ → F₂` and `j : S₁ × S₂ → F` with `Dᵢ x + ιᵢ` and `D x + j`
onto for every `x ∈ s`. Let `g x : K₁ x × K₂ x ≃ K x` be isomorphisms of the stabilized kernels
which are restrictions of a family `Γ x : (E₁ × S₁) × (E₂ × S₂) → E × (S₁ × S₂)` of ambient
operators continuous on `s`, as for the gluing maps of analytic linear gluing. If `v₁` and `v₂`
are coherent families of elements of the determinant lines of `D₁` and `D₂` on `s`, then their
glued family

`w x = detLineGluingEquiv (g x) (v₁ x ⊗ v₂ x)`

is coherent for `D` on `s`: the ordered gluing isomorphism carries continuous orientations of the
determinant lines of the pieces to a continuous orientation of the determinant lines of the glued
family, although kernels and cokernels jump. This is the compatibility of the gluing
isomorphism with parameters: the gluing maps of a continuous family of gluing data give a
continuous family of gluing isomorphisms of determinant lines. -/
theorem IsDetLineCoherentOn.detLineGluingEquiv (hD₁ : ContinuousOn D₁ s)
    (hD₂ : ContinuousOn D₂ s) (hD : ContinuousOn D s)
    (h₁ : ∀ x ∈ s, Function.Surjective ((D₁ x).coprod ι₁))
    (h₂ : ∀ x ∈ s, Function.Surjective ((D₂ x).coprod ι₂))
    (h : ∀ x ∈ s, Function.Surjective ((D x).coprod j)) (hΓ : ContinuousOn Γ s)
    (g : ∀ x, (((D₁ x).coprod ι₁).ker × ((D₂ x).coprod ι₂).ker) ≃ₗ[ℝ] ((D x).coprod j).ker)
    (hg : ∀ x ∈ s, ∀ k, (g x k : E × (S₁ × S₂)) = Γ x ((k.1 : E₁ × S₁), (k.2 : E₂ × S₂)))
    (hv₁ : IsDetLineCoherentOn D₁ v₁ s) (hv₂ : IsDetLineCoherentOn D₂ v₂ s)
    (hw : ∀ x (hx : x ∈ s), ∀ [FiniteDimensional ℝ (D₁ x).ker] [FiniteDimensional ℝ (D₂ x).ker],
      w x = ContinuousLinearMap.detLineGluingEquiv (h₁ x hx) (h₂ x hx) (h x hx) (g x)
        (v₁ x ⊗ₜ v₂ x)) :
    IsDetLineCoherentOn D w s := by
  refine isDetLineCoherentOn_iff.2 fun x₀ hx₀ ↦ ?_
  -- Coherence at `x₀` gives finite-dimensional kernels there, so kernel charts with the gluing
  -- stabilizers exist at `x₀`.
  obtain ⟨-, S₀₁, _, G₀₁, _, q₀₁, h₀₁, -⟩ :=
    isDetLineCoherentWithinAt_iff.1 (isDetLineCoherentOn_iff.1 hv₁ x₀ hx₀)
  obtain ⟨-, S₀₂, _, G₀₂, _, q₀₂, h₀₂, -⟩ :=
    isDetLineCoherentWithinAt_iff.1 (isDetLineCoherentOn_iff.1 hv₂ x₀ hx₀)
  have := finiteDimensional_ker_of_isInvertible_prod_coprod h₀₁
  have := finiteDimensional_ker_of_isInvertible_prod_coprod h₀₂
  have : FiniteDimensional ℝ ((D x₀).coprod j).ker := (g x₀).finiteDimensional
  have := finiteDimensional_ker_of_finiteDimensional_ker_coprod (D x₀) j
  obtain ⟨q₁, hq₁⟩ := exists_isInvertible_prod_ker_of_surjective (h₁ x₀ hx₀)
  obtain ⟨q₂, hq₂⟩ := exists_isInvertible_prod_ker_of_surjective (h₂ x₀ hx₀)
  obtain ⟨q, hq⟩ := exists_isInvertible_prod_ker_of_surjective (h x₀ hx₀)
  exact isDetLineCoherentWithinAt_detLineGluingEquiv hx₀ hD₁ hD₂ hD h₁ h₂ h hΓ g hg hv₁ hv₂ hw
    hq₁ hq₂ hq

section Transport

variable {D₁ : ℝ → E₁ →L[ℝ] F₁} {D₂ : ℝ → E₂ →L[ℝ] F₂} {D : ℝ → E →L[ℝ] F} {a b : ℝ}

/-- **Orientation transport commutes with gluing.** Along paths `D₁`, `D₂` and `D` of operators
which are continuous and Fredholm between `a` and `b`, glued as in
`TauCeti.IsDetLineCoherentOn.detLineGluingEquiv` by kernel isomorphisms `g t` restricting a
continuous family of ambient operators, let the orientations of `v₀` and `w₀` be transported to
those of `v₁` and `w₁`. Then along `D` the orientation of the glued element of `v₀` and `w₀` is
transported to the orientation of the glued element of `v₁` and `w₁`. -/
theorem detLineOrientationTransport_detLineGluingEquiv (hD₁ : ContinuousOn D₁ (uIcc a b))
    (hD₂ : ContinuousOn D₂ (uIcc a b)) (hD : ContinuousOn D (uIcc a b))
    (hF₁ : ∀ t ∈ uIcc a b, IsFredholm (D₁ t)) (hF₂ : ∀ t ∈ uIcc a b, IsFredholm (D₂ t))
    (hF : ∀ t ∈ uIcc a b, IsFredholm (D t))
    (h₁ : ∀ t ∈ uIcc a b, Function.Surjective ((D₁ t).coprod ι₁))
    (h₂ : ∀ t ∈ uIcc a b, Function.Surjective ((D₂ t).coprod ι₂))
    (h : ∀ t ∈ uIcc a b, Function.Surjective ((D t).coprod j))
    {Γ : ℝ → (E₁ × S₁) × (E₂ × S₂) →L[ℝ] E × (S₁ × S₂)} (hΓ : ContinuousOn Γ (uIcc a b))
    (g : ∀ t, (((D₁ t).coprod ι₁).ker × ((D₂ t).coprod ι₂).ker) ≃ₗ[ℝ] ((D t).coprod j).ker)
    (hg : ∀ t ∈ uIcc a b, ∀ k,
      (g t k : E × (S₁ × S₂)) = Γ t ((k.1 : E₁ × S₁), (k.2 : E₂ × S₂)))
    [FiniteDimensional ℝ (D₁ a).ker] [FiniteDimensional ℝ (D₂ a).ker]
    [FiniteDimensional ℝ (D₁ b).ker] [FiniteDimensional ℝ (D₂ b).ker]
    {v₀ : (D₁ a : E₁ →ₗ[ℝ] F₁).detLine} {w₀ : (D₂ a : E₂ →ₗ[ℝ] F₂).detLine}
    {v₁ : (D₁ b : E₁ →ₗ[ℝ] F₁).detLine} {w₁ : (D₂ b : E₂ →ₗ[ℝ] F₂).detLine} (hv₀ : v₀ ≠ 0)
    (hw₀ : w₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hw₁ : w₁ ≠ 0)
    (htr : detLineOrientationTransport a b hD₁ hF₁ (rayOfNeZero ℝ v₀ hv₀) = rayOfNeZero ℝ v₁ hv₁)
    (htr' : detLineOrientationTransport a b hD₂ hF₂ (rayOfNeZero ℝ w₀ hw₀) =
      rayOfNeZero ℝ w₁ hw₁) :
    detLineOrientationTransport a b hD hF (rayOfNeZero ℝ
        (ContinuousLinearMap.detLineGluingEquiv (h₁ a left_mem_uIcc) (h₂ a left_mem_uIcc)
          (h a left_mem_uIcc) (g a) (v₀ ⊗ₜ w₀))
        ((LinearEquiv.map_ne_zero_iff _).2 (tmul_ne_zero hv₀ hw₀))) =
      rayOfNeZero ℝ
        (ContinuousLinearMap.detLineGluingEquiv (h₁ b right_mem_uIcc) (h₂ b right_mem_uIcc)
          (h b right_mem_uIcc) (g b) (v₁ ⊗ₜ w₁))
        ((LinearEquiv.map_ne_zero_iff _).2 (tmul_ne_zero hv₁ hw₁)) := by
  classical
  refine detLineOrientationTransport_rayOfNeZero_apply_tmul hD₁ hD₂ hD hF₁ hF₂ hF
    (ContinuousLinearMap.detLineGluingEquiv (h₁ a left_mem_uIcc) (h₂ a left_mem_uIcc)
      (h a left_mem_uIcc) (g a)).toLinearMap
    (ContinuousLinearMap.detLineGluingEquiv (h₁ b right_mem_uIcc) (h₂ b right_mem_uIcc)
      (h b right_mem_uIcc) (g b)).toLinearMap
    (fun V W hV hW ↦ ?_) hv₀ hw₀ hv₁ hw₁ _ _ htr htr'
  -- The glued coherent families form a coherent family for `D`.
  let U (t : ℝ) : (D t : E →ₗ[ℝ] F).detLine :=
    if ht : t ∈ uIcc a b then
      have := (hF₁ t ht).finite_ker
      have := (hF₂ t ht).finite_ker
      ContinuousLinearMap.detLineGluingEquiv (h₁ t ht) (h₂ t ht) (h t ht) (g t) (V t ⊗ₜ W t)
    else 0
  exact ⟨U, hV.detLineGluingEquiv hD₁ hD₂ hD h₁ h₂ h hΓ g hg hW fun t ht _ _ ↦ dite_eq_left ht,
    dite_eq_left left_mem_uIcc, dite_eq_left right_mem_uIcc⟩

end Transport

end Coherent

end TauCeti
