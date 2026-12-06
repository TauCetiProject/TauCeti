/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Basic
public import TauCeti.LinearAlgebra.Determinant.Pi.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear

/-!
# The determinant line of an operator extended by finitely many directions

Let `D₁ : E →L[𝕜] F` have finite-dimensional kernel and cokernel, and let `D₂ : Λ →L[𝕜] F` be a
map from a finite-dimensional space `Λ`. The **extended operator** `D₁.coprod D₂ : E × Λ →L[𝕜] F`,
`(x, l) ↦ D₁ x + D₂ l`, adjoins the directions `D₂` to the domain of `D₁`. Unlike a
stabilization (`ContinuousLinearMap.detLineCoprodEquiv`), it is not assumed to be onto. Its index
is `ind D₁ + dim Λ` (`ContinuousLinearMap.index_coprod`), and the five-term exact sequence

`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0`

of `TauCeti.Analysis.Fredholm.Parametric` refines this to a canonical isomorphism of determinant
lines

`det (D₁.coprod D₂) ≃ det D₁ ⊗ det Λ`

(`ContinuousLinearMap.detLineCoprodTensorEquiv`), with no choice of bases or complements. It is
the six-term isomorphism `TauCeti.detLineSixTermEquiv` of that sequence followed by the zero space,
whose determinant line is canonically `𝕜`.

Extended operators arise at the ends of Fredholm problems with degenerate asymptotics. When the
asymptotic operator `A_e` at an end has a kernel, one works in a weighted Sobolev space on which
the operator `D` is Fredholm, and adjoins the cutoff extensions `E_e (v) = χ_e v` of the vectors
`v ∈ ker A_e` as free endpoint variables: the extended operator
`(ξ, v) ↦ D ξ + D (E_e v)` is `D.coprod (D ∘ E_e)`. Its determinant line, which orients the moduli
spaces with free asymptotic ends, is then `det D ⊗ det (ker A_e)`.

The identification is natural for isomorphisms of extended operators
(`ContinuousLinearMap.detLineCoprodTensorEquiv_detLineCongr`). Let `e : E × Λ ≃ E' × Λ'` and
`eF : F ≃ F'` intertwine `D₁.coprod D₂` with `D₁'.coprod D₂'`, where `e` restricts to
`eE : E ≃ E'` on `E × 0` and induces `eΛ : Λ ≃ Λ'` on the second factor. Transporting determinant
lines along `(e, eF)` carries the identification for `D₁.coprod D₂` to the one for
`D₁'.coprod D₂'`, through the transport along `(eE, eF)` of the determinant line of `D₁` and the
isomorphism of determinant lines induced by `eΛ`. This covers

* changes of cutoff, where `D₂ = D₂' + D₁ ∘ L` for a linear `L : Λ → E` and
  `e (x, l) = (x + L l, l)`: the cutoff extensions of two cutoff functions differ by a vector of
  the weighted domain;
* relabelings of the free variables, where `D₂ = D₂' ∘ eΛ` and `e = id × eΛ`;
* changes of trivialization, where `e = eE × eΛ` and `eF` conjugate `D₁` to `D₁'` and `D₂` to
  `D₂'`: the extended operator written in two trivializations of the bundles over the domain and
  of the asymptotic kernels at the ends.

For a change of cutoff the transport is the identity on `det D₁ ⊗ det Λ`: if
`(D₁.coprod D₂') ∘ shear L = D₁.coprod D₂` for the shear `(x, l) ↦ (x + L l, l)` along
`L : Λ →L[𝕜] E`, transporting along the shear and then identifying `det (D₁.coprod D₂')` with
`det D₁ ⊗ det Λ` is the identification for `D₁.coprod D₂`
(`ContinuousLinearMap.detLineCongr_shearEquiv_trans_detLineCoprodTensorEquiv`). Applied to the
shears of `TauCeti.WeakDerivStep.coprod_endTailL_comp_cutoffChangeL_shearEquiv` and
`TauCeti.WeakDerivStep.coprod_endTailL_comp_domainCutoffChangeL_shearEquiv`, this says that the
determinant line `det D ⊗ det (ker A_e)` of a trajectory operator with free endpoint variables does
not depend on the cutoffs extending them into the line.

The same holds for any isomorphisms of the kernels, cokernels and free directions which commute
with the maps of the two exact sequences, whether or not they come from a commuting square of the
operators (`ContinuousLinearMap.detLineCoprodTensorEquiv_congrKerCoker`).

When the free directions form a finite product `Λ = Π i, U i`, one factor for each end, an
enumeration `e : Fin n ≃ κ` of the ends orders the determinant line of `Λ` as a tensor product
(`TauCeti.detLinePiOrderedEquiv`), and gives the ordered identification
`det (D₁.coprod D₃) ≃ det D₁ ⊗ ⨂ i, det (U i)` (`ContinuousLinearMap.detLineCoprodPiTensorEquiv`).
Reordering the ends multiplies it by the Koszul sign of the permutation on the dimensions of the
factors (`ContinuousLinearMap.detLineCoprodPiTensorEquiv_perm_trans`), and it is natural in the same
way, with the isomorphism induced on `⨂ i, det (U i)` by isomorphisms of the factors
(`ContinuousLinearMap.detLineCoprodPiTensorEquiv_detLineCongr`); in particular it does not change
under shears (`ContinuousLinearMap.detLineCongr_shearEquiv_trans_detLineCoprodPiTensorEquiv`).

## Main definitions

* `ContinuousLinearMap.detLineCoprodTensorEquiv`: the isomorphism
  `det (D₁.coprod D₂) ≃ det D₁ ⊗ det Λ`.
* `ContinuousLinearMap.detLineCoprodPiTensorEquiv`: for a product of free directions and an
  enumeration of its factors, the isomorphism `det (D₁.coprod D₃) ≃ det D₁ ⊗ ⨂ i, det (U i)`.

## Main results

* `ContinuousLinearMap.detLineCoprodTensorEquiv_tmul`: its value on exterior products.
* `ContinuousLinearMap.detLineCoprodTensorEquiv_detLineCongr`: it is natural for isomorphisms of
  extended operators.
* `ContinuousLinearMap.detLineCoprodTensorEquiv_congrKerCoker`: it is natural for isomorphisms
  of the five-term exact sequences.
* `ContinuousLinearMap.detLineCongr_shearEquiv_trans_detLineCoprodTensorEquiv`,
  `ContinuousLinearMap.detLineCongr_shearEquiv_trans_detLineCoprodPiTensorEquiv`: the unordered
  and ordered identifications do not change when the directions are moved by a shear, as under a
  change of cutoff.
* `ContinuousLinearMap.detLineCoprodPiTensorEquiv_detLineCongr`: the ordered identification is
  natural for isomorphisms of extended operators acting on the free directions factorwise.
* `ContinuousLinearMap.detLineCoprodPiTensorEquiv_perm_trans`: the permutation law of the ordered
  identification.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant lines of exact sequences).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368.
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 (F ⧸ D₁.range)] [FiniteDimensional 𝕜 Λ]

attribute [local instance] finiteDimensional_quotient_range_coprod

/-- The zero space closing the five-term sequence of an extension has rank zero. -/
private theorem finrank_punit : finrank 𝕜 PUnit.{1} = 0 :=
  finrank_zero_of_subsingleton

variable (𝕜 Λ) in
/-- The isomorphism `det Λ ⊗ (det 0)^* ≃ det Λ`, through the canonical generator of the
determinant line of the zero space. -/
private noncomputable def detLineTensorDualPUnitEquiv :
    TauCeti.detLine 𝕜 Λ ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 PUnit.{1}) ≃ₗ[𝕜] TauCeti.detLine 𝕜 Λ :=
  TensorProduct.congr (LinearEquiv.refl 𝕜 _)
      ((TauCeti.detLineEquivOfFinrankEqZero finrank_punit).symm.dualMap ≪≫ₗ
        LinearMap.ringLmapEquivSelf 𝕜 𝕜 𝕜) ≪≫ₗ
    TensorProduct.rid 𝕜 _

omit [TopologicalSpace Λ] [FiniteDimensional 𝕜 Λ] in
private theorem detLineTensorDualPUnitEquiv_tmul (γ : TauCeti.detLine 𝕜 Λ) :
    detLineTensorDualPUnitEquiv 𝕜 Λ
        (γ ⊗ₜ (TauCeti.detLineEquivOfFinrankEqZero finrank_punit).toLinearMap) = γ := by
  simp [detLineTensorDualPUnitEquiv]

variable (D₁ D₂) in
/-- The six-term isomorphism `TauCeti.detLineSixTermEquiv` of the exact sequence
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0 → 0`
of the extension. -/
private noncomputable def detLineCoprodSixTermEquiv :
    ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F).detLine ≃ₗ[𝕜]
      (TauCeti.detLine 𝕜 D₁.ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ D₁.range))) ⊗[𝕜]
        (TauCeti.detLine 𝕜 Λ ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 PUnit.{1})) :=
  TauCeti.detLineSixTermEquiv (kerCoprodHom_injective D₁ D₂)
    (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
    (exact_parameterToCoker_cokerCoprodHom D₁ D₂)
    ((LinearMap.exact_zero_iff_surjective PUnit.{1} _).2 (cokerCoprodHom_surjective D₁ D₂))
    (Function.surjective_to_subsingleton _)

variable (D₁ D₂) in
/-- **The determinant line of an extended operator.** For `D₁ : E →L[𝕜] F` with
finite-dimensional kernel and cokernel and finitely many directions `D₂ : Λ →L[𝕜] F`, the
canonical isomorphism `det (D₁.coprod D₂) ≃ det D₁ ⊗ det Λ`. It is `TauCeti.detLineSixTermEquiv`
for the exact sequence
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0 → 0`,
followed by the identification of the determinant line of the zero space with `𝕜`; its value on
exterior products is `ContinuousLinearMap.detLineCoprodTensorEquiv_tmul`. The extended operator
need not be onto. -/
noncomputable def detLineCoprodTensorEquiv :
    ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F).detLine ≃ₗ[𝕜]
      (D₁ : E →ₗ[𝕜] F).detLine ⊗[𝕜] TauCeti.detLine 𝕜 Λ :=
  detLineCoprodSixTermEquiv D₁ D₂ ≪≫ₗ (detLineTensorDualPUnitEquiv 𝕜 Λ).lTensor _

/-- `ContinuousLinearMap.detLineCoprodTensorEquiv` is the six-term isomorphism of the exact
sequence of the extension, followed by the identification of `det 0` with `𝕜`. -/
private theorem detLineCoprodTensorEquiv_apply
    (t : ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F).detLine) :
    detLineCoprodTensorEquiv D₁ D₂ t =
      (detLineTensorDualPUnitEquiv 𝕜 Λ).lTensor _ (detLineCoprodSixTermEquiv D₁ D₂ t) :=
  (rfl)

/-- **The value of `ContinuousLinearMap.detLineCoprodTensorEquiv` on exterior products.** Choose
`u`, a family of `dim (ker D₁)` vectors of `ker D₁`, and families `v`, `w` and `x` in
`ker (D₁.coprod D₂)`, `Λ` and `F ⧸ range D₁` whose images complete them along the exact sequence
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0`. Let `β`, `γ`,
`δ` and `ε` be the exterior products in `ker (D₁.coprod D₂)`, `Λ`, `F ⧸ range D₁` and
`F ⧸ range (D₁.coprod D₂)` of the images of `u`, `v`, `w` and `x` followed by `v`, `w`, `x` and
nothing. If `ψ` takes the value `1` at `δ`, then `β ⊗ φ` goes to `φ ε • ((α ⊗ ψ) ⊗ γ)`, with `α`
the exterior product of `u`. -/
theorem detLineCoprodTensorEquiv_tmul (u : Fin (finrank 𝕜 D₁.ker) → D₁.ker)
    (v : Fin (finrank 𝕜 (parameterProj D₁ D₂).range) → (D₁.coprod D₂).ker)
    (w : Fin (finrank 𝕜 (LinearMap.range (parameterToCoker D₁ D₂))) → Λ)
    (x : Fin (finrank 𝕜 (LinearMap.range (cokerCoprodHom D₁ D₂))) → F ⧸ D₁.range)
    {β : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker} (hβ : (β : ExteriorAlgebra 𝕜 (D₁.coprod D₂).ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (kerCoprodHom D₁ D₂ ∘ u) v))
    {γ : TauCeti.detLine 𝕜 Λ} (hγ : (γ : ExteriorAlgebra 𝕜 Λ) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (parameterProj D₁ D₂ ∘ v) w))
    {δ : TauCeti.detLine 𝕜 (F ⧸ D₁.range)} (hδ : (δ : ExteriorAlgebra 𝕜 (F ⧸ D₁.range)) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (parameterToCoker D₁ D₂ ∘ w) x))
    {ε : TauCeti.detLine 𝕜 (F ⧸ (D₁.coprod D₂).range)}
    (hε : (ε : ExteriorAlgebra 𝕜 (F ⧸ (D₁.coprod D₂).range)) =
      ExteriorAlgebra.ιMulti 𝕜 _ (cokerCoprodHom D₁ D₂ ∘ x))
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ (D₁.coprod D₂).range)))
    {ψ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ D₁.range))} (hψ : ψ δ = 1) :
    detLineCoprodTensorEquiv D₁ D₂ (β ⊗ₜ φ) =
      φ ε • ((exteriorPower.ιMulti 𝕜 _ u ⊗ₜ ψ) ⊗ₜ γ) := by
  -- The empty family closing the sequence at the zero space.
  set y : Fin (finrank 𝕜 PUnit.{1}) → F ⧸ (D₁.coprod D₂).range := Fin.elim0 ∘ Fin.cast finrank_punit
  have hε' : (ε : ExteriorAlgebra 𝕜 (F ⧸ (D₁.coprod D₂).range)) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (cokerCoprodHom D₁ D₂ ∘ x) y) := by
    rw [hε, ← ExteriorAlgebra.ιMulti_mul_ιMulti, TauCeti.ExteriorAlgebra.ιMulti_comp_cast,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rw [detLineCoprodTensorEquiv_apply, detLineCoprodSixTermEquiv,
    TauCeti.detLineSixTermEquiv_tmul _ _ _ _ _ _ u v w x y hβ hγ hδ hε' φ hψ
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti finrank_punit _),
    LinearEquiv.map_smul, LinearEquiv.lTensor_tmul, detLineTensorDualPUnitEquiv_tmul]

section Naturality

/-! ### Isomorphisms of extended operators -/

variable {E' Λ' F' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] [AddCommGroup Λ']
  [Module 𝕜 Λ'] [TopologicalSpace Λ'] [FiniteDimensional 𝕜 Λ'] [AddCommGroup F'] [Module 𝕜 F']
  [TopologicalSpace F'] [ContinuousAdd F'] {D₁' : E' →L[𝕜] F'} {D₂' : Λ' →L[𝕜] F'}
  [FiniteDimensional 𝕜 D₁'.ker] [FiniteDimensional 𝕜 (F' ⧸ D₁'.range)]

omit [TopologicalSpace Λ] [FiniteDimensional 𝕜 Λ] [TopologicalSpace Λ'] [FiniteDimensional 𝕜 Λ'] in
/-- The identification `det Λ ⊗ (det 0)^* ≃ det Λ`, applied to the second factor, commutes with
the isomorphisms induced by `eΛ : Λ ≃ Λ'` and by isomorphisms of the other factors. -/
private theorem lTensor_detLineTensorDualPUnitEquiv_congr {A B A' B' : Type*} [AddCommGroup A]
    [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B] [AddCommGroup A'] [Module 𝕜 A'] [AddCommGroup B']
    [Module 𝕜 B'] (eA : A ≃ₗ[𝕜] A') (eB : B ≃ₗ[𝕜] B') (eΛ : Λ ≃ₗ[𝕜] Λ')
    (s : (TauCeti.detLine 𝕜 A ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 B)) ⊗[𝕜]
      (TauCeti.detLine 𝕜 Λ ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 PUnit.{1}))) :
    (detLineTensorDualPUnitEquiv 𝕜 Λ').lTensor _
        (TensorProduct.congr (TensorProduct.congr eA.detLineCongr eB.detLineCongr.symm.dualMap)
          (TensorProduct.congr eΛ.detLineCongr
            (LinearEquiv.refl 𝕜 PUnit.{1}).detLineCongr.symm.dualMap) s) =
      TensorProduct.congr (TensorProduct.congr eA.detLineCongr eB.detLineCongr.symm.dualMap)
        eΛ.detLineCongr ((detLineTensorDualPUnitEquiv 𝕜 Λ).lTensor _ s) := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a s =>
    induction s using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul γ χ => simp [detLineTensorDualPUnitEquiv]

/-- **Naturality of the determinant line of an extended operator along exact sequences.** Let `eK`,
`eS`, `eΛ`, `eC` and `eC'` be isomorphisms of the kernels, of the kernels of the extended
operators, of the free directions, of the cokernels and of the cokernels of the extended operators
of `D₁.coprod D₂` and `D₁'.coprod D₂'`, commuting with the maps of the five-term exact sequences
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0`. Then the
identifications `det (D₁.coprod D₂) ≃ det D₁ ⊗ det Λ` intertwine the isomorphism of determinant
lines induced by `eS` and `eC'` with the isomorphism induced by `eK`, `eC` and `eΛ`. The
isomorphisms need not come from a commuting square of the operators themselves. -/
theorem detLineCoprodTensorEquiv_congrKerCoker {eΛ : Λ ≃ₗ[𝕜] Λ'} (eK : D₁.ker ≃ₗ[𝕜] D₁'.ker)
    (eS : (D₁.coprod D₂).ker ≃ₗ[𝕜] (D₁'.coprod D₂').ker)
    (eC : (F ⧸ D₁.range) ≃ₗ[𝕜] (F' ⧸ D₁'.range))
    (eC' : (F ⧸ (D₁.coprod D₂).range) ≃ₗ[𝕜] F' ⧸ (D₁'.coprod D₂').range)
    (hK : ∀ u, eS (kerCoprodHom D₁ D₂ u) = kerCoprodHom D₁' D₂' (eK u))
    (hS : ∀ y, parameterProj D₁' D₂' (eS y) = eΛ (parameterProj D₁ D₂ y))
    (hC : ∀ l, parameterToCoker D₁' D₂' (eΛ l) = eC (parameterToCoker D₁ D₂ l))
    (hC' : ∀ z, cokerCoprodHom D₁' D₂' (eC z) = eC' (cokerCoprodHom D₁ D₂ z))
    (t : ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F).detLine) :
    detLineCoprodTensorEquiv D₁' D₂'
        (TensorProduct.congr eS.detLineCongr eC'.detLineCongr.symm.dualMap t) =
      TensorProduct.congr (LinearMap.detLineCongrKerCoker eK eC) eΛ.detLineCongr
        (detLineCoprodTensorEquiv D₁ D₂ t) := by
  rw [detLineCoprodTensorEquiv_apply, detLineCoprodTensorEquiv_apply,
    LinearMap.detLineCongrKerCoker_def, ← lTensor_detLineTensorDualPUnitEquiv_congr eK eC eΛ]
  refine congrArg ((detLineTensorDualPUnitEquiv 𝕜 Λ').lTensor _) ?_
  -- The exactness data of both sequences is read off `detLineCoprodSixTermEquiv`.
  exact TauCeti.detLineSixTermEquiv_congr _ _ _ _ _ _ _ _ _ _ _ _ eK eS eΛ eC eC'
    (LinearEquiv.refl 𝕜 PUnit.{1}) (LinearMap.ext fun u ↦ (hK u).symm) (LinearMap.ext hS)
    (LinearMap.ext hC) (LinearMap.ext hC') (LinearMap.ext fun _ ↦ rfl) t

/-- **Naturality of the determinant line of an extended operator.** Let `e : E × Λ ≃ E' × Λ'` and
`eF : F ≃ F'` intertwine `D₁.coprod D₂` with `D₁'.coprod D₂'`, and let `e` restrict to
`eE : E ≃ E'` on `E × 0` and induce `eΛ : Λ ≃ Λ'` on the second factor. Then `eE` and `eF`
intertwine `D₁` with `D₁'`, and transporting determinant lines along `(e, eF)`
(`LinearMap.detLineCongr`) carries the identification `det (D₁.coprod D₂) ≃ det D₁ ⊗ det Λ` to
the identification `det (D₁'.coprod D₂') ≃ det D₁' ⊗ det Λ'`, through the transport along
`(eE, eF)` and the isomorphism `det Λ ≃ det Λ'` induced by `eΛ`.

For instance, with `eE`, `eF` the identities, `e (x, l) = (x + L l, eΛ l)` changes the cutoff of
the extension and relabels the free variables; with `e = eE × eΛ`, the extended operators are the
expressions of one extended operator in two trivializations. -/
theorem detLineCoprodTensorEquiv_detLineCongr (e : (E × Λ) ≃ₗ[𝕜] E' × Λ') (eE : E ≃ₗ[𝕜] E')
    (eΛ : Λ ≃ₗ[𝕜] Λ') (eF : F ≃ₗ[𝕜] F') (heE : ∀ x, e (x, 0) = (eE x, 0))
    (heΛ : ∀ p, (e p).2 = eΛ p.2)
    (hD : ((D₁'.coprod D₂' : E' × Λ' →L[𝕜] F') : E' × Λ' →ₗ[𝕜] F') ∘ₗ e.toLinearMap =
      eF.toLinearMap ∘ₗ ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F))
    (t : ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F).detLine) :
    detLineCoprodTensorEquiv D₁' D₂' (LinearMap.detLineCongr _ e eF hD t) =
      TensorProduct.congr
        ((D₁ : E →ₗ[𝕜] F).detLineCongr eE eF (comp_eq_of_coprod_comp_eq hD heE))
        eΛ.detLineCongr (detLineCoprodTensorEquiv D₁ D₂ t) := by
  rw [LinearMap.detLineCongr_eq_congr, LinearMap.detLineCongr_eq_detLineCongrKerCoker]
  refine detLineCoprodTensorEquiv_congrKerCoker _ _ _ _ (fun x ↦ Subtype.ext ?_) (fun p ↦ ?_)
    (fun l ↦ ?_) (fun z ↦ ?_) t
  · simp [kerCoprodHom_apply, heE]
  · simp [parameterProj_apply, heΛ]
  · rw [parameterToCoker_apply, parameterToCoker_apply]
    exact (quotientEquiv_mkQ_of_coprod_comp_eq hD heΛ _ l).symm
  · induction z using Submodule.Quotient.induction_on with
    | H y => simp

/-- **Changing the directions of an extension by a shear.** Let `L : Λ →L[𝕜] E`, and let `D₂'` be
directions with `(D₁.coprod D₂') ∘ shear L = D₁.coprod D₂`, that is `D₂ = D₂' + D₁ ∘ L`. Then
transport of determinant lines along the shear `(x, l) ↦ (x + L l, l)` and the identity of `F`,
followed by the identification `det (D₁.coprod D₂') ≃ det D₁ ⊗ det Λ`, is the identification
`det (D₁.coprod D₂) ≃ det D₁ ⊗ det Λ`. So the identification does not change when the directions
are moved by vectors of the domain of `D₁`, as for changes of cutoff of free endpoint
variables. -/
theorem detLineCongr_shearEquiv_trans_detLineCoprodTensorEquiv [IsTopologicalAddGroup E]
    {D₂' : Λ →L[𝕜] F} (L : Λ →L[𝕜] E)
    (h : (D₁.coprod D₂').comp (L.shearEquiv : E × Λ →L[𝕜] E × Λ) = D₁.coprod D₂) :
    LinearMap.detLineCongr ((D₁.coprod D₂ : E × Λ →L[𝕜] F) : E × Λ →ₗ[𝕜] F)
        L.shearEquiv.toLinearEquiv (LinearEquiv.refl 𝕜 F)
        (by rw [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, ← h]
            exact (toLinearMap_comp (D₁.coprod D₂') (L.shearEquiv : E × Λ →L[𝕜] E × Λ)).symm) ≪≫ₗ
      detLineCoprodTensorEquiv D₁ D₂' =
      detLineCoprodTensorEquiv D₁ D₂ := by
  refine LinearEquiv.ext fun t ↦ ?_
  rw [LinearEquiv.trans_apply, detLineCoprodTensorEquiv_detLineCongr _ (LinearEquiv.refl 𝕜 E)
    (LinearEquiv.refl 𝕜 Λ) _ (fun x ↦ by simp) (fun p ↦ by simp), LinearMap.detLineCongr_refl,
    LinearEquiv.detLineCongr_refl, TensorProduct.congr_refl_refl, LinearEquiv.refl_apply]

end Naturality

section Ordered

/-! ### Ordered free directions

When the free directions are a finite product `Λ = Π i, U i`, as for the free endpoint variables
attached to the ends `i` of a Fredholm problem, an enumeration `e : Fin n ≃ κ` of the factors orders
the determinant line of `Λ` as a tensor product of the determinant lines of the factors
(`TauCeti.detLinePiOrderedEquiv`). -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {U : κ → Type*} [∀ i, AddCommGroup (U i)]
  [∀ i, Module 𝕜 (U i)] [∀ i, TopologicalSpace (U i)] [∀ i, FiniteDimensional 𝕜 (U i)] {n : ℕ}
  {D₃ : ((i : κ) → U i) →L[𝕜] F}

variable (D₁ D₃) in
/-- **The ordered determinant line of an operator extended by a product of directions.** For an
operator `D₁` with finite-dimensional kernel and cokernel, directions `D₃ : Π i, U i →L[𝕜] F` with
finite-dimensional factors `U i`, and an enumeration `e : Fin n ≃ κ` of the factors, the
isomorphism `det (D₁.coprod D₃) ≃ det D₁ ⊗ ⨂ᵢ det (U i)`. It is
`ContinuousLinearMap.detLineCoprodTensorEquiv` followed by the inverse of the ordered isomorphism
`⨂ᵢ det (U i) ≃ det (Π i, U i)` of `e` (`TauCeti.detLinePiOrderedEquiv`), which lists the factors
in the order `e 0, …, e (n - 1)`. -/
noncomputable def detLineCoprodPiTensorEquiv (e : Fin n ≃ κ) :
    ((D₁.coprod D₃ : E × ((i : κ) → U i) →L[𝕜] F) : E × ((i : κ) → U i) →ₗ[𝕜] F).detLine ≃ₗ[𝕜]
      (D₁ : E →ₗ[𝕜] F).detLine ⊗[𝕜] (⨂[𝕜] i, TauCeti.detLine 𝕜 (U i)) :=
  detLineCoprodTensorEquiv D₁ D₃ ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl 𝕜 _) (TauCeti.detLinePiOrderedEquiv 𝕜 U e).symm

/-- `ContinuousLinearMap.detLineCoprodPiTensorEquiv` followed by the ordered isomorphism
`⨂ᵢ det (U i) ≃ det (Π i, U i)` is `ContinuousLinearMap.detLineCoprodTensorEquiv`. -/
theorem congr_detLineCoprodPiTensorEquiv (e : Fin n ≃ κ)
    (t : ((D₁.coprod D₃ : E × ((i : κ) → U i) →L[𝕜] F) :
      E × ((i : κ) → U i) →ₗ[𝕜] F).detLine) :
    TensorProduct.congr (LinearEquiv.refl 𝕜 _) (TauCeti.detLinePiOrderedEquiv 𝕜 U e)
        (detLineCoprodPiTensorEquiv D₁ D₃ e t) =
      detLineCoprodTensorEquiv D₁ D₃ t := by
  rw [detLineCoprodPiTensorEquiv, LinearEquiv.trans_apply, ← LinearEquiv.trans_apply,
    ← TensorProduct.congr_trans]
  simp

/-- **The permutation law of the ordered free directions.** Listing the factors in the order
`e (σ 0), …, e (σ (n - 1))` instead of `e 0, …, e (n - 1)` multiplies the identification
`det (D₁.coprod D₃) ≃ det D₁ ⊗ ⨂ᵢ det (U i)` by the Koszul sign `σ.koszulSign` of the dimensions
of the factors. -/
theorem detLineCoprodPiTensorEquiv_perm_trans (σ : Equiv.Perm (Fin n)) (e : Fin n ≃ κ)
    (t : ((D₁.coprod D₃ : E × ((i : κ) → U i) →L[𝕜] F) :
      E × ((i : κ) → U i) →ₗ[𝕜] F).detLine) :
    detLineCoprodPiTensorEquiv D₁ D₃ (σ.trans e) t =
      ((σ.koszulSign (fun k ↦ finrank 𝕜 (U (e k))) : ℤ) : 𝕜) •
        detLineCoprodPiTensorEquiv D₁ D₃ e t := by
  simp only [detLineCoprodPiTensorEquiv, LinearEquiv.trans_apply]
  induction detLineCoprodTensorEquiv D₁ D₃ t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      TauCeti.detLinePiOrderedEquiv_symm_perm_trans, TensorProduct.tmul_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]

/-- **Naturality of the ordered determinant line of an extended operator.** Let
`e : E × Π i, U i ≃ E' × Π i, V i` and `eF : F ≃ F'` intertwine `D₁.coprod D₃` with
`D₁'.coprod D₃'`, and let `e` restrict to `eE : E ≃ E'` on `E × 0` and act on the second factor
by isomorphisms `g i : U i ≃ V i` of the factors. Then transporting determinant lines along
`(e, eF)` carries the ordered identification `det (D₁.coprod D₃) ≃ det D₁ ⊗ ⨂ᵢ det (U i)` to the
ordered identification for `D₁'.coprod D₃'` of the same enumeration of the factors, through the
transport along `(eE, eF)` and the tensor product of the isomorphisms `det (U i) ≃ det (V i)`
induced by the `g i`.

With `eE`, `eF` and the `g i` the identities, this says that the ordered identification does not
depend on the cutoffs of the extension. -/
theorem detLineCoprodPiTensorEquiv_detLineCongr {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    [TopologicalSpace E'] [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [ContinuousAdd F']
    {D₁' : E' →L[𝕜] F'} [FiniteDimensional 𝕜 D₁'.ker] [FiniteDimensional 𝕜 (F' ⧸ D₁'.range)]
    {V : κ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)] [∀ i, TopologicalSpace (V i)]
    [∀ i, FiniteDimensional 𝕜 (V i)] {D₃' : ((i : κ) → V i) →L[𝕜] F'}
    (e : (E × ((i : κ) → U i)) ≃ₗ[𝕜] E' × ((i : κ) → V i)) (eE : E ≃ₗ[𝕜] E')
    (g : ∀ i, U i ≃ₗ[𝕜] V i) (eF : F ≃ₗ[𝕜] F') (heE : ∀ x, e (x, 0) = (eE x, 0))
    (heU : ∀ p, (e p).2 = LinearEquiv.piCongrRight g p.2)
    (hD : ((D₁'.coprod D₃' : E' × ((i : κ) → V i) →L[𝕜] F') :
        E' × ((i : κ) → V i) →ₗ[𝕜] F') ∘ₗ e.toLinearMap =
      eF.toLinearMap ∘ₗ ((D₁.coprod D₃ : E × ((i : κ) → U i) →L[𝕜] F) :
        E × ((i : κ) → U i) →ₗ[𝕜] F))
    (f : Fin n ≃ κ)
    (t : ((D₁.coprod D₃ : E × ((i : κ) → U i) →L[𝕜] F) :
      E × ((i : κ) → U i) →ₗ[𝕜] F).detLine) :
    detLineCoprodPiTensorEquiv D₁' D₃' f (LinearMap.detLineCongr _ e eF hD t) =
      TensorProduct.congr
        ((D₁ : E →ₗ[𝕜] F).detLineCongr eE eF (comp_eq_of_coprod_comp_eq hD heE))
        (PiTensorProduct.congr fun i ↦ (g i).detLineCongr)
        (detLineCoprodPiTensorEquiv D₁ D₃ f t) := by
  rw [detLineCoprodPiTensorEquiv, LinearEquiv.trans_apply,
    detLineCoprodTensorEquiv_detLineCongr e eE (LinearEquiv.piCongrRight g) eF heE heU hD,
    detLineCoprodPiTensorEquiv, LinearEquiv.trans_apply]
  induction detLineCoprodTensorEquiv D₁ D₃ t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    congr 1
    rw [LinearEquiv.symm_apply_eq, ← TauCeti.detLineCongr_piCongrRight_detLinePiOrderedEquiv,
      LinearEquiv.apply_symm_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]

/-- **Changing the directions of an extension by a shear, ordered form.** Let
`L : Π i, U i →L[𝕜] E`, and let `D₃'` be directions with `(D₁.coprod D₃') ∘ shear L = D₁.coprod D₃`.
For every enumeration `e` of the factors, transport of determinant lines along the shear
`(x, l) ↦ (x + L l, l)` and the identity of `F`, followed by the ordered identification
`det (D₁.coprod D₃') ≃ det D₁ ⊗ ⨂ᵢ det (U i)`, is the ordered identification for `D₁.coprod D₃`. -/
theorem detLineCongr_shearEquiv_trans_detLineCoprodPiTensorEquiv [IsTopologicalAddGroup E]
    {D₃' : ((i : κ) → U i) →L[𝕜] F} (L : ((i : κ) → U i) →L[𝕜] E)
    (h : (D₁.coprod D₃').comp (L.shearEquiv : E × ((i : κ) → U i) →L[𝕜] E × ((i : κ) → U i)) =
      D₁.coprod D₃) (e : Fin n ≃ κ) :
    LinearMap.detLineCongr ((D₁.coprod D₃ : E × ((i : κ) → U i) →L[𝕜] F) :
          E × ((i : κ) → U i) →ₗ[𝕜] F)
        L.shearEquiv.toLinearEquiv (LinearEquiv.refl 𝕜 F)
        (by rw [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, ← h]
            exact (toLinearMap_comp (D₁.coprod D₃')
              (L.shearEquiv : E × ((i : κ) → U i) →L[𝕜] E × ((i : κ) → U i))).symm) ≪≫ₗ
      detLineCoprodPiTensorEquiv D₁ D₃' e =
      detLineCoprodPiTensorEquiv D₁ D₃ e := by
  rw [detLineCoprodPiTensorEquiv, detLineCoprodPiTensorEquiv, ← LinearEquiv.trans_assoc,
    detLineCongr_shearEquiv_trans_detLineCoprodTensorEquiv L h]

end Ordered

end ContinuousLinearMap
