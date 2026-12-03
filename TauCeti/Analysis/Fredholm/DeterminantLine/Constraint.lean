/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Constraint
public import TauCeti.Analysis.Fredholm.DeterminantLine.Basic
public import TauCeti.LinearAlgebra.Determinant.Complex.LinearMap
public import TauCeti.LinearAlgebra.Determinant.Pi.Basic

/-!
# The determinant line of an operator extended by finitely many constraints

Let `D : E →L[𝕜] F` have finite-dimensional kernel and cokernel, and let `L : E →L[𝕜] G` be a map
to a finite-dimensional space `G`. The **constrained operator** `D.prod L : E →L[𝕜] F × G`,
`x ↦ (D x, L x)`, is the linearization of a problem cut down by finitely many conditions, such as
a pseudoholomorphic curve required to pass through given points, with `L` the evaluation at the
points followed by the projection to the normal spaces of the constraints. It is not assumed to
be onto. Its index is `ind D - dim G` (`ContinuousLinearMap.index_prod`), and the five-term exact
sequence

`0 → ker (D.prod L) → ker D → G → (F × G) ⧸ range (D.prod L) → F ⧸ range D → 0`

of `TauCeti.Analysis.Fredholm.Constraint` refines this to a canonical isomorphism of determinant
lines

`det (D.prod L) ≃ det D ⊗ (det G)^*`

(`ContinuousLinearMap.detLineProdTensorEquiv`), with no choice of bases or complements. It is the
six-term isomorphism `TauCeti.detLineSixTermEquiv` of that sequence preceded by the zero space,
whose determinant line is canonically `𝕜`. This is the target-side counterpart of
`ContinuousLinearMap.detLineCoprodTensorEquiv`, which treats directions adjoined to the domain.

An orientation of `det D`, for instance the orientation of a moduli space of curves, together with
an orientation of the constraint space `G`, for instance the complex orientation of the normal
spaces at the points, therefore orients the constrained problem, whether or not it is regular.
When `D.prod L` is onto, `det (D.prod L)` is the determinant line of the kernel of the constrained
problem, the tangent space to the constrained moduli space; when it is bijective, the isomorphism
compares `det D` with `det G`, which is how a rigid curve through the points is counted with a sign.

The identification does not depend on how the constraints are presented
(`ContinuousLinearMap.detLineProdTensorEquiv_detLineCongr`). An isomorphism
`e : F × G ≃ F × G'` that does not change the first component, restricts to `eG : G ≃ G'` on
`0 × G` and intertwines `D.prod L` with `D.prod L'` carries the identification for `L` to that for
`L'`, through the isomorphism of dual determinant lines induced by `eG`. This covers

* changes of the constraint map by the equation, where `L' = L + M ∘ D` for a linear `M : F → G`
  and `e (y, g) = (y, g + M y)`;
* relabelings of the constraint space, where `L' = eG ∘ L` and `e = id × eG`.

When the constraints form a finite product `G = Π i, V i`, one factor for each point, an
enumeration `e : Fin n ≃ κ` of the points orders the determinant line of `G` as a tensor product
(`TauCeti.detLinePiOrderedEquiv`), and gives the ordered identification
`det (D.prod L) ≃ det D ⊗ (⨂ i, det (V i))^*`
(`ContinuousLinearMap.detLineProdPiTensorEquiv`). Reordering the points multiplies it by the
Koszul sign of the permutation on the dimensions of the factors
(`ContinuousLinearMap.detLineProdPiTensorEquiv_perm_trans`). A point constraint on a curve in a
four-manifold has the normal plane as its factor, of even real dimension, so this sign is `+1`
and the ordered identification does not depend on the order of the points
(`ContinuousLinearMap.detLineProdPiTensorEquiv_eq_of_even`). It is compatible with changes of the
constraint map by the equation in the same way
(`ContinuousLinearMap.detLineProdPiTensorEquiv_detLineCongr`).

When `D` and `L` are complex linear, the determinant lines of `D` and of `D.prod L` and that of the
complex space `G` carry complex orientations, and the identification respects them
(`LinearMap.isComplexPositiveDetLine_prod_iff`): it is the six-term isomorphism of the real
restriction of a complex exact sequence
(`TauCeti.exists_isComplexPositiveTMulDual_detLineSixTermEquiv_congr_eq_tmul`), and complex spaces
have even real dimension. In particular, when `D.prod L` is bijective, the comparison of the
complex orientations of `det D` and of `G` through it has sign `+1`
(`LinearMap.exists_detLineProdTensorEquiv_detLineEquivOfBijective_symm_one_eq_tmul`): a regular
complex-linear incidence problem, such as the normal Cauchy–Riemann operator of a holomorphic curve
in a complex surface constrained by its values at points, counts with sign `+1`.

## Main definitions

* `ContinuousLinearMap.detLineProdTensorEquiv`: the isomorphism
  `det (D.prod L) ≃ det D ⊗ (det G)^*`.
* `ContinuousLinearMap.detLineProdPiTensorEquiv`: for a product of constraint spaces and an
  enumeration of its factors, the isomorphism `det (D.prod L) ≃ det D ⊗ (⨂ i, det (V i))^*`.

## Main results

* `ContinuousLinearMap.detLineProdTensorEquiv_tmul`: its value on exterior products.
* `ContinuousLinearMap.detLineProdTensorEquiv_detLineCongr`: it is natural for changes of the
  presentation of the constraints fixing `D`.
* `ContinuousLinearMap.detLineProdPiTensorEquiv_detLineCongr`: the ordered identification is
  natural for changes of the presentation of the constraints fixing `D` and the constraint space.
* `ContinuousLinearMap.detLineProdPiTensorEquiv_perm_trans`: the permutation law of the ordered
  identification.
* `ContinuousLinearMap.detLineProdPiTensorEquiv_eq_of_even`: for even-dimensional constraint
  spaces it does not depend on the enumeration.
* `LinearMap.IsComplexPositiveDetLine.exists_detLineProdTensorEquiv_eq_tmul`,
  `LinearMap.isComplexPositiveDetLine_prod_iff`: for complex-linear `D` and `L` the identification
  respects complex orientations.
* `LinearMap.exists_detLineProdTensorEquiv_detLineEquivOfBijective_symm_one_eq_tmul`: a bijective
  complex-linear constrained operator compares the complex orientations with sign `+1`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 3.4 (evaluation maps and transversality to cycles)
  and Section A.2 (determinant lines of exact sequences).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368.
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup G] [Module 𝕜 G]
  [TopologicalSpace G] {D : E →L[𝕜] F} {L : E →L[𝕜] G}
  [FiniteDimensional 𝕜 D.ker] [FiniteDimensional 𝕜 (F ⧸ D.range)] [FiniteDimensional 𝕜 G]

attribute [local instance] finiteDimensional_quotient_range_prod

omit [FiniteDimensional 𝕜 D.ker] [FiniteDimensional 𝕜 (F ⧸ D.range)] [FiniteDimensional 𝕜 G] in
/-- The zero map from the zero space into the kernel of the constrained operator. -/
private def punitToKerProd : PUnit.{1} →ₗ[𝕜] (D.prod L).ker := 0

omit [FiniteDimensional 𝕜 D.ker] [FiniteDimensional 𝕜 (F ⧸ D.range)] [FiniteDimensional 𝕜 G] in
private theorem punitToKerProd_injective : Function.Injective (punitToKerProd (D := D) (L := L)) :=
  Function.injective_of_subsingleton _

omit [FiniteDimensional 𝕜 D.ker] [FiniteDimensional 𝕜 (F ⧸ D.range)] [FiniteDimensional 𝕜 G] in
private theorem exact_punitToKerProd_kerProdToKer :
    Function.Exact (punitToKerProd (D := D) (L := L)) (kerProdToKer D L) :=
  (LinearMap.exact_zero_iff_injective _ _).2 (kerProdToKer_injective D L)

variable (𝕜 G) in
/-- The isomorphism `det 0 ⊗ (det G)^* ≃ (det G)^*`, through the canonical generator of the
determinant line of the zero space. -/
private noncomputable def detLinePUnitTensorDualEquiv :
    TauCeti.detLine 𝕜 PUnit.{1} ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 G) ≃ₗ[𝕜]
      Dual 𝕜 (TauCeti.detLine 𝕜 G) :=
  TensorProduct.congr (TauCeti.detLineEquivOfFinrankEqZero finrank_zero_of_subsingleton)
      (LinearEquiv.refl 𝕜 _) ≪≫ₗ
    TensorProduct.lid 𝕜 _

omit [TopologicalSpace G] [FiniteDimensional 𝕜 G] in
private theorem detLinePUnitTensorDualEquiv_tmul (u : Fin (finrank 𝕜 PUnit.{1}) → PUnit.{1})
    (ψ : Dual 𝕜 (TauCeti.detLine 𝕜 G)) :
    detLinePUnitTensorDualEquiv 𝕜 G (exteriorPower.ιMulti 𝕜 _ u ⊗ₜ ψ) = ψ := by
  simp [detLinePUnitTensorDualEquiv]

variable (D L) in
/-- The six-term isomorphism `TauCeti.detLineSixTermEquiv` of the exact sequence
`0 → 0 → ker (D.prod L) → ker D → G → (F × G) ⧸ range (D.prod L) → F ⧸ range D → 0`
of the constraints. -/
private noncomputable def detLineProdSixTermEquiv :
    ((D.prod L : E →L[𝕜] F × G) : E →ₗ[𝕜] F × G).detLine ≃ₗ[𝕜]
      (TauCeti.detLine 𝕜 PUnit.{1} ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 G)) ⊗[𝕜]
        (TauCeti.detLine 𝕜 D.ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ D.range))) :=
  TauCeti.detLineSixTermEquiv punitToKerProd_injective exact_punitToKerProd_kerProdToKer
    (exact_kerProdToKer_domRestrict D L) (exact_domRestrict_constraintToCoker D L)
    (exact_constraintToCoker_cokerProdHom D L) (cokerProdHom_surjective D L)

variable (D L) in
/-- **The determinant line of a constrained operator.** For `D : E →L[𝕜] F` with
finite-dimensional kernel and cokernel and finitely many constraints `L : E →L[𝕜] G`, the
canonical isomorphism `det (D.prod L) ≃ det D ⊗ (det G)^*`. It is `TauCeti.detLineSixTermEquiv`
for the exact sequence
`0 → 0 → ker (D.prod L) → ker D → G → (F × G) ⧸ range (D.prod L) → F ⧸ range D → 0`,
followed by the identification of the determinant line of the zero space with `𝕜`; its value on
exterior products is `ContinuousLinearMap.detLineProdTensorEquiv_tmul`. The constrained operator
need not be onto. -/
noncomputable def detLineProdTensorEquiv :
    ((D.prod L : E →L[𝕜] F × G) : E →ₗ[𝕜] F × G).detLine ≃ₗ[𝕜]
      (D : E →ₗ[𝕜] F).detLine ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 G) :=
  detLineProdSixTermEquiv D L ≪≫ₗ (detLinePUnitTensorDualEquiv 𝕜 G).rTensor _ ≪≫ₗ
    TensorProduct.comm 𝕜 _ _

/-- `ContinuousLinearMap.detLineProdTensorEquiv` is the six-term isomorphism of the exact sequence
of the constraints, followed by the identification of `det 0` with `𝕜` and the exchange of the
two factors. -/
private theorem detLineProdTensorEquiv_apply
    (t : ((D.prod L : E →L[𝕜] F × G) : E →ₗ[𝕜] F × G).detLine) :
    detLineProdTensorEquiv D L t =
      TensorProduct.comm 𝕜 _ _
        ((detLinePUnitTensorDualEquiv 𝕜 G).rTensor _ (detLineProdSixTermEquiv D L t)) :=
  (rfl)

/-- **The value of `ContinuousLinearMap.detLineProdTensorEquiv` on exterior products.** Choose
`v`, a family of `dim (ker (D.prod L))` vectors of `ker (D.prod L)`, and families `w`, `x`
and `y` in `ker D`, `G` and `(F × G) ⧸ range (D.prod L)` whose images complete them along the
exact sequence `0 → ker (D.prod L) → ker D → G → (F × G) ⧸ range (D.prod L) → F ⧸ range D → 0`.
Let `β`, `γ`, `δ` and `ε` be the exterior products in `ker (D.prod L)`, `ker D`, `G` and
`(F × G) ⧸ range (D.prod L)` of `v` and of the images of `v`, `w` and `x` followed by `w`, `x` and
`y`. If `ψ` takes the value `1` at `δ` and `χ` takes the value `1` at the exterior product of the
images of `y` in `F ⧸ range D`, then `β ⊗ φ` goes to `φ ε • ((γ ⊗ χ) ⊗ ψ)`. -/
theorem detLineProdTensorEquiv_tmul (v : Fin (finrank 𝕜 (D.prod L).ker) → (D.prod L).ker)
    (w : Fin (finrank 𝕜 (L.domRestrict D.ker).range) → D.ker)
    (x : Fin (finrank 𝕜 (LinearMap.range (constraintToCoker D L))) → G)
    (y : Fin (finrank 𝕜 (F ⧸ D.range)) → (F × G) ⧸ (D.prod L).range)
    {β : TauCeti.detLine 𝕜 (D.prod L).ker}
    (hβ : (β : ExteriorAlgebra 𝕜 (D.prod L).ker) = ExteriorAlgebra.ιMulti 𝕜 _ v)
    {γ : TauCeti.detLine 𝕜 D.ker} (hγ : (γ : ExteriorAlgebra 𝕜 D.ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (kerProdToKer D L ∘ v) w))
    {δ : TauCeti.detLine 𝕜 G} (hδ : (δ : ExteriorAlgebra 𝕜 G) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (L.domRestrict D.ker ∘ w) x))
    {ε : TauCeti.detLine 𝕜 ((F × G) ⧸ (D.prod L).range)}
    (hε : (ε : ExteriorAlgebra 𝕜 ((F × G) ⧸ (D.prod L).range)) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (constraintToCoker D L ∘ x) y))
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 ((F × G) ⧸ (D.prod L).range)))
    {ψ : Dual 𝕜 (TauCeti.detLine 𝕜 G)} (hψ : ψ δ = 1)
    {χ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ D.range))}
    (hχ : χ (exteriorPower.ιMulti 𝕜 _ (cokerProdHom D L ∘ y)) = 1) :
    detLineProdTensorEquiv D L (β ⊗ₜ φ) = φ ε • ((γ ⊗ₜ χ) ⊗ₜ ψ) := by
  -- The kernel of the constrained operator is the range of the injective inclusion of kernels.
  have hr : finrank 𝕜 (LinearMap.range (kerProdToKer D L)) = finrank 𝕜 (D.prod L).ker :=
    LinearMap.finrank_range_of_inj (kerProdToKer_injective D L)
  -- The empty family opening the sequence at the zero space.
  have hp : finrank 𝕜 PUnit.{1} = 0 := finrank_zero_of_subsingleton
  set u : Fin (finrank 𝕜 PUnit.{1}) → PUnit.{1} := Fin.elim0 ∘ Fin.cast hp with hu_def
  have hu : ExteriorAlgebra.ιMulti 𝕜 _ (punitToKerProd (D := D) (L := L) ∘ u) = 1 := by
    rw [hu_def, ← Function.comp_assoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast,
      ExteriorAlgebra.ιMulti_zero_apply]
  have hβ' : (β : ExteriorAlgebra 𝕜 (D.prod L).ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (punitToKerProd ∘ u) (v ∘ Fin.cast hr)) := by
    rw [hβ, ← ExteriorAlgebra.ιMulti_mul_ιMulti, TauCeti.ExteriorAlgebra.ιMulti_comp_cast, hu,
      one_mul]
  have hγ' : (γ : ExteriorAlgebra 𝕜 D.ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (kerProdToKer D L ∘ (v ∘ Fin.cast hr)) w) := by
    rw [hγ, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti,
      ← Function.comp_assoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  rw [detLineProdTensorEquiv_apply, detLineProdSixTermEquiv,
    TauCeti.detLineSixTermEquiv_tmul _ _ _ _ _ _ u (v ∘ Fin.cast hr) w x y hβ' hγ' hδ hε φ hψ hχ,
    LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.rTensor_tmul,
    detLinePUnitTensorDualEquiv_tmul, TensorProduct.comm_tmul]

section Naturality

/-! ### Changing the presentation of the constraints -/

variable {G' : Type*} [AddCommGroup G'] [Module 𝕜 G'] [TopologicalSpace G'] [FiniteDimensional 𝕜 G']
  {L' : E →L[𝕜] G'}

omit [TopologicalSpace G] [FiniteDimensional 𝕜 G] [TopologicalSpace G']
  [FiniteDimensional 𝕜 G'] in
/-- The identification `det 0 ⊗ (det G)^* ≃ (det G)^*`, applied to the first factor and followed
by the exchange of the factors, commutes with the isomorphisms induced by `eG : G ≃ G'` and by
identities. -/
private theorem comm_rTensor_detLinePUnitTensorDualEquiv_congr {A B : Type*} [AddCommGroup A]
    [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B] (eG : G ≃ₗ[𝕜] G')
    (s : (TauCeti.detLine 𝕜 PUnit.{1} ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 G)) ⊗[𝕜]
      (TauCeti.detLine 𝕜 A ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 B))) :
    TensorProduct.comm 𝕜 _ _ ((detLinePUnitTensorDualEquiv 𝕜 G').rTensor _
        (TensorProduct.congr
          (TensorProduct.congr (LinearEquiv.refl 𝕜 PUnit.{1}).detLineCongr
            eG.detLineCongr.symm.dualMap)
          (TensorProduct.congr (LinearEquiv.refl 𝕜 A).detLineCongr
            (LinearEquiv.refl 𝕜 B).detLineCongr.symm.dualMap) s)) =
      TensorProduct.congr (LinearEquiv.refl 𝕜 _) eG.detLineCongr.symm.dualMap
        (TensorProduct.comm 𝕜 _ _ ((detLinePUnitTensorDualEquiv 𝕜 G).rTensor _ s)) := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul s d =>
    induction s using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    | tmul a ψ => simp [detLinePUnitTensorDualEquiv]

/-- `ContinuousLinearMap.detLineProdTensorEquiv_detLineCongr` for given isomorphisms `e₂` of the
kernels and `e₅` of the cokernels of the two constrained operators, compatible with the five-term
exact sequences. -/
private theorem detLineProdTensorEquiv_congr (eG : G ≃ₗ[𝕜] G')
    (e₂ : (D.prod L).ker ≃ₗ[𝕜] (D.prod L').ker)
    (e₅ : ((F × G) ⧸ (D.prod L).range) ≃ₗ[𝕜] (F × G') ⧸ (D.prod L').range)
    (h₂ : ∀ v, kerProdToKer D L' (e₂ v) = kerProdToKer D L v)
    (h₃ : ∀ x : D.ker, L'.domRestrict D.ker x = eG (L.domRestrict D.ker x))
    (h₄ : ∀ g, constraintToCoker D L' (eG g) = e₅ (constraintToCoker D L g))
    (h₅ : ∀ z, cokerProdHom D L' (e₅ z) = cokerProdHom D L z)
    (t : ((D.prod L : E →L[𝕜] F × G) : E →ₗ[𝕜] F × G).detLine) :
    detLineProdTensorEquiv D L'
        (TensorProduct.congr e₂.detLineCongr e₅.detLineCongr.symm.dualMap t) =
      TensorProduct.congr (LinearEquiv.refl 𝕜 _) eG.detLineCongr.symm.dualMap
        (detLineProdTensorEquiv D L t) := by
  rw [detLineProdTensorEquiv_apply, detLineProdTensorEquiv_apply,
    ← comm_rTensor_detLinePUnitTensorDualEquiv_congr eG]
  refine congrArg (fun s ↦ TensorProduct.comm 𝕜 _ _
    ((detLinePUnitTensorDualEquiv 𝕜 G').rTensor _ s)) ?_
  -- The exactness data of both sequences is read off `detLineProdSixTermEquiv`.
  refine TauCeti.detLineSixTermEquiv_congr _ _ _ _ _ _ _ _ _ _ _ _ (LinearEquiv.refl 𝕜 PUnit.{1})
    e₂ (LinearEquiv.refl 𝕜 D.ker) eG e₅ (LinearEquiv.refl 𝕜 (F ⧸ D.range)) ?_ ?_ ?_ ?_ ?_ t
  exacts [LinearMap.ext fun _ ↦ (map_zero e₂).symm, LinearMap.ext h₂, LinearMap.ext h₃,
    LinearMap.ext h₄, LinearMap.ext h₅]

/-- **Independence of the presentation of the constraints.** Let `e : F × G ≃ F × G'` not change
the first component, restrict to `eG : G ≃ G'` on `0 × G`, and intertwine `D.prod L` with
`D.prod L'`. Then transporting determinant lines along `e` (`LinearMap.detLineCongr`) carries the
identification `det (D.prod L) ≃ det D ⊗ (det G)^*` to the identification
`det (D.prod L') ≃ det D ⊗ (det G')^*`, through the isomorphism `(det G)^* ≃ (det G')^*` induced by
`eG`.

For instance `e (y, g) = (y, g + M y)` with `L' = L + M ∘ D` changes the constraint map by the
equation, and `e = id × eG` with `L' = eG ∘ L` relabels the constraint space. -/
theorem detLineProdTensorEquiv_detLineCongr (e : (F × G) ≃ₗ[𝕜] F × G') (eG : G ≃ₗ[𝕜] G')
    (heF : ∀ p, (e p).1 = p.1) (heG : ∀ g, e (0, g) = (0, eG g))
    (hD : ((D.prod L' : E →L[𝕜] F × G') : E →ₗ[𝕜] F × G') ∘ₗ (LinearEquiv.refl 𝕜 E).toLinearMap =
      e.toLinearMap ∘ₗ ((D.prod L : E →L[𝕜] F × G) : E →ₗ[𝕜] F × G))
    (t : ((D.prod L : E →L[𝕜] F × G) : E →ₗ[𝕜] F × G).detLine) :
    detLineProdTensorEquiv D L' (LinearMap.detLineCongr _ (LinearEquiv.refl 𝕜 E) e hD t) =
      TensorProduct.congr (LinearEquiv.refl 𝕜 _) eG.detLineCongr.symm.dualMap
        (detLineProdTensorEquiv D L t) := by
  have hD' (x : E) : D.prod L' x = e (D.prod L x) := LinearMap.congr_fun hD x
  rw [LinearMap.detLineCongr_eq_congr]
  refine detLineProdTensorEquiv_congr eG _ _ (fun v ↦ Subtype.ext ?_) (fun x ↦ ?_)
    (fun g ↦ ?_) (fun z ↦ ?_) t
  · -- The kernels are identified by the identity of `E`.
    rw [coe_kerProdToKer_apply, coe_kerProdToKer_apply, LinearEquiv.ofSubmodules_apply,
      LinearEquiv.refl_apply]
  · -- On `ker D`, the constrained operators read `(0, L x)` and `(0, L' x) = e (0, L x)`.
    have hx := hD' x
    have h0 : D x = 0 := x.property
    rw [prod_apply, prod_apply, h0, heG] at hx
    rw [domRestrict_apply, domRestrict_apply]
    exact congrArg Prod.snd hx
  · rw [constraintToCoker_apply, constraintToCoker_apply, Submodule.Quotient.equiv_apply,
      Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, heG]
  · induction z using Submodule.Quotient.induction_on with
    | H y =>
      rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, cokerProdHom_mk, cokerProdHom_mk,
        LinearEquiv.coe_toLinearMap, heF]

end Naturality

section Ordered

/-! ### Ordered point constraints

When the constraint space is a finite product `G = Π i, V i`, as for the normal spaces at finitely
many points through which a curve is required to pass, an enumeration `e : Fin n ≃ κ` of the
factors orders the determinant line of `G` as a tensor product of the determinant lines of the
factors (`TauCeti.detLinePiOrderedEquiv`). -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {V : κ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module 𝕜 (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, FiniteDimensional 𝕜 (V i)] {n : ℕ}
  {L₃ : E →L[𝕜] (i : κ) → V i}

variable (D L₃) in
/-- **The ordered determinant line of an operator constrained at finitely many points.** For an
operator `D` with finite-dimensional kernel and cokernel, constraints `L₃ : E →L[𝕜] Π i, V i` with
finite-dimensional factors `V i`, and an enumeration `e : Fin n ≃ κ` of the factors, the
isomorphism `det (D.prod L₃) ≃ det D ⊗ (⨂ᵢ det (V i))^*`. It is
`ContinuousLinearMap.detLineProdTensorEquiv` followed by the dual of the ordered isomorphism
`⨂ᵢ det (V i) ≃ det (Π i, V i)` of `e` (`TauCeti.detLinePiOrderedEquiv`), which lists the factors
in the order `e 0, …, e (n - 1)`. -/
noncomputable def detLineProdPiTensorEquiv (e : Fin n ≃ κ) :
    ((D.prod L₃ : E →L[𝕜] F × ((i : κ) → V i)) : E →ₗ[𝕜] F × ((i : κ) → V i)).detLine ≃ₗ[𝕜]
      (D : E →ₗ[𝕜] F).detLine ⊗[𝕜] Dual 𝕜 (⨂[𝕜] i, TauCeti.detLine 𝕜 (V i)) :=
  detLineProdTensorEquiv D L₃ ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl 𝕜 _) (TauCeti.detLinePiOrderedEquiv 𝕜 V e).dualMap

/-- `ContinuousLinearMap.detLineProdPiTensorEquiv` followed by the dual of the inverse of the
ordered isomorphism `⨂ᵢ det (V i) ≃ det (Π i, V i)` is
`ContinuousLinearMap.detLineProdTensorEquiv`. -/
theorem congr_detLineProdPiTensorEquiv (e : Fin n ≃ κ)
    (t : ((D.prod L₃ : E →L[𝕜] F × ((i : κ) → V i)) :
      E →ₗ[𝕜] F × ((i : κ) → V i)).detLine) :
    TensorProduct.congr (LinearEquiv.refl 𝕜 _) (TauCeti.detLinePiOrderedEquiv 𝕜 V e).symm.dualMap
        (detLineProdPiTensorEquiv D L₃ e t) =
      detLineProdTensorEquiv D L₃ t := by
  have h : (TauCeti.detLinePiOrderedEquiv 𝕜 V e).dualMap.trans
      (TauCeti.detLinePiOrderedEquiv 𝕜 V e).symm.dualMap = LinearEquiv.refl 𝕜 _ := by
    ext φ s
    simp [LinearEquiv.dualMap_apply]
  rw [detLineProdPiTensorEquiv, LinearEquiv.trans_apply, ← LinearEquiv.trans_apply,
    ← TensorProduct.congr_trans, h]
  simp

/-- **The permutation law of ordered point constraints.** Listing the factors in the order
`e (σ 0), …, e (σ (n - 1))` instead of `e 0, …, e (n - 1)` multiplies the identification
`det (D.prod L₃) ≃ det D ⊗ (⨂ᵢ det (V i))^*` by the Koszul sign `σ.koszulSign` of the dimensions
of the factors. -/
theorem detLineProdPiTensorEquiv_perm_trans (σ : Equiv.Perm (Fin n)) (e : Fin n ≃ κ)
    (t : ((D.prod L₃ : E →L[𝕜] F × ((i : κ) → V i)) :
      E →ₗ[𝕜] F × ((i : κ) → V i)).detLine) :
    detLineProdPiTensorEquiv D L₃ (σ.trans e) t =
      ((σ.koszulSign (fun k ↦ finrank 𝕜 (V (e k))) : ℤ) : 𝕜) •
        detLineProdPiTensorEquiv D L₃ e t := by
  simp only [detLineProdPiTensorEquiv, LinearEquiv.trans_apply]
  induction detLineProdTensorEquiv D L₃ t using TensorProduct.inductionOn with
  | tmul a ψ =>
    rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, ← TensorProduct.tmul_smul]
    congr 1
    ext s
    simp [TauCeti.detLinePiOrderedEquiv_perm_trans]
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]

/-- **Even-dimensional point constraints need no order.** If every factor `V i` has even
dimension, as the normal plane at a point of a curve in a four-manifold does, the identification
`det (D.prod L₃) ≃ det D ⊗ (⨂ᵢ det (V i))^*` is the same for every enumeration of the factors:
the Koszul signs of the permutation law are all `+1`. -/
theorem detLineProdPiTensorEquiv_eq_of_even (h : ∀ i, Even (finrank 𝕜 (V i)))
    (e e' : Fin n ≃ κ) :
    detLineProdPiTensorEquiv D L₃ e' = detLineProdPiTensorEquiv D L₃ e := by
  ext t
  have he : (e'.trans e.symm).trans e = e' := by ext k; simp
  rw [← he, detLineProdPiTensorEquiv_perm_trans, Equiv.Perm.koszulSign_eq_one, Units.val_one,
    Int.cast_one, one_smul]
  exact fun k ↦ (h (e k)).neg_one_pow

/-- **Independence of the presentation of ordered point constraints.** If
`e : F × Π i, V i ≃ F × Π i, V i` does not change the first component, fixes `0 × Π i, V i`
pointwise and intertwines `D.prod L₃` with `D.prod L₃'`, then transporting determinant lines along
`e` (`LinearMap.detLineCongr`) carries the ordered identification for `L₃` to the one for `L₃'`,
for every enumeration of the factors. This covers `L₃' = L₃ + M ∘ D` with `e (y, g) = (y, g + M y)`.
-/
theorem detLineProdPiTensorEquiv_detLineCongr {L₃' : E →L[𝕜] (i : κ) → V i}
    (e : (F × ((i : κ) → V i)) ≃ₗ[𝕜] F × ((i : κ) → V i)) (heF : ∀ p, (e p).1 = p.1)
    (heV : ∀ g, e (0, g) = (0, g))
    (hD : ((D.prod L₃' : E →L[𝕜] F × ((i : κ) → V i)) : E →ₗ[𝕜] F × ((i : κ) → V i)) ∘ₗ
        (LinearEquiv.refl 𝕜 E).toLinearMap = e.toLinearMap ∘ₗ
        ((D.prod L₃ : E →L[𝕜] F × ((i : κ) → V i)) : E →ₗ[𝕜] F × ((i : κ) → V i)))
    (f : Fin n ≃ κ)
    (t : ((D.prod L₃ : E →L[𝕜] F × ((i : κ) → V i)) :
      E →ₗ[𝕜] F × ((i : κ) → V i)).detLine) :
    detLineProdPiTensorEquiv D L₃' f (LinearMap.detLineCongr _ (LinearEquiv.refl 𝕜 E) e hD t) =
      detLineProdPiTensorEquiv D L₃ f t := by
  simp only [detLineProdPiTensorEquiv, LinearEquiv.trans_apply]
  rw [detLineProdTensorEquiv_detLineCongr e (LinearEquiv.refl 𝕜 _) heF heV hD]
  induction detLineProdTensorEquiv D L₃ t using TensorProduct.inductionOn with
  | tmul a ψ => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end Ordered

end ContinuousLinearMap

/-! ### Complex orientations

For complex-linear `D : E →L[ℂ] F` and constraints `L : E →L[ℂ] G`, the real determinant lines of
`D` and of `D.prod L` carry complex orientations (`LinearMap.IsComplexPositiveDetLine`), and so
does the real determinant line of the complex space `G` (`TauCeti.IsComplexPositive`). The
identification `det (D.prod L) ≃ det D ⊗ (det G)^*` of the underlying real operators respects
them. -/

namespace LinearMap

open TauCeti ContinuousLinearMap

attribute [local instance] ContinuousLinearMap.finiteDimensional_quotient_range_prod

variable {E F G : Type*}
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G]
  {D : E →L[ℂ] F} {L : E →L[ℂ] G}
  [FiniteDimensional ℝ (D.restrictScalars ℝ).ker]
  [FiniteDimensional ℝ (F ⧸ (D.restrictScalars ℝ).range)] [FiniteDimensional ℝ G]

/-! The maps of the real sequence of the constraints commute with the identifications of the real
and complex kernels and cokernels. -/

-- The kernel and cokernel of the restriction of `D.prod L` agree with those of the product of the
-- restrictions only up to definitional unfolding, which defeats rewriting, so each square is
-- checked by an explicit chain of equations, as in
-- `LinearMap.kerCompToKer_comp_kerRestrictScalarsEquiv`.

omit [FiniteDimensional ℝ (D.restrictScalars ℝ).ker]
  [FiniteDimensional ℝ (F ⧸ (D.restrictScalars ℝ).range)] [FiniteDimensional ℝ G] in
/-- The inclusion of kernels commutes with the identifications of real and complex kernels. -/
private theorem kerProdToKer_comp_kerRestrictScalarsEquiv :
    kerProdToKer (D.restrictScalars ℝ) (L.restrictScalars ℝ) ∘ₗ
    (((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).kerRestrictScalarsEquiv ℝ).toLinearMap =
      ((D : E →ₗ[ℂ] F).kerRestrictScalarsEquiv ℝ).toLinearMap ∘ₗ
      (kerProdToKer D L).restrictScalars ℝ :=
  LinearMap.ext fun x ↦ Subtype.ext ((coe_kerProdToKer_apply _ _ _).trans
    ((((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).coe_kerRestrictScalarsEquiv_apply ℝ x).trans
      ((coe_kerProdToKer_apply D L x).symm.trans
        ((D : E →ₗ[ℂ] F).coe_kerRestrictScalarsEquiv_apply ℝ _).symm)))

omit [FiniteDimensional ℝ (D.restrictScalars ℝ).ker]
  [FiniteDimensional ℝ (F ⧸ (D.restrictScalars ℝ).range)] [FiniteDimensional ℝ G] in
/-- The constraint map on the kernel commutes with the identification of real and complex
kernels. -/
private theorem domRestrict_comp_kerRestrictScalarsEquiv :
    ((L.restrictScalars ℝ).domRestrict (D.restrictScalars ℝ).ker :
      (D.restrictScalars ℝ).ker →ₗ[ℝ] G) ∘ₗ
    ((D : E →ₗ[ℂ] F).kerRestrictScalarsEquiv ℝ).toLinearMap =
      (LinearEquiv.refl ℝ G).toLinearMap ∘ₗ
      (L.domRestrict D.ker : D.ker →ₗ[ℂ] G).restrictScalars ℝ :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap,
      ContinuousLinearMap.domRestrict_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.refl_apply]
    exact congrArg L ((D : E →ₗ[ℂ] F).coe_kerRestrictScalarsEquiv_apply ℝ x)

omit [FiniteDimensional ℝ (D.restrictScalars ℝ).ker]
  [FiniteDimensional ℝ (F ⧸ (D.restrictScalars ℝ).range)] [FiniteDimensional ℝ G] in
/-- The map from the constraint space to the cokernel commutes with the identification of real
and complex cokernels. -/
private theorem constraintToCoker_comp_refl :
    constraintToCoker (D.restrictScalars ℝ) (L.restrictScalars ℝ) ∘ₗ
    (LinearEquiv.refl ℝ G).toLinearMap =
      (((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).cokerRestrictScalarsEquiv ℝ).symm.toLinearMap ∘ₗ
      (constraintToCoker D L).restrictScalars ℝ :=
  LinearMap.ext fun g ↦ (constraintToCoker_apply _ _ g).trans
    ((cokerRestrictScalarsEquiv_symm_mk ℝ ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G) _).symm.trans
      (congrArg _ (constraintToCoker_apply D L g).symm))

omit [FiniteDimensional ℝ (D.restrictScalars ℝ).ker]
  [FiniteDimensional ℝ (F ⧸ (D.restrictScalars ℝ).range)] [FiniteDimensional ℝ G] in
/-- The map of cokernels commutes with the identifications of real and complex cokernels. -/
private theorem cokerProdHom_comp_cokerRestrictScalarsEquiv_symm :
    cokerProdHom (D.restrictScalars ℝ) (L.restrictScalars ℝ) ∘ₗ
    (((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).cokerRestrictScalarsEquiv ℝ).symm.toLinearMap =
      ((D : E →ₗ[ℂ] F).cokerRestrictScalarsEquiv ℝ).symm.toLinearMap ∘ₗ
      (cokerProdHom D L).restrictScalars ℝ :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦
    ((congrArg (cokerProdHom (D.restrictScalars ℝ) (L.restrictScalars ℝ))
      (cokerRestrictScalarsEquiv_symm_mk ℝ ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G) y)).trans
      (cokerProdHom_mk (D.restrictScalars ℝ) (L.restrictScalars ℝ) y)).trans
      ((cokerRestrictScalarsEquiv_symm_mk ℝ (D : E →ₗ[ℂ] F) y.1).symm.trans
        (congrArg _ (cokerProdHom_mk D L y).symm))

/-- The six-term exact sequence of the constraints of `D.restrictScalars ℝ` is the real
restriction of that of `D`, through the identifications of the real and complex kernels and
cokernels. So `TauCeti.exists_isComplexPositiveTMulDual_detLineSixTermEquiv_congr_eq_tmul`
applies: the six-term isomorphism sends a complex positive element of the determinant line of the
constrained operator to a tensor product of complex positive elements. -/
private theorem exists_detLineProdSixTermEquiv_eq_tmul
    {z : (((D.restrictScalars ℝ).prod (L.restrictScalars ℝ) : E →L[ℝ] F × G) :
      E →ₗ[ℝ] F × G).detLine}
    (hz : ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).IsComplexPositiveDetLine z) :
    ∃ (s₁ : TauCeti.detLine ℝ PUnit.{1} ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ G))
        (x : ((D.restrictScalars ℝ : E →L[ℝ] F) : E →ₗ[ℝ] F).detLine),
      IsComplexPositiveTMulDual s₁ ∧ (D : E →ₗ[ℂ] F).IsComplexPositiveDetLine x ∧
        detLineProdSixTermEquiv (D.restrictScalars ℝ) (L.restrictScalars ℝ) z =
          TensorProduct.congr (LinearEquiv.refl ℝ PUnit.{1}).detLineCongr
            (LinearEquiv.refl ℝ G).detLineCongr.symm.dualMap s₁ ⊗ₜ x := by
  set P : E →ₗ[ℂ] F × G := ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G)
  -- The first square between the complex sequence and the real one consists of zero maps out of
  -- the zero space; the other four are the lemmas above.
  obtain ⟨s₁, s₂, hs₁, hs₂, h⟩ := exists_isComplexPositiveTMulDual_detLineSixTermEquiv_congr_eq_tmul
    (f₁ := punitToKerProd (D := D) (L := L)) (f₂ := kerProdToKer D L)
    (f₃ := L.domRestrict D.ker) (f₄ := constraintToCoker D L) (f₅ := cokerProdHom D L)
    (punitToKerProd_injective (D := D.restrictScalars ℝ) (L := L.restrictScalars ℝ))
    (exact_punitToKerProd_kerProdToKer (D := D.restrictScalars ℝ) (L := L.restrictScalars ℝ))
    (exact_kerProdToKer_domRestrict (D.restrictScalars ℝ) (L.restrictScalars ℝ))
    (exact_domRestrict_constraintToCoker (D.restrictScalars ℝ) (L.restrictScalars ℝ))
    (exact_constraintToCoker_cokerProdHom (D.restrictScalars ℝ) (L.restrictScalars ℝ))
    (cokerProdHom_surjective (D.restrictScalars ℝ) (L.restrictScalars ℝ))
    (LinearEquiv.refl ℝ PUnit.{1}) (P.kerRestrictScalarsEquiv ℝ)
    ((D : E →ₗ[ℂ] F).kerRestrictScalarsEquiv ℝ) (LinearEquiv.refl ℝ G)
    (P.cokerRestrictScalarsEquiv ℝ).symm ((D : E →ₗ[ℂ] F).cokerRestrictScalarsEquiv ℝ).symm
    (LinearMap.ext fun _ ↦ (map_zero (P.kerRestrictScalarsEquiv ℝ)).symm)
    kerProdToKer_comp_kerRestrictScalarsEquiv domRestrict_comp_kerRestrictScalarsEquiv
    constraintToCoker_comp_refl cokerProdHom_comp_cokerRestrictScalarsEquiv_symm
    (isComplexPositiveDetLine_iff.1 hz)
  have hz' : TensorProduct.congr (P.kerRestrictScalarsEquiv ℝ).detLineCongr
      (P.cokerRestrictScalarsEquiv ℝ).symm.detLineCongr.symm.dualMap
        (P.detLineRestrictScalarsEquiv z) = z :=
    (LinearEquiv.congr_fun (detLineRestrictScalarsEquiv_symm_eq_congr P) _).symm.trans
      (LinearEquiv.symm_apply_apply _ z)
  -- `z` is the transport of `P.detLineRestrictScalarsEquiv z` along the identifications of the
  -- real and complex kernels and cokernels, and `detLineProdSixTermEquiv` is
  -- `detLineSixTermEquiv` for the real sequence by definition. The second factor is the
  -- transport of `s₂`, which is `(D : E →ₗ[ℂ] F).detLineRestrictScalarsEquiv.symm s₂`; its
  -- determinant line is that of `D.restrictScalars ℝ` by definition.
  refine ⟨s₁, (D : E →ₗ[ℂ] F).detLineRestrictScalarsEquiv.symm s₂, hs₁,
    by rwa [isComplexPositiveDetLine_iff, LinearEquiv.apply_symm_apply], ?_⟩
  rw [detLineRestrictScalarsEquiv_symm_eq_congr]
  exact (congrArg _ hz').symm.trans h

/-- **The identification of a constrained determinant line respects complex orientations.** For
complex-linear `D` and complex-linear constraints `L` to a finite-dimensional complex space `G`,
the isomorphism `det (D.prod L) ≃ det D ⊗ (det G)^*` of the underlying real operators
(`ContinuousLinearMap.detLineProdTensorEquiv`) sends a complex positive element of
`det (D.prod L)` to `x ⊗ ψ` for a complex positive `x ∈ det D` and a complex positive functional
`ψ` on `det G`. No sign enters, because complex vector spaces have even real dimension. -/
theorem IsComplexPositiveDetLine.exists_detLineProdTensorEquiv_eq_tmul
    {z : (((D.restrictScalars ℝ).prod (L.restrictScalars ℝ) : E →L[ℝ] F × G) :
      E →ₗ[ℝ] F × G).detLine}
    (hz : ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).IsComplexPositiveDetLine z) :
    ∃ (x : ((D.restrictScalars ℝ : E →L[ℝ] F) : E →ₗ[ℝ] F).detLine)
        (ψ : Dual ℝ (TauCeti.detLine ℝ G)),
      (D : E →ₗ[ℂ] F).IsComplexPositiveDetLine x ∧ IsComplexPositiveDual ψ ∧
        (D.restrictScalars ℝ).detLineProdTensorEquiv (L.restrictScalars ℝ) z = x ⊗ₜ ψ := by
  obtain ⟨s₁, x, hs₁, hx, key⟩ := exists_detLineProdSixTermEquiv_eq_tmul hz
  -- The first factor is `(c • 1) ⊗ ψ` for the generator `1` of `det 0` and some `c > 0`, which
  -- the identification `det 0 ⊗ (det G)^* ≃ (det G)^*` sends to `c • ψ`.
  obtain ⟨a, ψ, ha, hψ, rfl⟩ := isComplexPositiveTMulDual_iff.1 hs₁
  obtain ⟨c, hc, rfl⟩ := (isComplexPositive_ιMulti_of_subsingleton
    (fun _ ↦ PUnit.unit : Fin (finrank ℝ PUnit.{1}) → PUnit.{1})).exists_pos_smul_eq ha
  refine ⟨x, c • ψ, hx, hψ.smul hc, ?_⟩
  rw [detLineProdTensorEquiv_apply, key]
  simp only [LinearEquiv.detLineCongr_refl, LinearEquiv.refl_symm, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.dualMap_refl]
  rw [← TensorProduct.smul_tmul', LinearEquiv.rTensor_tmul, map_smul,
    detLinePUnitTensorDualEquiv_tmul, TensorProduct.comm_tmul]

/-- **The complex orientation of a constrained determinant line.** For complex-linear `D` and
complex-linear constraints `L` to a finite-dimensional complex space `G`, an element of the real
determinant line of `D.prod L` is complex positive exactly when the isomorphism
`det (D.prod L) ≃ det D ⊗ (det G)^*` (`ContinuousLinearMap.detLineProdTensorEquiv`) sends it to
`x ⊗ ψ` for a complex positive `x ∈ det D` and a complex positive functional `ψ` on `det G`. So
the complex orientation of the constrained problem is the one induced by the complex orientations
of `det D` and of the constraint space. -/
theorem isComplexPositiveDetLine_prod_iff
    {z : (((D.restrictScalars ℝ).prod (L.restrictScalars ℝ) : E →L[ℝ] F × G) :
      E →ₗ[ℝ] F × G).detLine} :
    ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G).IsComplexPositiveDetLine z ↔
      ∃ (x : ((D.restrictScalars ℝ : E →L[ℝ] F) : E →ₗ[ℝ] F).detLine)
        (ψ : Dual ℝ (TauCeti.detLine ℝ G)),
        (D : E →ₗ[ℂ] F).IsComplexPositiveDetLine x ∧ IsComplexPositiveDual ψ ∧
          (D.restrictScalars ℝ).detLineProdTensorEquiv (L.restrictScalars ℝ) z = x ⊗ₜ ψ := by
  refine ⟨IsComplexPositiveDetLine.exists_detLineProdTensorEquiv_eq_tmul, ?_⟩
  rintro ⟨x, ψ, hx, hψ, hz⟩
  set P : E →ₗ[ℂ] F × G := ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G)
  -- The complex kernels and cokernels are finite dimensional, as the real ones are.
  have : FiniteDimensional ℝ (LinearMap.ker (P.restrictScalars ℝ)) :=
    Submodule.finiteDimensional_of_le
      (S₂ := LinearMap.ker ((D.restrictScalars ℝ : E →L[ℝ] F) : E →ₗ[ℝ] F)) fun v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        simpa [P] using congrArg Prod.fst hv
  have : Module.Finite ℝ (LinearMap.ker P) := Module.Finite.equiv (P.kerRestrictScalarsEquiv ℝ).symm
  have : FiniteDimensional ℂ (LinearMap.ker P) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : Module.Finite ℝ ((F × G) ⧸ LinearMap.range (P.restrictScalars ℝ)) :=
    ContinuousLinearMap.finiteDimensional_quotient_range_prod (D := D.restrictScalars ℝ)
      (L := L.restrictScalars ℝ)
  have : Module.Finite ℝ ((F × G) ⧸ LinearMap.range P) :=
    Module.Finite.equiv (P.cokerRestrictScalarsEquiv ℝ)
  have : FiniteDimensional ℂ ((F × G) ⧸ LinearMap.range P) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  -- `(D.restrictScalars ℝ).range` is `LinearMap.range ((D : E →ₗ[ℂ] F).restrictScalars ℝ)` by
  -- definition (`ContinuousLinearMap.coe_restrictScalars` is `rfl`), so the instance applies.
  have : Module.Finite ℝ (F ⧸ LinearMap.range ((D : E →ₗ[ℂ] F).restrictScalars ℝ)) :=
    ‹FiniteDimensional ℝ (F ⧸ (D.restrictScalars ℝ).range)›
  have : Module.Finite ℝ (F ⧸ LinearMap.range (D : E →ₗ[ℂ] F)) :=
    Module.Finite.equiv ((D : E →ₗ[ℂ] F).cokerRestrictScalarsEquiv ℝ)
  have : FiniteDimensional ℂ (F ⧸ LinearMap.range (D : E →ₗ[ℂ] F)) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : FiniteDimensional ℂ G := Module.Finite.of_restrictScalars_finite ℝ ℂ G
  -- Compare `z` with a complex positive element `z₀`, whose image is a positive multiple of the
  -- image of `z`.
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : (((D.restrictScalars ℝ).prod (L.restrictScalars ℝ) :
      E →L[ℝ] F × G) : E →ₗ[ℝ] F × G).detLine, P.IsComplexPositiveDetLine z₀ :=
    P.exists_isComplexPositiveDetLine
  obtain ⟨x₀, ψ₀, hx₀, hψ₀, h₀⟩ := hz₀.exists_detLineProdTensorEquiv_eq_tmul
  obtain ⟨a, ha, hxa⟩ := hx₀.exists_pos_smul_eq hx
  obtain ⟨b, hb, rfl⟩ := hψ₀.exists_pos_smul_eq hψ
  -- `hxa` is stated in the determinant line of `(D : E →ₗ[ℂ] F).restrictScalars ℝ`, which is
  -- that of `D.restrictScalars ℝ` by definition, so the last step is closed up to unfolding.
  have hzz₀ : z = (a * b) • z₀ := ((D.restrictScalars ℝ).detLineProdTensorEquiv
    (L.restrictScalars ℝ)).injective (by
      rw [map_smul, h₀, hz, hxa]
      exact TensorProduct.smul_tmul_smul _ _ _ _)
  rw [hzz₀]
  exact hz₀.smul (mul_pos ha hb)

/-- **A regular complex-linear constrained problem has sign `+1`.** If the underlying real operator
of `D.prod L` is bijective, for complex-linear `D` and `L`, the isomorphism
`det (D.prod L) ≃ det D ⊗ (det G)^*` (`ContinuousLinearMap.detLineProdTensorEquiv`) sends the
generator `1` of `det (D.prod L)` given by bijectivity (`LinearMap.detLineEquivOfBijective`) to
`x ⊗ ψ` for a complex positive `x ∈ det D` and a complex positive functional `ψ` on `det G`. In
other words, comparing the complex orientation of `det D` with the complex orientation of `G`
through the bijective constrained operator gives the sign `+1`, the sign with which a rigid
solution of a complex-linear problem cut down by complex-linear conditions is counted. -/
theorem exists_detLineProdTensorEquiv_detLineEquivOfBijective_symm_one_eq_tmul
    (h : Function.Bijective ((D.restrictScalars ℝ).prod (L.restrictScalars ℝ))) :
    ∃ (x : ((D.restrictScalars ℝ : E →L[ℝ] F) : E →ₗ[ℝ] F).detLine)
        (ψ : Dual ℝ (TauCeti.detLine ℝ G)),
      (D : E →ₗ[ℂ] F).IsComplexPositiveDetLine x ∧ IsComplexPositiveDual ψ ∧
        (D.restrictScalars ℝ).detLineProdTensorEquiv (L.restrictScalars ℝ)
          ((detLineEquivOfBijective h).symm 1) = x ⊗ₜ ψ :=
  (isComplexPositiveDetLine_detLineEquivOfBijective_symm_one
    (f := ((D.prod L : E →L[ℂ] F × G) : E →ₗ[ℂ] F × G)) h).exists_detLineProdTensorEquiv_eq_tmul

end LinearMap
