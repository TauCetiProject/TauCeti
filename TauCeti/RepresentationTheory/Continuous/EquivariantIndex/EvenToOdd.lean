/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.EvenToOdd

/-!
# The equivariant index of the even-to-odd part of an equivariant odd operator

Let a monoid `G` act on a Hilbert space `E` by a strongly continuous representation `π`, let `Γ`
be a grading of `E` commuting with `π`, and let `D` be a self-adjoint operator with closed range,
commuting with `π` and anticommuting with `Γ`. The even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻` of `D`
(`LinearPMap.evenToOddIntertwiningMap`) is an intertwining map, and when it is Fredholm its
equivariant index (`ContIntertwiningMap.equivariantIndex`) is

`ind_G D⁺ = [ker D ∩ E⁺] - [ker D ∩ E⁻]`

(`LinearPMap.equivariantIndex_evenToOddIntertwiningMap`), where `G` acts on the two parts of the
kernel of `D` by restriction of `π` (`LinearPMap.kerInfEigenspaceRepresentation`). This refines the
index formula `LinearPMap.index_evenToOddPart`: its two identifications, of `ker D⁺` with
`ker D ∩ E⁺` through the first projection and of `coker D⁺` with `ker D ∩ E⁻`
(`LinearPMap.kerEvenToOddPartEquiv`, `LinearPMap.cokerEvenToOddPartEquiv`), commute with the
actions. When the two parts of the kernel are themselves identified with other representations,
the formula is read through these identifications
(`LinearPMap.equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv`); for the graded
tensor sum `D_A ⊗ 1 + Γ ⊗ D_B` of two Hermitian dilations they are tensor products of kernels, and
this gives the product formula for the equivariant index
(`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`).

The even part `dom D ∩ E⁺` of the graph space is a subspace of a subspace of `E × E`, and its
normed space structure is not found by instance search from that of `E` in the presence of an
inner product. The statements therefore give the carriers of `D⁺` explicitly, so that their
instances are unified with those in the type of `LinearPMap.evenToOddIntertwiningMap`, as in
`LinearPMap.isUnitary_evenGraphSpaceRepresentation`.

## Main statements

* `LinearPMap.equivariantIndex_evenToOddIntertwiningMap`:
  `ind_G D⁺ = [ker D ∩ E⁺] - [ker D ∩ E⁻]`.
* `LinearPMap.equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv`: the same, read
  through equivariant identifications of `ker D ∩ E⁺` and `ker D ∩ E⁻`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index) and §9 (the even-to-odd part of the graded product).
-/

public section

open CategoryTheory ContRepresentation Module Module.End TauCeti

namespace LinearPMap

/-! ### The even-to-odd part -/

section EvenToOdd

variable {𝕜 G E : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}
  {π : ContRepresentation 𝕜 G E}

/-- **The equivariant index of the even-to-odd part.** Let `D` be a self-adjoint operator with
closed range on a Hilbert space `E`, commuting with a strongly continuous representation `π` and
anticommuting with an involution `Γ` that commutes with `π`. If the even-to-odd part
`D⁺ : dom D ∩ E⁺ → E⁻` is Fredholm, its equivariant index is

`ind_G D⁺ = [ker D ∩ E⁺] - [ker D ∩ E⁻]`,

where `G` acts on both parts of the kernel of `D` by restriction of `π`. This refines
`LinearPMap.index_evenToOddPart`. The instance arguments, which hold whenever `D⁺` is Fredholm,
are the ones needed to state the formula. -/
theorem equivariantIndex_evenToOddIntertwiningMap
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D)
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E))
    (hF : (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1)]
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1))] :
    -- The instances of the even part of the graph space are unified with those in the type of
    -- `LinearPMap.evenToOddIntertwiningMap`, rather than synthesized, as in
    -- `LinearPMap.isUnitary_evenGraphSpaceRepresentation`.
    (@ContIntertwiningMap.equivariantIndex 𝕜 G
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
        _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ) hF
        (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
        (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ) : contRepRing 𝕜 G) =
      SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ 1)
          (continuous_kerInfEigenspaceRepresentation hD hΓπ 1 hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ (-1))
          (continuous_kerInfEigenspaceRepresentation hD hΓπ (-1) hπ)) := by
  have hT := toContinuousLinearMap_evenToOddIntertwiningMap hΓ hD hΓπ
  set e := cokerEvenToOddPartEquiv hΓ hΓinv hDs hR
  -- Rewriting, rather than applying, unifies the instances of the even part of the graph space with
  -- those of the goal.
  rw [ContIntertwiningMap.equivariantIndex_eq_sub_of_linearEquiv
    (σ := kerInfEigenspaceRepresentation hD hΓπ 1)
    (σ' := kerInfEigenspaceRepresentation hD hΓπ (-1))
    (hσ := continuous_kerInfEigenspaceRepresentation hD hΓπ 1 hπ)
    (hσ' := continuous_kerInfEigenspaceRepresentation hD hΓπ (-1) hπ)]
  case e => exact (LinearEquiv.ofEq _ _ (by rw [hT])).trans (kerEvenToOddPartEquiv hΓ)
  case he =>
    -- The kernel of `D⁺` is `ker D ∩ E⁺` through the first projection, which commutes with `π`.
    intro g z
    ext
    simp
  case e' => exact (Submodule.quotEquivOfEq _ _ (by rw [hT])).trans e
  case he' =>
    -- The cokernel of `D⁺` is `ker D ∩ E⁻`, whose vectors are sent to their classes; the classes of
    -- `y` and of its representative `k` in `ker D ∩ E⁻` differ by `D⁺ w`, and those of their
    -- images under `g` by `D⁺ (g w)`.
    intro g z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    set k := e (Submodule.Quotient.mk y)
    have hk : (Submodule.Quotient.mk y : _ ⧸ LinearMap.range (evenToOddPart hΓ).toLinearMap) =
        Submodule.Quotient.mk (Submodule.inclusion inf_le_right k) := by
      rw [← cokerEvenToOddPartEquiv_symm_apply hΓ hΓinv hDs hR, LinearEquiv.symm_apply_apply]
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hk
    apply e.symm.injective
    simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      ContIntertwiningMap.cokerRepresentation_apply_mk, LinearEquiv.symm_apply_apply,
      cokerEvenToOddPartEquiv_symm_apply, e]
    refine (Submodule.Quotient.eq _).2 ⟨evenGraphSpaceRepresentation hΓ hD hΓπ g w, Subtype.ext ?_⟩
    have hw' := congrArg Subtype.val hw
    simp only [ContinuousLinearMap.coe_coe, coe_evenToOddPart_apply, Submodule.coe_sub,
      Submodule.coe_inclusion] at hw'
    simp only [ContinuousLinearMap.coe_coe, coe_evenToOddPart_apply,
      graphSnd_evenGraphSpaceRepresentation_apply, Submodule.coe_sub,
      coe_eigenspaceRepresentation_apply, Submodule.coe_inclusion,
      coe_kerInfEigenspaceRepresentation_apply]
    rw [hw', (π g).map_sub]

/-- **The equivariant index of the even-to-odd part, from models of the parts of the kernel.**
Under the hypotheses of `LinearPMap.equivariantIndex_evenToOddIntertwiningMap`, if the even and
odd parts `ker D ∩ E⁺` and `ker D ∩ E⁻` of the kernel of `D` are equivariantly identified with
finite-dimensional representations `σ` and `σ'`, then `ind_G D⁺ = [σ] - [σ']`. -/
theorem equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv {W W' : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] [NormedAddCommGroup W']
    [NormedSpace 𝕜 W'] [FiniteDimensional 𝕜 W']
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D)
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E))
    (hF : (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (σ : ContRepresentation 𝕜 G W)
    (σ' : ContRepresentation 𝕜 G W') (hσ : Continuous σ) (hσ' : Continuous σ')
    (e : W ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1))
    (he : ∀ g v, e (σ g v) = kerInfEigenspaceRepresentation hD hΓπ 1 g (e v))
    (e' : W' ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)))
    (he' : ∀ g v, e' (σ' g v) = kerInfEigenspaceRepresentation hD hΓπ (-1) g (e' v)) :
    (@ContIntertwiningMap.equivariantIndex 𝕜 G
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
        _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ) hF
        (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
        (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ) : contRepRing 𝕜 G) =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) -
        SplitK0.of (ContFDRep.ofContRepresentation σ' hσ') := by
  have := e.finiteDimensional
  have := e'.finiteDimensional
  rw [equivariantIndex_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hDs hR hF hπ,
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso e he hσ _),
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso e' he' hσ' _)]

end EvenToOdd

end LinearPMap
