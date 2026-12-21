/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.EvenToOdd
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GraphSpace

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
`LinearPMap.isUnitary_evenGraphSpaceRepresentation`. For concrete Hilbert spaces, such as spaces of
`L²` sections, even these statements are too slow to elaborate, so the equivariant index of `D⁺`
for an operator `D` that is Fredholm on its graph space is also given a name,
`LinearPMap.evenToOddEquivariantIndex`, whose arguments involve only `E`.

The operator `D` can also be read between the two parts. If a unitary `e : E ≃ₗᵢ E₀ ⊕ E₁` carries
`Γ` to `1 ⊕ -1` and `π` to representations `σ ⊕ τ`, and `K : E₀ → E₁` sends `x` to `y` exactly
when `D` sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`, then `K` commutes with `σ` and `τ`
(`LinearPMap.IsEquivariant.of_forall_mem_graph_iff`), and as an intertwining map on its graph space
it has the equivariant index of `D⁺`
(`LinearPMap.equivariantIndex_graphSndIntertwiningMap_eq_evenToOddEquivariantIndex`):
`x ↦ e⁻¹ (x, 0)` and `y ↦ e⁻¹ (0, y)` identify `ker K` and `ker K†` with the two parts of
`ker D`, equivariantly. For the graded tensor sum this is the external product block of Atiyah and
Singer, an operator from the sections of the even bundle to those of the odd bundle.

## Main statements

* `LinearPMap.isFredholm_evenToOddIntertwiningMap`: `D⁺` is Fredholm when `D` is Fredholm on its
  graph space.
* `LinearPMap.evenToOddEquivariantIndex`: the equivariant index of `D⁺` for such `D`, with
  `LinearPMap.evenToOddEquivariantIndex_eq_sub`: it is `[ker D ∩ E⁺] - [ker D ∩ E⁻]`.
* `LinearPMap.equivariantIndex_evenToOddIntertwiningMap`:
  `ind_G D⁺ = [ker D ∩ E⁺] - [ker D ∩ E⁻]`.
* `LinearPMap.equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv`: the same, read
  through equivariant identifications of `ker D ∩ E⁺` and `ker D ∩ E⁻`.
* `LinearPMap.equivariantIndex_graphSndIntertwiningMap_eq_evenToOddEquivariantIndex`: the operator
  `K : E₀ → E₁` read from `D` through a splitting has the equivariant index of `D⁺`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index) and §9 (the even-to-odd part of the graded product).
-/

public section

open CategoryTheory ContRepresentation Module Module.End TauCeti

namespace LinearPMap

/-! ### The equivariant index of the even-to-odd part, as a function of `D` -/

section Normed

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NeZero (2 : 𝕜)] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}
  {π : ContRepresentation 𝕜 G E}

omit [CompleteSpace 𝕜] [TopologicalSpace G] in
/-- **The even-to-odd part is Fredholm.** If `D` is Fredholm on its graph space and anticommutes
with an involution `Γ`, its even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻`, as an intertwining map, is
Fredholm. This is `LinearPMap.isFredholm_evenToOddPart`, stated with the instances in the type of
`LinearPMap.evenToOddIntertwiningMap`. -/
theorem isFredholm_evenToOddIntertwiningMap
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hF : D.graphSnd.IsFredholm) :
    (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap.IsFredholm := by
  rw [toContinuousLinearMap_evenToOddIntertwiningMap]
  exact isFredholm_evenToOddPart hΓ hΓinv hF

/-- **The equivariant index of the even-to-odd part.** Let `D` commute with a strongly continuous
representation `π` and anticommute with an involution `Γ` that commutes with `π`, and let `D` be
Fredholm on its graph space. Then its even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻`
(`LinearPMap.evenToOddIntertwiningMap`) is Fredholm
(`LinearPMap.isFredholm_evenToOddIntertwiningMap`), and this is its equivariant index
`ind_G D⁺ = [ker D⁺] - [coker D⁺]` (`LinearPMap.evenToOddEquivariantIndex_def`),
the virtual representation computed by `LinearPMap.evenToOddEquivariantIndex_eq_sub`.

Its instances on the even part of the graph space are those in the type of `D⁺`, and its arguments
involve only `E`, so that it can be stated for concrete spaces `E`, for which instance search on
that subspace of a subspace of `E × E` is too slow. -/
noncomputable def evenToOddEquivariantIndex
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hF : D.graphSnd.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : contRepRing 𝕜 G :=
  @ContIntertwiningMap.equivariantIndex 𝕜 G
    (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
    _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ)
    (isFredholm_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hF)
    (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
    (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ)

/-- `LinearPMap.evenToOddEquivariantIndex` is the equivariant index of the intertwining map
`D⁺` (`LinearPMap.evenToOddIntertwiningMap`). -/
theorem evenToOddEquivariantIndex_def
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hF : D.graphSnd.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) :
    evenToOddEquivariantIndex hΓ hD hΓπ hΓinv hF hπ =
      (@ContIntertwiningMap.equivariantIndex 𝕜 G
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
        _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ)
        (isFredholm_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hF)
        (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
        (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ) : contRepRing 𝕜 G) :=
  (rfl)

end Normed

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
    -- `D⁺ (g w) = π g (D⁺ w) = π g y - π g k`, since `D⁺` commutes with the action of `G`.
    simpa [map_sub] using congr(π g $(congrArg Subtype.val hw))

/-- **The equivariant index of the even-to-odd part is the graded kernel.** Let `D` be a
self-adjoint operator, Fredholm on its graph space, commuting with a strongly continuous
representation `π` and anticommuting with an involution `Γ` that commutes with `π`. Then

`ind_G D⁺ = [ker D ∩ E⁺] - [ker D ∩ E⁻]`,

where `G` acts on both parts of the kernel of `D` by restriction of `π`. The instance arguments,
which hold since `D` is Fredholm, are the ones needed to state the formula. -/
theorem evenToOddEquivariantIndex_eq_sub
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D)
    (hF : D.graphSnd.IsFredholm) (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1)]
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1))] :
    evenToOddEquivariantIndex hΓ hD hΓπ hΓinv hF hπ =
      SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ 1)
          (continuous_kerInfEigenspaceRepresentation hD hΓπ 1 hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ (-1))
          (continuous_kerInfEigenspaceRepresentation hD hΓπ (-1) hπ)) :=
  equivariantIndex_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hDs
    (by simpa only [range_graphSnd] using hF.isClosed_range) _ hπ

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

/-! ### The even-to-odd block through a splitting -/

section Splitting

variable {𝕜 G E E₀ E₁ : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedAddCommGroup E₀] [InnerProductSpace 𝕜 E₀] [NormedAddCommGroup E₁]
  [InnerProductSpace 𝕜 E₁] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E} {π : ContRepresentation 𝕜 G E}
  {σ : ContRepresentation 𝕜 G E₀} {τ : ContRepresentation 𝕜 G E₁}
  {e : E ≃ₗᵢ[𝕜] WithLp 2 (E₀ × E₁)} {K : E₀ →ₗ.[𝕜] E₁}
  (heπ : ∀ g x, e (π g x) = WithLp.toLp 2 (σ g (e x).fst, τ g (e x).snd))
  (hK : ∀ x y, (x, y) ∈ K.graph ↔
    (e.symm (WithLp.toLp 2 (x, 0)), e.symm (WithLp.toLp 2 (0, y))) ∈ D.graph)

include heπ in
/-- `e⁻¹` carries `σ ⊕ τ` to `π`. -/
private theorem symm_toLp_apply_eq_apply_symm (g : G) (x : E₀) (y : E₁) :
    e.symm (WithLp.toLp 2 (σ g x, τ g y)) = π g (e.symm (WithLp.toLp 2 (x, y))) := by
  rw [LinearIsometryEquiv.symm_apply_eq, heπ, LinearIsometryEquiv.apply_symm_apply]
  rfl

include heπ in
/-- Following a splitting `e` carrying `π` to `σ ⊕ τ` by unitaries `U ⊕ U'` carrying `σ` to `σ'` and
`τ` to `τ'` gives a splitting carrying `π` to `σ' ⊕ τ'`. -/
theorem _root_.LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_apply {E₀' E₁' : Type*}
    [NormedAddCommGroup E₀'] [InnerProductSpace 𝕜 E₀'] [NormedAddCommGroup E₁']
    [InnerProductSpace 𝕜 E₁'] {σ' : ContRepresentation 𝕜 G E₀'} {τ' : ContRepresentation 𝕜 G E₁'}
    (U : E₀ ≃ₗᵢ[𝕜] E₀') (U' : E₁ ≃ₗᵢ[𝕜] E₁') (hU : ∀ g x, U (σ g x) = σ' g (U x))
    (hU' : ∀ g y, U' (τ g y) = τ' g (U' y)) (g : G) (x : E) :
    e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U') (π g x) =
      WithLp.toLp 2 (σ' g (e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U') x).fst,
        τ' g (e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U') x).snd) := by
  simp [heπ, hU, hU']

include heπ hK in
/-- **An operator read through a splitting is equivariant.** If `D` commutes with `π`, `e` carries
`π` to `σ ⊕ τ`, and `K` sends `x` to `y` exactly when `D` sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`, then
`K` commutes with `σ` and `τ`. -/
theorem IsEquivariant.of_forall_mem_graph_iff (hD : D.IsEquivariant π π) : K.IsEquivariant σ τ := by
  refine isEquivariant_iff.2 fun g x y hxy ↦ ?_
  rw [hK] at hxy ⊢
  have h := isEquivariant_iff.1 hD g _ _ hxy
  rwa [← symm_toLp_apply_eq_apply_symm heπ, ← symm_toLp_apply_eq_apply_symm heπ,
    ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero] at h

variable (he : ∀ x, e (Γ x) = WithLp.toLp 2 ((e x).fst, -(e x).snd))

include he in
/-- A vector of the even part `E⁺` is carried by `e` into `E₀`. -/
private theorem toLp_fst_zero_eq_of_mem_eigenspace_one {z : E}
    (hz : z ∈ eigenspace (Γ : End 𝕜 E) 1) : WithLp.toLp 2 ((e z).fst, (0 : E₁)) = e z := by
  have h := congrArg (fun v ↦ (e v).snd) (mem_eigenspace_iff.1 hz)
  simp only [ContinuousLinearMap.coe_coe, one_smul, he] at h
  -- `-(e z)₂ = (e z)₂`, so `(e z)₂ = 0`.
  have h2 : (2 : 𝕜) • (e z).snd = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  rw [← (smul_eq_zero.1 h2).resolve_left two_ne_zero]
  rfl

include he in
/-- A vector of the odd part `E⁻` is carried by `e` into `E₁`. -/
private theorem toLp_zero_snd_eq_of_mem_eigenspace_neg_one {z : E}
    (hz : z ∈ eigenspace (Γ : End 𝕜 E) (-1)) : WithLp.toLp 2 ((0 : E₀), (e z).snd) = e z := by
  have h : e (Γ z) = e ((-1 : 𝕜) • z) := congrArg e (mem_eigenspace_iff.1 hz)
  rw [he, LinearIsometryEquiv.map_smul] at h
  replace h : (e z).fst = -(e z).fst := by simpa using congrArg WithLp.fst h
  -- `(e z)₁ = -(e z)₁`, so `(e z)₁ = 0`.
  have h2 : (2 : 𝕜) • (e z).fst = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  rw [← (smul_eq_zero.1 h2).resolve_left two_ne_zero]
  rfl

include he hK in
/-- `x ↦ e⁻¹ (x, 0)` identifies `ker K` with the even part `ker D ∩ E⁺` of `ker D`. -/
private noncomputable def kerEquivKerInfEigenspaceOne :
    K.ker ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1) where
  toFun x := ⟨e.symm (WithLp.toLp 2 ((x : E₀), 0)), Submodule.mem_inf.2
    ⟨(mem_ker_iff_of_forall_mem_graph_iff hK).1 x.property, mem_eigenspace_iff.2 <| by
      rw [one_smul, ← LinearIsometryEquiv.map_eq_iff e]
      simp [he]⟩⟩
  invFun z := ⟨(e z).fst, (mem_ker_iff_of_forall_mem_graph_iff hK).2 <| by
    rw [toLp_fst_zero_eq_of_mem_eigenspace_one he (Submodule.mem_inf.1 z.property).2,
      LinearIsometryEquiv.symm_apply_apply]
    exact (Submodule.mem_inf.1 z.property).1⟩
  map_add' x x' := Subtype.ext <| by
    simp only [Submodule.coe_add]
    rw [← LinearIsometryEquiv.map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c x := Subtype.ext <| by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [← LinearIsometryEquiv.map_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  left_inv x := Subtype.ext (by simp)
  right_inv z := Subtype.ext <| by
    simp only
    rw [toLp_fst_zero_eq_of_mem_eigenspace_one he (Submodule.mem_inf.1 z.property).2,
      LinearIsometryEquiv.symm_apply_apply]

omit [Group G] in
private theorem coe_kerEquivKerInfEigenspaceOne_apply (x : K.ker) :
    (kerEquivKerInfEigenspaceOne hK he x : E) = e.symm (WithLp.toLp 2 ((x : E₀), 0)) :=
  (rfl)

variable [CompleteSpace E] [CompleteSpace E₀] [CompleteSpace E₁]
  (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph)

include hΓ he hK in
/-- `y ↦ e⁻¹ (0, y)` identifies `ker K†` with the odd part `ker D ∩ E⁻` of `ker D`, for
self-adjoint `D`. -/
private noncomputable def kerAdjointEquivKerInfEigenspaceNegOne (hD : IsSelfAdjoint D) :
    K†.ker ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) where
  toFun y := ⟨e.symm (WithLp.toLp 2 (0, (y : E₁))), Submodule.mem_inf.2
    ⟨(mem_ker_adjoint_iff_of_forall_mem_graph_iff hΓ he hK hD).1 y.property,
      mem_eigenspace_iff.2 <| by
        rw [neg_one_smul, ← LinearIsometryEquiv.map_eq_iff e]
        simp [he, ← WithLp.toLp_neg]⟩⟩
  invFun z := ⟨(e z).snd, (mem_ker_adjoint_iff_of_forall_mem_graph_iff hΓ he hK hD).2 <| by
    rw [toLp_zero_snd_eq_of_mem_eigenspace_neg_one he (Submodule.mem_inf.1 z.property).2,
      LinearIsometryEquiv.symm_apply_apply]
    exact (Submodule.mem_inf.1 z.property).1⟩
  map_add' y y' := Subtype.ext <| by
    simp only [Submodule.coe_add]
    rw [← LinearIsometryEquiv.map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c y := Subtype.ext <| by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [← LinearIsometryEquiv.map_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  left_inv y := Subtype.ext (by simp)
  right_inv z := Subtype.ext <| by
    simp only
    rw [toLp_zero_snd_eq_of_mem_eigenspace_neg_one he (Submodule.mem_inf.1 z.property).2,
      LinearIsometryEquiv.symm_apply_apply]

omit [Group G] in
private theorem coe_kerAdjointEquivKerInfEigenspaceNegOne_apply (hD : IsSelfAdjoint D)
    (y : K†.ker) :
    (kerAdjointEquivKerInfEigenspaceNegOne hK he hΓ hD y : E) =
      e.symm (WithLp.toLp 2 (0, (y : E₁))) :=
  (rfl)

include hΓ he heπ hK in
/-- **The operator read through a splitting has the equivariant index of the even-to-odd part.**
Let `D` be a self-adjoint operator on a Hilbert space `E`, Fredholm on its graph space, commuting
with a strongly continuous representation `π` and anticommuting with an involution `Γ` that
commutes with `π`. Let a unitary `e : E ≃ₗᵢ E₀ ⊕ E₁` carry `Γ` to `1 ⊕ -1` and `π` to `σ ⊕ τ`, for
strongly continuous unitary representations `σ` and `τ`, and let `K : E₀ → E₁` send `x` to `y`
exactly when `D` sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`. Then `K`, as an intertwining map on its graph
space, has the equivariant index of the even-to-odd part `D⁺`:

`ind_G K = ind_G D⁺ = [ker D ∩ E⁺] - [ker D ∩ E⁻]`.

`K` is Fredholm on its graph space by `LinearPMap.isFredholm_graphSnd_of_forall_mem_graph_iff`. -/
theorem equivariantIndex_graphSndIntertwiningMap_eq_evenToOddEquivariantIndex
    [TopologicalSpace G] (hD : D.IsEquivariant π π) (hΓπ : ∀ g, Commute Γ (π g))
    (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D) (hF : D.graphSnd.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hσ : ∀ v, Continuous fun g ↦ σ g v)
    (hτ : ∀ v, Continuous fun g ↦ τ g v) (hσu : σ.IsUnitary) (hτu : τ.IsUnitary)
    (hKF : (graphSndIntertwiningMap
      (IsEquivariant.of_forall_mem_graph_iff heπ hK hD)).toContinuousLinearMap.IsFredholm) :
    (graphSndIntertwiningMap (IsEquivariant.of_forall_mem_graph_iff heπ hK hD)).equivariantIndex
        hKF (continuous_graphSpaceRepresentation_apply _ hσ hτ) hτ =
      evenToOddEquivariantIndex hΓ hD hΓπ hΓinv hF hπ := by
  have hK' := IsEquivariant.of_forall_mem_graph_iff heπ hK hD
  have : FiniteDimensional 𝕜 D.ker := (hDs.isFredholm_graphSnd_iff.1 hF).1
  have : FiniteDimensional 𝕜 K.ker := (kerEquivKerInfEigenspaceOne hK he).symm.finiteDimensional
  have : FiniteDimensional 𝕜 K†.ker :=
    (kerAdjointEquivKerInfEigenspaceNegOne hK he hΓ hDs).symm.finiteDimensional
  rw [equivariantIndex_graphSndIntertwiningMap hK'
      (isClosed_of_forall_mem_graph_iff hK hDs.isClosed)
      (dense_domain_of_forall_mem_graph_iff hΓ he hK hDs) hσu hτu hKF hσ hτ,
    evenToOddEquivariantIndex_eq_sub hΓ hD hΓπ hΓinv hDs hF hπ]
  -- `x ↦ e⁻¹ (x, 0)` and `y ↦ e⁻¹ (0, y)` commute with the actions, since `e` carries `π` to
  -- `σ ⊕ τ`.
  congr 1
  · refine SplitK0.of_congr (ContFDRep.ofContRepresentationIso (kerEquivKerInfEigenspaceOne hK he)
      (fun g x ↦ Subtype.ext ?_) _ _)
    rw [coe_kerEquivKerInfEigenspaceOne_apply, coe_kerInfEigenspaceRepresentation_apply,
      coe_kerEquivKerInfEigenspaceOne_apply, IsEquivariant.coe_kerRepresentation_apply]
    simpa using symm_toLp_apply_eq_apply_symm heπ g (x : E₀) 0
  · refine SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (kerAdjointEquivKerInfEigenspaceNegOne hK he hΓ hDs) (fun g y ↦ Subtype.ext ?_) _ _)
    rw [coe_kerAdjointEquivKerInfEigenspaceNegOne_apply, coe_kerInfEigenspaceRepresentation_apply,
      coe_kerAdjointEquivKerInfEigenspaceNegOne_apply, IsEquivariant.coe_kerRepresentation_apply]
    simpa using symm_toLp_apply_eq_apply_symm heπ g 0 (y : E₁)

end Splitting

end LinearPMap
