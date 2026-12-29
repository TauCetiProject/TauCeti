/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.PairAction
public import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Analysis.Convex.PathConnected
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Pair-groupoid actions over a disconnected base

Let the pair groupoid of a manifold `M` act smoothly on `p : X → M`. For one point `m₀` the action
gives a trivialisation `X ≅ M × p⁻¹(m₀)`. When `M` is not connected it is natural to choose a base
point `b c` in every connected component `c` instead: the action then gives a componentwise
trivialisation

`X ≅ ∐ c, c × p⁻¹(b c)`, `x ↦ (p x, (b c, p x) · x)` for `p x` in the component `c`

(`TauCeti.PairGroupoid.diffeomorphSigmaComponents`), and an equivariant map becomes, over each
component `c`, the product of the identity with its restriction to the fibre over `b c`
(`TauCeti.GroupoidAction.IsEquivariant.equivSigmaProdFiber_comp`).

The components play no role beyond being open: the statement holds for the decomposition of `M` into
the fibres of any locally constant function `π : M → ι` and any choice of points `b : ι → M`
(`TauCeti.PairGroupoid.diffeomorphSigmaFiber`). In particular `b c` need not lie in `c`. This is
special to the pair groupoid, which has an arrow between any two points of `M`, also in different
components, so that all fibres of `p` are diffeomorphic.

## Main definitions

* `TauCeti.PairGroupoid.diffeomorphSigmaFiber`: the trivialisation of a smooth action over each
  piece of a decomposition of the base into open sets, with one base point for each piece.
* `TauCeti.PairGroupoid.diffeomorphSigmaComponents`: the trivialisation over each connected
  component, with one base point for each component.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

open CategoryTheory Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.PairGroupoid

variable {E H EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  (p : X → Codiscrete M) [GroupoidAction (Codiscrete M) p]
  [IsLieGroupoidAction I (I.prod I) K p]

section LocallyConstant

variable {ι : Type*} {π : M → ι} (hπ : IsLocallyConstant π) (b : ι → M)

/-- **A smooth action of the pair groupoid is trivial over each piece of the base.** Let
`π : M → ι` be locally constant, so that `M` is the disjoint union of the open sets `π⁻¹(i)`, and
choose a point `b i` for every `i`. For a smooth action of the pair groupoid of `M` on `p : X → M`,
the diffeomorphism `x ↦ (p x, (b i, p x) · x)`, `i = π (p x)`, from `X` onto the disjoint union of
the products `π⁻¹(i) × p⁻¹(b i)`, with inverse `(m, y) ↦ (m, b i) · y`. -/
def diffeomorphSigmaFiber :
    letI (i : ι) := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk (b i)))
    X ≃ₘ^∞⟮K, I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)⟯
      (Σ i, (⟨π ⁻¹' {i}, hπ.isOpen_fiber i⟩ : Opens M) × {x : X // p x = Codiscrete.mk (b i)}) :=
  letI (i : ι) := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
    (isRegularValue_anchor I K p (Codiscrete.mk (b i)))
  { toEquiv := GroupoidAction.equivSigmaProdFiber p π b
    contMDiff_toFun := fun x ↦ by
      have hp : ContMDiff K I ∞ fun x ↦ (p x).as := contMDiff_objects_iff.1
        (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := I.prod I) (K := K) (p := p))
      let i := π (p x).as
      let U : Opens M := ⟨π ⁻¹' {i}, hπ.isOpen_fiber i⟩
      -- Near `x` the map stays in the summand of `i`, where it is `x' ↦ (p x', (b i, p x') · x')`.
      have hev : ∀ᶠ x' in 𝓝 x, π (p x').as = i :=
        hp.continuous.continuousAt.eventually (hπ.eventually_eq _)
      classical
      let f (x' : X) : U := if h : π (p x').as = i then ⟨(p x').as, h⟩ else ⟨(p x).as, rfl⟩
      have hf : ContMDiffAt K I ∞ f x := (ContMDiffAt.subtypeVal_comp_iff U f x).1 <|
        (hp x).congr_of_eventuallyEq <| hev.mono fun x' h ↦ by simp [f, h]
      refine ((contMDiff_sigmaMk i _).comp x
        (hf.prodMk ((diffeomorphProdFiber I K p (b i)).contMDiff.snd x))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x' h
      refine (GroupoidAction.equivSigmaProdFiber_apply π b x' h).trans ?_
      simp only [Function.comp_apply, f, h, dite_true, diffeomorphProdFiber_apply]
      rfl
    contMDiff_invFun := contMDiff_sigma_iff.2 fun i ↦
      ((diffeomorphProdFiber I K p (b i)).symm.contMDiff.comp
        (contMDiff_subtypeVal.prodMap contMDiff_id)).congr fun z ↦
          (GroupoidAction.equivSigmaProdFiber_symm_apply π b ⟨i, z⟩).trans
            (diffeomorphProdFiber_symm_apply I K p (b i) (z.1, z.2)).symm }

/-- Over the piece `π⁻¹(i)` the diffeomorphism is the trivialisation with base point `b i`. -/
@[simp]
theorem diffeomorphSigmaFiber_apply (x : X) :
    letI (i : ι) := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk (b i)))
    diffeomorphSigmaFiber I K p hπ b x = GroupoidAction.equivSigmaProdFiber p π b x :=
  (rfl)

/-- The inverse of the diffeomorphism sends `(m, y)` in `π⁻¹(i) × p⁻¹(b i)` to `(m, b i) · y`. -/
@[simp]
theorem diffeomorphSigmaFiber_symm_apply
    (z : Σ i, (⟨π ⁻¹' {i}, hπ.isOpen_fiber i⟩ : Opens M) × {x : X // p x = Codiscrete.mk (b i)}) :
    letI (i : ι) := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk (b i)))
    (diffeomorphSigmaFiber I K p hπ b).symm z =
      (GroupoidAction.equivProdFiber p (b z.1)).symm (z.2.1, z.2.2) :=
  GroupoidAction.equivSigmaProdFiber_symm_apply π b z

end LocallyConstant

section Components

include I in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] in
/-- The map sending a point of a manifold to its connected component is locally constant. -/
theorem isLocallyConstant_connectedComponentsMk :
    IsLocallyConstant (ConnectedComponents.mk : M → ConnectedComponents M) :=
  have := I.convex_range.locallyPathConnectedSpace'
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  (IsLocallyConstant.iff_continuous _).2 ConnectedComponents.continuous_coe

/-- **Over a disconnected base a smooth action of the pair groupoid is trivial componentwise, with
one base point for each component.** For a choice of points `b c : M`, one for every connected
component `c` of `M`, the diffeomorphism `x ↦ (p x, (b c, p x) · x)`, for `p x` in the component
`c`, from `X` onto the disjoint union of the products `c × p⁻¹(b c)`. -/
abbrev diffeomorphSigmaComponents (b : ConnectedComponents M → M) :=
  diffeomorphSigmaFiber I K p (isLocallyConstant_connectedComponentsMk I) b

end Components

end TauCeti.PairGroupoid
