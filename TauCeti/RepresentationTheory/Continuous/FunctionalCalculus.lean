/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power.Complex
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
import TauCeti.Algebra.Group.Semiconj

/-!
# The functional calculus of an equivariant self-adjoint operator

Let a monoid `G` act on a complex Hilbert space `H` by a continuous representation `π`, and let
`A` be an unbounded operator on `H` commuting with `π` (`LinearPMap.IsEquivariant`): every `π g`
preserves the domain of `A` and `A (π g x) = π g (A x)` there. This file shows that every operator
built from `A` by its functional calculus commutes with `π` as well.

* **Resolvents.** At a resolvent point `z`, the resolvent `(z - A)⁻¹` commutes with every `π g`,
  and conversely (`LinearPMap.isEquivariant_iff_forall_commute_resolvent`, in
  `TauCeti.RepresentationTheory.Continuous.GraphSpace`).
* **Spectral projections.** For self-adjoint `A`, the operator `A` is equivariant exactly when every
  spectral projection of `A` commutes with every `π g`
  (`LinearPMap.isEquivariant_iff_forall_commute_spectralPVM_proj`). Then so does every bounded
  Borel function of `A` (`LinearPMap.IsEquivariant.commute_spectralPVM_integral`), and the
  spectral subspaces of `A` are invariant under `π`
  (`LinearPMap.IsEquivariant.apply_mem_range_spectralPVM_proj`), as are its eigenspaces
  (`LinearPMap.IsEquivariant.map_apply_of_apply_eq_smul`).
* **Powers.** For self-adjoint `A` with compact resolvent, the Green powers `A^{-s}`
  (`LinearPMap.negPow`) commute with every `π g` (`LinearPMap.IsEquivariant.commute_negPow`).
  Their graph inverses `A^s` (`LinearPMap.posPow`) are equivariant on their domains
  (`LinearPMap.IsEquivariant.posPow`). This includes the zero action on the range of a
  noninjective Green power. If the Green operator is not nonnegative, all its powers vanish.
  The complex powers are equivariant as well: the negative powers `A^{-s}` (`LinearPMap.negCpow`)
  commute with every `π g` (`LinearPMap.IsEquivariant.commute_negCpow`), and the positive powers
  `A^s` (`LinearPMap.posCpow`) are equivariant on their domains
  (`LinearPMap.IsEquivariant.posCpow`). Unlike `LinearPMap.negPow`, for `0 < re s` the complex
  negative powers do not collapse to zero when the Green operator is not nonnegative. For
  strictly positive `A` and `0 < re s < 1` they are Seeley's contour integrals of the resolvent.
* **Graph spaces of the powers.** If `A` is also nonnegative with trivial kernel,
  `A^s` identifies the representation on its graph space with
  `π` (`LinearPMap.posPowGraphSndEquiv`), and for a closed operator `R` commuting with `π` and `ρ`
  whose domain is that of `A^s`, the map `f ↦ (A^{-s} f, R A^{-s} f)` identifies `π` with the
  representation on the graph space of `R` (`LinearPMap.negPowGraphSpaceEquiv`). So the bounded
  operator `R A^{-s}` on `H` is `R`, as a bounded operator on its graph space, composed with an
  equivalence of representations.

For an invariant elliptic operator on a compact manifold, realized in `L²` with its Sobolev domain,
these are the statements that its spectral powers, used to change the order of an elliptic
operator, are again invariant.

## Main results

* `LinearPMap.isEquivariant_iff_forall_commute_spectralPVM_proj`: a self-adjoint operator is
  equivariant exactly when its spectral projections commute with the representation.
* `LinearPMap.IsEquivariant.commute_spectralPVM_integral`: bounded Borel functions of an
  equivariant self-adjoint operator commute with the representation.
* `LinearPMap.IsEquivariant.apply_mem_range_spectralPVM_proj`: spectral subspaces of an
  equivariant self-adjoint operator are invariant.
* `LinearPMap.IsEquivariant.commute_negPow`, `LinearPMap.IsEquivariant.posPow`: the spectral
  powers of an equivariant self-adjoint operator with compact resolvent are equivariant.
* `LinearPMap.IsEquivariant.commute_negCpow`, `LinearPMap.IsEquivariant.posCpow`: so are its
  complex powers.
* `LinearPMap.negPowIntertwiningMap`: the negative powers as intertwining maps.
* `LinearPMap.posPowGraphSndEquiv`, `LinearPMap.negPowGraphSpaceEquiv`: the powers as
  equivalences of representations between graph spaces.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Graduate Texts in
  Mathematics 265, Springer (2012), Proposition 5.15 (the bounded operators commuting with a
  self-adjoint operator are those commuting with its spectral measure).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

open TauCeti
open scoped NNReal InnerProductSpace ContRepresentation

namespace LinearPMap

variable {G H : Type*} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {π : ContRepresentation ℂ G H}

/-! ### Spectral projections -/

section SpectralMeasure

variable (hA : IsSelfAdjoint A)
include hA

/-- **Equivariance through the spectral measure.** A self-adjoint operator `A` is equivariant for
`π` exactly when every spectral projection of `A` commutes with every `π g`. -/
theorem isEquivariant_iff_forall_commute_spectralPVM_proj :
    A.IsEquivariant π π ↔ ∀ g B hB, Commute ((A.spectralPVM hA).proj B hB) (π g) := by
  simp only [isEquivariant_iff_forall_intertwines,
    hA.intertwines_iff_forall_commute_spectralPVM_proj]

/-- The spectral projections of an equivariant self-adjoint operator commute with the
representation. -/
theorem IsEquivariant.commute_spectralPVM_proj (hπ : A.IsEquivariant π π) (B : Set ℝ)
    (hB : MeasurableSet B) (g : G) : Commute ((A.spectralPVM hA).proj B hB) (π g) :=
  (isEquivariant_iff_forall_commute_spectralPVM_proj hA).1 hπ g B hB

/-- **Bounded functions of an equivariant operator are equivariant.** Every bounded Borel function
`f(A)` of an equivariant self-adjoint operator `A`, the integral of `f` against the spectral
measure of `A`, commutes with the representation. -/
theorem IsEquivariant.commute_spectralPVM_integral (hπ : A.IsEquivariant π π)
    (f : BoundedBorelFunction ℝ) (g : G) : Commute ((A.spectralPVM hA).integral f) (π g) :=
  (((A.spectralPVM hA).forall_commute_integral_iff (π g)).2
    (fun B hB ↦ (hπ.commute_spectralPVM_proj hA B hB g).symm) f).symm

/-- **Spectral subspaces are invariant.** The range of every spectral projection of an equivariant
self-adjoint operator is invariant under the representation. -/
theorem IsEquivariant.apply_mem_range_spectralPVM_proj (hπ : A.IsEquivariant π π) {B : Set ℝ}
    (hB : MeasurableSet B) (g : G) {x : H} (hx : x ∈ ((A.spectralPVM hA).proj B hB).range) :
    π g x ∈ ((A.spectralPVM hA).proj B hB).range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨π g y, ?_⟩
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using
    DFunLike.congr_fun (hπ.commute_spectralPVM_proj hA B hB g).eq y

end SpectralMeasure

/-! ### Spectral powers -/

section Power

variable {hA : IsSelfAdjoint A} {h : A.HasCompactResolvent}

/-- **The negative powers of an equivariant operator are equivariant.** For a self-adjoint
operator `A` with compact resolvent which commutes with `π`, every negative
power `A^{-s}` commutes with every `π g`. -/
theorem IsEquivariant.commute_negPow (hπ : A.IsEquivariant π π) (s : ℝ≥0)
    (g : G) : Commute (A.negPow hA h s) (π g) :=
  ((isEquivariant_iff_forall_intertwines.mp hπ g).comp_negPow Iff.rfl s).symm

/-- **The negative power as an intertwining map.** The negative power `A^{-s}` of a self-adjoint
operator with compact resolvent commuting with `π`, as an intertwining map of `π`. -/
noncomputable def negPowIntertwiningMap (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)
    (hπ : A.IsEquivariant π π) (s : ℝ≥0) : π →ⁱL π where
  toContinuousLinearMap := A.negPow hA h s
  isIntertwining' g := (hπ.commute_negPow s g).eq

@[simp]
theorem toContinuousLinearMap_negPowIntertwiningMap (hπ : A.IsEquivariant π π) (s : ℝ≥0) :
    (negPowIntertwiningMap hA h hπ s).toContinuousLinearMap = A.negPow hA h s :=
  (rfl)

@[simp]
theorem negPowIntertwiningMap_apply (hπ : A.IsEquivariant π π) (s : ℝ≥0) (x : H) :
    negPowIntertwiningMap hA h hπ s x = A.negPow hA h s x :=
  (rfl)

/-- **The complex powers of an equivariant operator are equivariant.** For a self-adjoint
operator `A` with compact resolvent which commutes with `π`, every complex negative power
`A^{-s}`, `s ∈ ℂ`, commutes with every `π g`. -/
theorem IsEquivariant.commute_negCpow (hπ : A.IsEquivariant π π) (s : ℂ) (g : G) :
    Commute (A.negCpow hA h s) (π g) :=
  have hX := isEquivariant_iff_forall_intertwines.mp hπ g
  LinearPMap.commute_negCpow (fun u hu ↦ hX.mem_domain ⟨u, hu⟩) (fun u ↦ (hX.apply_eq u).symm) s

/-- **The positive powers of an equivariant operator are equivariant.** For a
self-adjoint operator `A` with compact resolvent which commutes with `π`, every
`π g` preserves the domain of every positive power `A^s` and commutes with `A^s` there. -/
theorem IsEquivariant.posPow (hπ : A.IsEquivariant π π) (s : ℝ≥0) :
    (A.posPow hA h s).IsEquivariant π π :=
  isEquivariant_iff_forall_intertwines.mpr fun g ↦
    (isEquivariant_iff_forall_intertwines.mp hπ g).posPow Iff.rfl s Iff.rfl

/-- **The positive complex powers of an equivariant operator are equivariant.** For a self-adjoint
operator `A` with compact resolvent which commutes with `π`, every `π g` preserves the domain of
every positive complex power `A^s` and commutes with `A^s` there. -/
theorem IsEquivariant.posCpow (hπ : A.IsEquivariant π π) (s : ℂ) :
    (A.posCpow hA h s).IsEquivariant π π :=
  isEquivariant_iff_forall_intertwines.mpr fun g ↦
    have hX := isEquivariant_iff_forall_intertwines.mp hπ g
    have hU := LinearPMap.posCpow_apply_of_commute (hA := hA) (h := h)
      (fun u hu ↦ hX.mem_domain ⟨u, hu⟩) (fun u ↦ (hX.apply_eq u).symm) s
    ⟨fun u ↦ (hU u).1, fun u ↦ ((hU u).2).symm⟩

end Power

/-! ### The graph spaces of the powers -/

section GraphSpace

variable {hA : IsSelfAdjoint A} {h : A.HasCompactResolvent} (hπ : A.IsEquivariant π π)
  (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)

/-- **The graph space of a positive power is equivalent to `H`.** For a strictly positive
self-adjoint operator `A` with compact resolvent commuting with `π`, the positive power `A^s` maps
its graph space isomorphically onto `H`, by `(u, A^s u) ↦ A^s u` with inverse
`f ↦ (A^{-s} f, f)`, and this is an equivalence of the representation on the graph space with `π`.
For an elliptic operator `A` of order `d` on a compact manifold, realized in `L²`, the graph space
of `A^s` is the Sobolev space `H^{s d}`, so this identifies the representation on `H^{s d}` with
the one on `L²`. -/
noncomputable def posPowGraphSndEquiv (s : ℝ≥0) :
    ((A.posPow hA h s).graphSpaceRepresentation π π (hπ.posPow s)).Equiv π :=
  .mk (.ofContinuousLinearMap (A.posPow hA h s).graphSnd
      ((isSelfAdjoint_posPow hpos hker s).isClosed.graphSpaceLift (A.negPow hA h s)
        (negPow_mem_posPow_domain s))
      (ContinuousLinearMap.ext fun f ↦ by
        rw [ContinuousLinearMap.comp_apply, IsClosed.graphSnd_graphSpaceLift,
          posPow_negPow hpos hker, ContinuousLinearMap.id_apply])
      (ContinuousLinearMap.ext fun z ↦ (A.posPow hA h s).graphFst_injective <| by
        rw [ContinuousLinearMap.comp_apply, IsClosed.graphFst_graphSpaceLift,
          graphSnd_apply_eq_apply_graphFst, negPow_posPow hpos hker,
          ContinuousLinearMap.id_apply]))
    fun g ↦ ContinuousLinearMap.ext fun z ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_ofContinuousLinearMap, graphSndIntertwiningMap_apply,
        graphSnd_apply] using (graphSndIntertwiningMap (hπ.posPow s)).isIntertwining g z

@[simp]
theorem posPowGraphSndEquiv_apply (s : ℝ≥0) (z : (A.posPow hA h s).graphSpace) :
    posPowGraphSndEquiv hπ hpos hker s z = (A.posPow hA h s).graphSnd z :=
  (rfl)

/-- The inverse of `LinearPMap.posPowGraphSndEquiv` has second coordinate `f`. -/
theorem graphSnd_posPowGraphSndEquiv_symm_apply (s : ℝ≥0) (f : H) :
    (A.posPow hA h s).graphSnd ((posPowGraphSndEquiv hπ hpos hker s).symm f) = f :=
  (posPowGraphSndEquiv_apply hπ hpos hker s _).symm.trans
    (ContRepresentation.Equiv.apply_symm_apply _ f)

/-- The inverse of `LinearPMap.posPowGraphSndEquiv` sends `f` to `(A^{-s} f, f)`. -/
theorem graphFst_posPowGraphSndEquiv_symm_apply (s : ℝ≥0) (f : H) :
    (A.posPow hA h s).graphFst ((posPowGraphSndEquiv hπ hpos hker s).symm f) =
      A.negPow hA h s f :=
  (negPow_posPow hpos hker s _).symm.trans <| congrArg (A.negPow hA h s) <|
    (graphSnd_apply_eq_apply_graphFst _ _).symm.trans
      (graphSnd_posPowGraphSndEquiv_symm_apply hπ hpos hker s f)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : ContRepresentation ℂ G K} {R : H →ₗ.[ℂ] K} (hR : R.IsClosed) (hRπ : R.IsEquivariant π ρ)
  {s : ℝ≥0} (hdom : R.domain = (A.posPow hA h s).domain)

/-- **Negative powers onto the graph space of an operator with the same domain.** Let `A` be a
strictly positive self-adjoint operator with compact resolvent commuting with `π`, and `R` a closed
operator commuting with `π` and `ρ` whose domain is that of `A^s`. Then `f ↦ (A^{-s} f, R A^{-s} f)`
is an equivalence of `π` with the representation on the graph space of `R`. Composed with the
bounded operator `R` on its graph space, it gives the bounded operator `R A^{-s}` on `H`. -/
noncomputable def negPowGraphSpaceEquiv :
    π.Equiv (R.graphSpaceRepresentation π ρ hRπ) :=
  graphSpaceRepresentationEquiv hRπ hR (negPowIntertwiningMap hA h hπ s)
    (fun f f' hff' ↦ negPow_injective hpos hker s <| by
      simpa only [negPowIntertwiningMap_apply] using hff')
    (by rw [toContinuousLinearMap_negPowIntertwiningMap, hdom, posPow_domain])

/-- The equivalence `LinearPMap.negPowGraphSpaceEquiv` is the lift of `A^{-s}` into the graph
space of `R`. -/
@[simp]
theorem negPowGraphSpaceEquiv_apply (f : H) :
    negPowGraphSpaceEquiv hπ hpos hker hR hRπ hdom f =
      hR.graphSpaceLift (A.negPow hA h s) (fun f ↦ hdom ▸ negPow_mem_posPow_domain s f)
        f := by
  rw [IsClosed.graphSpaceLift_apply]
  -- By definition, `negPowGraphSpaceEquiv` is `graphSpaceRepresentationEquiv` for the intertwining
  -- map `A^{-s}`.
  refine (graphSpaceRepresentationEquiv_apply hRπ hR _ _ _ f).trans ?_
  simp only [negPowIntertwiningMap_apply]

/-- The equivalence `LinearPMap.negPowGraphSpaceEquiv` sends `f` to `(A^{-s} f, R A^{-s} f)`. -/
theorem graphFst_negPowGraphSpaceEquiv_apply (f : H) :
    R.graphFst (negPowGraphSpaceEquiv hπ hpos hker hR hRπ hdom f) = A.negPow hA h s f := by
  rw [negPowGraphSpaceEquiv_apply, IsClosed.graphFst_graphSpaceLift]

/-- The second coordinate of `LinearPMap.negPowGraphSpaceEquiv f` is `R A^{-s} f`. -/
theorem graphSnd_negPowGraphSpaceEquiv_apply (f : H) :
    R.graphSnd (negPowGraphSpaceEquiv hπ hpos hker hR hRπ hdom f) =
      R ⟨A.negPow hA h s f, hdom ▸ negPow_mem_posPow_domain s f⟩ := by
  rw [negPowGraphSpaceEquiv_apply, IsClosed.graphSnd_graphSpaceLift]

/-- The inverse of `LinearPMap.negPowGraphSpaceEquiv` sends `(u, R u)` to `A^s u`. -/
theorem negPowGraphSpaceEquiv_symm_apply (z : R.graphSpace) :
    (negPowGraphSpaceEquiv hπ hpos hker hR hRπ hdom).symm z =
      A.posPow hA h s ⟨R.graphFst z, hdom ▸ R.range_graphFst ▸ LinearMap.mem_range_self _ z⟩ := by
  refine EquivLike.injective (negPowGraphSpaceEquiv hπ hpos hker hR hRπ hdom)
    (R.graphFst_injective ?_)
  rw [ContRepresentation.Equiv.apply_symm_apply, graphFst_negPowGraphSpaceEquiv_apply,
    negPow_posPow hpos hker]

end GraphSpace

end LinearPMap
