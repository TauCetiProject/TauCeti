/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.Geometry.Lie.Exponential.DiscreteQuotient
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Toric.Delzant.Quotient.Hamiltonian
public import TauCeti.Geometry.Toric.Delzant.Stabilizer
import Mathlib.LinearAlgebra.Countable

/-!
# The residual torus of a Delzant quotient

Let `i : N →+ V` be an integral lattice and `(u, c)` the facet presentation of a Delzant polytope
`Δ`, with Delzant quotient `M_Δ = Z / N_Δ` (`TauCeti.Toric.DelzantQuotient i u c`), symplectic form
`ω_Δ` (`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm`) and reduced moment map
`μ_Δ : M_Δ → V*` (`TauCeti.Toric.DelzantQuotient.reducedMomentMap`). The torus `(ℝ / 2πℤ)^ι` acts
on `M_Δ` through the surjective homomorphism

`π : (ℝ / 2πℤ)^ι → T = V / 2π i(N)`, `[t] ↦ [Σ_j t_j i(u_j)]`

(`TauCeti.Toric.facetTorusHom`), whose kernel is the kernel torus `N_Δ`. This file makes the
*residual torus* `T` itself act on `M_Δ`, and shows that `M_Δ` is a Hamiltonian `T`-manifold with
moment map `μ_Δ`. Unlike `(ℝ / 2πℤ)^ι`, the torus `T` acts effectively and has dimension
`dim V`, half the dimension of `M_Δ` (`TauCeti.Toric.IsDelzant.finrank_delzantQuotientModelSpace`),
and its period lattice is the given lattice `i(N)`. These are the hypotheses under which the
general theory of symplectic toric manifolds applies to `M_Δ`.

* **The torus.** The lattice `2π i(N)` is discrete
  (`TauCeti.Toric.IsIntegralLattice.discreteTopology_range_smul`), so `T` is a Lie group
  modelled on `V`, with Lie algebra `V` and exponential the projection `V → T`
  (`AddSubgroup.mulInvariantExp_quotient`).
  So `exp (2π ξ) = 1` exactly when `ξ ∈ i(N)`
  (`TauCeti.Toric.IsIntegralLattice.mulInvariantExp_smul_eq_one_iff`): the period lattice of `T`
  is `i(N)`, normalized as in the moment polytope theorem
  (`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isDelzant_facetPolyhedron_eq_convexHull_range`).
* **The action.** The class `π(θ)` acts as `θ` does
  (`TauCeti.Toric.DelzantQuotient.residualTorusAddAction`,
  `TauCeti.Toric.DelzantQuotient.facetTorusHom_vadd`). The action is effective
  (`TauCeti.Toric.IsDelzant.faithfulVAdd_residualTorus`) and smooth
  (`TauCeti.Toric.IsDelzant.contMDiffVAdd_residualTorus`): `[v] ∈ T` acts as the angles `[r v]`
  for a linear right inverse `r` of `β_ℝ : ℝ^ι → V`, `t ↦ Σ_j t_j i(u_j)`.
* **The moment map.** The derivative of `π` is `β_ℝ` at every point
  (`TauCeti.Toric.hasMFDerivAt_facetTorusHom`), so it is the map induced by `π` on Lie algebras
  (`TauCeti.Toric.groupLieAlgebraMap_toMultiplicative_facetTorusHom`), and `β_ℝ^* μ_Δ` is the
  moment map of the action of `(ℝ / 2πℤ)^ι`
  (`TauCeti.Toric.IsDelzant.hamiltonianTorusData_delzantQuotientSymplecticForm`). So
  `μ_Δ` itself is an invariant moment map of the action of `T` by symplectomorphisms
  (`TauCeti.Toric.IsDelzant.hamiltonianTorusData_residualTorus`); its image is `Δ`
  (`TauCeti.Toric.DelzantQuotient.range_reducedMomentMap`).
* **Stabilizers.** The stabilizer of `q ∈ M_Δ` in `T` is the face subtorus of the facets active at
  `μ_Δ(q)`, the image in `T` of the span of their normals
  (`TauCeti.Toric.DelzantQuotient.stabilizer_eq_faceSubtorus`). So, for nonzero normals, `T` acts
  freely exactly over the points of `Δ` on no facet
  (`TauCeti.Toric.DelzantQuotient.stabilizer_eq_bot_iff`), and it fixes exactly the points over
  the vertices of `Δ` (`TauCeti.Toric.DelzantQuotient.stabilizer_eq_top_iff`).

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29.
-/

public section

noncomputable section

open Module Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosResidualTorus : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The period lattice -/

/-- **The period lattice of the torus `V / p i(N)` is `i(N)`.** For `p ≠ 0`, the Lie group
`V / p i(N)` has Lie algebra `V` and exponential the projection
(`AddSubgroup.mulInvariantExp_quotient`), so `exp (p ξ) = 1` exactly when `ξ ∈ i(N)`. For `p = 2π`
this is the normalization of the period lattice in the moment polytope theorem
(`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isDelzant_facetPolyhedron_eq_convexHull_range`). -/
theorem IsIntegralLattice.mulInvariantExp_smul_eq_one_iff [FiniteDimensional ℝ V]
    (hi : IsIntegralLattice i) {p : ℝ} (hp : p ≠ 0) (ξ : V) :
    haveI := hi.discreteTopology_range_smul p
    mulInvariantExp (I := 𝓘(ℝ, V)) (G := Multiplicative (V ⧸ (p • i).range)) (p • ξ) = 1 ↔
      ξ ∈ range i := by
  have := hi.discreteTopology_range_smul p
  rw [AddSubgroup.mulInvariantExp_quotient, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [AddMonoidHom.smul_apply, smul_right_inj hp, mem_range]

/-! ### Smoothness and derivative of the torus homomorphism -/

section Derivative

/-- On the real covers, the torus homomorphism `(ℝ / pℤ)^ι → V / p i(N)` is the projection of the
linear map `β_ℝ : ℝ^ι → V`. -/
private theorem facetTorusHom_comp_coe_pi (p : ℝ) :
    facetTorusHom i u p ∘ (fun t : ι → ℝ ↦ fun j ↦ (t j : AddCircle p)) =
      (QuotientAddGroup.mk : V → V ⧸ (p • i).range) ∘
        LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j ↦ i (u j)) :=
  funext fun t ↦ facetTorusHom_coe i u p t

variable {p : ℝ} [Fact (0 < p)]

/-- **The torus homomorphism is smooth.** For a discrete rescaled lattice `p i(N)`, the
homomorphism `(ℝ / pℤ)^ι → V / p i(N)` is smooth. -/
theorem contMDiff_facetTorusHom [DiscreteTopology (p • i).range] :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, V) ∞ (facetTorusHom i u p) := by
  -- On the real covers the homomorphism is the projection of the linear map `β_ℝ`, and the
  -- covering map of `(ℝ / pℤ)^ι` is a local diffeomorphism.
  refine ((AddCircle.isLocalDiffeomorph_coe_pi (fun _ : ι ↦ p) ∞).contMDiff_comp_iff
    (fun θ ↦ AddCircle.exists_pi_coe_eq θ) le_rfl).1 ?_
  rw [facetTorusHom_comp_coe_pi]
  exact (AddSubgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, V)) (n := ∞)
    (p • i).range).contMDiff.comp (LinearMap.toContinuousLinearMap _).contMDiff

/-- The homomorphism `(ℝ / pℤ)^ι → V / p i(N)` is smooth on the multiplicative copies of the tori,
for a discrete rescaled lattice `p i(N)`. -/
theorem contMDiff_toMultiplicative_facetTorusHom [DiscreteTopology (p • i).range] :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, V) ∞
      (AddMonoidHom.toMultiplicative (facetTorusHom i u p)) :=
  -- The multiplicative copy of a torus carries the charts of the torus, by definition.
  contMDiff_facetTorusHom (i := i) (u := u) (p := p)

/-- **The derivative of the torus homomorphism.** For a discrete rescaled lattice `p i(N)`, the
homomorphism `(ℝ / pℤ)^ι → V / p i(N)` has derivative `β_ℝ : ℝ^ι → V`, `t ↦ Σ_j t_j i(u_j)`, at
every point. -/
theorem hasMFDerivAt_facetTorusHom [DiscreteTopology (p • i).range] (θ : ι → AddCircle p) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, V) (facetTorusHom i u p) θ
      (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j ↦ i (u j))) := by
  -- On the real covers the homomorphism is the projection of the linear map `β_ℝ`, and both
  -- covering maps have the identity as derivative.
  set β := LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j ↦ i (u j))
  have hsmooth := contMDiff_facetTorusHom (i := i) (u := u) (p := p)
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  have h₁ := (hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (AddCircle.hasMFDerivAt_coe_pi (fun _ : ι ↦ p) t)
  have h₂ : HasMFDerivAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, V)
      ((QuotientAddGroup.mk : V → V ⧸ (p • i).range) ∘ β) t
      ((ContinuousLinearMap.id ℝ V).comp β) :=
    ((p • i).range.hasMFDerivAt_quotientMk (β t)).comp t β.hasMFDerivAt
  rw [← facetTorusHom_comp_coe_pi] at h₂
  have h := h₁.mfderiv.symm.trans h₂.mfderiv
  refine (hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv ?_
  ext v
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] V ↦ L v) h

/-- **The Lie algebra map of the torus homomorphism.** Read on the multiplicative copies of the
tori, the homomorphism `(ℝ / pℤ)^ι → V / p i(N)`, for a discrete rescaled lattice `p i(N)`, induces
on Lie algebras the map `β_ℝ : ℝ^ι → V`, `t ↦ Σ_j t_j i(u_j)`. -/
theorem groupLieAlgebraMap_toMultiplicative_facetTorusHom [DiscreteTopology (p • i).range] :
    (AddMonoidHom.toMultiplicative (facetTorusHom i u p)).groupLieAlgebraMap
        (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, V) =
      LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j ↦ i (u j)) := by
  -- The homomorphism is `facetTorusHom` read through the type synonym `Multiplicative`, whose
  -- charted space (`Multiplicative.chartedSpace`) is that of the underlying type, and
  -- `1 = ofAdd 0`; so its derivative at `1` is, by definition, that of `facetTorusHom` at `0`.
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, V)
      (AddMonoidHom.toMultiplicative (facetTorusHom i u p)) 1
      (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j ↦ i (u j))) :=
    hasMFDerivAt_facetTorusHom (u := u) (0 : ι → AddCircle p)
  ext ξ
  exact (MonoidHom.groupLieAlgebraMap_apply _ _ ξ).trans (congrArg (· ξ) h.mfderiv)

end Derivative

namespace DelzantQuotient

/-! ### The action of the residual torus -/

variable (hπ : Function.Surjective (facetTorusHom i u (2 * π)))

/-- **The residual torus `V / 2π i(N)` acts on the Delzant quotient.** When the homomorphism
`(ℝ / 2πℤ)^ι → V / 2π i(N)` is surjective, as for a Delzant polytope, it identifies the quotient of
`(ℝ / 2πℤ)^ι` by the kernel torus with `V / 2π i(N)`, and the action of the former on `M_Δ`
becomes an action of the latter. -/
@[instance_reducible]
def residualTorusAddAction : AddAction (V ⧸ ((2 * π) • i).range) (DelzantQuotient i u c) :=
  AddAction.compHom _ (QuotientAddGroup.quotientKerEquivOfSurjective _ hπ).symm.toAddMonoidHom

/-- The image `π(θ)` of an angle `θ ∈ (ℝ / 2πℤ)^ι` in the residual torus acts on the Delzant
quotient as `θ` does. -/
theorem facetTorusHom_vadd (θ : ι → AddCircle (2 * π)) (q : DelzantQuotient i u c) :
    letI := residualTorusAddAction (c := c) hπ
    facetTorusHom i u (2 * π) θ +ᵥ q = θ +ᵥ q := by
  let _ := residualTorusAddAction (c := c) hπ
  -- By definition, `π(θ)` acts through its preimage under the isomorphism
  -- `(ℝ / 2πℤ)^ι / N_Δ ≃ V / 2π i(N)` induced by `π`, which is the class of `θ`.
  change (QuotientAddGroup.quotientKerEquivOfSurjective _ hπ).symm
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hπ θ) +ᵥ q = θ +ᵥ q
  rw [AddEquiv.symm_apply_apply]
  exact coe_vadd θ q

variable [FiniteDimensional ℝ V]

/-- **Stabilizers of the residual torus are face subtori.** An element of `V / 2π i(N)` fixes a
point `q` of the Delzant quotient exactly when it lies in the face subtorus of the facets active at
`μ_Δ(q)`, the image of the real span of their normals. -/
theorem vadd_eq_self_iff_mem_faceSubtorus
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    {t : V ⧸ ((2 * π) • i).range} {q : DelzantQuotient i u c} :
    letI := residualTorusAddAction (c := c) hπ
    t +ᵥ q = q ↔
      t ∈ faceSubtorus i u (2 * π) (activeSet (facetPairing i u) c (reducedMomentMap hβ q)) := by
  let _ := residualTorusAddAction (c := c) hπ
  obtain ⟨θ', rfl⟩ := hπ t
  obtain ⟨θ, rfl⟩ := AddCircle.exists_pi_coe_eq θ'
  induction q using DelzantQuotient.inductionOn with | h x
  rw [facetTorusHom_vadd, vadd_mk, mk_eq_mk_iff,
    ← exists_weightRotation_neg_apply_eq_iff_mem_faceSubtorus_activeSet
      fun j ↦ (reducedMomentMap_mk_apply hβ x j).symm]
  -- On the level, both sides say that `θ` moves `x` as an element of the kernel torus does.
  simp only [Subtype.ext_iff, coe_vadd_delzantLevel, torusRotation_coe]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨s, rfl⟩ := AddCircle.exists_pi_coe_eq n
    exact ⟨s, hn, by rw [← h, torusRotation_coe]⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨_, hs, by rw [torusRotation_coe, h]⟩

/-- **The stabilizer of a point of the Delzant quotient** under the residual torus is the face
subtorus of the facets active at its image under the reduced moment map. -/
theorem stabilizer_eq_faceSubtorus
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (q : DelzantQuotient i u c) :
    letI := residualTorusAddAction (c := c) hπ
    AddAction.stabilizer (V ⧸ ((2 * π) • i).range) q =
      faceSubtorus i u (2 * π) (activeSet (facetPairing i u) c (reducedMomentMap hβ q)) :=
  AddSubgroup.ext fun _ ↦ vadd_eq_self_iff_mem_faceSubtorus hπ hβ

/-- **The residual torus acts freely exactly over the points of `Δ` on no facet.** For an integral
lattice and nonzero normals, the stabilizer of `q` in `V / 2π i(N)` is trivial exactly when no
facet is active at `μ_Δ(q)`. -/
theorem stabilizer_eq_bot_iff (hi : IsIntegralLattice i) (hu₀ : ∀ j, u j ≠ 0)
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (q : DelzantQuotient i u c) :
    letI := residualTorusAddAction (c := c) hπ
    AddAction.stabilizer (V ⧸ ((2 * π) • i).range) q = ⊥ ↔
      activeSet (facetPairing i u) c (reducedMomentMap hβ q) = ∅ := by
  have := hi.finite
  have := Countable.of_moduleFinite (R := ℤ) (M := N)
  rw [stabilizer_eq_faceSubtorus hπ hβ, faceSubtorus_eq_bot_iff, eq_empty_iff_forall_notMem]
  exact forall₂_congr fun j _ ↦ by simpa using hu₀ j ∘ (map_eq_zero_iff i hi.injective).1

/-- **The residual torus fixes exactly the points over the vertices of `Δ`.** For an integral
lattice, the whole of `V / 2π i(N)` fixes `q` exactly when `μ_Δ(q)` is a vertex of `Δ`. -/
theorem stabilizer_eq_top_iff (hi : IsIntegralLattice i)
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (q : DelzantQuotient i u c) :
    letI := residualTorusAddAction (c := c) hπ
    AddAction.stabilizer (V ⧸ ((2 * π) • i).range) q = ⊤ ↔
      reducedMomentMap hβ q ∈ (facetPolyhedron i u c).extremePoints ℝ := by
  have := hi.finite
  have := Countable.of_moduleFinite (R := ℤ) (M := N)
  rw [stabilizer_eq_faceSubtorus hπ hβ, faceSubtorus_eq_top_iff,
    mem_extremePoints_facetPolyhedron_iff_span_eq_top,
    and_iff_right (reducedMomentMap_mem_facetPolyhedron hβ q)]

end DelzantQuotient

namespace IsDelzant

variable [FiniteDimensional ℝ V] (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- **The residual torus acts effectively on the Delzant quotient.** An element of `V / 2π i(N)`
fixing every point of `M_Δ` is zero. -/
theorem faithfulVAdd_residualTorus :
    letI := DelzantQuotient.residualTorusAddAction (c := c) (hΔ.surjective_facetTorusHom hi (2 * π))
    FaithfulVAdd (V ⧸ ((2 * π) • i).range) (DelzantQuotient i u c) := by
  let _ := DelzantQuotient.residualTorusAddAction (c := c) (hΔ.surjective_facetTorusHom hi (2 * π))
  have := hΔ.faithfulVAdd_delzantQuotient hi
  refine ⟨fun {t t'} h ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := hΔ.surjective_facetTorusHom hi (2 * π) t
  obtain ⟨θ', rfl⟩ := hΔ.surjective_facetTorusHom hi (2 * π) t'
  -- The classes of `θ` and `θ'` in `(ℝ / 2πℤ)^ι / N_Δ` act alike, so they are equal.
  have h' (q : DelzantQuotient i u c) :
      (θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ q =
        (θ' : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ q := by
    rw [DelzantQuotient.coe_vadd, DelzantQuotient.coe_vadd,
      ← DelzantQuotient.facetTorusHom_vadd (hΔ.surjective_facetTorusHom hi (2 * π)),
      ← DelzantQuotient.facetTorusHom_vadd (hΔ.surjective_facetTorusHom hi (2 * π)), h]
  simpa only [QuotientAddGroup.kerLift_mk] using
    congrArg (QuotientAddGroup.kerLift _) (eq_of_vadd_eq_vadd h')

/-- **The residual torus acts smoothly on the Delzant quotient**, for the Lie group structure of
`V / 2π i(N)` modelled on `V` and the atlas `TauCeti.Toric.IsDelzant.delzantQuotientChartedSpace`.
-/
theorem contMDiffVAdd_residualTorus :
    letI := hΔ.delzantQuotientChartedSpace hi
    letI := DelzantQuotient.residualTorusAddAction (c := c) (hΔ.surjective_facetTorusHom hi (2 * π))
    haveI := hi.discreteTopology_range_smul (2 * π)
    ContMDiffVAdd 𝓘(ℝ, V) 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∞
      (V ⧸ ((2 * π) • i).range) (DelzantQuotient i u c) := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := DelzantQuotient.residualTorusAddAction (c := c) (hΔ.surjective_facetTorusHom hi (2 * π))
  have := hi.discreteTopology_range_smul (2 * π)
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffVAdd_delzantQuotient hi
  -- The class `[v]` of `v ∈ V` acts as the angles `[r v]`, for a linear right inverse `r` of
  -- `β_ℝ`, and the projection `V → V / 2π i(N)` is a local diffeomorphism.
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  obtain ⟨r, hr⟩ := (Fintype.linearCombination ℝ fun j ↦ i (u j)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hβ)
  have hmk := AddSubgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, V)) (n := ∞)
    ((2 * π) • i).range
  refine ⟨((hmk.prodMap (Diffeomorph.refl 𝓘(ℝ, ProperSMul.QuotientModelSpace
    (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (DelzantQuotient i u c) ∞).isLocalDiffeomorph).contMDiff_comp_iff
    (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id) le_rfl).1 ?_⟩
  -- On the cover `V`, the class `[v]` acts as the angles `[r v]`.
  have h : (fun p : (V ⧸ ((2 * π) • i).range) × DelzantQuotient i u c ↦ p.1 +ᵥ p.2) ∘
      Prod.map QuotientAddGroup.mk (Diffeomorph.refl 𝓘(ℝ, ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
          (DelzantQuotient i u c) ∞) =
      (fun p : (ι → AddCircle (2 * π)) × DelzantQuotient i u c ↦ p.1 +ᵥ p.2) ∘
        Prod.map (fun v j ↦ ((r v j : ℝ) : AddCircle (2 * π))) id :=
    funext fun ⟨v, q⟩ ↦ by
      simp only [Function.comp_apply, Prod.map_apply, Diffeomorph.coe_refl, id_eq]
      rw [← DelzantQuotient.facetTorusHom_vadd, facetTorusHom_coe, ← LinearMap.comp_apply, hr,
        LinearMap.id_apply]
  rw [h]
  exact contMDiff_vadd.comp ((((AddCircle.contMDiff_coe_pi (fun _ : ι ↦ 2 * π) ∞).comp
    (LinearMap.toContinuousLinearMap r).contMDiff)).prodMap contMDiff_id)

/-- **The Delzant quotient is a Hamiltonian manifold for its residual torus.** The torus
`T = V / 2π i(N)`, whose Lie algebra is `V`, acts smoothly on `(M_Δ, ω_Δ)` by symplectomorphisms,
with invariant moment map the reduced moment map `μ_Δ : M_Δ → V*` itself. -/
theorem hamiltonianTorusData_residualTorus
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    letI := hΔ.delzantQuotientChartedSpace hi
    letI := DelzantQuotient.residualTorusAddAction (c := c) (hΔ.surjective_facetTorusHom hi (2 * π))
    haveI := hi.discreteTopology_range_smul (2 * π)
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := hΔ.contMDiffVAdd_residualTorus hi
    (hΔ.delzantQuotientSymplecticForm hi).HamiltonianTorusData (I := 𝓘(ℝ, V))
      (G := Multiplicative (V ⧸ ((2 * π) • i).range))
      fun q ↦ (DelzantQuotient.reducedMomentMap hβ q).toLinearMap := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := DelzantQuotient.residualTorusAddAction (c := c) (hΔ.surjective_facetTorusHom hi (2 * π))
  have := hi.discreteTopology_range_smul (2 * π)
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffVAdd_residualTorus hi
  have := hΔ.contMDiffVAdd_delzantQuotient hi
  -- The action of `(ℝ / 2πℤ)^ι` factors through the surjective homomorphism `(ℝ / 2πℤ)^ι → T`
  -- with derivative `β_ℝ`, and its moment map is `β_ℝ^* μ_Δ`.
  have hT := hΔ.hamiltonianTorusData_delzantQuotientSymplecticForm hi hβ
  set φ := AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π))
  have hφ : ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, V) ∞ φ :=
    contMDiff_toMultiplicative_facetTorusHom
  have hdφ := groupLieAlgebraMap_toMultiplicative_facetTorusHom (i := i) (u := u) (p := 2 * π)
  have hsmul (g : Multiplicative (ι → AddCircle (2 * π))) (x : DelzantQuotient i u c) :
      g • x = φ g • x := by
    rw [← toAdd_vadd, ← toAdd_vadd, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      Function.comp_apply, toAdd_ofAdd, DelzantQuotient.facetTorusHom_vadd]
  have hφs : Function.Surjective φ := fun q ↦
    let ⟨θ, hθ⟩ := hΔ.surjective_facetTorusHom hi (2 * π) q.toAdd
    ⟨Multiplicative.ofAdd θ, by
      rw [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply, toAdd_ofAdd,
        hθ, ofAdd_toAdd]⟩
  refine ⟨SmoothTwoForm.IsEquivariantMomentMap.of_comp_monoidHom φ
    (hφ.mdifferentiableAt (by simp)) hsmul hφs (by rw [hdφ]; exact hβ)
    (by rw [hdφ]; exact hT.toIsEquivariantMomentMap), fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hφs q
  simpa only [hsmul] using hT.mpullback_smul g

end IsDelzant

end TauCeti.Toric
