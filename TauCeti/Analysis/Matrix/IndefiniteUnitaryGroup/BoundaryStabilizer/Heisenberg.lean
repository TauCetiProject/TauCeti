/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Siegel
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
import TauCeti.Topology.Algebra.ProperAction.Continuity

/-!
# The Heisenberg group of a boundary point of the complex ball

Every point `b` of the unit sphere is the pole of a unitary splitting `e` of the coordinates of the
complex ball (`TauCeti.exists_siegelPole_eq`). The Heisenberg translations of the Siegel domain in
the coordinates `e` form a subgroup `N` of `PU(1, q)` fixing `b`. This file shows that `N` depends
only on `b`, not on `e`, and calls it the *Heisenberg group `N_b` of `b`*. An element `σ` of
`PU(1, q)` conjugates `N_b` to `N_(σ • b)`. In particular `N_b` is normal in the stabilizer of `b`,
and it is the subgroup obtained by transporting `N` from the pole to `b` by any element of
`PU(1, q)` which carries the pole to `b`.

The homomorphism from the Heisenberg group to `PU(1, q)` is a closed embedding. So `N_b` is a closed
subgroup, isomorphic to the Heisenberg group as a topological group. It is not compact.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.heisenbergSubgroup`: the group `N_b`.
* `TauCeti.SiegelHeisenberg.equivHeisenbergSubgroup`: its isomorphism with the Heisenberg group of
  translations of the Siegel domain.

## Main results

* `TauCeti.SiegelHeisenberg.range_toProjective`: for every unitary splitting with pole `b`, the
  Heisenberg translations are the group `N_b`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.conjAct_smul_heisenbergSubgroup`: conjugation.
* `TauCeti.SiegelHeisenberg.isClosedEmbedding_toProjective`: the topology.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.1.
-/

public section

open Matrix.GeneralLinearGroup Metric MulAction Module Topology WithLp
open TauCeti.Matrix TauCeti.Matrix.indefiniteUnitaryGroup
open TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
open scoped Pointwise

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  {q : Type*} [Fintype q] [DecidableEq q]

/-! ### Independence of the splitting -/

omit [DecidableEq q] in
/-- The horizontal space of a unitary splitting is finite-dimensional, of dimension one less than
the ball. -/
private theorem finiteDimensional_and_finrank_add_one
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ)) :
    FiniteDimensional ℂ E ∧ finrank ℂ E + 1 = Fintype.card q := by
  let f := e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv
  have : FiniteDimensional ℂ (E × ℂ) := f.finiteDimensional
  have : FiniteDimensional ℂ E :=
    Module.Finite.of_surjective (LinearMap.fst ℂ E ℂ) LinearMap.fst_surjective
  refine ⟨this, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℂ), f.finrank_eq, finrank_prod, finrank_self]

namespace SiegelHeisenberg

/-- Two unitary splittings differ by a unitary map of the ball, which carries one pole to the other
and conjugates the Heisenberg translations of the first to those of the second. -/
private theorem exists_smul_siegelPole_eq_and_conj_toProjective_mem
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))
    (e' : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E' × ℂ)) :
    ∃ k : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ, k • siegelPole e = siegelPole e' ∧
      ∀ n, k * toProjective e n * k⁻¹ ∈ (toProjective e').range := by
  obtain ⟨_, h⟩ := finiteDimensional_and_finrank_add_one e
  obtain ⟨_, h'⟩ := finiteDimensional_and_finrank_add_one e'
  let V : E ≃ₗᵢ[ℂ] E' := .ofFinrankEq (by omega)
  let T := e.trans ((LinearIsometryEquiv.withLpProdCongr 2 V (.refl ℂ ℂ)).trans e'.symm)
  have hT (w : EuclideanSpace ℂ q) : e' (T w) = toLp 2 (V (e w).fst, (e w).snd) := by
    simp only [T, LinearIsometryEquiv.trans_apply, e'.apply_symm_apply]
    -- The product of two isometries acts on each coordinate by definition.
    rfl
  obtain ⟨g, hg⟩ := exists_ballMap_eq_linearIsometryEquiv T
  have hC (w : EuclideanSpace ℂ q) :
      siegelCayley (e' (T w)) = (V (siegelCayley (e w)).1, (siegelCayley (e w)).2) := by
    rw [hT, siegelCayley_apply, siegelCayley_apply]
    simp
  refine ⟨g, Subtype.ext ?_, fun n ↦ ⟨.of (V n.right.toAdd) n.left.toAdd, ?_⟩⟩
  · rw [coe_mk_smul_sphere, hg, coe_siegelPole e', ← e'.symm_apply_apply (T _), hT,
      apply_siegelPole]
    simp
  · rw [eq_mul_inv_iff_mul_eq]
    refine FaithfulSMul.eq_of_smul_eq_smul (α := ball (0 : EuclideanSpace ℂ q) 1) fun w ↦
      Subtype.ext (injOn_siegelCayley_comp e' (Subtype.property _) (Subtype.property _) ?_)
    simp only [mul_smul, siegelCayley_toProjective_smul, coe_mk_smul_ball, hg, hC]
    rw [← of_right_left n, of_smul, of_smul]
    generalize siegelCayley (e w) = z
    simp

/-- Conjugation by an element of `PU(1, q)` carrying the pole of `e` to the pole of `e'` maps the
Heisenberg translations of `e` to those of `e'`. -/
private theorem conj_toProjective_mem_range
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))
    (e' : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E' × ℂ))
    {σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} (hσ : σ • siegelPole e = siegelPole e')
    (n : SiegelHeisenberg E) : σ * toProjective e n * σ⁻¹ ∈ (toProjective e').range := by
  obtain ⟨k, hk, hconj⟩ := exists_smul_siegelPole_eq_and_conj_toProjective_mem e e'
  -- The element `k⁻¹ σ` fixes the pole of `e`, so it normalizes the translations.
  obtain ⟨p, hp⟩ := (SiegelParabolic.range_toProjective e).ge
    (mem_stabilizer_iff.2 (by rw [mul_smul, hσ, inv_smul_eq_iff, hk]) :
      k⁻¹ * σ ∈ stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (siegelPole e))
  obtain ⟨m, hm⟩ : p * .inl n * p⁻¹ ∈ (SemidirectProduct.inl : SiegelHeisenberg E →* _).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact (MonoidHom.normal_ker _).conj_mem _ (by simp [MonoidHom.mem_ker]) p
  have h := hconj m
  rwa [← SiegelParabolic.toProjective_inl, hm, map_mul, map_mul, map_inv, hp,
    SiegelParabolic.toProjective_inl, show k * (k⁻¹ * σ * toProjective e n * (k⁻¹ * σ)⁻¹) * k⁻¹ =
      σ * toProjective e n * σ⁻¹ by group] at h

/-- **Conjugation carries the Heisenberg translations of one splitting to those of another** when
it carries the one pole to the other. For `σ = 1` the two splittings have the same pole. -/
private theorem conjAct_smul_range_toProjective
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))
    (e' : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E' × ℂ))
    {σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} (hσ : σ • siegelPole e = siegelPole e') :
    ConjAct.toConjAct σ • (toProjective e).range = (toProjective e').range := by
  refine (Subgroup.eq_conjAct_smul_iff.2 fun γ ↦ ⟨fun h ↦ ?_, ?_⟩).symm
  · obtain ⟨n, hn⟩ := h
    have := conj_toProjective_mem_range e' e (σ := σ⁻¹) (by rw [← hσ, inv_smul_smul]) n
    rwa [hn, show σ⁻¹ * (σ * γ * σ⁻¹) * σ⁻¹⁻¹ = γ by group] at this
  · rintro ⟨n, rfl⟩
    exact conj_toProjective_mem_range e e' hσ n

end SiegelHeisenberg

/-! ### The Heisenberg group of a boundary point -/

/-- **The Heisenberg group `N_b` of a boundary point `b` of the complex ball**: the subgroup of
`PU(1, q)` of Heisenberg translations of the Siegel domain in which `b` is at infinity. It is the
group of translations for every unitary splitting of the coordinates with pole `b`
(`TauCeti.SiegelHeisenberg.range_toProjective`). -/
noncomputable def Matrix.ProjectiveIndefiniteUnitaryGroup.heisenbergSubgroup
    (b : sphere (0 : EuclideanSpace ℂ q) 1) :
    Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) :=
  (SiegelHeisenberg.toProjective (exists_siegelPole_eq b).choose).range

/-- **The Heisenberg translations depend only on the pole**: for every unitary splitting `e` of the
coordinates of the ball, they form the Heisenberg group of the pole of `e`. -/
theorem SiegelHeisenberg.range_toProjective (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ)) :
    (toProjective e).range = heisenbergSubgroup (siegelPole e) := by
  rw [heisenbergSubgroup]
  simpa using conjAct_smul_range_toProjective e (exists_siegelPole_eq (siegelPole e)).choose
    (σ := 1) (by rw [one_smul, (exists_siegelPole_eq (siegelPole e)).choose_spec])

@[simp]
theorem SiegelHeisenberg.toProjective_mem_heisenbergSubgroup
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ)) (n : SiegelHeisenberg E) :
    toProjective e n ∈ heisenbergSubgroup (siegelPole e) :=
  (range_toProjective e).le ⟨n, rfl⟩

namespace Matrix.ProjectiveIndefiniteUnitaryGroup

variable {b : sphere (0 : EuclideanSpace ℂ q) 1}
  {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ}

/-- **Conjugation by `σ` maps the Heisenberg group of `b` to the one of `σ • b`.** -/
@[simp]
theorem conjAct_smul_heisenbergSubgroup (σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
    (b : sphere (0 : EuclideanSpace ℂ q) 1) :
    ConjAct.toConjAct σ • heisenbergSubgroup b = heisenbergSubgroup (σ • b) :=
  SiegelHeisenberg.conjAct_smul_range_toProjective _ _
    (by rw [(exists_siegelPole_eq b).choose_spec, (exists_siegelPole_eq (σ • b)).choose_spec])

/-- The Heisenberg group of `b` fixes `b`. -/
theorem heisenbergSubgroup_le_stabilizer (b : sphere (0 : EuclideanSpace ℂ q) 1) :
    heisenbergSubgroup b ≤ stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) b := by
  rintro _ ⟨n, rfl⟩
  have h := SiegelHeisenberg.toProjective_smul_siegelPole (exists_siegelPole_eq b).choose n
  rwa [(exists_siegelPole_eq b).choose_spec] at h

/-- An element of the Heisenberg group of `b` fixes `b`. -/
theorem smul_eq_of_mem_heisenbergSubgroup (h : γ ∈ heisenbergSubgroup b) : γ • b = b :=
  heisenbergSubgroup_le_stabilizer b h

/-- The Heisenberg group of `b` is normal in the stabilizer of `b`. -/
instance normal_heisenbergSubgroup_subgroupOf_stabilizer :
    ((heisenbergSubgroup b).subgroupOf
      (stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) b)).Normal where
  conj_mem n hn σ := by
    have h := Subgroup.smul_mem_pointwise_smul _
      (ConjAct.toConjAct (σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)) _
      (Subgroup.mem_subgroupOf.1 hn)
    rw [conjAct_smul_heisenbergSubgroup, mem_stabilizer_iff.1 σ.property,
      ConjAct.toConjAct_smul] at h
    exact Subgroup.mem_subgroupOf.2 (by simpa using h)

/-- **The nontrivial elements of the Heisenberg group of a boundary point are parabolic.** -/
theorem isParabolic_of_mem_heisenbergSubgroup (h : γ ∈ heisenbergSubgroup b) (h1 : γ ≠ 1) :
    IsParabolic γ := by
  obtain ⟨n, rfl⟩ := h
  exact (SiegelHeisenberg.isParabolic_toProjective_iff _).2 fun hn ↦ h1 (by rw [hn, map_one])

/-- The Heisenberg groups of distinct boundary points meet only in the identity. -/
theorem disjoint_heisenbergSubgroup {b' : sphere (0 : EuclideanSpace ℂ q) 1} (hb : b ≠ b') :
    Disjoint (heisenbergSubgroup b) (heisenbergSubgroup b') :=
  Subgroup.disjoint_def.2 fun h h' ↦ by_contra fun h1 ↦
    hb ((isParabolic_of_mem_heisenbergSubgroup h h1).eq_of_mem_fixedBy_sphere
      (smul_eq_of_mem_heisenbergSubgroup h) (smul_eq_of_mem_heisenbergSubgroup h'))

end Matrix.ProjectiveIndefiniteUnitaryGroup

/-! ### The topology -/

namespace SiegelHeisenberg

variable (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- **The Heisenberg group embeds in `PU(1, q)` as a closed subgroup.** -/
theorem isClosedEmbedding_toProjective : IsClosedEmbedding (toProjective e) := by
  -- The orbit map of the origin, in horospherical coordinates, is a left inverse.
  let r (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) : SiegelHeisenberg E :=
    (horosphericalCoords (siegelCayley (e (γ • origin : ball (0 : EuclideanSpace ℂ q) 1)))).1
  have hr : Continuous r := by
    refine continuous_fst.comp (horosphericalCoords.continuous.comp
      (siegelCayley.continuousOn.comp_continuous ?_ fun γ ↦
        apply_mem_siegelCayley_source e (Subtype.property _)))
    fun_prop
  refine Function.LeftInverse.isClosedEmbedding (f := r) (fun n ↦ ?_) hr
    ((ProperSMul.continuous_iff_forall_continuous_smul
      (X := ball (0 : EuclideanSpace ℂ q) 1)).2 fun w ↦ ?_)
  · simp only [r]
    rw [siegelCayley_toProjective_smul, horosphericalCoords_smul]
    simp
  · have h (n : SiegelHeisenberg E) : ((toProjective e n • w : ball (0 : EuclideanSpace ℂ q) 1) :
        EuclideanSpace ℂ q) = e.symm (siegelCayley.symm (n • siegelCayley (e w))) := by
      rw [← siegelCayley_toProjective_smul, siegelCayley.left_inv
        (apply_mem_siegelCayley_source e (Subtype.property _)), e.symm_apply_apply]
    refine continuous_induced_rng.2 ((e.symm.continuous.comp
      (siegelCayley.symm.continuousOn.comp_continuous (f := fun n : SiegelHeisenberg E ↦
        n • siegelCayley (e w)) (by fun_prop) fun n ↦ ?_)).congr fun n ↦ (h n).symm)
    exact siegelDomain_subset_siegelCayley_target
      ((bijOn_smul n).mapsTo (siegelCayley_apply_mem_siegelDomain e w.property))

/-- **The Heisenberg group of the pole of a unitary splitting `e`**, as a topological group, is the
group of Heisenberg translations of the Siegel domain. -/
noncomputable def equivHeisenbergSubgroup :
    SiegelHeisenberg E ≃ₜ* heisenbergSubgroup (siegelPole e) where
  toMulEquiv := (MonoidHom.ofInjective (toProjective_injective e)).trans
    (MulEquiv.subgroupCongr (range_toProjective e))
  continuous_toFun := (isClosedEmbedding_toProjective e).continuous.subtype_mk _
  continuous_invFun := by
    refine (isClosedEmbedding_toProjective e).isInducing.continuous_iff.2
      (continuous_subtypeVal.congr fun γ ↦ ?_)
    let f := (MonoidHom.ofInjective (toProjective_injective e)).trans
      (MulEquiv.subgroupCongr (range_toProjective e))
    obtain ⟨n, rfl⟩ := f.surjective γ
    exact congrArg (toProjective e) (f.symm_apply_apply n).symm

@[simp]
theorem coe_equivHeisenbergSubgroup (n : SiegelHeisenberg E) :
    (equivHeisenbergSubgroup e n : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) =
      toProjective e n :=
  (rfl)

/-- The Heisenberg group of the Siegel domain is not compact: the vertical coordinate takes all real
values. -/
instance instNoncompactSpace : NoncompactSpace (SiegelHeisenberg E) := by
  refine not_compactSpace_iff.1 fun _ ↦ not_compactSpace_iff.2 (inferInstance :
    NoncompactSpace ℝ) ?_
  have hsurj : Function.Surjective fun n : SiegelHeisenberg E ↦ n.left.toAdd :=
    fun t ↦ ⟨.of 0 t, by simp⟩
  exact hsurj.compactSpace (continuous_toAdd.comp FactorSet.Extension.continuous_left)

end SiegelHeisenberg

namespace Matrix.ProjectiveIndefiniteUnitaryGroup

variable (b : sphere (0 : EuclideanSpace ℂ q) 1)

/-- The Heisenberg group of a boundary point is closed in `PU(1, q)`. -/
theorem isClosed_heisenbergSubgroup :
    IsClosed (heisenbergSubgroup b : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)) :=
  (SiegelHeisenberg.isClosedEmbedding_toProjective _).isClosed_range

instance instLocallyCompactSpaceHeisenbergSubgroup : LocallyCompactSpace (heisenbergSubgroup b) :=
  (isClosed_heisenbergSubgroup b).locallyCompactSpace

/-- The Heisenberg group of a boundary point is not compact. -/
instance instNoncompactSpaceHeisenbergSubgroup : NoncompactSpace (heisenbergSubgroup b) := by
  have h := (SiegelHeisenberg.equivHeisenbergSubgroup
    (exists_siegelPole_eq b).choose).toHomeomorph.isClosedEmbedding.noncompactSpace
  rwa [(exists_siegelPole_eq b).choose_spec] at h

instance instSecondCountableTopologyHeisenbergSubgroup :
    SecondCountableTopology (heisenbergSubgroup b) := by
  obtain ⟨_, -⟩ := finiteDimensional_and_finrank_add_one (exists_siegelPole_eq b).choose
  have h := (SiegelHeisenberg.equivHeisenbergSubgroup
    (exists_siegelPole_eq b).choose).symm.toHomeomorph.secondCountableTopology
  rwa [(exists_siegelPole_eq b).choose_spec] at h

variable {b}

/-- **Conjugation by `σ`, as an isomorphism of topological groups from `N_b` to `N_(σ • b)`.** -/
noncomputable def heisenbergSubgroupConj (σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
    (b : sphere (0 : EuclideanSpace ℂ q) 1) :
    heisenbergSubgroup b ≃ₜ* heisenbergSubgroup (σ • b) where
  toMulEquiv := (Subgroup.equivSMul (ConjAct.toConjAct σ) _).trans
    (MulEquiv.subgroupCongr (conjAct_smul_heisenbergSubgroup σ b))
  continuous_toFun := Continuous.subtype_mk
    (f := fun γ : heisenbergSubgroup b ↦ σ * γ * σ⁻¹) (by fun_prop) _
  continuous_invFun := by
    refine continuous_induced_rng.2 (Continuous.congr
      (f := fun γ : heisenbergSubgroup (σ • b) ↦ σ⁻¹ * (γ : _) * σ) (by fun_prop) fun γ ↦ ?_)
    let f := (Subgroup.equivSMul (ConjAct.toConjAct σ) _).trans
      (MulEquiv.subgroupCongr (conjAct_smul_heisenbergSubgroup σ b))
    obtain ⟨δ, rfl⟩ := f.surjective γ
    have h : σ⁻¹ * (σ * (δ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) * σ⁻¹) * σ = δ := by
      group
    exact h.trans (congrArg Subtype.val (f.symm_apply_apply δ).symm)

@[simp]
theorem coe_heisenbergSubgroupConj (σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
    (δ : heisenbergSubgroup b) :
    (heisenbergSubgroupConj σ b δ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) =
      σ * δ * σ⁻¹ :=
  (rfl)

end Matrix.ProjectiveIndefiniteUnitaryGroup

end TauCeti
