/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Polar
public import TauCeti.Geometry.Lie.SymmetricPair
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.Algebra.ProperAction.Coset
import TauCeti.Topology.Algebra.ProperAction.Slice

/-!
# The homogeneous space `G ⧸ K` of a real reductive group

Let `θ` be a Cartan involution of a real Lie group `G` (`TauCeti.Lie.CartanInvolution`), `K = G^θ`
its compact fixed subgroup, and `𝔭 = ker (dθ + 1)`. This file studies the smooth manifold
`X = G ⧸ K`, with base point `o = [1]`.

* `(G, K, θ)` is a symmetric pair (`TauCeti.Lie.CartanInvolution.isSymmetricPair`). So
  `dπ_1` restricts to an `Ad(K)`-equivariant isomorphism `𝔭 ≃ T_o X`
  (`TauCeti.Lie.IsSymmetricPair.tangentEquiv`), and `[g] ↦ [θ g]` is a diffeomorphism of `X` with
  differential `-1` at `o` (`TauCeti.Lie.IsSymmetricPair.symmetry`).
* `Y ↦ exp Y · o` is a diffeomorphism `𝔭 ≃ X` (`TauCeti.Lie.CartanInvolution.expDiffeomorph`), by
  the Cartan decomposition. It is `K`-equivariant for `Ad` on `𝔭`, and carries `Y ↦ -Y` to the
  symmetry at `o`.
* `X` is contractible, and so simply connected.
* `G` acts properly on `X`, so every discrete subgroup of `G` acts properly discontinuously. The
  stabilizer of `g · o` is `g K g⁻¹` (`QuotientGroup.stabilizer_mk`).

The manifold structure of `X` is that of `Subgroup.quotientChartedSpaceOfIsClosed`, which is an
instance here.

## Main definitions

* `TauCeti.Lie.CartanInvolution.expDiffeomorph`: the diffeomorphism `Y ↦ exp Y · o` from `𝔭` onto
  `G ⧸ K`.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §3, Theorem 3, p. 11, and §6, p. 17.
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 3.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.CartanInvolution

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  (D : CartanInvolution I G)

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- The fixed subgroup of a Cartan involution is closed. -/
theorem isClosed_fixedSubgroup : IsClosed (D.fixedSubgroup : Set G) :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  D.isCompact_fixedSubgroup.isClosed

/-- **A Cartan involution and its fixed subgroup form a symmetric pair.** -/
theorem isSymmetricPair : IsSymmetricPair I D.θ D.fixedSubgroup :=
  .of_connectedComponentIn_subset D.involutive D.isClosed_fixedSubgroup
    (fun _ ↦ D.mem_fixedSubgroup.1)
    ((connectedComponentIn_subset _ _).trans fun _ ↦ D.mem_fixedSubgroup.2)

/-! ### The manifold `G ⧸ K` -/

variable [I.Boundaryless]

/-- The charts of `G ⧸ K` for the fixed subgroup `K` of a Cartan involution. -/
instance instChartedSpaceQuotient :
    ChartedSpace (Subgroup.QuotientModelSpace I D.fixedSubgroup) (G ⧸ D.fixedSubgroup) :=
  Subgroup.quotientChartedSpaceOfIsClosed I D.isClosed_fixedSubgroup

/-- `G ⧸ K` is a smooth manifold. -/
instance instIsManifoldQuotient :
    IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) ∞ (G ⧸ D.fixedSubgroup) :=
  Subgroup.isManifold_quotientOfIsClosed D.isClosed_fixedSubgroup

/-- `G` acts smoothly on `G ⧸ K`. -/
instance instContMDiffSMulQuotient :
    ContMDiffSMul I 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) ∞ G
      (G ⧸ D.fixedSubgroup) :=
  Subgroup.contMDiffSMul_quotientOfIsClosed D.isClosed_fixedSubgroup

/-! ### The exponential diffeomorphism -/

omit [I.Boundaryless] in
/-- The coset of `exp (-X)` is the coset of `g`, for `X` the `𝔭`-coordinate of `g⁻¹ = k exp X`. -/
private theorem mk_lieExp_neg_cartanHomeomorph_symm_inv (g : G) :
    ((lieExp (-((D.cartanHomeomorph.symm g⁻¹).2 : LeftInvariantDerivation I G)) : G) :
      G ⧸ D.fixedSubgroup) = g := by
  have h := D.coe_cartanHomeomorph_symm_apply_fst g⁻¹
  rw [lieExp_neg, eq_comm, QuotientGroup.eq, ← h]
  exact (D.cartanHomeomorph.symm g⁻¹).1.property

omit [I.Boundaryless] in
private theorem bijective_mk_lieExp :
    Bijective fun Y : D.differential.cartanP ↦
      ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup) := by
  refine ⟨fun Y Z h ↦ ?_, fun x ↦ ?_⟩
  · -- If `k = (exp Y)⁻¹ exp Z` is in `K`, then `1 * exp (-Y) = k * exp (-Z)`.
    have hk := QuotientGroup.eq.1 h
    have := D.cartanHomeomorph.injective (a₁ := (1, -Y)) (a₂ := (⟨_, hk⟩, -Z)) (by simp)
    exact neg_injective (Prod.ext_iff.1 this).2
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨-(D.cartanHomeomorph.symm g⁻¹).2, D.mk_lieExp_neg_cartanHomeomorph_symm_inv g⟩

omit [I.Boundaryless] in
private theorem ofBijective_symm_mk (g : G) :
    (Equiv.ofBijective _ D.bijective_mk_lieExp).symm (g : G ⧸ D.fixedSubgroup) =
      -(D.cartanHomeomorph.symm g⁻¹).2 :=
  (Equiv.symm_apply_eq _).2 (D.mk_lieExp_neg_cartanHomeomorph_symm_inv g).symm

/-- **`𝔭` is diffeomorphic to `G ⧸ K`** by `Y ↦ exp Y · o`, for a Cartan involution of `G` with
fixed subgroup `K` and `-1`-eigenspace `𝔭`. -/
def expDiffeomorph :
    D.differential.cartanP ≃ₘ^∞⟮𝓘(ℝ, D.differential.cartanP),
      𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)⟯ G ⧸ D.fixedSubgroup where
  toEquiv := Equiv.ofBijective _ D.bijective_mk_lieExp
  contMDiff_toFun := (Subgroup.contMDiff_quotientMk D.isClosed_fixedSubgroup).comp
    (contMDiff_lieExp.comp D.differential.cartanP.subtypeL.contDiff.contMDiff)
  contMDiff_invFun := by
    refine ((Subgroup.isSubmersion_quotientMk D.isClosed_fixedSubgroup).contMDiff_comp_iff
      QuotientGroup.mk_surjective le_rfl).1 ?_
    exact ((contDiff_neg.contMDiff.comp D.contMDiff_cartanHomeomorph_symm_snd).comp
      (contMDiff_inv I ∞)).congr D.ofBijective_symm_mk

/-- The diffeomorphism `𝔭 ≃ G ⧸ K` sends `Y` to the coset of `exp Y`. -/
@[simp]
theorem expDiffeomorph_apply (Y : D.differential.cartanP) :
    D.expDiffeomorph Y = ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup) :=
  (rfl)

/-- The inverse of the diffeomorphism `𝔭 ≃ G ⧸ K` sends the coset of `g` to `-X`, for `X` the
`𝔭`-coordinate of `g⁻¹` in the Cartan decomposition. -/
@[simp]
theorem expDiffeomorph_symm_mk (g : G) :
    D.expDiffeomorph.symm (g : G ⧸ D.fixedSubgroup) = -(D.cartanHomeomorph.symm g⁻¹).2 :=
  D.ofBijective_symm_mk g

/-- The diffeomorphism `𝔭 ≃ G ⧸ K` sends `0` to the base point. -/
theorem expDiffeomorph_zero : D.expDiffeomorph 0 = ((1 : G) : G ⧸ D.fixedSubgroup) := by
  simp

/-- **`𝔭 ≃ G ⧸ K` is `K`-equivariant**, for the action of `K` on `𝔭` by `Ad`. -/
theorem expDiffeomorph_Ad {k : G} (hk : k ∈ D.fixedSubgroup) (Y : D.differential.cartanP) :
    D.expDiffeomorph ⟨Ad (I := I) k Y, D.isSymmetricPair.Ad_mem_cartanP hk Y.property⟩ =
      k • D.expDiffeomorph Y := by
  rw [expDiffeomorph_apply, expDiffeomorph_apply, ← conj_lieExp, MulAction.Quotient.smul_coe,
    smul_eq_mul]
  exact QuotientGroup.mk_mul_of_mem _ (inv_mem hk)

/-- The symmetry of `G ⧸ K` at the base point is `exp Y · o ↦ exp (-Y) · o`. -/
theorem symmetry_expDiffeomorph (Y : D.differential.cartanP) :
    D.isSymmetricPair.symmetry (D.expDiffeomorph Y) = D.expDiffeomorph (-Y) := by
  rw [expDiffeomorph_apply, expDiffeomorph_apply, IsSymmetricPair.symmetry_mk,
    D.θ_lieExp_of_mem_cartanP Y.property, Submodule.coe_neg, lieExp_neg]

/-! ### Topology and proper actions -/

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] in
/-- **`G ⧸ K` is contractible**, being homeomorphic to the vector space `𝔭`. -/
instance instContractibleSpaceQuotient : ContractibleSpace (G ⧸ D.fixedSubgroup) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [D.fixedSubgroup_eq_compactSubgroup]
  -- The Cartan decomposition of the model does not need the model space of `G` to be
  -- finite-dimensional or boundaryless, unlike `expDiffeomorph`.
  let e := D.model.cartanHomeomorph
  have he (k : D.model.compactSubgroup) (p) : (k : G) * e p = e (k * p.1, p.2) := by
    simp [e, mul_assoc]
  have hsymm (k : D.model.compactSubgroup) (g : G) : (e.symm (k * g)).2 = (e.symm g).2 := by
    obtain ⟨p, rfl⟩ := e.surjective g
    rw [he, e.symm_apply_apply, e.symm_apply_apply]
  let f : G ⧸ D.model.compactSubgroup → D.model.H.hermitianLieSubmodule :=
    Quotient.lift (fun g ↦ (e.symm g⁻¹).2) fun a b hab ↦ by
      have hk := inv_mem (QuotientGroup.leftRel_apply.1 hab)
      simpa using (hsymm ⟨_, hk⟩ a⁻¹).symm
  have hf : Continuous f :=
    (continuous_snd.comp (e.symm.continuous.comp continuous_inv)).quotient_lift _
  let φ : D.model.H.hermitianLieSubmodule ≃ₜ G ⧸ D.model.compactSubgroup :=
    { toFun X := ((e (1, X))⁻¹ : G)
      invFun := f
      left_inv X := by simp [f]
      right_inv x := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨p, hp⟩ := e.surjective g⁻¹
        obtain rfl := inv_eq_iff_eq_inv.1 hp.symm
        have h1 := he p.1 (1, p.2)
        rw [mul_one] at h1
        simp only [f, Quotient.lift_mk, inv_inv, e.symm_apply_apply, QuotientGroup.eq]
        rw [← h1]
        simp
      continuous_toFun := QuotientGroup.continuous_mk.comp
        (e.continuous.comp (Continuous.prodMk_right 1)).inv
      continuous_invFun := hf }
  exact φ.contractibleSpace_iff.1 inferInstance

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] in
/-- **`G` acts properly on `G ⧸ K`**, because `K` is compact. -/
instance instProperSMulQuotient : ProperSMul G (G ⧸ D.fixedSubgroup) :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  QuotientGroup.properSMul_of_isCompact D.isCompact_fixedSubgroup

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] in
/-- **A discrete subgroup of `G` acts properly discontinuously on `G ⧸ K`.** -/
theorem properlyDiscontinuousSMul_quotient (Γ : Subgroup G) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (G ⧸ D.fixedSubgroup) :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := I.t2Space_of_lieGroup (G := G) ∞
  ProperSMul.properlyDiscontinuousSMul Γ (G ⧸ D.fixedSubgroup)

end TauCeti.Lie.CartanInvolution
