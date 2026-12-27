/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Centralizer
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Basic
public import TauCeti.Geometry.Lie.RealReductive.RestrictedReflection
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Equiv
import TauCeti.Geometry.Lie.RealReductive.Quotient
import TauCeti.Geometry.Lie.RealReductive.TraceForm
import TauCeti.Geometry.Lie.Subgroup.FiniteIndex
import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain

/-!
# The restricted Weyl group of a real reductive group

Let `D` be Iwasawa data of a real Lie group `G`, with maximal compact subgroup `K` and maximal
abelian subspace `𝔞` of `𝔭`. The restricted Weyl group is the quotient `W = N_K(𝔞) / Z_K(𝔞)` of the
normalizer by the centralizer of `𝔞` in `K`, for the adjoint action. It is finite, acts faithfully
on `𝔞`, permutes the restricted roots and contains the reflection of every restricted root. So
every orbit of `W` in `𝔞` meets the closed positive chamber, and `W` is transitive on the open
chambers.

The reflections of the restricted roots need not generate `W`, since `G` may be disconnected: for
the group `O(1, 1)` there are no restricted roots, but `W` has two elements.

The decomposition `G = K A K`, whose middle factor is unique modulo `W`, is in
`TauCeti.Geometry.Lie.RealReductive.Iwasawa.CartanDecomposition`.

## Main definitions

* `TauCeti.Lie.IwasawaData.normalizerK`, `TauCeti.Lie.IwasawaData.centralizerK`: the groups
  `N_K(𝔞)` and `M = Z_K(𝔞)`.
* `TauCeti.Lie.IwasawaData.restrictedWeylGroup`: the restricted Weyl group `N_K(𝔞) / Z_K(𝔞)`.
* `TauCeti.Lie.IwasawaData.restrictedWeylGroupAction`: its action on `𝔞`.

## Main results

* `TauCeti.Lie.IwasawaData.restrictedWeylGroupAction_injective`: the action is faithful.
* `TauCeti.Lie.IwasawaData.finite_restrictedWeylGroup`: `W` is finite.
* `TauCeti.Lie.IwasawaData.comp_restrictedWeylGroupAction_mem_restrictedRoots_iff`: `W` permutes the
  restricted roots.
* `TauCeti.Lie.IwasawaData.exists_restrictedWeylGroupAction_eq_reflection`: `W` contains the
  reflections of the restricted roots.
* `TauCeti.Lie.IwasawaData.exists_restrictedWeylGroupAction_mem_chamber`: every orbit of `W` meets
  the closed positive chamber.
* `TauCeti.Lie.IwasawaData.exists_forall_pos_restrictedWeylGroupAction`: `W` is transitive on the
  open chambers.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5.
-/

public noncomputable section

open Module
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.IwasawaData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

variable (D : IwasawaData I G)

/-! ### Centralizers in `K` -/

/-- The centralizer `Z_K(S)` in `K` of a set `S` of the Lie algebra is compact. -/
theorem isCompact_K_inf_adjointCentralizer (S : Set (LeftInvariantDerivation I G)) :
    IsCompact ((D.K ⊓ adjointCentralizer S : Subgroup G) : Set G) :=
  D.cartan.isCompact_fixedSubgroup.inter_right (isClosed_adjointCentralizer S)

/-- The Lie algebra of the centralizer `Z_K(S)` in `K` of a set `S` of the Lie algebra consists of
the elements of the Lie algebra of `K` which commute with `S`. -/
theorem mem_lieSubalgebraOfSubgroup_K_inf_adjointCentralizer
    {S : Set (LeftInvariantDerivation I G)} {Z : LeftInvariantDerivation I G} :
    Z ∈ lieSubalgebraOfSubgroup (I := I) (D.K ⊓ adjointCentralizer S) ↔
      Z ∈ lieSubalgebraOfSubgroup (I := I) D.K ∧ ∀ X ∈ S, ⁅Z, X⁆ = 0 := by
  rw [← mem_lieSubalgebraOfSubgroup_adjointCentralizer,
    mem_lieSubalgebraOfSubgroup (D.isCompact_K_inf_adjointCentralizer S).isClosed,
    mem_lieSubalgebraOfSubgroup D.cartan.isClosed_fixedSubgroup,
    mem_lieSubalgebraOfSubgroup (isClosed_adjointCentralizer S), ← forall_and]
  rfl

/-! ### The normalizer and the centralizer of `𝔞` in `K` -/

/-- The normalizer `N_K(𝔞) = {k ∈ K | Ad_k 𝔞 = 𝔞}`. -/
def normalizerK : Subgroup G := D.K ⊓ adjointNormalizer D.𝔞

/-- The centralizer `M = Z_K(𝔞) = {k ∈ K | Ad_k X = X for all X ∈ 𝔞}`. -/
def centralizerK : Subgroup G := D.K ⊓ adjointCentralizer (D.𝔞 : Set (LeftInvariantDerivation I G))

variable {D} in
theorem mem_normalizerK {g : G} :
    g ∈ D.normalizerK ↔ g ∈ D.K ∧ ∀ X ∈ D.𝔞, Ad (I := I) g X ∈ D.𝔞 := by
  rw [normalizerK, Subgroup.mem_inf, mem_adjointNormalizer_iff_forall_mem]

variable {D} in
theorem mem_centralizerK {g : G} :
    g ∈ D.centralizerK ↔ g ∈ D.K ∧ ∀ X ∈ D.𝔞, Ad (I := I) g X = X := by
  rw [centralizerK, Subgroup.mem_inf, mem_adjointCentralizer]
  simp only [SetLike.mem_coe]

theorem centralizerK_le_normalizerK : D.centralizerK ≤ D.normalizerK := fun _ hg ↦
  mem_normalizerK.2 ⟨(mem_centralizerK.1 hg).1, fun X hX ↦ by
    rwa [(mem_centralizerK.1 hg).2 X hX]⟩

theorem isCompact_normalizerK : IsCompact (D.normalizerK : Set G) :=
  D.cartan.isCompact_fixedSubgroup.inter_right (isClosed_adjointNormalizer D.𝔞)

theorem isCompact_centralizerK : IsCompact (D.centralizerK : Set G) :=
  D.isCompact_K_inf_adjointCentralizer _

/-- **`N_K(𝔞)` and `Z_K(𝔞)` have the same Lie algebra**, the centralizer of `𝔞` in `𝔨`. -/
theorem lieSubalgebraOfSubgroup_normalizerK :
    lieSubalgebraOfSubgroup (I := I) D.normalizerK =
      lieSubalgebraOfSubgroup (I := I) D.centralizerK := by
  refine le_antisymm (fun Z hZ ↦ ?_) (lieSubalgebraOfSubgroup_mono D.centralizerK_le_normalizerK)
  have hZK := lieSubalgebraOfSubgroup_mono (I := I) inf_le_left hZ
  have hZN := mem_lieSubalgebraOfSubgroup_adjointNormalizer.1
    (lieSubalgebraOfSubgroup_mono (I := I) inf_le_right hZ)
  refine D.mem_lieSubalgebraOfSubgroup_K_inf_adjointCentralizer.2 ⟨hZK, fun X hX ↦ ?_⟩
  -- `ad X` is symmetric and kills `⁅X, Z⁆ ∈ 𝔞`, so it kills `Z`
  let R := D.cartan.reductiveCartanDatum
  have hR : R.toCartanInvolution = D.cartan := D.cartan.toCartanInvolution_reductiveCartanDatum
  have hθ : R.differential X = -X := by
    rw [hR]
    exact LieEquiv.mem_cartanP.1 (D.isMaximalAbelianInP.le_cartanP hX)
  have h : R.innerForm ⁅X, Z⁆ ⁅X, Z⁆ = 0 := by
    rw [R.innerForm_lie_apply, hθ, neg_neg, D.lie_eq_zero hX, map_zero]
    rw [← lie_skew]
    exact neg_mem (hZN X hX)
  rw [← lie_skew, neg_eq_zero]
  by_contra hne
  exact (R.posDef_innerForm _ hne).ne' h

/-! ### The restricted Weyl group -/

/-- The action of `N_K(𝔞)` on `𝔞` by `Ad`. -/
def normalizerKAction : D.normalizerK →* (D.𝔞 ≃ₗ[ℝ] D.𝔞) where
  toFun n := (Ad (I := I) (n : G)).toLinearEquiv.ofSubmodules D.𝔞 D.𝔞
    (mem_adjointNormalizer_iff_map_eq.1 n.property.2)
  map_one' := by ext; simp
  map_mul' m n := by ext; simp

@[simp]
theorem coe_normalizerKAction_apply (n : D.normalizerK) (X : D.𝔞) :
    (D.normalizerKAction n X : LeftInvariantDerivation I G) = Ad (I := I) (n : G) X := (rfl)

/-- The kernel of the action of `N_K(𝔞)` on `𝔞` is `Z_K(𝔞)`. -/
theorem ker_normalizerKAction :
    D.normalizerKAction.ker = D.centralizerK.subgroupOf D.normalizerK := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_centralizerK, LinearEquiv.ext_iff]
  refine ⟨fun h ↦ ⟨n.property.1, fun X hX ↦ congrArg Subtype.val (h ⟨X, hX⟩)⟩,
    fun h X ↦ Subtype.ext (h.2 X X.property)⟩

instance normal_centralizerK_subgroupOf : (D.centralizerK.subgroupOf D.normalizerK).Normal :=
  D.ker_normalizerKAction ▸ inferInstance

/-- **The restricted Weyl group** `W = N_K(𝔞) / Z_K(𝔞)`. -/
abbrev restrictedWeylGroup : Type _ := D.normalizerK ⧸ D.centralizerK.subgroupOf D.normalizerK

/-- The action of the restricted Weyl group on `𝔞`, induced by `Ad`. -/
def restrictedWeylGroupAction : D.restrictedWeylGroup →* (D.𝔞 ≃ₗ[ℝ] D.𝔞) :=
  QuotientGroup.lift _ D.normalizerKAction D.ker_normalizerKAction.ge

@[simp]
theorem restrictedWeylGroupAction_mk (n : D.normalizerK) :
    D.restrictedWeylGroupAction (QuotientGroup.mk n) = D.normalizerKAction n := (rfl)

/-- **The restricted Weyl group acts faithfully on `𝔞`.** -/
theorem restrictedWeylGroupAction_injective : Function.Injective D.restrictedWeylGroupAction := by
  rw [injective_iff_map_eq_one]
  intro w hw
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [restrictedWeylGroupAction_mk, ← MonoidHom.mem_ker, D.ker_normalizerKAction] at hw
  exact (QuotientGroup.eq_one_iff n).2 hw

/-- **The restricted Weyl group is finite.** -/
instance finite_restrictedWeylGroup : Finite D.restrictedWeylGroup :=
  (finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le (I := I)
    D.isCompact_centralizerK.isClosed D.isCompact_normalizerK).2
      D.lieSubalgebraOfSubgroup_normalizerK.le

/-- **The restricted Weyl group permutes the restricted roots.** -/
theorem comp_restrictedWeylGroupAction_mem_restrictedRoots_iff (w : D.restrictedWeylGroup)
    {μ : Dual ℝ D.𝔞} :
    μ ∘ₗ (D.restrictedWeylGroupAction w).toLinearMap ∈ D.𝔞.restrictedRoots ↔
      μ ∈ D.𝔞.restrictedRoots := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  exact Submodule.comp_mem_restrictedRoots_iff (e := Ad (I := I) (n : G)) fun X ↦ by
    rw [restrictedWeylGroupAction_mk, coe_normalizerKAction_apply]

/-! ### Reflections and the chamber -/

-- A subspace of the Lie algebra is finite-dimensional, as the coroots of forms on `𝔞` need.
local instance instFiniteDimensionalLeftInvariantDerivationRestrictedWeylGroup :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

variable {D} in
/-- `𝔞` lies in `𝔭` for every reductive Cartan datum with the Cartan involution of `D`. -/
theorem le_cartanP_of_toCartanInvolution_eq {R : ReductiveCartanDatum I G}
    (hR : R.toCartanInvolution = D.cartan) : D.𝔞 ≤ R.differential.cartanP :=
  hR ▸ D.isMaximalAbelianInP.le_cartanP

/-- **The restricted Weyl group contains the reflections of the restricted roots.** For every
reductive Cartan datum `(θ, B)` with the Cartan involution of `D` and every restricted root `β`,
some element of the restricted Weyl group acts on `𝔞` by the reflection `X ↦ X - β(X) β^∨`, where
`β^∨` is the coroot of `β` for `B`. -/
theorem exists_restrictedWeylGroupAction_eq_reflection {R : ReductiveCartanDatum I G}
    (hR : R.toCartanInvolution = D.cartan) {β : Dual ℝ D.𝔞} (hβ : β ∈ D.𝔞.restrictedRoots) :
    ∃ w, D.restrictedWeylGroupAction w = reflection (LinearMap.BilinForm.apply_coroot
      (hB := (R.posDef_form_restrict (le_cartanP_of_toCartanInvolution_eq hR)).anisotropic)
      (Submodule.mem_restrictedRoots.1 hβ).1) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨k, hk, hact⟩ := R.exists_Ad_eq_reflection (hR ▸ D.isMaximalAbelianInP) hβ
  have hkK := Subgroup.ambientConnectedComponentOfOne_le _ hk.1
  rw [hR] at hkK
  refine ⟨QuotientGroup.mk ⟨k, hkK, hk.2⟩, LinearEquiv.ext fun X ↦ Subtype.ext ?_⟩
  rw [restrictedWeylGroupAction_mk, coe_normalizerKAction_apply]
  exact hact X

/-- **Every orbit of the restricted Weyl group in `𝔞` meets the closed positive chamber.** -/
theorem exists_restrictedWeylGroupAction_mem_chamber (X : D.𝔞) :
    ∃ w, (D.restrictedWeylGroupAction w X : LeftInvariantDerivation I G) ∈ D.chamber := by
  obtain ⟨H₀, -, hpos⟩ := D.exists_regular
  let R := D.cartan.reductiveCartanDatum
  have hR : R.toCartanInvolution = D.cartan := D.cartan.toCartanInvolution_reductiveCartanDatum
  let ρ : Representation ℝ D.restrictedWeylGroup D.𝔞 :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp D.restrictedWeylGroupAction
  -- the closed chamber of `H₀` for the positive roots is the closed positive chamber
  obtain ⟨w, hw⟩ := ρ.exists_apply_mem_closedChamber (B := R.form.restrict D.𝔞)
    (α := fun μ : D.positiveRestrictedRoots ↦ (μ : Dual ℝ D.𝔞))
    (fun Y hY ↦ R.posDef_form_restrict (le_cartanP_of_toCartanInvolution_eq hR) Y hY)
    (fun μ ↦ by
      have hμ := D.positiveRestrictedRoots_subset μ.property
      obtain ⟨w, hw⟩ := D.exists_restrictedWeylGroupAction_eq_reflection hR hμ
      exact ⟨_, _, fun Y hY ↦
        LinearMap.BilinForm.apply_coroot_eq_zero_of_apply_eq_zero R.isSymm_form hY,
        w, congrArg LinearEquiv.toLinearMap hw⟩) H₀ X
  refine ⟨w, D.coe_mem_chamber.2 fun μ hμ ↦ ?_⟩
  have hμ₀ : 0 < μ H₀ := by
    rw [hpos] at hμ
    exact hμ.2
  exact nonneg_of_mul_nonneg_left (TauCeti.mem_closedChamber.1 hw ⟨μ, hμ⟩) hμ₀

/-- **The restricted Weyl group is transitive on the open chambers**: every regular element of `𝔞`
is moved by some element of `W` to a point where all positive restricted roots are positive. -/
theorem exists_forall_pos_restrictedWeylGroupAction {X : D.𝔞}
    (hX : ∀ μ ∈ D.𝔞.restrictedRoots, μ X ≠ 0) :
    ∃ w, ∀ μ ∈ D.positiveRestrictedRoots, 0 < μ (D.restrictedWeylGroupAction w X) := by
  obtain ⟨w, hw⟩ := D.exists_restrictedWeylGroupAction_mem_chamber X
  refine ⟨w, fun μ hμ ↦ (D.coe_mem_chamber.1 hw μ hμ).lt_of_ne' ?_⟩
  exact hX _ ((D.comp_restrictedWeylGroupAction_mem_restrictedRoots_iff w).2
    (D.positiveRestrictedRoots_subset hμ))

end TauCeti.Lie.IwasawaData
