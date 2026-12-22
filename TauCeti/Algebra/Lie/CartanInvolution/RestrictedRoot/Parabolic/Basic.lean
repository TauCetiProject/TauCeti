/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootPairing

/-!
# Standard parabolic subalgebras of a real semisimple Lie algebra

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with fixed subalgebra `𝔨` and
`-1`-eigenspace `𝔭`, let `𝔞` be a maximal abelian subspace of `𝔭`, and let `Σ` be the restricted
roots. Positive systems `Σ⁺` of `Σ` correspond to bases `b` of the indivisible restricted roots
(`LieEquiv.IsCartanInvolution.exists_base_restrictedRootPairing_indivisible_forall_pos_iff`): the
positive roots are the nonnegative integer combinations of the simple roots `Π`, the support of `b`.
For a set `J ⊆ Π` put `Σ_J = Σ ∩ span J`. This file defines

* the standard parabolic subalgebra `𝔮_J = 𝔪 ⊕ 𝔞 ⊕ ⨁_{μ ∈ Σ⁺ ∪ Σ_J} 𝔤_μ`, where `𝔪 ⊕ 𝔞 = 𝔤_0` is the
  centralizer of `𝔞`;
* its nilradical `𝔫_J = ⨁_{μ ∈ Σ⁺ ∖ Σ_J} 𝔤_μ`;
* the split component `𝔞_J = {H ∈ 𝔞 | α(H) = 0 for α ∈ J}`;
* the standard Levi subalgebra `𝔩_J`, the centralizer of `𝔞_J` in `𝔤₀`.

So `J` lists the simple roots whose negatives are roots of `𝔩_J`: `𝔮_∅` is the minimal parabolic
subalgebra and `𝔮_Π = 𝔤₀`.

The proofs go through the *dynamical description*. The simple roots form a basis of `𝔞*`, so some
`X ∈ 𝔞` in the closed positive chamber is annihilated by exactly the simple roots in `J`. For each
such `X`, a restricted root is nonnegative, zero or positive at `X` exactly when it is a root of
`𝔮_J`, `𝔩_J` or `𝔫_J`, so `𝔮_J` is the sum of the eigenspaces of `ad X` with nonnegative eigenvalue,
`𝔩_J` is the kernel of `ad X` and `𝔫_J` is the sum of the eigenspaces with positive eigenvalue. The
bracket adds eigenvalues, so `𝔮_J` is a subalgebra and `𝔫_J` an ideal of it, and `θ X = -X`, so
`𝔮_J ∩ θ 𝔮_J = 𝔩_J`.

## Main definitions

* `LieEquiv.IsCartanInvolution.standardParabolic`: `𝔮_J`, as a Lie subalgebra.
* `LieEquiv.IsCartanInvolution.standardNilradical`: `𝔫_J`, as a submodule of `𝔤₀`;
  `LieEquiv.IsCartanInvolution.standardNilradicalIdeal` is `𝔫_J` as an ideal of `𝔮_J`.
* `LieEquiv.IsCartanInvolution.splitComponent`: `𝔞_J`.
* `LieEquiv.IsCartanInvolution.standardLevi`: `𝔩_J`, as a Lie subalgebra.

## Main results

* `LieEquiv.IsCartanInvolution.toSubmodule_standardParabolic_eq_nonnegEigenspaces`: **the dynamical
  description**. If `X` lies in the closed positive chamber and `J = {α ∈ Π | α(X) = 0}`, then `𝔮_J`
  is the sum of the eigenspaces of `ad X` with nonnegative eigenvalue, equivalently
  (`LieEquiv.IsCartanInvolution.toSubmodule_standardParabolic_eq_iSup`) of the restricted root
  spaces of the roots nonnegative at `X`.
  `LieEquiv.IsCartanInvolution.toSubmodule_standardLevi_eq_ker_ad` and
  `LieEquiv.IsCartanInvolution.standardNilradical_eq_positiveRestrictedRootSpace` are the forms for
  `𝔩_J` and `𝔫_J`.
* `LieEquiv.IsCartanInvolution.standardLevi_sup_standardNilradical`,
  `LieEquiv.IsCartanInvolution.disjoint_standardLevi_standardNilradical`: `𝔮_J = 𝔩_J ⊕ 𝔫_J`.
* `LieEquiv.IsCartanInvolution.lie_mem_standardNilradical`: `𝔫_J` is an ideal of `𝔮_J`.
* `LieEquiv.IsCartanInvolution.standardParabolic_inf_map_standardParabolic`: `𝔩_J = 𝔮_J ∩ θ 𝔮_J`.
* `LieEquiv.IsCartanInvolution.toSubmodule_standardLevi_eq_sup`: `𝔩_J = 𝔤_0 ⊕ ⨁_{μ ∈ Σ_J} 𝔤_μ`.
* `LieEquiv.IsCartanInvolution.standardParabolic_le_standardParabolic_iff`: `𝔮_J ⊆ 𝔮_{J'}` exactly
  when `J ⊆ J'`.
* `LieEquiv.IsCartanInvolution.toSubmodule_standardParabolic_empty`: `𝔮_∅ = 𝔤_0 ⊕ 𝔫`, with `𝔫` the
  positive restricted root space of the positive system.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra Module Set

namespace LieEquiv.IsCartanInvolution

open Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}
  (b : (hθ.restrictedRootPairing h𝔞).indivisible.Base) (J : Set b.support)

/-! ### Definitions -/

/-- The real span of a set `J` of simple restricted roots. The restricted roots in it are the roots
`Σ_J = Σ ∩ span J` of the standard Levi subalgebra `𝔩_J`. -/
noncomputable def simpleRootSpan : Submodule ℝ (Dual ℝ 𝔞) :=
  span ℝ ((fun j : b.support ↦ (hθ.restrictedRootPairing h𝔞).indivisible.root j) '' J)

/-- The restricted roots of the standard parabolic subalgebra `𝔮_J`: the positive ones, and those in
the span of `J`. -/
def standardParabolicRoots : Set (Dual ℝ 𝔞) :=
  {μ ∈ 𝔞.restrictedRoots |
    μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) ∨
      μ ∈ simpleRootSpan b J}

/-- The restricted roots of the nilradical `𝔫_J` of the standard parabolic subalgebra `𝔮_J`: the
positive ones outside the span of `J`. -/
def standardNilradicalRoots : Set (Dual ℝ 𝔞) :=
  {μ ∈ 𝔞.restrictedRoots |
    μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) ∧
      μ ∉ simpleRootSpan b J}

variable {b J} {μ : Dual ℝ 𝔞} {X : 𝔞}

theorem simpleRootSpan_def : simpleRootSpan b J =
    span ℝ ((fun j : b.support ↦ (hθ.restrictedRootPairing h𝔞).indivisible.root j) '' J) :=
  (rfl)

theorem root_mem_simpleRootSpan {j : b.support} (hj : j ∈ J) :
    (hθ.restrictedRootPairing h𝔞).indivisible.root j ∈ simpleRootSpan b J :=
  subset_span ⟨j, hj, rfl⟩

/-- A simple restricted root lies in the span of `J` only if it lies in `J`. -/
theorem root_mem_simpleRootSpan_iff {j : b.support} :
    (hθ.restrictedRootPairing h𝔞).indivisible.root j ∈ simpleRootSpan b J ↔ j ∈ J :=
  ⟨not_imp_not.mp fun hj ↦ b.linearIndepOn_root.linearIndependent.notMem_span_image hj,
    root_mem_simpleRootSpan⟩

@[simp]
theorem mem_standardParabolicRoots : μ ∈ standardParabolicRoots b J ↔ μ ∈ 𝔞.restrictedRoots ∧
    (μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) ∨
      μ ∈ simpleRootSpan b J) :=
  Iff.rfl

@[simp]
theorem mem_standardNilradicalRoots : μ ∈ standardNilradicalRoots b J ↔ μ ∈ 𝔞.restrictedRoots ∧
    μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) ∧
      μ ∉ simpleRootSpan b J :=
  Iff.rfl

/-! ### Elements of the closed positive chamber -/

variable (b J) in
/-- For every set `J` of simple restricted roots, some element of the closed positive chamber is
annihilated by exactly the simple roots of `J`. -/
theorem exists_forall_root_apply_nonneg_and_eq_zero_iff : ∃ X : 𝔞, ∀ j : b.support,
    0 ≤ (hθ.restrictedRootPairing h𝔞).indivisible.root j X ∧
      ((hθ.restrictedRootPairing h𝔞).indivisible.root j X = 0 ↔ j ∈ J) := by
  classical
  have := hθ.finiteDimensional
  have : Finite 𝔞.restrictedRoots := (hθ.finite_restrictedRoots 𝔞).to_subtype
  let f : Dual ℝ (Dual ℝ 𝔞) := b.toWeightBasis.constr ℝ fun j ↦ if j ∈ J then 0 else 1
  refine ⟨(evalEquiv ℝ 𝔞).symm f, fun j ↦ ?_⟩
  have h : (hθ.restrictedRootPairing h𝔞).indivisible.root j ((evalEquiv ℝ 𝔞).symm f) =
      if j ∈ J then 0 else 1 := by
    rw [apply_evalEquiv_symm_apply, ← b.toWeightBasis_apply, Basis.constr_basis]
  rw [h]
  split_ifs with hj <;> simp [hj]

/-- A functional in the span of `J` vanishes on every element of `𝔞` annihilated by `J`. -/
theorem apply_eq_zero_of_mem_simpleRootSpan (hμ : μ ∈ simpleRootSpan b J)
    (hX : ∀ j ∈ J, (hθ.restrictedRootPairing h𝔞).indivisible.root j X = 0) : μ X = 0 := by
  have h : simpleRootSpan b J ≤ LinearMap.ker (Dual.eval ℝ 𝔞 X) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hX j hj
  exact h hμ

/-- On an element `X` of the closed positive chamber, a nonnegative integer combination of simple
restricted roots is nonnegative, and it vanishes only if it lies in the span of the simple roots
annihilating `X`. -/
private theorem apply_nonneg_and_mem_simpleRootSpan_of_mem_closure
    (hX : ∀ j : b.support, 0 ≤ (hθ.restrictedRootPairing h𝔞).indivisible.root j X)
    (hJ : ∀ j : b.support, (hθ.restrictedRootPairing h𝔞).indivisible.root j X = 0 → j ∈ J)
    (hμ : μ ∈ AddSubmonoid.closure
      ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support)) :
    0 ≤ μ X ∧ (μ X = 0 → μ ∈ simpleRootSpan b J) := by
  induction hμ using AddSubmonoid.closure_induction with
  | mem μ h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨hX ⟨j, hj⟩, fun h ↦ root_mem_simpleRootSpan (hJ ⟨j, hj⟩ h)⟩
  | zero => exact ⟨le_rfl, fun _ ↦ zero_mem _⟩
  | add μ ν _ _ hμ hν =>
    rw [LinearMap.add_apply]
    refine ⟨add_nonneg hμ.1 hν.1, fun h ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg_left hμ.1 hν.1).mp h
    exact add_mem (hμ.2 h₁) (hν.2 h₂)

/-- The restricted root spaces of a maximal abelian subspace `𝔞` of `𝔭` span `𝔤₀`. -/
private theorem iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP
    (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ :=
  hθ.iSup_restrictedRootSpace_eq_top h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy

/-- If a predicate `p` holds on a restricted root exactly when it lies in `S ⊆ Σ`, the sum of the
restricted root spaces `𝔤_μ` with `p μ` is the sum over `S`, plus `𝔤_0` when `p 0`. -/
private theorem iSup₂_restrictedRootSpace_eq_sup {p : Dual ℝ 𝔞 → Prop} {S : Set (Dual ℝ 𝔞)}
    (hS : S ⊆ 𝔞.restrictedRoots) (hp : ∀ μ ∈ 𝔞.restrictedRoots, p μ ↔ μ ∈ S) :
    ⨆ (μ : Dual ℝ 𝔞) (_ : p μ), 𝔞.restrictedRootSpace μ =
      (⨆ _ : p 0, 𝔞.restrictedRootSpace 0) ⊔ ⨆ μ ∈ S, 𝔞.restrictedRootSpace μ :=
  le_antisymm (iSup₂_restrictedRootSpace_le (fun h ↦ le_sup_of_le_left (le_iSup_of_le h le_rfl))
      fun μ hμ h ↦ le_sup_of_le_right (le_iSup₂_of_le μ ((hp μ hμ).mp h) le_rfl))
    (sup_le (iSup_le fun h ↦ le_iSup₂_of_le 0 h le_rfl)
      (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ ((hp μ (hS hμ)).mpr hμ) le_rfl))

section Chamber

variable (hX : ∀ j : b.support, 0 ≤ (hθ.restrictedRootPairing h𝔞).indivisible.root j X)
  (hJ : ∀ j : b.support, (hθ.restrictedRootPairing h𝔞).indivisible.root j X = 0 ↔ j ∈ J)
include hX hJ

/-- For `X` in the closed positive chamber, annihilated by exactly the simple roots of `J`, the
restricted roots vanishing at `X` are those in the span of `J`. -/
theorem apply_eq_zero_iff_mem_simpleRootSpan (hμ : μ ∈ 𝔞.restrictedRoots) :
    μ X = 0 ↔ μ ∈ simpleRootSpan b J := by
  refine ⟨fun h ↦ ?_, fun h ↦ apply_eq_zero_of_mem_simpleRootSpan h fun j hj ↦ (hJ j).mpr hj⟩
  rcases mem_or_neg_mem_closure_simpleRoots b hμ with hpos | hneg
  · exact (apply_nonneg_and_mem_simpleRootSpan_of_mem_closure hX (fun j ↦ (hJ j).mp) hpos).2 h
  · exact neg_mem_iff.mp <|
      (apply_nonneg_and_mem_simpleRootSpan_of_mem_closure hX (fun j ↦ (hJ j).mp) hneg).2 (by simpa)

/-- For `X` in the closed positive chamber, annihilated by exactly the simple roots of `J`, the
restricted roots nonnegative at `X` are the roots of `𝔮_J`. -/
theorem apply_nonneg_iff_mem_standardParabolicRoots (hμ : μ ∈ 𝔞.restrictedRoots) :
    0 ≤ μ X ↔ μ ∈ standardParabolicRoots b J := by
  have h0 := apply_eq_zero_iff_mem_simpleRootSpan hX hJ hμ
  rw [mem_standardParabolicRoots, and_iff_right hμ, ← h0]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim
    (fun h ↦ (apply_nonneg_and_mem_simpleRootSpan_of_mem_closure hX (fun j ↦ (hJ j).mp) h).1)
    fun h ↦ h.ge⟩
  refine (mem_or_neg_mem_closure_simpleRoots b hμ).imp id fun hneg ↦ le_antisymm ?_ h
  simpa using (apply_nonneg_and_mem_simpleRootSpan_of_mem_closure hX (fun j ↦ (hJ j).mp) hneg).1

/-- For `X` in the closed positive chamber, annihilated by exactly the simple roots of `J`, the
restricted roots positive at `X` are the roots of `𝔫_J`. -/
theorem apply_pos_iff_mem_standardNilradicalRoots (hμ : μ ∈ 𝔞.restrictedRoots) :
    0 < μ X ↔ μ ∈ standardNilradicalRoots b J := by
  rw [lt_iff_le_and_ne, ne_comm, apply_nonneg_iff_mem_standardParabolicRoots hX hJ hμ, Ne,
    apply_eq_zero_iff_mem_simpleRootSpan hX hJ hμ, mem_standardParabolicRoots,
    mem_standardNilradicalRoots]
  tauto

/-- The sum `𝔤_0 + ∑ 𝔤_μ` over the roots `μ` of `𝔮_J` is the sum of the eigenspaces of `ad X` with
nonnegative eigenvalue. -/
private theorem nonnegEigenspaces_ad_eq_sup : (ad ℝ L (X : L)).nonnegEigenspaces =
    𝔞.restrictedRootSpace 0 ⊔ ⨆ μ ∈ standardParabolicRoots b J, 𝔞.restrictedRootSpace μ := by
  rw [nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace
      (iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP hθ h𝔞),
    iSup₂_restrictedRootSpace_eq_sup (S := standardParabolicRoots b J) (fun _ h ↦ h.1) fun μ hμ ↦
      apply_nonneg_iff_mem_standardParabolicRoots hX hJ hμ,
    iSup_pos (LinearMap.zero_apply X).ge]

end Chamber

/-! ### The standard parabolic subalgebra and its nilradical -/

variable (b J) in
/-- **The standard parabolic subalgebra** `𝔮_J = 𝔤_0 ⊕ ⨁_{μ ∈ Σ⁺ ∪ Σ_J} 𝔤_μ` of a set `J` of simple
restricted roots, where `𝔤_0 = 𝔪 ⊕ 𝔞` is the centralizer of `𝔞` and `Σ_J = Σ ∩ span J`. -/
noncomputable def standardParabolic : LieSubalgebra ℝ L where
  toSubmodule :=
    𝔞.restrictedRootSpace 0 ⊔ ⨆ μ ∈ standardParabolicRoots b J, 𝔞.restrictedRootSpace μ
  lie_mem' {x y} hx hy := by
    obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
    have h := nonnegEigenspaces_ad_eq_sup (fun j ↦ (hX j).1) fun j ↦ (hX j).2
    rw [Submodule.mem_carrier, SetLike.mem_coe, ← h] at hx hy ⊢
    exact lie_mem_nonnegEigenspaces_ad hx hy

/-- The standard parabolic subalgebra is `𝔤_0 ⊕ ⨁_{μ ∈ Σ⁺ ∪ Σ_J} 𝔤_μ`. -/
theorem toSubmodule_standardParabolic : (standardParabolic b J).toSubmodule =
    𝔞.restrictedRootSpace 0 ⊔ ⨆ μ ∈ standardParabolicRoots b J, 𝔞.restrictedRootSpace μ :=
  (rfl)

/-- **`𝔮_J = 𝔪 ⊕ 𝔞 ⊕ ⨁_{μ ∈ Σ⁺ ∪ Σ_J} 𝔤_μ`**, with `𝔪` the centralizer of `𝔞` in `𝔨`. -/
theorem toSubmodule_standardParabolic_eq_sup : (standardParabolic b J).toSubmodule =
    𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞 ⊔
      ⨆ μ ∈ standardParabolicRoots b J, 𝔞.restrictedRootSpace μ := by
  rw [← h𝔞.restrictedRootSpace_zero_eq_sup two_ne_zero.isUnit hθ.involutive,
    toSubmodule_standardParabolic]

variable (b J) in
/-- The nilradical `𝔫_J = ⨁_{μ ∈ Σ⁺ ∖ Σ_J} 𝔤_μ` of the standard parabolic subalgebra `𝔮_J`, as a
submodule of the ambient Lie algebra. It is an ideal of `𝔮_J`
(`LieEquiv.IsCartanInvolution.lie_mem_standardNilradical`). -/
noncomputable def standardNilradical : Submodule ℝ L :=
  ⨆ μ ∈ standardNilradicalRoots b J, 𝔞.restrictedRootSpace μ

theorem standardNilradical_def :
    standardNilradical b J = ⨆ μ ∈ standardNilradicalRoots b J, 𝔞.restrictedRootSpace μ :=
  (rfl)

theorem standardNilradical_le_standardParabolic :
    standardNilradical b J ≤ (standardParabolic b J).toSubmodule := by
  rw [toSubmodule_standardParabolic]
  exact le_sup_of_le_right (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ ⟨hμ.1, .inl hμ.2.1⟩ le_rfl)

/-! ### The standard Levi subalgebra -/

variable (b J) in
/-- The split component `𝔞_J = {H ∈ 𝔞 | α(H) = 0 for α ∈ J}` of the standard parabolic subalgebra
`𝔮_J`. -/
noncomputable def splitComponent : Submodule ℝ L :=
  (simpleRootSpan b J).dualCoannihilator.map 𝔞.subtype

theorem splitComponent_def :
    splitComponent b J = (simpleRootSpan b J).dualCoannihilator.map 𝔞.subtype :=
  (rfl)

theorem splitComponent_le : splitComponent b J ≤ 𝔞 :=
  map_subtype_le _ _

/-- An element of `𝔞` lies in `𝔞_J` exactly when every simple root of `J` vanishes on it. -/
@[simp]
theorem coe_mem_splitComponent_iff : (X : L) ∈ splitComponent b J ↔
    ∀ j ∈ J, (hθ.restrictedRootPairing h𝔞).indivisible.root j X = 0 := by
  have h : (X : L) ∈ splitComponent b J ↔ X ∈ (simpleRootSpan b J).dualCoannihilator :=
    ⟨fun ⟨_, hY, h⟩ ↦ Subtype.ext h ▸ hY, fun h ↦ ⟨X, h, rfl⟩⟩
  rw [h, mem_dualCoannihilator]
  exact ⟨fun h j hj ↦ h _ (root_mem_simpleRootSpan hj),
    fun h μ hμ ↦ apply_eq_zero_of_mem_simpleRootSpan hμ h⟩

/-- `𝔞_J` consists of the elements of `𝔞` on which every simple root of `J` vanishes. -/
theorem mem_splitComponent_iff {x : L} : x ∈ splitComponent b J ↔
    ∃ h : x ∈ 𝔞, ∀ j ∈ J, (hθ.restrictedRootPairing h𝔞).indivisible.root j ⟨x, h⟩ = 0 :=
  ⟨fun hx ↦ ⟨splitComponent_le hx, (coe_mem_splitComponent_iff (X := ⟨x, _⟩)).mp hx⟩,
    fun ⟨h, hx⟩ ↦ (coe_mem_splitComponent_iff (X := ⟨x, h⟩)).mpr hx⟩

variable (b J) in
/-- **The standard Levi subalgebra** `𝔩_J`, the centralizer in `𝔤₀` of the split component `𝔞_J`. -/
noncomputable def standardLevi : LieSubalgebra ℝ L where
  toSubmodule := (splitComponent b J).restrictedRootSpace 0
  lie_mem' hx hy := by simpa using lie_mem_restrictedRootSpace hx hy

theorem toSubmodule_standardLevi :
    (standardLevi b J).toSubmodule = (splitComponent b J).restrictedRootSpace 0 :=
  (rfl)

/-- `𝔩_J` is the centralizer of `𝔞_J`. -/
theorem mem_standardLevi_iff {x : L} :
    x ∈ standardLevi b J ↔ ∀ H ∈ splitComponent b J, ⁅H, x⁆ = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_standardLevi, mem_restrictedRootSpace_zero,
    Subtype.forall]

/-! ### The dynamical description -/

section Chamber

variable (hX : ∀ j : b.support, 0 ≤ (hθ.restrictedRootPairing h𝔞).indivisible.root j X)
  (hJ : ∀ j : b.support, (hθ.restrictedRootPairing h𝔞).indivisible.root j X = 0 ↔ j ∈ J)
include hX hJ

/-- **The dynamical description of the standard parabolic subalgebra.** For `X` in the closed
positive chamber, annihilated by exactly the simple roots of `J`, `𝔮_J` is the sum of the
eigenspaces of `ad X` with nonnegative eigenvalue. -/
theorem toSubmodule_standardParabolic_eq_nonnegEigenspaces :
    (standardParabolic b J).toSubmodule = (ad ℝ L (X : L)).nonnegEigenspaces := by
  rw [toSubmodule_standardParabolic, nonnegEigenspaces_ad_eq_sup hX hJ]

/-- For `X` in the closed positive chamber, annihilated by exactly the simple roots of `J`, `𝔮_J` is
the sum of the restricted root spaces of the roots nonnegative at `X`. -/
theorem toSubmodule_standardParabolic_eq_iSup : (standardParabolic b J).toSubmodule =
    ⨆ (μ : Dual ℝ 𝔞) (_ : 0 ≤ μ X), 𝔞.restrictedRootSpace μ := by
  rw [toSubmodule_standardParabolic_eq_nonnegEigenspaces hX hJ,
    nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace
      (iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP hθ h𝔞)]

/-- For `X` in the closed positive chamber, annihilated by exactly the simple roots of `J`, `𝔫_J` is
the sum of the restricted root spaces of the roots positive at `X`. -/
theorem standardNilradical_eq_positiveRestrictedRootSpace :
    standardNilradical b J = 𝔞.positiveRestrictedRootSpace X := by
  rw [positiveRestrictedRootSpace_eq_iSup,
    iSup₂_restrictedRootSpace_eq_sup (S := standardNilradicalRoots b J) (fun _ h ↦ h.1)
      fun μ hμ ↦ apply_pos_iff_mem_standardNilradicalRoots hX hJ hμ,
    iSup_neg (LinearMap.zero_apply X).not_gt, bot_sup_eq, standardNilradical_def]

/-- For `X` in the closed positive chamber, annihilated by exactly the simple roots of `J`, `𝔩_J` is
the centralizer of `X`. -/
theorem toSubmodule_standardLevi_eq_ker_ad :
    (standardLevi b J).toSubmodule = LinearMap.ker (ad ℝ L (X : L)) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · exact LinearMap.mem_ker.mpr (mem_standardLevi_iff.mp hx X
      (coe_mem_splitComponent_iff.mpr fun j hj ↦ (hJ j).mpr hj))
  rw [ker_ad_eq_iSup_restrictedRootSpace
    (iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP hθ h𝔞)]
  refine iSup₂_restrictedRootSpace_le (fun _ x hx ↦ mem_standardLevi_iff.mpr fun H hH ↦
      mem_restrictedRootSpace_zero.mp hx ⟨H, splitComponent_le hH⟩)
    fun μ hμR hμ x hx ↦ mem_standardLevi_iff.mpr fun H hH ↦ ?_
  obtain ⟨hH𝔞, hHJ⟩ := mem_splitComponent_iff.mp hH
  rw [mem_restrictedRootSpace.mp hx ⟨H, hH𝔞⟩, apply_eq_zero_of_mem_simpleRootSpan
    ((apply_eq_zero_iff_mem_simpleRootSpan hX hJ hμR).mp hμ) hHJ, zero_smul]

end Chamber

/-! ### The Levi decomposition -/

/-- **`𝔩_J = 𝔤_0 ⊕ ⨁_{μ ∈ Σ_J} 𝔤_μ`**: the centralizer of `𝔞_J` is spanned by the centralizer `𝔤_0`
of `𝔞` and the restricted root spaces of the roots in the span of `J`. -/
theorem toSubmodule_standardLevi_eq_sup : (standardLevi b J).toSubmodule =
    𝔞.restrictedRootSpace 0 ⊔
      ⨆ μ ∈ 𝔞.restrictedRoots ∩ simpleRootSpan b J, 𝔞.restrictedRootSpace μ := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  rw [toSubmodule_standardLevi_eq_ker_ad (fun j ↦ (hX j).1) fun j ↦ (hX j).2,
    ker_ad_eq_iSup_restrictedRootSpace
      (iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP hθ h𝔞),
    iSup₂_restrictedRootSpace_eq_sup inter_subset_left fun μ hμ ↦
      (apply_eq_zero_iff_mem_simpleRootSpan (fun j ↦ (hX j).1) (fun j ↦ (hX j).2) hμ).trans
        (and_iff_right hμ).symm,
    iSup_pos (LinearMap.zero_apply X)]

variable (b J) in
/-- **`𝔮_J = 𝔩_J + 𝔫_J`.** The sum is direct by
`LieEquiv.IsCartanInvolution.disjoint_standardLevi_standardNilradical`. -/
theorem standardLevi_sup_standardNilradical :
    (standardLevi b J).toSubmodule ⊔ standardNilradical b J =
      (standardParabolic b J).toSubmodule := by
  rw [toSubmodule_standardLevi_eq_sup, toSubmodule_standardParabolic, standardNilradical_def,
    sup_assoc]
  congr 1
  refine le_antisymm (sup_le (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ ⟨hμ.1, .inr hμ.2⟩ le_rfl)
    (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ ⟨hμ.1, .inl hμ.2.1⟩ le_rfl)) (iSup₂_le fun μ hμ ↦ ?_)
  by_cases h : μ ∈ simpleRootSpan b J
  · exact le_sup_of_le_left (le_iSup₂_of_le μ ⟨hμ.1, h⟩ le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le μ ⟨hμ.1, hμ.2.resolve_right h, h⟩ le_rfl)

variable (b J) in
/-- **`𝔩_J ∩ 𝔫_J = 0`.** -/
theorem disjoint_standardLevi_standardNilradical :
    Disjoint (standardLevi b J).toSubmodule (standardNilradical b J) := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  rw [toSubmodule_standardLevi_eq_ker_ad (fun j ↦ (hX j).1) fun j ↦ (hX j).2,
    standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (hX j).1) fun j ↦ (hX j).2,
    ← End.eigenspace_zero]
  refine ((ad ℝ L (X : L)).eigenspaces_iSupIndep.disjoint_biSup (x := 0) (y := Ioi 0)
    (by simp)).mono_right ?_
  exact positiveRestrictedRootSpace_le_iff.mpr fun μ hμ ↦
    (restrictedRootSpace_le_eigenspace_ad X μ).trans
      (le_biSup (fun c ↦ (ad ℝ L (X : L)).eigenspace c) (mem_Ioi.mpr hμ))

theorem standardLevi_le_standardParabolic : standardLevi b J ≤ standardParabolic b J :=
  LieSubalgebra.toSubmodule_le_toSubmodule _ _ |>.mp
    (le_sup_left.trans (standardLevi_sup_standardNilradical b J).le)

/-- **`𝔫_J` is an ideal of `𝔮_J`**: `[𝔮_J, 𝔫_J] ⊆ 𝔫_J`. -/
theorem lie_mem_standardNilradical {x y : L} (hx : x ∈ standardParabolic b J)
    (hy : y ∈ standardNilradical b J) : ⁅x, y⁆ ∈ standardNilradical b J := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  rw [← LieSubalgebra.mem_toSubmodule,
    toSubmodule_standardParabolic_eq_iSup (fun j ↦ (hX j).1) fun j ↦ (hX j).2] at hx
  rw [standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (hX j).1) fun j ↦ (hX j).2]
    at hy ⊢
  have h : ⨆ (μ : Dual ℝ 𝔞) (_ : 0 ≤ μ X), 𝔞.restrictedRootSpace μ ≤
      (𝔞.positiveRestrictedRootSpace X).comap (ad ℝ L y) := iSup₂_le fun μ hμ z hz ↦ by
    rw [mem_comap, ad_apply, ← lie_skew, neg_mem_iff]
    exact lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace hμ hz hy
  rw [← lie_skew, neg_mem_iff]
  exact h hx

variable (b J) in
/-- The nilradical `𝔫_J` as an ideal of the standard parabolic subalgebra `𝔮_J`. -/
noncomputable def standardNilradicalIdeal : LieIdeal ℝ (standardParabolic b J) where
  toSubmodule := (standardNilradical b J).comap (standardParabolic b J).toSubmodule.subtype
  lie_mem {x _} hy := lie_mem_standardNilradical x.property hy

@[simp]
theorem mem_standardNilradicalIdeal {x : standardParabolic b J} :
    x ∈ standardNilradicalIdeal b J ↔ (x : L) ∈ standardNilradical b J :=
  Iff.rfl

/-! ### The Levi subalgebra and the Cartan involution -/

/-- `𝔩_J` is stable under `θ`. -/
@[simp]
theorem apply_mem_standardLevi_iff {x : L} :
    θ x ∈ standardLevi b J ↔ x ∈ standardLevi b J := by
  have key {x : L} (hx : x ∈ standardLevi b J) : θ x ∈ standardLevi b J := by
    rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_standardLevi] at hx ⊢
    simpa using apply_mem_restrictedRootSpace_neg (splitComponent_le.trans h𝔞.le_cartanP) hx
  exact ⟨fun h ↦ hθ.involutive x ▸ key h, key⟩

variable (b J) in
/-- **`𝔩_J = 𝔮_J ∩ θ 𝔮_J`.** -/
theorem standardParabolic_inf_map_standardParabolic :
    standardParabolic b J ⊓ (standardParabolic b J).map θ.toLieHom = standardLevi b J := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  have hspan := iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP hθ h𝔞
  have hneg : (-ad ℝ L (X : L)).nonnegEigenspaces =
      (ad ℝ L (X : L)).nonnegEigenspaces.map (θ : L →ₗ[ℝ] L) := by
    have had : -ad ℝ L (X : L) = ad ℝ L ((-X : 𝔞) : L) := by simp
    rw [had, nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace hspan,
      nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace hspan,
      map_iSup_nonneg_restrictedRootSpace h𝔞.le_cartanP]
    simp only [map_neg, neg_nonneg]
  have hθ' : θ.toLieHom.toLinearMap = θ.toLinearEquiv.toLinearMap := LinearMap.ext fun _ ↦ by simp
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.inf_toSubmodule,
    LieSubalgebra.map_toSubmodule, hθ',
    toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2,
    ← hneg, End.nonnegEigenspaces_inf_nonnegEigenspaces_neg,
    toSubmodule_standardLevi_eq_ker_ad (fun j ↦ (hX j).1) fun j ↦ (hX j).2]

/-! ### Dependence on the set of simple roots -/

/-- A restricted root space `𝔤_μ`, `μ ∈ Σ`, lies in `𝔮_J` exactly when `μ` is positive or lies in
the span of `J`. -/
theorem restrictedRootSpace_le_standardParabolic_iff (hμ : μ ∈ 𝔞.restrictedRoots) :
    𝔞.restrictedRootSpace μ ≤ (standardParabolic b J).toSubmodule ↔
      μ ∈ standardParabolicRoots b J := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
    rw [toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2]
      at h
    rw [← apply_nonneg_iff_mem_standardParabolicRoots (fun j ↦ (hX j).1) (fun j ↦ (hX j).2) hμ]
    -- Otherwise `𝔤_μ` lies in an eigenspace of `ad X` of negative eigenvalue.
    by_contra hneg
    refine (mem_restrictedRoots.mp hμ).2 (disjoint_self.mp ?_)
    refine ((ad ℝ L (X : L)).eigenspaces_iSupIndep.disjoint_biSup (x := μ X) (y := Ici 0)
      (by simpa using hneg)).mono (restrictedRootSpace_le_eigenspace_ad X μ) (h.trans ?_)
    exact End.nonnegEigenspaces_le_iff.mpr fun c hc ↦
      le_biSup (fun c ↦ (ad ℝ L (X : L)).eigenspace c) (mem_Ici.mpr hc)
  · rw [toSubmodule_standardParabolic]
    exact le_sup_of_le_right (le_iSup₂_of_le μ h le_rfl)

/-- **`J ↦ 𝔮_J` is an order embedding**: `𝔮_J ≤ 𝔮_{J'}` exactly when `J ⊆ J'`. -/
@[simp]
theorem standardParabolic_le_standardParabolic_iff {J' : Set b.support} :
    standardParabolic b J ≤ standardParabolic b J' ↔ J ⊆ J' := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · -- `𝔤_{-α} ⊆ 𝔮_J ⊆ 𝔮_{J'}` for the simple root `α` indexed by `j`, and `-α` is not positive.
    set α := (hθ.restrictedRootPairing h𝔞).indivisible.root j with hα
    have hαR : -α ∈ 𝔞.restrictedRoots :=
      (neg_mem_restrictedRoots_iff h𝔞.le_cartanP).mpr (by simp [hα])
    have hle := (restrictedRootSpace_le_standardParabolic_iff (b := b) (J := J) hαR).mpr
      ⟨hαR, .inr (neg_mem (root_mem_simpleRootSpan hj))⟩
    have hmem := (restrictedRootSpace_le_standardParabolic_iff (b := b) (J := J') hαR).mp
      (hle.trans h)
    obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J'
    have h0 := (apply_nonneg_iff_mem_standardParabolicRoots (fun j ↦ (hX j).1)
      (fun j ↦ (hX j).2) hαR).mpr hmem
    rw [LinearMap.neg_apply, neg_nonneg] at h0
    exact (hX j).2.mp (le_antisymm h0 (hX j).1)
  · rw [← LieSubalgebra.toSubmodule_le_toSubmodule, toSubmodule_standardParabolic,
      toSubmodule_standardParabolic]
    exact sup_le_sup_left (biSup_mono fun μ hμ ↦
      ⟨hμ.1, hμ.2.imp_right fun h' ↦ span_mono (image_mono h) h'⟩) _

variable (b) in
/-- Distinct sets of simple restricted roots have distinct standard parabolic subalgebras. -/
theorem standardParabolic_injective : Function.Injective (standardParabolic b) := fun _ _ h ↦
  Subset.antisymm (standardParabolic_le_standardParabolic_iff.mp h.le)
    (standardParabolic_le_standardParabolic_iff.mp h.ge)

variable (b) in
/-- **The minimal parabolic subalgebra** `𝔮_∅ = 𝔤_0 ⊕ 𝔫`: if `b` is the base of the positive system
`{λ ∈ Σ | λ(H₀) > 0}` of `H₀ ∈ 𝔞`, then `𝔮_∅` is the sum of the centralizer `𝔤_0 = 𝔪 ⊕ 𝔞` of `𝔞` and
the positive restricted root space of `H₀`. -/
theorem toSubmodule_standardParabolic_empty {H₀ : 𝔞} (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, 0 < μ H₀ ↔
      μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support)) :
    (standardParabolic b ∅).toSubmodule =
      𝔞.restrictedRootSpace 0 ⊔ 𝔞.positiveRestrictedRootSpace H₀ := by
  have hX (j : b.support) : 0 < (hθ.restrictedRootPairing h𝔞).indivisible.root j H₀ :=
    (hH₀ _ (by simp)).mpr (AddSubmonoid.subset_closure ⟨j, j.property, rfl⟩)
  have hJ (j : b.support) :
      (hθ.restrictedRootPairing h𝔞).indivisible.root j H₀ = 0 ↔ j ∈ (∅ : Set b.support) := by
    simpa using (hX j).ne'
  have hspan : simpleRootSpan b ∅ = ⊥ := by rw [simpleRootSpan_def, image_empty, span_empty]
  rw [← standardLevi_sup_standardNilradical, toSubmodule_standardLevi_eq_sup, hspan,
    standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (hX j).le) hJ]
  congr 1
  refine sup_eq_left.mpr (iSup₂_le fun μ hμ ↦ ?_)
  rw [(mem_bot ℝ).mp hμ.2]

variable (b) in
/-- **`𝔮_Π = 𝔤₀`** for the set `Π` of all simple restricted roots. -/
@[simp]
theorem standardParabolic_univ : standardParabolic b univ = ⊤ := by
  have h := toSubmodule_standardParabolic_eq_nonnegEigenspaces (b := b) (J := univ) (X := 0)
    (by simp) (by simp)
  rw [← LieSubalgebra.toSubmodule_inj, h, LieSubalgebra.top_toSubmodule, eq_top_iff]
  exact fun x _ ↦ End.ker_le_nonnegEigenspaces _ (by simp)

variable (b) in
/-- `𝔩_Π = 𝔤₀` for the set `Π` of all simple restricted roots. -/
@[simp]
theorem standardLevi_univ : standardLevi b univ = ⊤ := by
  rw [← LieSubalgebra.toSubmodule_inj,
    toSubmodule_standardLevi_eq_ker_ad (X := 0) (by simp) (by simp)]
  simp

variable (b) in
/-- `𝔫_Π = 0` for the set `Π` of all simple restricted roots. -/
@[simp]
theorem standardNilradical_univ : standardNilradical b univ = ⊥ := by
  rw [standardNilradical_eq_positiveRestrictedRootSpace (X := 0) (by simp) (by simp), eq_bot_iff,
    positiveRestrictedRootSpace_le_iff]
  simp

variable (b) in
/-- `𝔞_∅ = 𝔞`. -/
@[simp]
theorem splitComponent_empty : splitComponent b ∅ = 𝔞 :=
  le_antisymm splitComponent_le fun x hx ↦
    (coe_mem_splitComponent_iff (X := ⟨x, hx⟩)).mpr (by simp)

variable (b) in
/-- `𝔞_Π = 0` for the set `Π` of all simple restricted roots: it centralizes `𝔤₀`, whose centre is
zero. -/
@[simp]
theorem splitComponent_univ : splitComponent b univ = ⊥ := by
  have := hθ.isSemisimple
  refine (Submodule.eq_bot_iff _).mpr fun H hH ↦ ?_
  rw [← LieSubmodule.mem_bot (R := ℝ) (L := L), ← center_eq_bot (R := ℝ) (L := L),
    LieModule.mem_maxTrivSubmodule]
  intro x
  have hx : x ∈ standardLevi b univ := by simp
  rw [← lie_skew, mem_standardLevi_iff.mp hx H hH, neg_zero]

variable (b) in
/-- `𝔩_∅ = 𝔤_0` is the centralizer of `𝔞`. -/
theorem toSubmodule_standardLevi_empty :
    (standardLevi b ∅).toSubmodule = 𝔞.restrictedRootSpace 0 := by
  ext x
  rw [LieSubalgebra.mem_toSubmodule, mem_standardLevi_iff, splitComponent_empty,
    mem_restrictedRootSpace_zero, Subtype.forall]

end LieEquiv.IsCartanInvolution
