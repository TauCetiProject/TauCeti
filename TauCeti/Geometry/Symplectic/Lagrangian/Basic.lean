/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.TotallyIsotropic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Isotropic, coisotropic, Lagrangian, and symplectic subspaces of a symplectic form

A symplectic form `ω` on a real module gives every submodule `L` a *symplectic complement*
`L^ω = {x | ∀ y ∈ L, ω(y, x) = 0}`, the orthogonal complement for the bilinear form `ω`. The three
standard size conditions on `L` relative to its complement organize the whole subject:

* `L` is **isotropic** when `L ≤ L^ω`, equivalently `ω` vanishes on `L × L`;
* `L` is **coisotropic** when `L^ω ≤ L`;
* `L` is **Lagrangian** when `L^ω = L`, i.e. isotropic and coisotropic at once.

The opposite extreme is a **symplectic** subspace, `L ∩ L^ω = 0`, on which `ω` restricts
nondegenerately; in finite dimension it splits off, `V = L ⊕ L^ω`.

Lagrangian subspaces are the linear model for the boundary conditions of Lagrangian Floer homology
and for the totally real tori in `Sym^g(Σ)`. *Totally real* and *Lagrangian* are kept as separate
named hypotheses, so this file builds the Lagrangian notion on the symplectic form `ω` rather than
on an almost complex structure. The two meet on the standard model `V × V`: its coordinate factors
are simultaneously maximal totally real
(`TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_product`) and Lagrangian
(`isLagrangian_prod_top_bot` below).

This is the pointwise linear-algebra layer, with no topology or smoothness bundled, built directly
on Mathlib's bilinear-form orthogonal complement
(`Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean`). Mathlib has the complement and its
dimension count but no isotropic/Lagrangian vocabulary, which this file supplies.

## Main declarations

* `TauCeti.SymplecticForm.orthogonal`: the symplectic complement `L^ω`.
* `TauCeti.SymplecticForm.IsIsotropic`, `IsCoisotropic`, `IsLagrangian`, `IsSymplectic`: the four
  predicates on subspaces.
* `TauCeti.SymplecticForm.isIsotropic_iff`: isotropy is the vanishing of `ω` on `L × L`, and
  `isIsotropic_span_iff` tests it on spanning vectors.
* `TauCeti.SymplecticForm.isLagrangian_iff`: Lagrangian is isotropic and coisotropic.
* `TauCeti.SymplecticForm.IsIsotropic.isLagrangian_of_codisjoint`: an isotropic subspace which
  spans the whole space together with another isotropic subspace is Lagrangian, in any dimension.
* `TauCeti.SymplecticForm.isLagrangian_iff_maximal_isIsotropic`: Lagrangian subspaces are exactly
  the maximal isotropic subspaces, in any dimension.
* `TauCeti.SymplecticForm.isIsotropic_of_finrank_le_one`: a subspace of dimension at most one is
  isotropic.
* `TauCeti.SymplecticForm.isSymplectic_iff_nondegenerate_restrict`: a subspace is symplectic exactly
  when `ω` restricts to it nondegenerately, and in finite dimension
  `isSymplectic_iff_isCompl` identifies this with the splitting `V = L ⊕ L^ω`.
* `TauCeti.SymplecticForm.Tames.isSymplectic_of_mem_invtSubmodule`: a subspace invariant under
  an almost complex structure tamed by `ω` is symplectic.
* `TauCeti.SymplecticForm.iSupIndep_of_pairwise_apply_eq_zero`: pairwise `ω`-orthogonal
  symplectic subspaces are independent, so their dimensions add up to at most that of any subspace
  containing them (`sum_finrank_le_finrank_of_pairwise_apply_eq_zero`,
  `card_mul_le_finrank_of_pairwise_apply_eq_zero`).
* `TauCeti.SymplecticForm.finrank_add_finrank_orthogonal`: `dim L + dim L^ω = dim V`.
* `TauCeti.SymplecticForm.ker_eq_comap_orthogonal_range`: the kernel of the form `B` pulled back
  along a linear map `ι` is the preimage of the symplectic orthogonal of the image of `ι`, and
  `finrank_ker_add_finrank_of_isCoisotropic` gives `dim ker B + dim W = dim V` when `ι` is
  injective with coisotropic image.
* `TauCeti.SymplecticForm.IsLagrangian.two_mul_finrank`: a Lagrangian subspace is half-dimensional,
  `2 · dim L = dim V`, so two Lagrangian subspaces have complementary dimensions
  (`IsLagrangian.finrank_add_finrank`), and `IsIsotropic.isLagrangian_of_finrank` and
  `IsCoisotropic.isLagrangian_of_finrank` are the converses for an isotropic or coisotropic subspace
  of half the dimension. Isotropic subspaces have at most and coisotropic subspaces at least half
  the dimension (`IsIsotropic.two_mul_finrank_le`, `IsCoisotropic.finrank_le_two_mul_finrank`).
* `TauCeti.SymplecticForm.isCoisotropic_of_finrank_le_finrank_add_one`: a subspace of codimension
  at most one is coisotropic, since its symplectic orthogonal has dimension at most one and every
  such subspace is isotropic (`isIsotropic_of_finrank_le_one`).
* `TauCeti.SymplecticForm.isLagrangian_bot_iff` and `isLagrangian_top_iff`: the zero subspace, or
  the whole space, is Lagrangian exactly when the ambient space is zero.
* `TauCeti.SymplecticForm.isLagrangian_prod_top_bot` and `isLagrangian_prod_bot_top`: the two
  coordinate factors of the standard model `V × V` are Lagrangian.

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.3.
-/

public section

namespace TauCeti

namespace SymplecticForm

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : SymplecticForm V} {L L' : Submodule ℝ V}

/-- The symplectic complement `L^ω = {x | ∀ y ∈ L, ω(y, x) = 0}` of a submodule `L`, namely the
orthogonal complement of `L` for the bilinear form `ω`. -/
@[expose] def orthogonal (ω : SymplecticForm V) (L : Submodule ℝ V) : Submodule ℝ V :=
  ω.toBilinForm.orthogonal L

lemma orthogonal_def (ω : SymplecticForm V) (L : Submodule ℝ V) :
    ω.orthogonal L = ω.toBilinForm.orthogonal L := rfl

@[simp]
lemma mem_orthogonal_iff {x : V} : x ∈ ω.orthogonal L ↔ ∀ y ∈ L, ω y x = 0 := Iff.rfl

/-- Membership in the symplectic complement, tested on the left argument of `ω`. -/
lemma mem_orthogonal_iff' {x : V} : x ∈ ω.orthogonal L ↔ ∀ y ∈ L, ω x y = 0 := by
  refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · have := h y hy
    linarith [ω.neg_eq x y]
  · have := h y hy
    linarith [ω.neg_eq y x]

/-- The symplectic complement is antitone: a larger subspace has a smaller complement. -/
lemma orthogonal_le (h : L ≤ L') : ω.orthogonal L' ≤ ω.orthogonal L :=
  ω.toBilinForm.orthogonal_le h

/-- The complement of a sum is the intersection of the complements: a vector is `ω`-orthogonal
to `L ⊔ L'` exactly when it is `ω`-orthogonal to `L` and to `L'`. -/
lemma orthogonal_sup (ω : SymplecticForm V) (L L' : Submodule ℝ V) :
    ω.orthogonal (L ⊔ L') = ω.orthogonal L ⊓ ω.orthogonal L' :=
  Submodule.orthogonalBilin_sup L L'

/-- The complement of a sum of subspaces is the intersection of their complements. -/
lemma orthogonal_iSup (ω : SymplecticForm V) {ι : Sort*} (H : ι → Submodule ℝ V) :
    ω.orthogonal (⨆ i, H i) = ⨅ i, ω.orthogonal (H i) :=
  Submodule.orthogonalBilin_iSup H

/-- A subspace is contained in the complement of its complement. -/
lemma le_orthogonal_orthogonal : L ≤ ω.orthogonal (ω.orthogonal L) :=
  ω.toBilinForm.le_orthogonal_orthogonal ω.isRefl

/-- A submodule is isotropic if it is contained in its symplectic complement, equivalently `ω`
vanishes on it. -/
def IsIsotropic (ω : SymplecticForm V) (L : Submodule ℝ V) : Prop :=
  L ≤ ω.orthogonal L

/-- A submodule is coisotropic if it contains its symplectic complement. -/
def IsCoisotropic (ω : SymplecticForm V) (L : Submodule ℝ V) : Prop :=
  ω.orthogonal L ≤ L

/-- A submodule is Lagrangian if it equals its own symplectic complement. -/
def IsLagrangian (ω : SymplecticForm V) (L : Submodule ℝ V) : Prop :=
  ω.orthogonal L = L

/-- Isotropy as an order statement: `L` is contained in its symplectic complement. -/
lemma isIsotropic_iff_le : ω.IsIsotropic L ↔ L ≤ ω.orthogonal L :=
  Iff.rfl

/-- Coisotropy as an order statement: the symplectic complement is contained in `L`. -/
lemma isCoisotropic_iff_le : ω.IsCoisotropic L ↔ ω.orthogonal L ≤ L :=
  Iff.rfl

/-- Isotropy is the vanishing of the symplectic form on the subspace. -/
lemma isIsotropic_iff : ω.IsIsotropic L ↔ ∀ v ∈ L, ∀ w ∈ L, ω v w = 0 := by
  constructor
  · intro h v hv w hw
    have hwv : ω w v = 0 := (mem_orthogonal_iff.1 (h hv)) w hw
    linarith [ω.neg_eq v w]
  · intro h v hv
    rw [mem_orthogonal_iff]
    intro y hy
    exact h y hy v hv

/-- Coisotropy is containment of the symplectic complement. -/
lemma isCoisotropic_iff : ω.IsCoisotropic L ↔ ∀ v, v ∈ ω.orthogonal L → v ∈ L :=
  Iff.rfl

/-- The symplectic complement of a span is tested on the spanning vectors. -/
lemma mem_orthogonal_span_iff {s : Set V} {x : V} :
    x ∈ ω.orthogonal (Submodule.span ℝ s) ↔ ∀ y ∈ s, ω y x = 0 :=
  -- Both sides say that the span, respectively `s`, lies in the kernel of `ω (·, x)`.
  (Submodule.span_le (p := LinearMap.ker (ω.toBilinForm.flip x)))

/-- A subspace of dimension at most one is isotropic: on a line spanned by `u`,
`ω(a u, b u) = a b ω(u, u) = 0`. -/
lemma isIsotropic_of_finrank_le_one [Module.Finite ℝ L] (h : finrank ℝ L ≤ 1) :
    ω.IsIsotropic L := by
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 h
  refine isIsotropic_iff.2 fun v hv w hw ↦ ?_
  obtain ⟨a, ha⟩ := hu ⟨v, hv⟩
  obtain ⟨b, hb⟩ := hu ⟨w, hw⟩
  have hv' : v = a • (u : V) := (congrArg Subtype.val ha).symm
  have hw' : w = b • (u : V) := (congrArg Subtype.val hb).symm
  -- `ω(a u, b u) = a b ω(u, u)` vanishes by bilinearity and alternation.
  simp [hv', hw']

/-- A span is isotropic exactly when `ω` vanishes on pairs of spanning vectors. -/
lemma isIsotropic_span_iff {s : Set V} :
    ω.IsIsotropic (Submodule.span ℝ s) ↔ ∀ v ∈ s, ∀ w ∈ s, ω v w = 0 := by
  rw [isIsotropic_iff_le, Submodule.span_le]
  exact ⟨fun h v hv w hw ↦ mem_orthogonal_span_iff.1 (h hw) v hv,
    fun h w hw ↦ mem_orthogonal_span_iff.2 fun v hv ↦ h v hv w hw⟩

/-- A subspace of an isotropic subspace is isotropic. -/
lemma IsIsotropic.mono (h : ω.IsIsotropic L') (hL : L ≤ L') : ω.IsIsotropic L :=
  isIsotropic_iff.2 fun v hv w hw => isIsotropic_iff.1 h v (hL hv) w (hL hw)

/-- The zero subspace is isotropic. -/
@[simp]
lemma isIsotropic_bot : ω.IsIsotropic (⊥ : Submodule ℝ V) :=
  isIsotropic_iff.2 fun v hv => by simp [(Submodule.mem_bot ℝ).1 hv]

/-- The whole space is coisotropic. -/
@[simp]
lemma isCoisotropic_top : ω.IsCoisotropic (⊤ : Submodule ℝ V) :=
  le_top

/-- A Lagrangian subspace is both isotropic and coisotropic, and conversely. -/
lemma isLagrangian_iff : ω.IsLagrangian L ↔ ω.IsIsotropic L ∧ ω.IsCoisotropic L := by
  rw [IsLagrangian, IsIsotropic, IsCoisotropic, le_antisymm_iff, and_comm]

/-- A Lagrangian subspace is isotropic. -/
lemma IsLagrangian.isIsotropic (h : ω.IsLagrangian L) : ω.IsIsotropic L :=
  (isLagrangian_iff.1 h).1

/-- A Lagrangian subspace is coisotropic. -/
lemma IsLagrangian.isCoisotropic (h : ω.IsLagrangian L) : ω.IsCoisotropic L :=
  (isLagrangian_iff.1 h).2

/-- The symplectic form vanishes on a Lagrangian subspace. -/
lemma IsLagrangian.symplecticForm_apply_eq_zero (h : ω.IsLagrangian L) {v w : V}
    (hv : v ∈ L) (hw : w ∈ L) : ω v w = 0 :=
  isIsotropic_iff.1 h.isIsotropic v hv w hw

/-- The symplectic complement of the zero subspace is the whole space. -/
@[simp]
lemma orthogonal_bot : ω.orthogonal ⊥ = ⊤ :=
  ω.toBilinForm.orthogonal_bot

/-- The symplectic complement of the whole space is zero, by nondegeneracy of `ω`. -/
@[simp]
lemma orthogonal_top : ω.orthogonal ⊤ = ⊥ :=
  ω.toBilinForm.orthogonal_top_eq_bot ω.nondegenerate

/-- **Two isotropic subspaces spanning the whole space are Lagrangian**, in any dimension. The
complement of `L` meets `L'` in a subspace orthogonal to both `L` and `L'`, which is zero. Since
`L` lies in its complement, the modular law identifies the two. -/
theorem IsIsotropic.isLagrangian_of_codisjoint (hL : ω.IsIsotropic L)
    (hL' : ω.IsIsotropic L') (h : Codisjoint L L') : ω.IsLagrangian L := by
  have hbot : L' ⊓ ω.orthogonal L = ⊥ := by
    refine eq_bot_iff.2 ((inf_le_inf_right _ (isIsotropic_iff_le.1 hL')).trans ?_)
    rw [← ω.orthogonal_sup, h.symm.eq_top, orthogonal_top]
  rw [IsLagrangian, ← top_inf_eq (ω.orthogonal L), ← h.eq_top,
    sup_inf_assoc_of_le _ (isIsotropic_iff_le.1 hL), hbot, sup_bot_eq]

/-- The zero subspace is Lagrangian exactly when the ambient space is zero. -/
@[simp]
lemma isLagrangian_bot_iff : ω.IsLagrangian ⊥ ↔ Subsingleton V := by
  rw [IsLagrangian, orthogonal_bot, eq_comm, subsingleton_iff_bot_eq_top,
    Submodule.subsingleton_iff]

/-- The whole space is Lagrangian exactly when it is zero. -/
@[simp]
lemma isLagrangian_top_iff : ω.IsLagrangian ⊤ ↔ Subsingleton V := by
  rw [IsLagrangian, orthogonal_top, subsingleton_iff_bot_eq_top, Submodule.subsingleton_iff]

/-- Adjoining a vector of the symplectic complement to an isotropic subspace keeps it
isotropic. -/
lemma IsIsotropic.sup_span_singleton (h : ω.IsIsotropic L) {v : V} (hv : v ∈ ω.orthogonal L) :
    ω.IsIsotropic (L ⊔ ℝ ∙ v) :=
  ω.isAlt.isRefl.sup_span_singleton_le_orthogonal h hv (ω.isAlt v)

/-- An isotropic subspace contained in no strictly larger isotropic subspace is coisotropic. -/
lemma isCoisotropic_of_maximal_isIsotropic (h : Maximal ω.IsIsotropic L) :
    ω.IsCoisotropic L := fun v hv =>
  h.2 (h.1.sup_span_singleton hv) le_sup_left <|
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)

/-- A Lagrangian subspace is a maximal isotropic subspace. -/
lemma IsLagrangian.maximal_isIsotropic (h : ω.IsLagrangian L) : Maximal ω.IsIsotropic L :=
  ⟨h.isIsotropic, fun _ hL' hLL' => hL'.trans <| (orthogonal_le hLL').trans h.le⟩

/-- Lagrangian subspaces are exactly the maximal isotropic subspaces, in any dimension. -/
theorem isLagrangian_iff_maximal_isIsotropic : ω.IsLagrangian L ↔ Maximal ω.IsIsotropic L :=
  ⟨IsLagrangian.maximal_isIsotropic, fun h =>
    isLagrangian_iff.2 ⟨h.1, isCoisotropic_of_maximal_isIsotropic h⟩⟩

/-- A submodule is **symplectic** if it meets its symplectic complement only in zero,
equivalently (`isSymplectic_iff_nondegenerate_restrict`) `ω` restricts to it nondegenerately. -/
def IsSymplectic (ω : SymplecticForm V) (L : Submodule ℝ V) : Prop :=
  Disjoint L (ω.orthogonal L)

/-- A symplectic subspace is one disjoint from its symplectic complement. -/
lemma isSymplectic_iff_disjoint : ω.IsSymplectic L ↔ Disjoint L (ω.orthogonal L) :=
  Iff.rfl

/-- A subspace is symplectic exactly when `ω` restricts to it as a nondegenerate form, in any
dimension. -/
lemma isSymplectic_iff_nondegenerate_restrict :
    ω.IsSymplectic L ↔ (ω.toBilinForm.restrict L).Nondegenerate :=
  (LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal ω.isRefl).symm

/-- The restriction of `ω` to a symplectic subspace is nondegenerate, so `ω.restrict L` applies. -/
lemma IsSymplectic.nondegenerate_restrict (h : ω.IsSymplectic L) :
    (ω.toBilinForm.restrict L).Nondegenerate :=
  isSymplectic_iff_nondegenerate_restrict.1 h

/-- The zero subspace is symplectic. -/
@[simp]
lemma isSymplectic_bot : ω.IsSymplectic (⊥ : Submodule ℝ V) :=
  disjoint_bot_left

/-- The whole space is symplectic. -/
@[simp]
lemma isSymplectic_top : ω.IsSymplectic (⊤ : Submodule ℝ V) := by
  rw [isSymplectic_iff_disjoint, orthogonal_top]
  exact disjoint_bot_right

/-- A subspace invariant under an almost complex structure `J` tamed by `ω` is symplectic: a
nonzero vector `v` of it pairs positively with `J v`, which lies in it too. -/
lemma Tames.isSymplectic_of_mem_invtSubmodule {J : AlmostComplexStructure V} (hJ : ω.Tames J)
    (hL : L ∈ Module.End.invtSubmodule J.toLinearMap) : ω.IsSymplectic L := by
  rw [isSymplectic_iff_disjoint, Submodule.disjoint_def]
  intro v hv hvo
  by_contra h
  exact (hJ v h).ne' ((mem_orthogonal_iff'.1 hvo) (J v) ((Module.End.mem_invtSubmodule _).1 hL hv))

/-- A subspace that is both isotropic and symplectic is zero. -/
lemma IsIsotropic.eq_bot_of_isSymplectic (h : ω.IsIsotropic L) (hs : ω.IsSymplectic L) : L = ⊥ :=
  disjoint_self.1 (hs.mono_right h)

/-- **Pairwise orthogonal symplectic subspaces are independent.** If the symplectic subspaces
`G j` are pairwise `ω`-orthogonal, each meets the sum of the others only in zero. -/
theorem iSupIndep_of_pairwise_apply_eq_zero {ι : Type*} {G : ι → Submodule ℝ V}
    (hG : ∀ j, ω.IsSymplectic (G j))
    (horth : Pairwise fun j k ↦ ∀ v ∈ G j, ∀ w ∈ G k, ω v w = 0) : iSupIndep G := fun j ↦
  -- The sum of the other subspaces is `ω`-orthogonal to the symplectic subspace `G j`.
  (isSymplectic_iff_disjoint.1 (hG j)).mono_right <| iSup₂_le fun _ hk w hw ↦
    mem_orthogonal_iff.2 fun y hy ↦ horth (Ne.symm hk) y hy w hw

/-- A graph is isotropic exactly when its defining map is symmetric for a pairing whose
associated product symplectic form is specified by the hypothesis. -/
theorem isIsotropic_graph_iff_of_pairing
    {V D : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup D] [Module ℝ D]
    (ω : SymplecticForm (V × D)) (pair : D → V → ℝ)
    (hω : ∀ x y, ω x y = pair y.2 x.1 - pair x.2 y.1)
    (A : V →ₗ[ℝ] D) :
    ω.IsIsotropic A.graph ↔ ∀ v w, pair (A v) w = pair (A w) v := by
  rw [isIsotropic_iff]
  constructor
  · intro h v w
    have hzero := h (v, A v) (by simp) (w, A w) (by simp)
    rw [hω] at hzero
    exact (sub_eq_zero.mp hzero).symm
  · intro hsym v hv w hw
    rw [LinearMap.mem_graph_iff] at hv hw
    rw [hω]
    simp [hv, hw, hsym]

/-- A graph is Lagrangian exactly when its defining map is symmetric for a pairing whose
associated product symplectic form is specified by the hypothesis. -/
theorem isLagrangian_graph_iff_of_pairing
    {V D : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup D] [Module ℝ D]
    (ω : SymplecticForm (V × D)) (pair : D → V → ℝ)
    (hω : ∀ x y, ω x y = pair y.2 x.1 - pair x.2 y.1)
    (A : V →ₗ[ℝ] D) :
    ω.IsLagrangian A.graph ↔ ∀ v w, pair (A v) w = pair (A w) v := by
  constructor
  · exact fun h ↦ (isIsotropic_graph_iff_of_pairing ω pair hω A).1 h.isIsotropic
  · intro hsym
    apply isLagrangian_iff.mpr
    constructor
    · exact (isIsotropic_graph_iff_of_pairing ω pair hω A).2 hsym
    · apply isCoisotropic_iff.mpr
      intro x hx
      rw [LinearMap.mem_graph_iff, ← sub_eq_zero]
      have h0 := ω.separatingLeft ((0, x.2) - (0, A x.1)) fun y ↦ by
        have hy := (mem_orthogonal_iff.mp hx) (y.1, A y.1) (by simp)
        have hsymy := hsym y.1 x.1
        have hx0 := hω (0, x.2) y
        have hAx0 := hω (0, A x.1) y
        rw [hω] at hy
        simp only [map_sub, LinearMap.sub_apply] at hx0 hAx0 hy ⊢
        linarith
      simpa using congrArg Prod.snd h0

section Pullback

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {B : LinearMap.BilinForm ℝ W}
  {ι : W →ₗ[ℝ] V}

/-- If `ι` pulls `ω` back to `B`, the kernel of `B` is the preimage under `ι` of the symplectic
orthogonal of the image of `ι`. -/
theorem ker_eq_comap_orthogonal_range (ω : SymplecticForm V)
    (hω : ∀ w w', ω (ι w) (ι w') = B w w') :
    LinearMap.ker B = (ω.orthogonal (LinearMap.range ι)).comap ι := by
  ext w
  simp only [LinearMap.mem_ker, Submodule.mem_comap, mem_orthogonal_iff', LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, hω]
  exact LinearMap.ext_iff

/-- If `ι` pulls `ω` back to `B` and has coisotropic image, `ι` carries the kernel of `B` onto the
symplectic orthogonal of its image. -/
theorem map_ker_eq_orthogonal_range (ω : SymplecticForm V)
    (hω : ∀ w w', ω (ι w) (ι w') = B w w') (hC : ω.IsCoisotropic (LinearMap.range ι)) :
    (LinearMap.ker B).map ι = ω.orthogonal (LinearMap.range ι) := by
  rw [ker_eq_comap_orthogonal_range ω hω, Submodule.map_comap_eq,
    inf_eq_right.2 (isCoisotropic_iff_le.1 hC)]

end Pullback

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- The symplectic complement has complementary dimension: `dim L^ω = dim V - dim L`. -/
lemma finrank_orthogonal (ω : SymplecticForm V) (L : Submodule ℝ V) :
    finrank ℝ (ω.orthogonal L) = finrank ℝ V - finrank ℝ L :=
  ω.toBilinForm.finrank_orthogonal ω.nondegenerate L

/-- The double complement of a subspace is itself. -/
lemma orthogonal_orthogonal (ω : SymplecticForm V) (L : Submodule ℝ V) :
    ω.orthogonal (ω.orthogonal L) = L :=
  ω.toBilinForm.orthogonal_orthogonal ω.nondegenerate ω.isRefl L

/-- In finite dimension the complement of an intersection is the sum of the complements. -/
lemma orthogonal_iInf (ω : SymplecticForm V) {ι : Sort*} (H : ι → Submodule ℝ V) :
    ω.orthogonal (⨅ i, H i) = ⨆ i, ω.orthogonal (H i) := by
  have h : ω.orthogonal (⨆ i, ω.orthogonal (H i)) = ⨅ i, H i := by
    simp only [orthogonal_iSup, orthogonal_orthogonal]
  rw [← h, orthogonal_orthogonal]

section

variable {ι : Type*} {H : ι → Submodule ℝ V} {C : ι → V}

/-- The symplectic orthogonal of the common tangent space is spanned by the individual
characteristic vectors. -/
theorem orthogonal_iInf_eq_span_range
    (hC : ∀ i, ω.orthogonal (H i) = Submodule.span ℝ {C i}) :
    ω.orthogonal (⨅ i, H i) = Submodule.span ℝ (Set.range C) := by
  simp only [orthogonal_iInf, hC, Submodule.span_range_eq_iSup]

/-- Pairwise symplectically orthogonal characteristic lines give a coisotropic intersection. -/
theorem isCoisotropic_iInf_of_pairwise
    (hC : ∀ i, ω.orthogonal (H i) = Submodule.span ℝ {C i})
    (hω : Pairwise fun i j ↦ ω (C i) (C j) = 0) :
    ω.IsCoisotropic (⨅ i, H i) := by
  rw [isCoisotropic_iff_le]
  conv_rhs => rw [← ω.orthogonal_orthogonal (⨅ i, H i)]
  rw [orthogonal_iInf_eq_span_range hC, ← isIsotropic_iff_le, isIsotropic_span_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rcases eq_or_ne i j with rfl | h
  · exact ω.isAlt _
  · exact hω h

end

/-- **A subspace of codimension at most one is coisotropic.** Its symplectic orthogonal has
dimension at most one, so it is isotropic, and is therefore contained in its own symplectic
orthogonal, which is the subspace itself. -/
theorem isCoisotropic_of_finrank_le_finrank_add_one (hL : finrank ℝ V ≤ finrank ℝ L + 1) :
    ω.IsCoisotropic L := by
  have h : ω.IsIsotropic (ω.orthogonal L) :=
    isIsotropic_of_finrank_le_one (by rw [finrank_orthogonal]; omega)
  rw [isCoisotropic_iff_le]
  exact (isIsotropic_iff_le.1 h).trans (ω.orthogonal_orthogonal L).le

/-- The complement of an intersection is the sum of the complements. -/
lemma orthogonal_inf (ω : SymplecticForm V) (L L' : Submodule ℝ V) :
    ω.orthogonal (L ⊓ L') = ω.orthogonal L ⊔ ω.orthogonal L' :=
  ω.toBilinForm.orthogonal_inf ω.nondegenerate L L'

/-- An isotropic subspace has at most half the dimension of the ambient space. -/
lemma IsIsotropic.two_mul_finrank_le (h : ω.IsIsotropic L) :
    2 * finrank ℝ L ≤ finrank ℝ V :=
  ω.toBilinForm.two_mul_finrank_le_finrank_of_le_orthogonal ω.nondegenerate h

/-- A Lagrangian subspace is exactly half-dimensional: `2 · dim L = dim V`. -/
lemma IsLagrangian.two_mul_finrank (h : ω.IsLagrangian L) :
    2 * finrank ℝ L = finrank ℝ V := by
  have hf : finrank ℝ (ω.orthogonal L) = finrank ℝ L := by rw [h]
  rw [finrank_orthogonal] at hf
  have := L.finrank_le
  omega

/-- Two Lagrangian subspaces have complementary dimensions: `dim L + dim L' = dim V`. -/
lemma IsLagrangian.finrank_add_finrank (h : ω.IsLagrangian L) (h' : ω.IsLagrangian L') :
    finrank ℝ L + finrank ℝ L' = finrank ℝ V := by
  have := h.two_mul_finrank
  have := h'.two_mul_finrank
  omega

/-- An isotropic subspace of half the dimension of the ambient space is Lagrangian. -/
lemma IsIsotropic.isLagrangian_of_finrank (h : ω.IsIsotropic L)
    (hdim : 2 * finrank ℝ L = finrank ℝ V) : ω.IsLagrangian L := by
  refine (Submodule.eq_of_le_of_finrank_eq h ?_).symm
  rw [finrank_orthogonal]
  omega

/-- The symplectic complement has complementary dimension, in additive form:
`dim L + dim L^ω = dim V`. -/
lemma finrank_add_finrank_orthogonal (ω : SymplecticForm V) (L : Submodule ℝ V) :
    finrank ℝ L + finrank ℝ (ω.orthogonal L) = finrank ℝ V := by
  rw [finrank_orthogonal]
  have := L.finrank_le
  omega

/-- **The kernel of the form induced on a coisotropic subspace has its codimension.** If an
injective `ι : W → V` pulls `ω` back to `B` and has coisotropic image, then
`dim ker B + dim W = dim V`. -/
theorem finrank_ker_add_finrank_of_isCoisotropic {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {ι : W →ₗ[ℝ] V} (ω : SymplecticForm V)
    (hι : Function.Injective ι) (hω : ∀ w w', ω (ι w) (ι w') = B w w')
    (hC : ω.IsCoisotropic (LinearMap.range ι)) :
    finrank ℝ (LinearMap.ker B) + finrank ℝ W = finrank ℝ V := by
  have : FiniteDimensional ℝ W := .of_injective ι hι
  rw [(Submodule.equivMapOfInjective ι hι _).finrank_eq, map_ker_eq_orthogonal_range ω hω hC,
    ← LinearMap.finrank_range_of_inj hι, add_comm]
  exact ω.finrank_add_finrank_orthogonal _

omit [FiniteDimensional ℝ V] in
/-- A coisotropic subspace has at least half the dimension of the ambient space. -/
lemma IsCoisotropic.finrank_le_two_mul_finrank (h : ω.IsCoisotropic L) :
    finrank ℝ V ≤ 2 * finrank ℝ L :=
  ω.toBilinForm.finrank_le_two_mul_finrank_of_orthogonal_le h

/-- A coisotropic subspace of half the dimension of the ambient space is Lagrangian. -/
lemma IsCoisotropic.isLagrangian_of_finrank (h : ω.IsCoisotropic L)
    (hdim : 2 * finrank ℝ L = finrank ℝ V) : ω.IsLagrangian L := by
  refine Submodule.eq_of_le_of_finrank_eq h ?_
  rw [finrank_orthogonal]
  omega

/-- In finite dimension a subspace is symplectic exactly when it splits the space together with
its symplectic complement, `V = L ⊕ L^ω`. -/
lemma isSymplectic_iff_isCompl : ω.IsSymplectic L ↔ IsCompl L (ω.orthogonal L) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ω.isRefl).symm

/-- A symplectic subspace splits the space together with its symplectic complement. -/
lemma IsSymplectic.isCompl (h : ω.IsSymplectic L) : IsCompl L (ω.orthogonal L) :=
  isSymplectic_iff_isCompl.1 h

/-- The symplectic complement of a subspace is symplectic exactly when the subspace is. -/
@[simp]
lemma isSymplectic_orthogonal_iff : ω.IsSymplectic (ω.orthogonal L) ↔ ω.IsSymplectic L := by
  rw [isSymplectic_iff_disjoint, isSymplectic_iff_disjoint, orthogonal_orthogonal, disjoint_comm]

/-- The symplectic complement of a symplectic subspace is symplectic. -/
lemma IsSymplectic.orthogonal (h : ω.IsSymplectic L) : ω.IsSymplectic (ω.orthogonal L) :=
  isSymplectic_orthogonal_iff.2 h

/-- The dimensions of pairwise `ω`-orthogonal symplectic subspaces `G j` of `W` add up to at most
the dimension of `W`. -/
theorem sum_finrank_le_finrank_of_pairwise_apply_eq_zero {ι : Type*} [Fintype ι]
    {G : ι → Submodule ℝ V} (hG : ∀ j, ω.IsSymplectic (G j))
    (horth : Pairwise fun j k ↦ ∀ v ∈ G j, ∀ w ∈ G k, ω v w = 0) {W : Submodule ℝ V}
    (hle : ∀ j, G j ≤ W) : ∑ j, finrank ℝ (G j) ≤ finrank ℝ W := by
  rw [← finrank_iSup_eq_sum_finrank_of_iSupIndep (iSupIndep_of_pairwise_apply_eq_zero hG horth)]
  exact Submodule.finrank_mono (iSup_le hle)

/-- If pairwise `ω`-orthogonal symplectic subspaces `G j` of `W` each have dimension at least `c`,
then `W` has dimension at least `c` times their number. -/
theorem card_mul_le_finrank_of_pairwise_apply_eq_zero {ι : Type*} [Fintype ι]
    {G : ι → Submodule ℝ V} (hG : ∀ j, ω.IsSymplectic (G j))
    (horth : Pairwise fun j k ↦ ∀ v ∈ G j, ∀ w ∈ G k, ω v w = 0) {c : ℕ}
    (hc : ∀ j, c ≤ finrank ℝ (G j)) {W : Submodule ℝ V} (hle : ∀ j, G j ≤ W) :
    Fintype.card ι * c ≤ finrank ℝ W :=
  calc Fintype.card ι * c = ∑ _j : ι, c := by simp
    _ ≤ ∑ j, finrank ℝ (G j) := Finset.sum_le_sum fun j _ ↦ hc j
    _ ≤ finrank ℝ W := sum_finrank_le_finrank_of_pairwise_apply_eq_zero hG horth hle

end FiniteDimensional

section StandardModel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped InnerProductSpace

/-- The first coordinate factor `V × {0}` is Lagrangian for the standard symplectic form. -/
lemma isLagrangian_prod_top_bot :
    (stdSymplecticForm (V := V)).IsLagrangian ((⊤ : Submodule ℝ V).prod ⊥) := by
  refine Submodule.ext fun x => ?_
  rw [mem_orthogonal_iff, Submodule.mem_prod]
  refine ⟨fun h => ⟨trivial, ?_⟩, fun h y hy => ?_⟩
  · rw [Submodule.mem_bot]
    have hh := h (x.2, 0) (Submodule.mem_prod.2 ⟨trivial, Submodule.zero_mem _⟩)
    simpa using hh
  · have hy2 : y.2 = 0 := (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hy).2
    have hx2 : x.2 = 0 := (Submodule.mem_bot ℝ).1 h.2
    simp [hy2, hx2]

/-- The second coordinate factor `{0} × V` is Lagrangian for the standard symplectic form. -/
lemma isLagrangian_prod_bot_top :
    (stdSymplecticForm (V := V)).IsLagrangian ((⊥ : Submodule ℝ V).prod ⊤) := by
  refine Submodule.ext fun x => ?_
  rw [mem_orthogonal_iff, Submodule.mem_prod]
  refine ⟨fun h => ⟨?_, trivial⟩, fun h y hy => ?_⟩
  · rw [Submodule.mem_bot]
    have hh := h (0, x.1) (Submodule.mem_prod.2 ⟨Submodule.zero_mem _, trivial⟩)
    simpa using hh
  · have hy1 : y.1 = 0 := (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hy).1
    have hx1 : x.1 = 0 := (Submodule.mem_bot ℝ).1 h.1
    simp [hy1, hx1]

end StandardModel

end SymplecticForm

end TauCeti
