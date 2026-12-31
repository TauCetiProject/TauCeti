/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
-- Access the body of `IsLocalDiffeomorphAt` to destructure and construct its witness.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Partial diffeomorphisms and open subsets

Mathlib's `OpenPartialHomeomorph.restrOpen` shrinks the source of an open partial homeomorphism
to its intersection with an open set. This file provides the same operation for Mathlib's
`PartialDiffeomorph`: the restriction is still `C^n` in both directions, because both of its
domains are subsets of the original ones. It is used to make charts small, for example to make
finitely many charts centred at distinct points pairwise disjoint. A partial diffeomorphism of `M`
also restricts to a partial diffeomorphism of any nonempty open subset of `M`, the analogue of
Mathlib's `OpenPartialHomeomorph.subtypeRestr`.

A partial diffeomorphism is also a diffeomorphism between its source and its target, each an open
subset carrying the charts Mathlib restricts to it. This is the analogue for partial
diffeomorphisms of Mathlib's `OpenPartialHomeomorph.toHomeomorphSourceTarget`, and lets results
about diffeomorphisms be applied to a partial diffeomorphism on its domain.

The file also records that the inclusion of an open subset in `M`, and of one open subset in a
larger one, with the charts Mathlib restricts to them, are local diffeomorphisms. Structures
defined through charts, such as orientations, can then be compared on an open subset and on the
ambient manifold. An open subset equal to the whole manifold is diffeomorphic to it through its
inclusion. A partial diffeomorphism from a nonempty open subset `U` of `M` to an open subset `V`
of `N` lifts to a partial diffeomorphism between the ambient manifolds. Its source and target are
the images of the original source and target under the inclusions. The source may be empty.
Composing a diffeomorphism between open subsets with a partial diffeomorphism gives a
diffeomorphism onto an open subset wherever the first map lands in the source of the second.

## Main declarations

* `OpenPartialHomeomorph.contMDiffOn_subtypeRestr`,
  `OpenPartialHomeomorph.contMDiffOn_subtypeRestr_symm`: restricting a partial homeomorphism that is
  `C^n` on its source, or whose inverse is `C^n` on its target, to an open subset keeps that
  property; `OpenPartialHomeomorph.mfderiv_subtypeRestr_symm_apply`: the inverse of the restriction
  has the differential of the original inverse.
* `PartialDiffeomorph.restrOpen`: the restriction of a partial diffeomorphism to an open set.
  `PartialDiffeomorph.exists_source_eq_univ_prod_Ioo` uses it to shrink a source
  containing `{(x, t) | |t| < r x}` over a compact base to a product `X × (-ε, ε)`.
  Restricted to the points of its source that it sends into a set `t`, a partial diffeomorphism
  equivariant on its invariant source stays so when `t` is invariant
  (`PartialDiffeomorph.restrOpen_inter_preimage_smul`).
* `PartialDiffeomorph.subtypeRestr`: the restriction of a partial diffeomorphism to a nonempty open
  subset, as a partial diffeomorphism of that subset.
* `PartialDiffeomorph.toDiffeomorphSourceTarget`: a partial diffeomorphism as a diffeomorphism
  between its open source and its open target.
* `PartialDiffeomorph.subtypeVal`: the inclusion of a nonempty open subset as a partial
  diffeomorphism. Its underlying open partial homeomorphism is Mathlib's
  `TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe`.
* `PartialDiffeomorph.exists_ambient_of_opens`: a partial diffeomorphism out of a nonempty open
  subset lifts to a partial diffeomorphism out of the ambient manifold with the same target and
  the image of its source.
* `PartialDiffeomorph.liftOpens`: a partial diffeomorphism from a nonempty open subset to an open
  subset, viewed in the ambient manifolds. On the first open subset it has the
  values (`PartialDiffeomorph.liftOpens_comp_subtypeVal`) and the differentials
  (`PartialDiffeomorph.mfderiv_liftOpens_apply_coe`) of the original one. Inversion commutes with
  lifting (`PartialDiffeomorph.liftOpens_symm`), so the same formulas apply to the inverse.
  For equalities of bundled maps, `PartialDiffeomorph.liftOpens_def` gives the full composition
  with the two inclusions, including the values outside the open subsets.
* `PartialDiffeomorph.mfderiv_trans_liftOpens_eq`: precomposing a partial diffeomorphism with a
  lifted correction that fixes a point to first order preserves the differential there.
* `Diffeomorph.ofTop`: an open subset equal to `⊤` is diffeomorphic to the ambient manifold.
* `Diffeomorph.nestedOpen`: for nested open subsets `U ≤ D`, the preimage of `U` in `D` is
  diffeomorphic to `U`. It compares structures on a restriction to `D` followed by a restriction
  to `U` with the direct restriction to `U`.
* `TauCeti.isLocalDiffeomorph_subtype_val`, `TauCeti.isLocalDiffeomorph_inclusion`: the inclusions
  of an open subset in `M` and in a larger open subset are `C^n` local diffeomorphisms.
* `TauCeti.bijective_mfderiv_subtype_val`, `TauCeti.bijective_mfderiv_inclusion`: the inclusions
  of an open subset in `M` and in a larger open subset have bijective differentials.
* `Submodule.comap_mfderiv_subtype_val`: pulling a subspace of `T_x M` back along the differential
  of the inclusion of an open subset gives the same subspace.
* `IsLocalDiffeomorphAt.exists_partialDiffeomorph_eqOn`: a local diffeomorphism at `x` agrees with
  a partial diffeomorphism whose source contains `x` and lies in a prescribed neighbourhood of `x`.
* `IsLocalDiffeomorphAt.bijective_mfderiv_of_val_eq`: a map between open subsets that agrees with a
  local diffeomorphism at `x` has a bijective differential at `x`.
* `PartialDiffeomorph.exists_diffeomorph_opens_comp_eq`: the composite of a diffeomorphism between
  open subsets with a partial diffeomorphism is a diffeomorphism onto an open subset when
  restricted to an open set mapped into the source of the partial diffeomorphism.
-/

public section

open Set
open scoped Manifold

namespace OpenPartialHomeomorph

variable {𝕜 E H M E' H' N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞} {e : OpenPartialHomeomorph M N}
  {U : TopologicalSpace.Opens M}

/-- The restriction `e|_U` of a partial homeomorphism that is `C^n` on its source to an open
subset `U` is `C^n` on its source. -/
theorem contMDiffOn_subtypeRestr (hU : Nonempty U) (he : ContMDiffOn I J n e e.source) :
    ContMDiffOn I J n (e.subtypeRestr hU) (e.subtypeRestr hU).source := by
  rw [subtypeRestr_coe, subtypeRestr_source]
  exact he.comp contMDiff_subtypeVal.contMDiffOn fun _ hx ↦ hx

/-- If the inverse of a partial homeomorphism `e` is `C^n` on its target, so is the inverse of its
restriction `e|_U` to an open subset `U`. -/
theorem contMDiffOn_subtypeRestr_symm (hU : Nonempty U)
    (he : ContMDiffOn J I n e.symm e.target) :
    ContMDiffOn J I n (e.subtypeRestr hU).symm (e.subtypeRestr hU).target := by
  rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff]
  exact (he.mono (e.subtypeRestr_target_subset hU)).congr (e.subtypeRestr_symm_eqOn hU).symm

/-- On the target of the restriction `e|_U` of a partial homeomorphism to an open subset `U`, the
inverse of `e|_U` has the same differential as the inverse of `e`, the tangent spaces of `U` being
those of `M`. -/
theorem mfderiv_subtypeRestr_symm_apply (hU : Nonempty U) {y : N}
    (hy : y ∈ (e.subtypeRestr hU).target) (v : TangentSpace J y) :
    mfderiv J I (e.subtypeRestr hU).symm y v = mfderiv J I e.symm y v := by
  have hev : (Subtype.val ∘ (e.subtypeRestr hU).symm) =ᶠ[nhds y] e.symm :=
    Filter.eventuallyEq_of_mem ((e.subtypeRestr hU).open_target.mem_nhds hy)
      fun z hz ↦ e.subtypeRestr_symm_apply hU hz
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, hev.mfderiv_eq]
  -- The base points `(Subtype.val ∘ (e|_U)⁻¹) y` and `e⁻¹ y` differ syntactically, so
  -- `mfderiv_eq` inserts a cast between their tangent spaces, which is the identity of `E`.
  rfl

end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

section RestrOpen

variable (Φ : PartialDiffeomorph I J M N n) {s : Set M}

/-- The restriction of a partial diffeomorphism to an open set `s`: its source is
`Φ.source ∩ s`, and its target is the image of that set. -/
def restrOpen (s : Set M) (hs : IsOpen s) : PartialDiffeomorph I J M N n where
  toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen s hs).toPartialEquiv
  open_source := (Φ.toOpenPartialHomeomorph.restrOpen s hs).open_source
  open_target := (Φ.toOpenPartialHomeomorph.restrOpen s hs).open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left

/-- The underlying partial equivalence of the restriction is the restriction of the underlying
partial equivalence. -/
theorem restrOpen_toPartialEquiv (hs : IsOpen s) :
    (Φ.restrOpen s hs).toPartialEquiv = Φ.toPartialEquiv.restr s :=
  (rfl)

/-- The underlying open partial homeomorphism of the restriction to `s` is Mathlib's restriction
to that open set. -/
@[simp]
theorem restrOpen_toOpenPartialHomeomorph (hs : IsOpen s) :
    (Φ.restrOpen s hs).toOpenPartialHomeomorph = Φ.toOpenPartialHomeomorph.restrOpen s hs :=
  (rfl)

/-- The source of the restriction to `s` is `Φ.source ∩ s`. -/
@[simp]
theorem restrOpen_source (hs : IsOpen s) : (Φ.restrOpen s hs).source = Φ.source ∩ s :=
  (rfl)

/-- The target of the restriction to `s` consists of the points of `Φ.target` whose preimage
lies in `s`. -/
@[simp]
theorem restrOpen_target (hs : IsOpen s) :
    (Φ.restrOpen s hs).target = Φ.target ∩ Φ.toPartialEquiv.symm ⁻¹' s :=
  (rfl)

/-- The restriction has the same forward map. -/
@[simp]
theorem coe_restrOpen (hs : IsOpen s) : ⇑(Φ.restrOpen s hs) = Φ :=
  (rfl)

/-- The restriction has the same inverse map. -/
@[simp]
theorem coe_restrOpen_toPartialEquiv_symm (hs : IsOpen s) :
    ⇑(Φ.restrOpen s hs).toPartialEquiv.symm = Φ.toPartialEquiv.symm :=
  (rfl)

/-- The inverse partial diffeomorphism of the restriction has the inverse map of `Φ`. Not
`@[simp]`, like `PartialDiffeomorph.coe_toPartialEquiv_symm`: the simp-normal form of an inverse
is `Φ.toPartialEquiv.symm` (`PartialDiffeomorph.coe_restrOpen_toPartialEquiv_symm`). -/
theorem coe_restrOpen_symm (hs : IsOpen s) : ⇑(Φ.restrOpen s hs).symm = Φ.symm :=
  (rfl)

/-- A point lies in the source of the restriction of `Φ` to the points of its source that it sends
into `t` exactly when it lies in the source of `Φ` and `Φ` sends it into `t`. -/
theorem mem_restrOpen_inter_preimage_source {t : Set N} (hs : IsOpen (Φ.source ∩ Φ ⁻¹' t))
    {x : M} : x ∈ (Φ.restrOpen _ hs).source ↔ x ∈ Φ.source ∧ Φ x ∈ t := by
  rw [restrOpen_source, mem_inter_iff, mem_inter_iff, mem_preimage, and_self_left]

/-- **Restricting an equivariant partial diffeomorphism to an invariant set of values.** If a
group `G` acts on `M` and `N`, `Φ` is equivariant on its `G`-invariant source and `t` is a
`G`-invariant subset of `N`, then the restriction of `Φ` to the points of its source that it sends
into `t` is again equivariant on its `G`-invariant source. -/
theorem restrOpen_inter_preimage_smul {G : Type*} [SMul G M] [SMul G N]
    (hΦ : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) {t : Set N}
    (ht : ∀ (g : G) (y), y ∈ t → g • y ∈ t) (hs : IsOpen (Φ.source ∩ Φ ⁻¹' t)) :
    ∀ g : G, ∀ x ∈ (Φ.restrOpen _ hs).source,
      g • x ∈ (Φ.restrOpen _ hs).source ∧ Φ.restrOpen _ hs (g • x) = g • Φ.restrOpen _ hs x := by
  intro g x hx
  rw [mem_restrOpen_inter_preimage_source] at hx
  obtain ⟨hgx, hgΦ⟩ := hΦ g x hx.1
  rw [mem_restrOpen_inter_preimage_source, coe_restrOpen, hgΦ]
  exact ⟨⟨hgx, ht g _ hx.2⟩, rfl⟩

/-- The open partial homeomorphism of a partial diffeomorphism has its source. -/
theorem toOpenPartialHomeomorph_source :
    Φ.toOpenPartialHomeomorph.source = Φ.source :=
  congrArg PartialEquiv.source (Φ.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv)

/-- The open partial homeomorphism of a partial diffeomorphism has its target. -/
theorem toOpenPartialHomeomorph_target :
    Φ.toOpenPartialHomeomorph.target = Φ.target :=
  congrArg PartialEquiv.target (Φ.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv)

/-- The inverse of the open partial homeomorphism of a partial diffeomorphism is the inverse
function of the partial diffeomorphism. -/
@[simp]
theorem coe_toOpenPartialHomeomorph_symm :
    ⇑Φ.toOpenPartialHomeomorph.symm = Φ.symm :=
  (rfl)

/-- **A constant radius on a compact base.** Let `c` be a partial diffeomorphism out of `X × ℝ`
whose source contains `{(x, t) | |t| < r x}` for a positive continuous function `r` on a compact
nonempty `X`. For some `ε > 0`, a restriction of `c` (`PartialDiffeomorph.restrOpen`) has source
`X × (-ε, ε)`: it has the same values as `c`, its source and target lie in those of `c`, and its
target contains the image `c (x, 0)` of every point of the zero section. -/
theorem exists_source_eq_univ_prod_Ioo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [ChartedSpace H (X × ℝ)] (c : PartialDiffeomorph I J (X × ℝ) N n) {r : X → ℝ}
    (hr : Continuous r) (hpos : ∀ x, 0 < r x) (hsource : {p : X × ℝ | |p.2| < r p.1} ⊆ c.source) :
    ∃ ε > 0, ∃ c' : PartialDiffeomorph I J (X × ℝ) N n,
      c'.source = univ ×ˢ Ioo (-ε) ε ∧ c'.source ⊆ c.source ∧ c'.target ⊆ c.target ∧
      (∀ x, c (x, 0) ∈ c'.target) ∧ ⇑c' = ⇑c := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hr.continuousOn
  have hS : IsOpen ((univ : Set X) ×ˢ Ioo (-r x₀) (r x₀)) := isOpen_univ.prod isOpen_Ioo
  have hle : (univ : Set X) ×ˢ Ioo (-r x₀) (r x₀) ⊆ c.source :=
    fun p hp ↦ hsource ((abs_lt.2 hp.2).trans_le (hx₀ (mem_univ p.1)))
  have hsource' : (c.restrOpen _ hS).source = univ ×ˢ Ioo (-r x₀) (r x₀) := by
    rw [restrOpen_source, inter_eq_right.2 hle]
  refine ⟨r x₀, hpos x₀, c.restrOpen _ hS, hsource', hsource'.subset.trans hle, ?_,
    fun x ↦ ?_, coe_restrOpen ..⟩
  · rw [restrOpen_target]
    exact inter_subset_left
  · rw [← coe_restrOpen c hS]
    exact (c.restrOpen _ hS).map_source (by rw [hsource']; simpa using hpos x₀)

end RestrOpen

/-- For a partial diffeomorphism into a product, the second coordinates of the images of
points in the intersection of its source with an open set form an open set. -/
theorem isOpen_snd_image_source_inter {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [ChartedSpace G (P × Q)] (e : PartialDiffeomorph I J M (P × Q) n) {s : Set M}
    (hs : IsOpen s) : IsOpen ((Prod.snd ∘ e) '' (e.source ∩ s)) := by
  simpa only [e.toOpenPartialHomeomorph_source, e.toFun'_toOpenPartialHomeomorph]
    using e.toOpenPartialHomeomorph.isOpen_snd_image_source_inter hs

section SubtypeRestr

variable (Φ : PartialDiffeomorph I J M N n)

/-- The restriction of a partial diffeomorphism of `M` to a nonempty open subset `U` of `M`, as a
partial diffeomorphism of `U` carrying the charts that Mathlib restricts to it. This is the
counterpart for partial diffeomorphisms of Mathlib's `OpenPartialHomeomorph.subtypeRestr`; its
source is the preimage of `Φ.source` in `U`. -/
noncomputable def subtypeRestr (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I J U N n where
  toPartialEquiv := (Φ.toOpenPartialHomeomorph.subtypeRestr hU).toPartialEquiv
  open_source := (Φ.toOpenPartialHomeomorph.subtypeRestr hU).open_source
  open_target := (Φ.toOpenPartialHomeomorph.subtypeRestr hU).open_target
  contMDiffOn_toFun := Φ.toOpenPartialHomeomorph.contMDiffOn_subtypeRestr hU Φ.contMDiffOn
  contMDiffOn_invFun :=
    Φ.toOpenPartialHomeomorph.contMDiffOn_subtypeRestr_symm hU Φ.symm.contMDiffOn

/-- The underlying open partial homeomorphism of the restriction to `U` is Mathlib's
restriction to that open subset. -/
@[simp]
theorem subtypeRestr_toOpenPartialHomeomorph (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (Φ.subtypeRestr U hU).toOpenPartialHomeomorph = Φ.toOpenPartialHomeomorph.subtypeRestr hU :=
  (rfl)

/-- The source of the restriction to `U` is the preimage of `Φ.source` in `U`. -/
@[simp]
theorem subtypeRestr_source (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (Φ.subtypeRestr U hU).source = Subtype.val ⁻¹' Φ.source :=
  Φ.toOpenPartialHomeomorph.subtypeRestr_source hU

/-- The target of the restriction to `U` consists of the points of `Φ.target` whose preimage
lies in `U`. -/
@[simp]
theorem subtypeRestr_target (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (Φ.subtypeRestr U hU).target = Φ.target ∩ Φ.symm ⁻¹' U := by
  rw [← toOpenPartialHomeomorph_target, subtypeRestr_toOpenPartialHomeomorph]
  simp [OpenPartialHomeomorph.subtypeRestr_def, mfld_simps]

/-- The restriction to `U` evaluates as `Φ`. -/
@[simp]
theorem subtypeRestr_apply (U : TopologicalSpace.Opens M) (hU : Nonempty U) (x : U) :
    Φ.subtypeRestr U hU x = Φ x :=
  congrFun (Φ.toOpenPartialHomeomorph.subtypeRestr_coe hU) x

/-- On its target, the inverse of the restriction to `U` is the inverse of `Φ`, read in `U`. -/
theorem coe_subtypeRestr_symm_apply (U : TopologicalSpace.Opens M) (hU : Nonempty U) {y : N}
    (hy : y ∈ (Φ.subtypeRestr U hU).target) :
    ((Φ.subtypeRestr U hU).symm y : M) = Φ.symm y :=
  (Φ.toOpenPartialHomeomorph.subtypeRestr_symm_eqOn hU hy).symm

/-- A partial diffeomorphism is a diffeomorphism between its source and its target, as open
subsets of `M` and `N`. -/
def toDiffeomorphSourceTarget :
    (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) ≃ₘ^n⟮I, J⟯
      (⟨Φ.target, Φ.open_target⟩ : TopologicalSpace.Opens N) where
  toEquiv := Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    (Φ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    (Φ.symm.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)

/-- The diffeomorphism `PartialDiffeomorph.toDiffeomorphSourceTarget` evaluates as the partial
diffeomorphism. -/
@[simp]
theorem toDiffeomorphSourceTarget_apply_coe
    (x : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M)) :
    (Φ.toDiffeomorphSourceTarget x : N) = Φ x :=
  (rfl)

/-- The inverse of `PartialDiffeomorph.toDiffeomorphSourceTarget` evaluates as the inverse of the
partial diffeomorphism. -/
@[simp]
theorem toDiffeomorphSourceTarget_symm_apply_coe
    (x : (⟨Φ.target, Φ.open_target⟩ : TopologicalSpace.Opens N)) :
    (Φ.toDiffeomorphSourceTarget.symm x : M) = Φ.symm x :=
  (rfl)

end SubtypeRestr

section SubtypeVal

/-- The inclusion of a nonempty open subset `U` of `M`, charted by the restrictions of the charts
of `M`, as a `C^n` partial diffeomorphism from `U` to `M`. Its source is all of `U` and its target
is `U`. The nonemptiness hypothesis provides the junk values of the inverse off `U`. -/
noncomputable def subtypeVal (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U) : PartialDiffeomorph I I U M n where
  toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe hU).toPartialEquiv
  open_source := (U.openPartialHomeomorphSubtypeCoe hU).open_source
  open_target := (U.openPartialHomeomorphSubtypeCoe hU).open_target
  contMDiffOn_toFun := contMDiff_subtypeVal.contMDiffOn
  contMDiffOn_invFun := (TauCeti.ContMDiffOn.subtypeVal_comp_iff U _ _).1 <|
    contMDiffOn_id.congr fun _ hz ↦ (U.openPartialHomeomorphSubtypeCoe hU).right_inv hz

/-- The underlying open partial homeomorphism of the inclusion of `U` is Mathlib's inclusion. -/
@[simp]
theorem subtypeVal_toOpenPartialHomeomorph (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (subtypeVal I n U hU).toOpenPartialHomeomorph = U.openPartialHomeomorphSubtypeCoe hU :=
  (rfl)

@[simp]
theorem coe_subtypeVal (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    ⇑(subtypeVal I n U hU) = Subtype.val :=
  (rfl)

@[simp]
theorem subtypeVal_source (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (subtypeVal I n U hU).source = univ :=
  U.openPartialHomeomorphSubtypeCoe_source hU

@[simp]
theorem subtypeVal_target (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (subtypeVal I n U hU).target = U :=
  U.openPartialHomeomorphSubtypeCoe_target hU

/-- The inverse of the inclusion of `U` sends each point of `U` to itself. -/
theorem subtypeVal_symm_apply (U : TopologicalSpace.Opens M) (hU : Nonempty U) {x : M}
    (hx : x ∈ U) : (subtypeVal I n U hU).toPartialEquiv.symm x = ⟨x, hx⟩ :=
  (U.openPartialHomeomorphSubtypeCoe hU).left_inv (x := ⟨x, hx⟩) (mem_univ _)

@[simp]
theorem subtypeVal_symm_apply_coe (U : TopologicalSpace.Opens M) (hU : Nonempty U) (x : U) :
    (subtypeVal I n U hU).toPartialEquiv.symm x = x :=
  subtypeVal_symm_apply U hU x.property

end SubtypeVal

section LiftOpens

/-- **Carrying a partial diffeomorphism out of an open subset to the ambient manifold.** A `C^n`
partial diffeomorphism `Φ` out of a nonempty open subset `U` of `M` lifts to a `C^n` partial
diffeomorphism `e` out of `M` whose source is the image of `Φ.source` in `M`, whose target is
`Φ.target`, which agrees with `Φ` on `U`, and whose inverse is the inverse of `Φ` followed by the
inclusion of `U`. -/
theorem exists_ambient_of_opens {U : TopologicalSpace.Opens M}
    (Φ : PartialDiffeomorph I J U N n) (hU : Nonempty U) :
    ∃ e : PartialDiffeomorph I J M N n,
      e.source = Subtype.val '' Φ.source ∧ e.target = Φ.target ∧
        (∀ y : U, e y = Φ y) ∧ ∀ z, e.symm z = (Φ.symm z : M) := by
  refine ⟨(subtypeVal I n U hU).symm.trans Φ, ?_, ?_, fun y ↦ ?_, fun z ↦ ?_⟩
  · rw [trans_source]
    exact ((subtypeVal I n U hU).toPartialEquiv.image_eq_target_inter_inv_preimage
      (subset_univ Φ.source)).symm
  · simp [subtypeVal_source]
  · simp [symm_toPartialEquiv]
  · rw [coe_trans_symm, Function.comp_apply]
    exact congrFun (coe_subtypeVal U hU) (Φ.symm z)

/-- **A partial diffeomorphism between open subsets, read in the ambient manifolds.** A partial
diffeomorphism `Φ` from a nonempty open subset `U` of `M` to an open subset `V` of `N` is a partial
diffeomorphism from `M` to `N`, with source and target the images of those of `Φ` in `M` and `N`,
and which agrees with `Φ` on `U`. The nonemptiness of `U` (and hence of `V`, via `Φ`) provides the
junk values off `U` and `V`. -/
noncomputable def liftOpens {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (Φ : PartialDiffeomorph I J U V n) (hU : Nonempty U) :
    PartialDiffeomorph I J M N n :=
  (subtypeVal I n U hU).symm.trans (Φ.trans (subtypeVal J n V (hU.map Φ)))

variable {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
  (Ψ : PartialDiffeomorph I J U V n) (hU : Nonempty U)

/-- The ambient lift first applies the partial inverse of the inclusion of `U`, then `Ψ`, then
the inclusion of `V`. This determines both total maps even outside `U` and `V`. -/
theorem liftOpens_def :
    Ψ.liftOpens hU = (subtypeVal I n U hU).symm.trans (Ψ.trans (subtypeVal J n V (hU.map Ψ))) :=
  (rfl)

/-- On `U`, the lift of `Ψ` is `Ψ`. -/
@[simp]
theorem liftOpens_apply_coe (x : U) : ⇑(Ψ.liftOpens ⟨x⟩) x = Ψ x := by
  simp only [liftOpens_def, coe_trans, Function.comp_apply, symm_toPartialEquiv,
    subtypeVal_symm_apply_coe, coe_subtypeVal]

/-- The lift of `Ψ` restricts to `Ψ` on `U`. -/
theorem liftOpens_comp_subtypeVal :
    ⇑(Ψ.liftOpens hU) ∘ Subtype.val = Subtype.val ∘ Ψ :=
  funext Ψ.liftOpens_apply_coe

/-- On `U`, the lift of `Ψ` has the differential of `Ψ`, the tangent spaces of `U` and `V` being
those of `M` and `N`. -/
theorem mfderiv_liftOpens_apply_coe (x : U) (v : TangentSpace I (x : M)) :
    mfderiv I J (Ψ.liftOpens ⟨x⟩) x v = mfderiv I J Ψ x v :=
  (TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq
    (Ψ.liftOpens_comp_subtypeVal ⟨x⟩).symm v).symm

/-- If `Φ` fixes `x` with identity differential and `Ψ` is differentiable at `↑x`, then precomposing
`Ψ` with the ambient lift of `Φ` preserves its differential at `↑x`. The open set `U` need not be
the source of `Ψ`, and `x` need not belong to the source of `Φ`. -/
theorem mfderiv_trans_liftOpens_eq (Ψ : PartialDiffeomorph I J M N n)
    (Φ : PartialDiffeomorph I I U U n) {x : U} (hΨ : MDifferentiableAt I J Ψ (x : M))
    (hfix : Φ x = x) (hd : mfderiv I I Φ x = ContinuousLinearMap.id 𝕜 (TangentSpace I x)) :
    mfderiv I J ((Φ.liftOpens ⟨x⟩).trans Ψ) x = mfderiv I J Ψ x := by
  have hΛ : Φ.liftOpens ⟨x⟩ x = x :=
    (Φ.liftOpens_apply_coe x).trans (congrArg Subtype.val hfix)
  have hdΛ (v : TangentSpace I (x : M)) : mfderiv I I (Φ.liftOpens ⟨x⟩) x v = v := by
    -- The tangent spaces of `U` and `M` are both definitionally `E`.
    rw [mfderiv_liftOpens_apply_coe, hd]
    rfl
  -- The identity differential gives differentiability even outside the source of `Φ`.
  have hdiff : MDifferentiableAt I I (Φ.liftOpens ⟨x⟩) (x : M) :=
    mdifferentiableAt_of_mfderiv_injective (fun v w h ↦ (hdΛ v).symm.trans (h.trans (hdΛ w)))
  ext v
  rw [coe_trans, mfderiv_comp_apply_of_eq _ hΨ hdiff hΛ, hdΛ]
  rfl

/-- The inverse of the ambient lift is the ambient lift of the inverse. -/
@[simp]
theorem liftOpens_symm : (Ψ.liftOpens hU).symm = Ψ.symm.liftOpens (hU.map Ψ) := by
  apply toPartialEquiv_injective
  simp only [liftOpens_def, symm_toPartialEquiv, trans_toPartialEquiv,
    OpenPartialHomeomorph.trans_toPartialEquiv,
    toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv,
    PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.symm_symm, PartialEquiv.trans_assoc]

/-- On `V`, the inverse of the lift of `Ψ` is the inverse of `Ψ`. -/
@[simp]
theorem liftOpens_symm_apply_coe (y : V) :
    (Ψ.liftOpens ⟨Ψ.symm y⟩).toPartialEquiv.symm y = Ψ.toPartialEquiv.symm y := by
  rw [← symm_toPartialEquiv, liftOpens_symm, liftOpens_apply_coe, symm_toPartialEquiv]

@[simp]
theorem liftOpens_source : (Ψ.liftOpens hU).source = Subtype.val '' Ψ.source := by
  simp only [liftOpens_def, trans_source, subtypeVal_source, preimage_univ, inter_univ]
  exact ((subtypeVal I n U hU).toPartialEquiv.image_eq_target_inter_inv_preimage
    (subset_univ Ψ.source)).symm

@[simp]
theorem liftOpens_target : (Ψ.liftOpens hU).target = Subtype.val '' Ψ.target := by
  rw [← PartialEquiv.symm_source, ← symm_toPartialEquiv, liftOpens_symm, liftOpens_source,
    symm_toPartialEquiv, PartialEquiv.symm_source]

end LiftOpens

end PartialDiffeomorph

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open subset `U` of `M` equal to `⊤` is `C^n` diffeomorphic to `M` through its inclusion. -/
def ofTop (U : TopologicalSpace.Opens M) (hU : U = ⊤) : U ≃ₘ^n⟮I, I⟯ M where
  toFun := Subtype.val
  invFun x := ⟨x, hU.symm ▸ trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtypeVal
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_id

/-- The diffeomorphism `Diffeomorph.ofTop` is the inclusion. -/
@[simp]
theorem ofTop_apply {U : TopologicalSpace.Opens M} {hU : U = ⊤} (x : U) :
    ofTop (I := I) (n := n) U hU x = x :=
  (rfl)

/-- The diffeomorphism `Diffeomorph.ofTop` is the inclusion, as a function. -/
theorem coe_ofTop {U : TopologicalSpace.Opens M} {hU : U = ⊤} :
    ⇑(ofTop (I := I) (n := n) U hU) = Subtype.val :=
  (rfl)

/-- The inverse of `Diffeomorph.ofTop` sends a point to itself, viewed in `U`. -/
@[simp]
theorem coe_ofTop_symm_apply {U : TopologicalSpace.Opens M} {hU : U = ⊤} (x : M) :
    ((ofTop (I := I) (n := n) U hU).symm x : M) = x :=
  (rfl)

/-- For nested open subsets `U ≤ D`, the preimage of `U` in `D` is diffeomorphic to `U`. -/
def nestedOpen {U D : TopologicalSpace.Opens M} (h : U ≤ D) :
    (TopologicalSpace.Opens.comap (⟨Subtype.val, continuous_subtypeVal⟩ : C(D, M)) U)
      ≃ₘ^n⟮I, I⟯ U where
  toFun x := ⟨x.val.val, x.property⟩
  invFun u := ⟨⟨u.val, h u.property⟩, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp
    ((contMDiff_subtypeVal (I := I) (U := D)).comp contMDiff_subtypeVal)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff D _).mp contMDiff_subtypeVal)

/-- The diffeomorphism `Diffeomorph.nestedOpen` keeps the underlying point. -/
@[simp]
theorem nestedOpen_apply {U D : TopologicalSpace.Opens M} (h : U ≤ D)
    (x : TopologicalSpace.Opens.comap (⟨Subtype.val, continuous_subtypeVal⟩ : C(D, M)) U) :
    nestedOpen (I := I) (n := n) h x = ⟨x.val.val, x.property⟩ :=
  (rfl)

/-- The inverse of `Diffeomorph.nestedOpen` views a point of `U` in `D`. -/
@[simp]
theorem nestedOpen_symm_apply {U D : TopologicalSpace.Opens M} (h : U ≤ D) (x : U) :
    (nestedOpen (I := I) (n := n) h).symm x = ⟨⟨x.val, h x.property⟩, x.property⟩ :=
  (rfl)

end Diffeomorph

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an open subset `U` of `M`, charted by the restrictions of the charts of `M`,
is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_subtype_val {U : TopologicalSpace.Opens M} :
    IsLocalDiffeomorph I I n (Subtype.val : U → M) := fun x ↦
  (PartialDiffeomorph.subtypeVal I n U ⟨x⟩).isLocalDiffeomorphAt I I n (mem_univ x)

/-- The inclusion of an open subset `U` into a larger open subset `V`, both charted by the
restrictions of the charts of `M`, is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_inclusion {U V : TopologicalSpace.Opens M} (h : U ≤ V) :
    IsLocalDiffeomorph I I n (TopologicalSpace.Opens.inclusion h) := fun x ↦
  -- By definition, `(nestedOpen h).symm` sends `x` to `⟨⟨x.val, h x.property⟩, x.property⟩`.
  -- Projecting with `Subtype.val` therefore gives exactly `Opens.inclusion h x`.
  ((Diffeomorph.nestedOpen (I := I) (n := n) h).symm.isLocalDiffeomorph x).comp
    (hg := isLocalDiffeomorph_subtype_val _)

/-- The inclusion of an open subset has bijective differentials. -/
theorem bijective_mfderiv_subtype_val {U : TopologicalSpace.Opens M} (x : U) :
    Function.Bijective (mfderiv I I (Subtype.val : U → M) x) :=
  ((isLocalDiffeomorph_subtype_val (n := 1) x).isInvertible_mfderiv one_ne_zero).bijective

/-- The differential of the inclusion of an open subset `U` is the identity of the common tangent
space, so pulling a subspace of `T_x M` back along it, at a point `x` of `U`, gives the same
subspace. -/
theorem _root_.Submodule.comap_mfderiv_subtype_val {U : TopologicalSpace.Opens M} {x : U}
    (S : Submodule 𝕜 (TangentSpace I (x : M))) :
    S.comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap = S :=
  Submodule.ext fun v ↦ Iff.of_eq (congrArg (· ∈ S) (Manifold.mfderiv_subtype_val_apply x v))

/-- The differential of the inclusion of `V` in `M` factors through the inclusion of `V` in a
larger open set `U`. -/
theorem mfderiv_subtype_val_inclusion_apply {U V : TopologicalSpace.Opens M} (h : V ≤ U) (y : V)
    (v : TangentSpace I y) :
    mfderiv I I (Subtype.val : U → M) (TopologicalSpace.Opens.inclusion h y)
        (mfderiv I I (TopologicalSpace.Opens.inclusion h) y v) =
      mfderiv I I (Subtype.val : V → M) y v := by
  rw [Manifold.mfderiv_subtype_val_apply, Manifold.mfderiv_subtype_val_apply,
    Manifold.mfderiv_inclusion_apply]

/-- The inclusion of nested open sets has bijective differentials. -/
theorem bijective_mfderiv_inclusion {U V : TopologicalSpace.Opens M} (h : V ≤ U) (y : V) :
    Function.Bijective (mfderiv I I (TopologicalSpace.Opens.inclusion h) y) :=
  ((isLocalDiffeomorph_inclusion (n := 1) h y).isInvertible_mfderiv one_ne_zero).bijective

end TauCeti

namespace IsLocalDiffeomorphAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {f : M → N} {x : M}

/-- A `C^n` local diffeomorphism at `x` agrees with a partial diffeomorphism on its source, which
contains `x` and lies inside any prescribed neighbourhood of `x`. -/
theorem exists_partialDiffeomorph_eqOn (hf : IsLocalDiffeomorphAt I J n f x) {s : Set M}
    (hs : s ∈ nhds x) :
    ∃ Φ : PartialDiffeomorph I J M N n, x ∈ Φ.source ∧ Φ.source ⊆ s ∧ EqOn f Φ Φ.source := by
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp hs
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf
  refine ⟨Φ.restrOpen t ht, ?_⟩
  rw [PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.coe_restrOpen]
  exact ⟨⟨hxΦ, hxt⟩, inter_subset_right.trans hts, hfΦ.mono inter_subset_left⟩

/-- A map between open subsets that agrees with a map `f` of the ambient manifolds has a bijective
differential at every point where `f` is a local diffeomorphism of nonzero smoothness. -/
theorem bijective_mfderiv_of_val_eq {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    {x : U} (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0) {j : U → V}
    (hj : ∀ y, (j y : N) = f y) : Function.Bijective (mfderiv I J j x) := by
  have h : ⇑(mfderiv I J j x) = mfderiv I J f (x : M) :=
    funext fun v ↦ TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq (funext hj) v
  rw [h]
  exact (hf.isInvertible_mfderiv hn).bijective

/-- Being a local diffeomorphism at a point depends only on the germ of the map there. -/
theorem congr_of_eventuallyEq {g : M → N} (hf : IsLocalDiffeomorphAt I J n f x)
    (h : g =ᶠ[nhds x] f) : IsLocalDiffeomorphAt I J n g x := by
  obtain ⟨Φ, hxΦ, hΦs, hfΦ⟩ := hf.exists_partialDiffeomorph_eqOn h
  exact ⟨Φ, hxΦ, fun y hy ↦ (hΦs hy).trans (hfΦ hy)⟩

end IsLocalDiffeomorphAt

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {K : ModelWithCorners 𝕜 E' H'}
  {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

open TopologicalSpace in
/-- **Correcting a partial diffeomorphism on an open subset.**
Let `Ψ` be a `C^n` partial diffeomorphism from `M` to `N` and `Θ : W' ≃ₘ W` a `C^n` diffeomorphism
from an open subset `W'` of `P` onto an open subset `W` of `M`. If `Θ` maps an open subset `U₀`
of `W'` into the source of `Ψ`, then `Ψ ∘ Θ` on `U₀` is a `C^n` diffeomorphism onto an open
subset of `N`. -/
theorem exists_diffeomorph_opens_comp_eq (Ψ : PartialDiffeomorph I J M N n) {W : Opens M}
    {W' : Opens P} (Θ : W' ≃ₘ^n⟮K, I⟯ W) {U₀ : Opens P} (hU₀ : U₀ ≤ W')
    (hΘ : ∀ z : U₀, (Θ (Opens.inclusion hU₀ z) : M) ∈ Ψ.source) :
    ∃ (U₁ : Opens N) (φ : U₀ ≃ₘ^n⟮K, J⟯ U₁),
      Subtype.val ∘ ⇑φ = (Ψ ∘ Subtype.val) ∘ Θ ∘ Opens.inclusion hU₀ := by
  let ι := Opens.inclusion hU₀
  let Φ : U₀ → N := (Ψ ∘ Subtype.val) ∘ Θ ∘ ι
  have hinj : Function.Injective Φ := fun z z' h ↦ by
    have h' := Ψ.toPartialEquiv.injOn (hΘ z) (hΘ z') h
    have hv := congrArg Subtype.val (Θ.injective (Subtype.ext h') : ι z = ι z')
    exact Subtype.ext hv
  have hloc : IsLocalDiffeomorph K J n Φ := fun z ↦
    (TauCeti.isLocalDiffeomorph_inclusion hU₀ z).comp (hg := (Θ.isLocalDiffeomorph _).comp
      (hg := (TauCeti.isLocalDiffeomorph_subtype_val _).comp
        (hg := Ψ.isLocalDiffeomorphAt I J n (hΘ z))))
  exact ⟨hloc.image, hloc.diffeomorphOfInjective hinj,
    funext (IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply hloc hinj)⟩

end PartialDiffeomorph
