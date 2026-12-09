/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# The nonvanishing locus of a section of an invertible sheaf

Let `M` be an invertible sheaf on a scheme `X` and `s` a section of `M` over an open `U`. The
**nonvanishing locus** `X_s` is the set of points `x ∈ U` at which the germ of `s` generates the
stalk `M_x`, equivalently at which `s` does not vanish in the fibre `M_x ⊗ κ(x)`. Over an open `V`
on which `M` is trivialized, `s` is a regular function times the basis section, and `X_s ∩ V` is
the basic open set of that function; in particular `X_s` is open. It generalizes the basic open
set `X_f` of a regular function, the case of the structure sheaf.

These open sets are the ones through which positivity of line bundles is defined: `M` is globally
generated when the sets `X_s` of its global sections cover `X`, and ample when `X` is
quasi-compact and the sets `X_s` that are affine, for global sections `s` of the positive tensor
powers of `M`, cover `X`.

The section `s` is a basis of `M` exactly over its nonvanishing locus: an open `W ⊆ U` lies in
`X_s` if and only if, on every open `W' ⊆ W`, every section of `M` is a unique regular multiple
of the restriction of `s`. In other words, `s` trivializes `M` over `X_s`.

On an affine open `U`, the nonvanishing locus of every section over `U` is affine: over a cover of
`U` by basic opens trivializing `M` it is a basic open of each member. Moreover the sections over
`U` generate every stalk, since the sections over a basic open `D(f) ⊆ U` are the localization at
`f` of the sections over `U`. These are the two facts making every invertible sheaf on an affine
scheme ample.

Pullback of sections commutes with nonvanishing loci for every scheme morphism, and the
nonvanishing locus of a tensor product of sections is the intersection of their loci. Positive
powers of a section retain its nonvanishing locus, in any representative of the tensor-power
class. These operations transport affine nonvanishing neighbourhoods in the study of ampleness.

The pullback, fibre and tensor arguments are adapted from `roed-math/TauCeti-w2-fresh`, branch
`lookahead/StableReduction/relative-ampleness`, commit `efa6fc8f3735`.

For a section of a line bundle on `X`, the image of its nonvanishing locus under
`f : X ⟶ Y` detects exactly which fibers contain a point where the section generates.
This description commutes with arbitrary base change. On reduced fibers it detects
nonzero restriction, while on nonreduced fibers a nonzero section can vanish at every point.

When `X` is integral and `f` is open over an open set `V` meeting its image, every nonzero
section restricts nontrivially after any base change meeting a suitable nonempty open
in `V` (`Scheme.Hom.exists_open_pullbackSections_ne_zero`). In particular this applies
to tensor powers of a twisted canonical line before identifying their restrictions by
adjunction, as in the fiber argument of OpenAI, *The reverse logarithmic Kodaira
inequality and additivity*, §2.2, first paragraph.

For a line bundle `L` whose class in the Picard group is trivial, `L` is only isomorphic to `𝒪_X`,
not equal to it, but the nonvanishing loci of its sections over `U` are still exactly the basic
open sets of the regular functions on `U`. When the global functions on `X` form a field, as on an
integral scheme universally closed over a field (`AlgebraicGeometry.isField_of_universallyClosed`),
a global section of `L` therefore vanishes either everywhere or nowhere.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus`: the open set `X_s` of points at which the
  germ of `s` generates the stalk.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_basicOpen`: on the domain of a rank-one
  trivialization, `X_s` is the basic open set of the coordinate of `s`;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_map` and
  `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_smul`: restriction intersects `X_s` with the
  smaller open, and `X_{r s} = X_r ∩ X_s` for a regular function `r`;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_bot_iff`: on a reduced scheme, `X_s` is
  empty only for `s = 0`;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_bot_of_mem_smul_top`: on a scheme over
  `S`, `X_s` is empty for a section `s ∈ J • Γ(M, U)` with `J` an ideal of nilpotent elements of
  `S`;
* `AlgebraicGeometry.Scheme.Modules.le_nonvanishingLocus_iff`: `s` is a basis of `M` exactly over
  open subsets of `X_s`;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_hom_app`: the nonvanishing locus is
  invariant under isomorphisms of invertible sheaves;
* `AlgebraicGeometry.Scheme.Modules.range_nonvanishingLocus_eq_of_iso`: isomorphic invertible
  sheaves have the same nonvanishing loci of sections over each open;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_unit`: on the structure sheaf, `X_r` is the
  basic open set of the regular function `r`;
* `AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus`: if `s|_V = f • e` with
  `e` nonvanishing on `V`, then `X_s ∩ V` is the basic open set of `f`, so that the germ of `f` at
  a point of `V` is a unit exactly where `s` generates
  (`AlgebraicGeometry.Scheme.Modules.isUnit_germ_iff_mem_nonvanishingLocus`);
* `AlgebraicGeometry.Scheme.Modules.quasiSeparatedSpace_of_forall_isAffineOpen_nonvanishingLocus`:
  a scheme covered by affine nonvanishing loci of global sections of `M` is quasi-separated;
* `AlgebraicGeometry.IsAffineOpen.nonvanishingLocus`: on an affine open, `X_s` is affine;
  `AlgebraicGeometry.IsAffineOpen.inf_nonvanishingLocus`: if `V` is affine and `V ≤ W`,
  then `V ∩ X_t` is affine for a section `t` over `W`;
* `AlgebraicGeometry.Scheme.Modules.exists_eq_mul_of_isAffineOpen_nonvanishingLocus`: if `X_s` is
  affine, every function on `X_s ∩ X_t` is a product of functions on `X_s` and on `X_t`;
* `AlgebraicGeometry.Scheme.Modules.isSeparated_of_forall_isAffineOpen_nonvanishingLocus`: a scheme
  covered by affine nonvanishing loci of global sections of `M` is separated;
* `AlgebraicGeometry.Scheme.Modules.isAffineHom_nonvanishingLocus_ι`: the inclusion of the
  nonvanishing locus of a global section is affine;
* `AlgebraicGeometry.Scheme.Modules.isCompact_nonvanishingLocus`: the nonvanishing locus of a
  section over a quasi-compact open is quasi-compact;
* `AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus_of_isAffineOpen`: every point of
  an affine open `U` lies in `X_s` for some section `s` over `U`;
* `AlgebraicGeometry.Scheme.Modules.exists_basicOpen_inf_nonvanishingLocus_eq`: on a
  quasi-compact quasi-separated open `U`, for every section `t` over `X_g ⊆ U` some section `s`
  over `U` satisfies `X_g ∩ X_s = X_t`;
* `AlgebraicGeometry.Scheme.Modules.exists_finset_iSup_nonvanishingLocus_eq_top`: on a
  quasi-compact scheme, finitely many nonvanishing loci from a pointwise cover already cover it;
* `AlgebraicGeometry.Scheme.Modules.mem_nonvanishingLocus_sub`: subtracting a section vanishing
  at `x` from one generating at `x` leaves a section generating at `x`;
* `AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_pullbackSections` and
  `AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_restrictAppIso_inv`: the nonvanishing locus
  of a pulled-back or restricted section is the preimage;
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_ne_zero_of_nonvanishingLocus_eq_top`: a nowhere
  vanishing section pulls back to a nonzero section on a nonempty scheme;
* `CategoryTheory.IsPullback.nonvanishingLocus_pullbackSections_ne_bot_iff`,
  `CategoryTheory.IsPullback.pullbackSections_ne_zero` and
  `CategoryTheory.IsPullback.pullbackSections_ne_zero_iff`: criteria for generation somewhere
  and nonzero restriction after base change.
* `AlgebraicGeometry.Scheme.Hom.exists_open_pullbackSections_ne_zero`: generic nonvanishing
  over an open set on which the morphism is open.
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isDominant`: on a reduced scheme,
  pullback of sections along a dominant morphism is injective;
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isSchemeTheoreticallyDominant`:
  pulling back sections of an invertible sheaf along a quasi-compact scheme-theoretically dominant
  morphism is injective;
* `AlgebraicGeometry.Scheme.Hom.preimage_nonvanishingLocus_eq_of_iso`: two morphisms along which
  the pullbacks of `M` are identified, compatibly with the pullbacks of a global section `s`, have
  the same preimage of `X_s`;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_tmulRight` and
  `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_tensorPowSection`: `X_{s ⊗ t} = X_s ∩ X_t`,
  and `X_{sᵏ} = X_s` for `k > 0`;
* `AlgebraicGeometry.Scheme.Modules.tmulRight_ne_zero`: on a reduced irreducible scheme, the tensor
  product of nonzero sections is nonzero;
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_mulTensorPowSections` and
  `AlgebraicGeometry.Scheme.Modules.mulTensorPowSections_ne_zero`: the same two facts for the
  product of sections of tensor powers;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow`: every
  representative of the class `(mk L₀)ᵏ`, with `k > 0`, has a section with the same
  nonvanishing locus as `s₀`;
* `InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one`:
  the nonvanishing loci of sections of a line bundle of trivial class are the basic open sets;
* `InvertibleSheaf.pullback_ι_mk_eq_one_iff`: the restriction of a line bundle to an open `V` is
  trivial exactly when some section over `V` vanishes nowhere on `V`;
* `InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one`:
  when `Γ(X, ⊤)` is a field, a global section of a line bundle of trivial class vanishes
  everywhere or nowhere;
* `InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField`: on an integral scheme whose global
  functions form a field, a line bundle is trivial exactly when it and a line bundle of the
  inverse class both have nonzero global sections.

## References

* The Stacks Project, Tag 01CT (the open `X_s` attached to a section of an invertible sheaf) and
  Tag 01PS (ample invertible sheaves).
* The Stacks Project, *Properties of Schemes*, the section on ample invertible sheaves (around
  Tag 01PS), for the affineness of `X_s` on an affine scheme.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 7.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (M : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- On the domain of a rank-one trivialization, the germ of a section generates the stalk exactly
when the germ of its coordinate is a unit of the local ring. -/
theorem span_germ_eq_top_iff_isUnit {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : W ⟶ V)
    (s : Γ(M, W)) {x : X} (hx : x ∈ W) :
    Submodule.span (X.presheaf.stalk x) {M.presheaf.germ W x hx s} = ⊤ ↔
      IsUnit (X.presheaf.germ W x hx (trivializationCoordinate M t i s)) := by
  conv_lhs => rw [eq_trivializationCoordinate_smul_map_trivializationGenerator M t i s]
  rw [germ_smul, TopCat.Presheaf.germ_res_apply, span_smul_eq_top_iff,
    span_germ_trivializationGenerator M x t (i.le hx)]
  exact and_iff_left rfl

/-- The **nonvanishing locus** `X_s` of a section `s` of an invertible sheaf over `U`: the open
set of points of `U` at which the germ of `s` generates the stalk. -/
def nonvanishingLocus {U : X.Opens} (s : Γ(M, U)) : X.Opens where
  carrier := {x | ∃ hx : x ∈ U,
    Submodule.span (X.presheaf.stalk x) {M.presheaf.germ U x hx s} = ⊤}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hx⟩
    obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M x
    let i : U ⊓ V ⟶ V := homOfLE inf_le_right
    let j : U ⊓ V ⟶ U := homOfLE inf_le_left
    -- Near `x`, the locus contains the basic open set of the coordinate of `s`.
    have key {y : X} (hy : y ∈ U ⊓ V) :
        Submodule.span (X.presheaf.stalk y) {M.presheaf.germ U y (j.le hy) s} = ⊤ ↔
          y ∈ X.basicOpen (trivializationCoordinate M t i (M.presheaf.map j.op s)) := by
      rw [X.mem_basicOpen _ _ hy, ← span_germ_eq_top_iff_isUnit M t i _ hy,
        TopCat.Presheaf.germ_res_apply]
    exact ⟨_, fun y hy ↦ ⟨_, (key (X.basicOpen_le _ hy)).mpr hy⟩, (X.basicOpen _).isOpen,
      (key ⟨hxU, hxV⟩).mp hx⟩

variable {M}

/-- A point lies in the nonvanishing locus of `s` exactly when it lies in the domain of `s` and the
germ of `s` there generates the stalk. -/
theorem mem_nonvanishingLocus_iff {U : X.Opens} {s : Γ(M, U)} {x : X} :
    x ∈ M.nonvanishingLocus s ↔
      ∃ hx : x ∈ U, Submodule.span (X.presheaf.stalk x) {M.presheaf.germ U x hx s} = ⊤ :=
  Iff.rfl

/-- A point of the domain of `s` lies in its nonvanishing locus exactly when the germ of `s`
generates the stalk there. -/
theorem mem_nonvanishingLocus_iff_of_mem {U : X.Opens} {s : Γ(M, U)} {x : X} (hx : x ∈ U) :
    x ∈ M.nonvanishingLocus s ↔
      Submodule.span (X.presheaf.stalk x) {M.presheaf.germ U x hx s} = ⊤ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- The nonvanishing locus of a section over `U` is contained in `U`. -/
theorem nonvanishingLocus_le {U : X.Opens} (s : Γ(M, U)) : M.nonvanishingLocus s ≤ U :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- On the domain of a rank-one trivialization, the nonvanishing locus of a section is the basic
open set of its coordinate. -/
theorem nonvanishingLocus_eq_basicOpen {U V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : U ⟶ V)
    (s : Γ(M, U)) :
    M.nonvanishingLocus s = X.basicOpen (trivializationCoordinate M t i s) := by
  ext x
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (X.mem_basicOpen _ _ hx).mpr ((span_germ_eq_top_iff_isUnit M t i s hx).mp h)
  · have hx := X.basicOpen_le _ h
    exact ⟨hx, (span_germ_eq_top_iff_isUnit M t i s hx).mpr ((X.mem_basicOpen _ _ hx).mp h)⟩

/-- The nonvanishing locus of a restricted section is the intersection of the smaller open with
the nonvanishing locus of the section. -/
@[simp]
theorem nonvanishingLocus_map {U W : X.Opens} (j : W ⟶ U) (s : Γ(M, U)) :
    M.nonvanishingLocus (M.presheaf.map j.op s) = W ⊓ M.nonvanishingLocus s := by
  ext x
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, j.le hx, ?_⟩, fun ⟨hx, _, h⟩ ↦ ⟨hx, ?_⟩⟩
  · rwa [TopCat.Presheaf.germ_res_apply] at h
  · rwa [TopCat.Presheaf.germ_res_apply]

/-- The nonvanishing locus of a regular multiple `r • s` is the intersection of the basic open set
of `r` with the nonvanishing locus of `s`. -/
@[simp]
theorem nonvanishingLocus_smul {U : X.Opens} (r : Γ(X, U)) (s : Γ(M, U)) :
    M.nonvanishingLocus (r • s) = X.basicOpen r ⊓ M.nonvanishingLocus s := by
  ext x
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, fun ⟨hr, hx, h⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [germ_smul, span_smul_eq_top_iff] at h
    exact ⟨(X.mem_basicOpen _ _ hx).mpr h.1, hx, h.2⟩
  · rw [germ_smul, span_smul_eq_top_iff]
    exact ⟨(X.mem_basicOpen _ _ hx).mp hr, h⟩

/-- The zero section vanishes everywhere. -/
@[simp]
theorem nonvanishingLocus_zero (U : X.Opens) : M.nonvanishingLocus (0 : Γ(M, U)) = ⊥ := by
  rw [← zero_smul Γ(X, U) (0 : Γ(M, U)), nonvanishingLocus_smul, X.basicOpen_zero, bot_inf_eq]

/-- A sum of sections can generate a rank-one stalk only where one summand generates it. -/
theorem nonvanishingLocus_add_le {U : X.Opens} (s t : Γ(M, U)) :
    M.nonvanishingLocus (s + t) ≤ M.nonvanishingLocus s ⊔ M.nonvanishingLocus t := by
  intro x hx
  obtain ⟨V, e, hxV⟩ := exists_mem_trivialization M x
  let i : U ⊓ V ⟶ V := homOfLE inf_le_right
  let j : U ⊓ V ⟶ U := homOfLE inf_le_left
  have hxsum : x ∈ M.nonvanishingLocus (M.presheaf.map j.op (s + t)) := by
    rw [nonvanishingLocus_map]
    exact ⟨⟨nonvanishingLocus_le _ hx, hxV⟩, hx⟩
  rw [nonvanishingLocus_eq_basicOpen e i, map_add, map_add] at hxsum
  have hle := X.basicOpen_add_le (trivializationCoordinate M e i (M.presheaf.map j.op s))
    (trivializationCoordinate M e i (M.presheaf.map j.op t))
  have hxs := hle hxsum
  rw [← nonvanishingLocus_eq_basicOpen e i, ← nonvanishingLocus_eq_basicOpen e i,
    nonvanishingLocus_map, nonvanishingLocus_map] at hxs
  rcases hxs with hs | ht
  · exact Or.inl hs.2
  · exact Or.inr ht.2

/-- A section in the span of a family generates only on their combined nonvanishing locus. -/
theorem nonvanishingLocus_le_iSup_of_mem_span {U : X.Opens} {ι : Type*}
    (s : ι → Γ(M, U)) (t : Γ(M, U)) (ht : t ∈ Submodule.span Γ(X, U) (Set.range s)) :
    M.nonvanishingLocus t ≤ ⨆ i, M.nonvanishingLocus (s i) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    exact le_iSup (fun i ↦ M.nonvanishingLocus (s i)) i
  | zero =>
    rw [nonvanishingLocus_zero]
    exact bot_le
  | add a b _ _ ha hb => exact (nonvanishingLocus_add_le a b).trans (sup_le ha hb)
  | smul r a _ ha =>
    rw [nonvanishingLocus_smul]
    exact inf_le_right.trans ha

/-- A spanning family and all sections have the same union of nonvanishing loci. -/
theorem iSup_nonvanishingLocus_eq_of_span_eq_top {U : X.Opens} {ι : Type*}
    (s : ι → Γ(M, U)) (hspan : Submodule.span Γ(X, U) (Set.range s) = ⊤) :
    (⨆ i, M.nonvanishingLocus (s i)) = ⨆ t : Γ(M, U), M.nonvanishingLocus t := by
  exact le_antisymm (iSup_le fun i ↦ le_iSup (fun t ↦ M.nonvanishingLocus t) (s i))
    (iSup_le fun t ↦ nonvanishingLocus_le_iSup_of_mem_span s t (hspan.symm ▸ Submodule.mem_top))

/-- **A section vanishing everywhere is zero on a reduced scheme.** The nonvanishing locus of a
section `s` of an invertible sheaf over `U` is empty exactly when `s = 0`. -/
@[simp]
theorem nonvanishingLocus_eq_bot_iff [IsReduced X] {U : X.Opens} (s : Γ(M, U)) :
    M.nonvanishingLocus s = ⊥ ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ nonvanishingLocus_zero U⟩
  refine TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) U
    s 0 fun x hx ↦ ?_
  -- On a trivializing open around `x`, the nonvanishing locus of `s` is the basic open set of its
  -- coordinate, which is empty; so the coordinate vanishes, as the scheme is reduced.
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M x
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  have hcoord : trivializationCoordinate M t j (M.presheaf.map i.op s) = 0 := by
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff, ← nonvanishingLocus_eq_basicOpen t j,
      nonvanishingLocus_map, h, inf_bot_eq]
  have hzero : M.presheaf.map i.op s = 0 := (LinearEquiv.map_eq_zero_iff _).mp hcoord
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf i x ⟨hx, hxV⟩, hzero, map_zero, map_zero]

/-- The basis section of a rank-one trivialization over `V` vanishes nowhere on `V`. -/
@[simp]
theorem nonvanishingLocus_trivializationGenerator {V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) :
    M.nonvanishingLocus (trivializationGenerator M t) = V := by
  rw [nonvanishingLocus_eq_basicOpen t (𝟙 V), trivializationCoordinate_trivializationGenerator,
    X.basicOpen_one]

/-- A section is a nonzerodivisor for the regular functions over any open contained in its
nonvanishing locus. -/
theorem injective_smul_of_le_nonvanishingLocus {U : X.Opens} {s : Γ(M, U)}
    (h : U ≤ M.nonvanishingLocus s) : Function.Injective fun r : Γ(X, U) ↦ r • s := by
  intro r r' hrr'
  refine TopCat.Presheaf.section_ext X.sheaf U r r' fun x hx ↦ ?_
  have hs := (mem_nonvanishingLocus_iff_of_mem hx).mp (h hx)
  refine (bijective_toSpanSingleton_of_span_eq_top M x hs).1 ?_
  have hgerm := congrArg (M.presheaf.germ U x hx) hrr'
  simp only [germ_smul] at hgerm
  exact hgerm

/-- Every section over an open contained in the nonvanishing locus of `s` is a regular multiple
of `s`. -/
theorem surjective_smul_of_le_nonvanishingLocus {U : X.Opens} {s : Γ(M, U)}
    (h : U ≤ M.nonvanishingLocus s) : Function.Surjective fun r : Γ(X, U) ↦ r • s := by
  intro m
  -- Near each point `x` of `U`, the germ of `m` is a multiple of the germ of `s`, so `m` is a
  -- multiple `r x • s` on a neighbourhood `N x ⊆ U` of `x`.
  have hloc (x : U) : ∃ (N : X.Opens) (_ : (x : X) ∈ N) (k : N ⟶ U) (r : Γ(X, N)),
      r • M.presheaf.map k.op s = M.presheaf.map k.op m := by
    have hs := (mem_nonvanishingLocus_iff_of_mem x.property).mp (h x.property)
    obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hs
        (M.presheaf.germ U x x.property m)
    obtain ⟨W, hxW, r, rfl⟩ := X.presheaf.exists_germ_eq a
    let p : W ⊓ U ⟶ W := homOfLE inf_le_left
    let q : W ⊓ U ⟶ U := homOfLE inf_le_right
    have hxWU : (x : X) ∈ W ⊓ U := ⟨hxW, x.property⟩
    have ha' : M.presheaf.germ (W ⊓ U) x hxWU
        (X.presheaf.map p.op r • M.presheaf.map q.op s) =
          M.presheaf.germ (W ⊓ U) x hxWU (M.presheaf.map q.op m) := by
      rw [germ_smul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply]
      exact ha
    obtain ⟨N, hxN, k, k', hk⟩ := M.presheaf.germ_eq _ hxWU hxWU _ _ ha'
    rw [Subsingleton.elim k' k] at hk
    refine ⟨N, hxN, k ≫ q, X.presheaf.map (k ≫ p).op r, ?_⟩
    simpa only [map_smul, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hk
  choose N hxN k r hr using hloc
  have hcover : U ≤ iSup N := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩
  -- The local coefficients agree on overlaps, because `s` is a nonzerodivisor there.
  have hres {x : U} {O : X.Opens} (j : O ⟶ N x) (a : O ⟶ U) :
      X.presheaf.map j.op (r x) • M.presheaf.map a.op s = M.presheaf.map a.op m := by
    obtain rfl : a = j ≫ k x := Subsingleton.elim _ _
    have hx := congrArg (M.presheaf.map j.op) (hr x)
    simpa only [map_smul, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hx
  obtain ⟨c, hc, -⟩ : ∃! c : Γ(X, U), ∀ x, X.presheaf.map (k x).op c = r x :=
    X.sheaf.existsUnique_gluing' N U k hcover r fun x y ↦ by
      let a : N x ⊓ N y ⟶ U := Opens.infLELeft _ _ ≫ k x
      have ha : N x ⊓ N y ≤ M.nonvanishingLocus (M.presheaf.map a.op s) := by
        rw [nonvanishingLocus_map]
        exact le_inf le_rfl (a.le.trans h)
      exact injective_smul_of_le_nonvanishingLocus ha
        ((hres _ a).trans (hres (Opens.infLERight _ _) a).symm)
  -- The glued coefficient works, since both sides have the same germ at every point of `U`.
  refine ⟨c, TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U _ _ fun x hx ↦ ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (k ⟨x, hx⟩) _ (hxN ⟨x, hx⟩),
    ← TopCat.Presheaf.germ_res_apply M.presheaf (k ⟨x, hx⟩) _ (hxN ⟨x, hx⟩)]
  exact congrArg _ ((map_smul M _ c s).trans
    ((congrArg (· • _) (hc ⟨x, hx⟩)).trans (hr ⟨x, hx⟩)))

/-- **A section is a basis exactly over its nonvanishing locus.** An open `W ⊆ U` lies in the
nonvanishing locus of `s` if and only if, on every open `W' ⊆ W`, every section of `M` is a unique
regular multiple of the restriction of `s`. -/
theorem le_nonvanishingLocus_iff {U W : X.Opens} (s : Γ(M, U)) (i : W ⟶ U) :
    W ≤ M.nonvanishingLocus s ↔ ∀ (W' : X.Opens) (j : W' ⟶ W),
      Function.Bijective fun r : Γ(X, W') ↦ r • M.presheaf.map (j ≫ i).op s := by
  refine ⟨fun h W' j ↦ ?_, fun h x hxW ↦ ⟨i.le hxW, ?_⟩⟩
  · have h' : W' ≤ M.nonvanishingLocus (M.presheaf.map (j ≫ i).op s) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl (j.le.trans h)
    exact ⟨injective_smul_of_le_nonvanishingLocus h', surjective_smul_of_le_nonvanishingLocus h'⟩
  · -- Every germ of `M` at `x` is the germ of a section over an open `W' ⊆ W`, which is a multiple
    -- of the restriction of `s`.
    refine (Submodule.span_singleton_eq_top_iff _ _).mpr fun m ↦ ?_
    obtain ⟨W'', hxW'', m, rfl⟩ := M.presheaf.exists_germ_eq m
    let j : W'' ⊓ W ⟶ W := homOfLE inf_le_right
    let k : W'' ⊓ W ⟶ W'' := homOfLE inf_le_left
    have hx : x ∈ W'' ⊓ W := ⟨hxW'', hxW⟩
    obtain ⟨r, hr⟩ := (h _ j).2 (M.presheaf.map k.op m)
    beta_reduce at hr
    refine ⟨X.presheaf.germ _ x hx r, ?_⟩
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf (j ≫ i) _ hx, ← germ_smul, hr,
      TopCat.Presheaf.germ_res_apply]

/-- Two sections with full nonvanishing locus differ by multiplication by a unit. -/
theorem exists_units_smul_eq_of_nonvanishingLocus_eq {U : X.Opens} {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {s t : Γ(M, U)}
    (hs : M.nonvanishingLocus s = U) (ht : M.nonvanishingLocus t = U) :
    ∃ a : Γ(X, U)ˣ, (a : Γ(X, U)) • t = s := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) t)
    ⟨injective_smul_of_le_nonvanishingLocus ht.ge, surjective_smul_of_le_nonvanishingLocus ht.ge⟩
  exact e.symm.exists_units_smul_eq_of_span_singleton_eq_top
    ((Submodule.span_singleton_eq_top_iff _ _).mpr (surjective_smul_of_le_nonvanishingLocus ht.ge))
    ((Submodule.span_singleton_eq_top_iff _ _).mpr (surjective_smul_of_le_nonvanishingLocus hs.ge))

/-- Restricting a nowhere-vanishing section gives a nowhere-vanishing section. -/
theorem nonvanishingLocus_map_eq {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U W : X.Opens} (j : W ⟶ U) {s : Γ(M, U)} (hs : M.nonvanishingLocus s = U) :
    M.nonvanishingLocus (M.presheaf.map j.op s) = W := by
  rw [nonvanishingLocus_map, hs, inf_eq_left.mpr j.le]

/-- Multiplying a section by a unit preserves its nonvanishing locus. -/
@[simp high]
theorem nonvanishingLocus_units_smul {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U : X.Opens} (a : Γ(X, U)ˣ) (s : Γ(M, U)) :
    M.nonvanishingLocus ((a : Γ(X, U)) • s) = M.nonvanishingLocus s := by
  rw [nonvanishingLocus_smul, X.basicOpen_of_isUnit a.isUnit,
    inf_eq_right.mpr (nonvanishingLocus_le s)]

/-- A nowhere-vanishing section freely generates the sections on each smaller open. -/
theorem bijective_smul_of_nonvanishingLocus_eq {U : X.Opens} {a : Γ(M, U)}
    (ha : M.nonvanishingLocus a = U) (W : X.Opens) (j : W ⟶ U) :
    Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map j.op a := by
  simpa only [Category.comp_id] using (le_nonvanishingLocus_iff a (𝟙 U)).mp ha.ge W j

/-- A nowhere-vanishing global section induces an isomorphism from the structure sheaf. -/
theorem isIso_unitHomEquivTop_symm_of_nonvanishingLocus_eq_top {s : Γ(M, ⊤)}
    (hs : M.nonvanishingLocus s = ⊤) : IsIso (M.unitHomEquivTop.symm s) :=
  M.isIso_unitHomEquivTop_symm_of_bijective s fun U ↦
    bijective_smul_of_nonvanishingLocus_eq hs U U.leTop

/-- Two nowhere-vanishing sections on the same open give an isomorphism between the restricted
line bundles that carries the first section to the second. -/
noncomputable def frameIso {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U) :
    M.over U ≅ N.over U :=
  (TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul a
    (bijective_smul_of_nonvanishingLocus_eq ha)).symm ≪≫
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul b (bijective_smul_of_nonvanishingLocus_eq hb)

/-- Swapping the two frames gives the inverse frame isomorphism. -/
@[simp]
theorem frameIso_symm {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U) :
    (frameIso ha hb).symm = frameIso hb ha := by
  simp only [frameIso, Iso.trans_symm, Iso.symm_symm_eq]

/-- On each subopen, the frame isomorphism preserves the scalar coefficient of a section
in the two frames. -/
@[simp]
theorem frameIso_hom_apply {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U W : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U)
    (j : W ⟶ U) (r : Γ(X, W)) :
    (frameIso ha hb).hom.val.app (op (Over.mk j)) (r • M.presheaf.map j.op a) =
      r • N.presheaf.map j.op b := by
  let e := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul a
    (bijective_smul_of_nonvanishingLocus_eq ha)
  let f := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul b
    (bijective_smul_of_nonvanishingLocus_eq hb)
  let J := op (Over.mk j)
  have he : e.hom.val.app J r = r • M.presheaf.map j.op a :=
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app a
      (bijective_smul_of_nonvanishingLocus_eq ha) (Over.mk j) r
  have hf : f.hom.val.app J r = r • N.presheaf.map j.op b :=
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app b
      (bijective_smul_of_nonvanishingLocus_eq hb) (Over.mk j) r
  simp only [frameIso, Iso.trans_hom, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    Iso.symm_hom]
  rw [← he]
  have h : e.inv.val.app J (e.hom.val.app J r) = r :=
    Iso.hom_inv_id_apply ((SheafOfModules.evaluation (X.ringCatSheaf.over U) J).mapIso e) r
  exact (congrArg (f.hom.val.app J) h).trans hf

/-- The inverse frame isomorphism preserves scalar coefficients on each subopen. -/
@[simp]
theorem frameIso_inv_apply {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U W : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U)
    (j : W ⟶ U) (r : Γ(X, W)) :
    (frameIso ha hb).inv.val.app (op (Over.mk j)) (r • N.presheaf.map j.op b) =
      r • M.presheaf.map j.op a := by
  simpa only [← Iso.symm_hom (frameIso ha hb), frameIso_symm] using
    frameIso_hom_apply hb ha j r

/-- The forward map carries the restricted source frame to the restricted target frame. -/
@[simp]
theorem frameIso_hom_apply_map {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U W : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U)
    (j : W ⟶ U) :
    (frameIso ha hb).hom.val.app (op (Over.mk j)) (M.presheaf.map j.op a) =
      N.presheaf.map j.op b := by
  simpa only [one_smul] using frameIso_hom_apply ha hb j 1

/-- The inverse map carries the restricted target frame to the restricted source frame. -/
@[simp]
theorem frameIso_inv_apply_map {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U W : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U)
    (j : W ⟶ U) :
    (frameIso ha hb).inv.val.app (op (Over.mk j)) (N.presheaf.map j.op b) =
      M.presheaf.map j.op a := by
  simpa only [one_smul] using frameIso_inv_apply ha hb j 1

/-- At the identity open, the forward frame isomorphism sends the source frame to the target. -/
@[simp]
theorem frameIso_hom_apply_self {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U) :
    (frameIso ha hb).hom.val.app (op (Over.mk (𝟙 U))) a = b := by
  simpa only [op_id, M.presheaf.map_id, N.presheaf.map_id, ConcreteCategory.id_apply] using
    frameIso_hom_apply_map ha hb (𝟙 U)

/-- At the identity open, the inverse frame isomorphism sends the target frame to the source. -/
@[simp]
theorem frameIso_inv_apply_self {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U) :
    (frameIso ha hb).inv.val.app (op (Over.mk (𝟙 U))) b = a := by
  simpa only [op_id, N.presheaf.map_id, M.presheaf.map_id, ConcreteCategory.id_apply] using
    frameIso_inv_apply_map ha hb (𝟙 U)

/-- The nonvanishing locus is invariant under isomorphisms of invertible sheaves. -/
@[simp]
theorem nonvanishingLocus_hom_app {N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (φ : M ≅ N) {U : X.Opens}
    (s : Γ(M, U)) :
    N.nonvanishingLocus (φ.hom.app U s) = M.nonvanishingLocus s := by
  have hnat {W W' : X.Opens} (j : W' ⟶ W) (y : Γ(M, W)) :
      φ.hom.app W' (M.presheaf.map j.op y) = N.presheaf.map j.op (φ.hom.app W y) := by
    simpa only [mapPresheaf_app, unop_op] using φ.hom.mapPresheaf.naturality_apply j.op y
  -- Multiplication by the image of `s` is multiplication by `s` followed by the bijection `φ`.
  have hbij {W' : X.Opens} (i : W' ⟶ U) :
      (Function.Bijective fun r : Γ(X, W') ↦ r • N.presheaf.map i.op (φ.hom.app U s)) ↔
        Function.Bijective fun r : Γ(X, W') ↦ r • M.presheaf.map i.op s := by
    have hφ : Function.Bijective (φ.hom.app W') :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    have heq : (fun r : Γ(X, W') ↦ r • N.presheaf.map i.op (φ.hom.app U s)) =
        φ.hom.app W' ∘ fun r : Γ(X, W') ↦ r • M.presheaf.map i.op s := by
      ext r
      simp [hnat]
    rw [heq, Function.Bijective.of_comp_iff' hφ]
  refine le_antisymm ?_ ?_
  · refine (le_nonvanishingLocus_iff s (homOfLE (nonvanishingLocus_le _))).mpr fun W' j ↦ ?_
    rw [← hbij]
    exact (le_nonvanishingLocus_iff _ (homOfLE (nonvanishingLocus_le _))).mp le_rfl W' j
  · refine (le_nonvanishingLocus_iff _ (homOfLE (nonvanishingLocus_le _))).mpr fun W' j ↦ ?_
    rw [hbij]
    exact (le_nonvanishingLocus_iff s (homOfLE (nonvanishingLocus_le _))).mp le_rfl W' j

/-- Isomorphic invertible sheaves have the same nonvanishing loci of sections over `U`: the set of
opens `X_s`, for `s` a section over `U`, is invariant under isomorphism. -/
theorem range_nonvanishingLocus_eq_of_iso {N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (φ : M ≅ N) (U : X.Opens) :
    Set.range (M.nonvanishingLocus (U := U)) = Set.range (N.nonvanishingLocus (U := U)) := by
  ext V
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨φ.hom.app U s, (nonvanishingLocus_hom_app φ s).trans hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨φ.symm.hom.app U s, (nonvanishingLocus_hom_app φ.symm s).trans hs⟩⟩

/-- If `e` vanishes nowhere on `V ≤ U` and `s|_V = f • e`, then `X_s ∩ V` is the basic open set
of `f`. -/
theorem basicOpen_eq_inf_nonvanishingLocus {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U))
    {e : Γ(M, V)} (he : V ≤ M.nonvanishingLocus e) {f : Γ(X, V)}
    (hf : f • e = M.presheaf.map i.op s) : X.basicOpen f = V ⊓ M.nonvanishingLocus s := by
  rw [← inf_eq_left.mpr ((X.basicOpen_le f).trans he), ← nonvanishingLocus_smul, hf,
    nonvanishingLocus_map]

/-- If `e` vanishes nowhere on `V ≤ U` and `s|_V = f • e`, then at a point `x ∈ V` the germ of
`f` is a unit exactly when `s` generates `M` at `x`. -/
theorem isUnit_germ_iff_mem_nonvanishingLocus {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U))
    {e : Γ(M, V)} (he : V ≤ M.nonvanishingLocus e) {f : Γ(X, V)}
    (hf : f • e = M.presheaf.map i.op s) {x : X} (hx : x ∈ V) :
    IsUnit (X.presheaf.germ V x hx f) ↔ x ∈ M.nonvanishingLocus s := by
  rw [← X.mem_basicOpen f x hx, basicOpen_eq_inf_nonvanishingLocus i s he hf]
  exact and_iff_right hx

/-- On the structure sheaf `𝒪_X`, regarded as an invertible sheaf, the nonvanishing locus of a
regular function `r` is its basic open set `X_r`. -/
@[simp]
theorem nonvanishingLocus_unit {U : X.Opens} (r : Γ(X, U)) :
    nonvanishingLocus (SheafOfModules.unit X.ringCatSheaf)
      (show Γ(SheafOfModules.unit X.ringCatSheaf, U) from r) = X.basicOpen r := by
  -- The sections of `𝒪_X` over an open `W` are, by definition, the regular functions on `W`,
  -- on which `Γ(X, W)` acts by multiplication and restriction is restriction of functions;
  -- the `show` in the statement and the term `h a` below use this identification.
  let one : Γ(SheafOfModules.unit X.ringCatSheaf, U) := (1 : Γ(X, U))
  have hone : nonvanishingLocus (SheafOfModules.unit X.ringCatSheaf) one = U := by
    refine le_antisymm (nonvanishingLocus_le one) ((le_nonvanishingLocus_iff one (𝟙 U)).mpr ?_)
    intro W j
    have h (a : Γ(X, W)) : a * X.presheaf.map (j ≫ 𝟙 U).op 1 = a := by rw [map_one, mul_one]
    exact ⟨fun a b hab ↦ (h a).symm.trans (hab.trans (h b)), fun a ↦ ⟨a, h a⟩⟩
  convert nonvanishingLocus_smul (M := SheafOfModules.unit X.ringCatSheaf) r one using 1
  · exact congrArg _ (mul_one r).symm
  · rw [hone]
    exact (inf_eq_left.mpr (X.basicOpen_le r)).symm

/-- **Nonvanishing loci in an affine open are affine.** If `U` is an affine open of `X`, then the
nonvanishing locus `X_s` of every section `s` of an invertible sheaf over `U` is affine. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.nonvanishingLocus {U : X.Opens}
    (hU : IsAffineOpen U) (s : Γ(M, U)) : IsAffineOpen (M.nonvanishingLocus s) := by
  -- Cover `U` by basic opens `D(f)` on which `M` is trivial; on each of them `X_s` is the basic
  -- open of the coordinate of `s`, so affine.
  have H (x : U) : ∃ f : Γ(X, U), (x : X) ∈ X.basicOpen f ∧
      IsAffineOpen (M.nonvanishingLocus s ⊓ X.basicOpen f) := by
    obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M x
    obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ x.property
    refine ⟨f, hxf, ?_⟩
    rw [inf_comm, ← nonvanishingLocus_map (homOfLE (X.basicOpen_le f)),
      nonvanishingLocus_eq_basicOpen t (homOfLE hfV)]
    exact (hU.basicOpen f).basicOpen _
  choose f hxf hf using H
  -- The restrictions of the functions `f` to `X_s` generate the unit ideal, and their basic opens
  -- are the affine opens `X_s ∩ D(f)`.
  let j : M.nonvanishingLocus s ⟶ U := homOfLE (M.nonvanishingLocus_le s)
  refine isAffineOpen_of_isAffineOpen_basicOpen _ (X.presheaf.map j.op '' Set.range f) ?_ ?_
  · rw [← Ideal.map_span, (hU.self_le_iSup_basicOpen_iff (s := Set.range f)).mp, Ideal.map_top]
    exact fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨f ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, hxf ⟨x, hx⟩⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [X.basicOpen_res]
    exact hf x

/-- The intersection of an affine open `V ≤ W` with the nonvanishing locus of a section over `W` is
affine: it is the nonvanishing locus of the restriction of the section to `V`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.inf_nonvanishingLocus {V W : X.Opens}
    (hV : IsAffineOpen V) (hVW : V ≤ W) (t : Γ(M, W)) :
    IsAffineOpen (V ⊓ M.nonvanishingLocus t) := by
  rw [← nonvanishingLocus_map (homOfLE hVW) t]
  exact hV.nonvanishingLocus _

/-- **Functions on the intersection of two nonvanishing loci.** Let `s` and `t` be sections over
`U` of an invertible sheaf with `X_s` affine. Every function on `X_s ∩ X_t` is the product of the
restrictions of a function on `X_s` and a function on `X_t`. On `X_s` write `t = g • s`, and on
`X_t` write `s = h • t`. Then `X_s ∩ X_t` is the basic open set of `g` in `X_s`, and `h` restricts
to the inverse of `g` there, so a function `a / gⁿ` on it is the product of `a` and `hⁿ`. -/
theorem exists_eq_mul_of_isAffineOpen_nonvanishingLocus {U : X.Opens} {s t : Γ(M, U)}
    (hs : IsAffineOpen (M.nonvanishingLocus s))
    (f : Γ(X, M.nonvanishingLocus s ⊓ M.nonvanishingLocus t)) :
    ∃ (a : Γ(X, M.nonvanishingLocus s)) (b : Γ(X, M.nonvanishingLocus t)),
      f = X.presheaf.map (homOfLE inf_le_left).op a *
        X.presheaf.map (homOfLE inf_le_right).op b := by
  let jU : M.nonvanishingLocus s ⟶ U := homOfLE (nonvanishingLocus_le s)
  let jV : M.nonvanishingLocus t ⟶ U := homOfLE (nonvanishingLocus_le t)
  let p : M.nonvanishingLocus s ⊓ M.nonvanishingLocus t ⟶ M.nonvanishingLocus s :=
    homOfLE inf_le_left
  let q : M.nonvanishingLocus s ⊓ M.nonvanishingLocus t ⟶ M.nonvanishingLocus t :=
    homOfLE inf_le_right
  have hU : M.nonvanishingLocus s ≤ M.nonvanishingLocus (M.presheaf.map jU.op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  have hV : M.nonvanishingLocus t ≤ M.nonvanishingLocus (M.presheaf.map jV.op t) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  -- On `X_s` write `t = g • s`, and on `X_t` write `s = h • t`.
  obtain ⟨g, hg⟩ := surjective_smul_of_le_nonvanishingLocus hU (M.presheaf.map jU.op t)
  obtain ⟨h, hh⟩ := surjective_smul_of_le_nonvanishingLocus hV (M.presheaf.map jV.op s)
  dsimp only at hg hh
  -- `X_s ∩ X_t` is the basic open set of `g` in the affine open `X_s`.
  have hb : M.nonvanishingLocus s ⊓ M.nonvanishingLocus t = X.basicOpen g :=
    (basicOpen_eq_inf_nonvanishingLocus jU t hU hg).symm
  -- The restrictions of `g` and `h` to `X_s ∩ X_t` are inverse to each other: writing `k` for the
  -- inclusion of `X_s ∩ X_t` in `U`, there `t = g • s` and `s = h • t`, and `t` vanishes nowhere.
  let k : M.nonvanishingLocus s ⊓ M.nonvanishingLocus t ⟶ U := p ≫ jU
  have hts : M.presheaf.map k.op t = X.presheaf.map p.op g • M.presheaf.map k.op s := by
    simp only [k, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hg, map_smul]
  have hst : M.presheaf.map k.op s = X.presheaf.map q.op h • M.presheaf.map k.op t := by
    rw [show k = q ≫ jV from rfl]
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hh, map_smul]
  have hgh : X.presheaf.map p.op g * X.presheaf.map q.op h = 1 := by
    have hW : M.nonvanishingLocus s ⊓ M.nonvanishingLocus t ≤
        M.nonvanishingLocus (M.presheaf.map k.op t) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl inf_le_right
    apply injective_smul_of_le_nonvanishingLocus hW
    dsimp only
    rw [one_smul, mul_smul, ← hst, ← hts]
  -- Write `f = a / gⁿ` in the localization of the functions on `X_s` at `g`.
  let := (X.presheaf.map p.op).hom.toAlgebra
  have := hs.isLocalization_of_eq_basicOpen g p hb
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) f
  refine ⟨a, h ^ n, ?_⟩
  rw [RingHom.algebraMap_toAlgebra] at ha
  calc f = f * (X.presheaf.map p.op g * X.presheaf.map q.op h) ^ n := by
        rw [hgh, one_pow, mul_one]
    _ = (f * X.presheaf.map p.op (g ^ n)) * X.presheaf.map q.op (h ^ n) := by
        rw [mul_pow, map_pow, map_pow, mul_assoc]
    _ = _ := by rw [ha]

/-- **A scheme covered by affine nonvanishing loci of global sections of one invertible sheaf is
separated.** Two such loci `X_s` and `X_t` meet in an affine open, the basic open set of `t / s` in
`X_s`, whose functions are products of functions on `X_s` and on `X_t`
(`Scheme.Modules.exists_eq_mul_of_isAffineOpen_nonvanishingLocus`); so
`Scheme.IsSeparated.of_iSup_eq_top_of_isAffineOpen` applies. -/
theorem isSeparated_of_forall_isAffineOpen_nonvanishingLocus
    (h : ∀ x : X, ∃ s : Γ(M, ⊤), x ∈ M.nonvanishingLocus s ∧
      IsAffineOpen (M.nonvanishingLocus s)) :
    X.IsSeparated := by
  let S := {s : Γ(M, ⊤) // IsAffineOpen (M.nonvanishingLocus s)}
  refine Scheme.IsSeparated.of_iSup_eq_top_of_isAffineOpen
    (fun s : S ↦ M.nonvanishingLocus s.val) (top_unique fun x _ ↦ ?_) (fun s ↦ s.property)
    (fun s t _ ↦ IsAffineOpen.inf_nonvanishingLocus s.property le_top t.val)
    fun s t _ ↦ eq_top_iff.mpr fun f _ ↦ ?_
  · obtain ⟨s, hxs, hs⟩ := h x
    exact Opens.mem_iSup.mpr ⟨⟨s, hs⟩, hxs⟩
  · obtain ⟨a, b, rfl⟩ := exists_eq_mul_of_isAffineOpen_nonvanishingLocus s.property f
    exact Subring.mul_mem _ (mem_of_le_of_mem le_sup_left ⟨a, rfl⟩)
      (mem_of_le_of_mem le_sup_right ⟨b, rfl⟩)

/-- A scheme covered by affine nonvanishing loci of global sections of an invertible sheaf is
quasi-separated, since it is even separated
(`Scheme.Modules.isSeparated_of_forall_isAffineOpen_nonvanishingLocus`). -/
theorem quasiSeparatedSpace_of_forall_isAffineOpen_nonvanishingLocus
    (h : ∀ x : X, ∃ s : Γ(M, ⊤), x ∈ M.nonvanishingLocus s ∧
      IsAffineOpen (M.nonvanishingLocus s)) :
    QuasiSeparatedSpace X :=
  have := isSeparated_of_forall_isAffineOpen_nonvanishingLocus h
  inferInstance

/-- The inclusion of the nonvanishing locus of a global section of an invertible sheaf is an
affine morphism. -/
instance isAffineHom_nonvanishingLocus_ι (s : Γ(M, ⊤)) :
    IsAffineHom (M.nonvanishingLocus s).ι where
  isAffine_preimage V hV := by
    rw [Scheme.Opens.isAffineOpen_ι_preimage_iff]
    exact hV.inf_nonvanishingLocus le_top s

/-- **Nonvanishing loci are quasi-compact over quasi-compact opens.** If `U` is quasi-compact, the
nonvanishing locus of every section of an invertible sheaf over `U` is quasi-compact: it is the
union of its intersections with finitely many affine opens covering `U`, which are affine.
The proof is adapted from Mathlib's `AlgebraicGeometry.Scheme.isCompact_basicOpen`. -/
theorem isCompact_nonvanishingLocus {U : X.Opens} (hU : IsCompact (U : Set X)) (s : Γ(M, U)) :
    IsCompact (M.nonvanishingLocus s : Set X) := by
  refine isCompact_iff_finite_and_eq_biUnion_affineOpens.mpr ?_
  obtain ⟨t, ht, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  let g : t → X.affineOpens := fun V ↦ ⟨V.val ⊓ M.nonvanishingLocus s,
    V.val.property.inf_nonvanishingLocus ((le_iSup₂ V.val V.property).trans_eq e.symm) s⟩
  have : Finite t := ht.to_subtype
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [iSup_range, ← iSup_inf_eq, iSup_subtype, ← e, inf_eq_right.mpr (nonvanishingLocus_le s)]

variable (M) in
/-- **Sections over an affine open generate the stalks.** Every point `x` of an affine open `U`
lies in the nonvanishing locus of some section of an invertible sheaf over `U`. -/
theorem exists_mem_nonvanishingLocus_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) : ∃ s : Γ(M, U), x ∈ M.nonvanishingLocus s := by
  have : M.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj ⟨M, ‹_›⟩
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M x
  obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  -- A power of `f` times the basis section over `D(f) ⊆ V` extends to a section `s` over `U`,
  -- so `s` vanishes nowhere on `D(f)`.
  obtain ⟨n, s, hs⟩ := M.exists_pow_smul_eq_map hU f rfl (X.basicOpen_le f)
    (M.presheaf.map (homOfLE hfV).op (trivializationGenerator M t))
  refine ⟨s, (inf_le_right : X.basicOpen f ⊓ _ ≤ _) ?_⟩
  rw [← nonvanishingLocus_map (homOfLE (X.basicOpen_le f)), ← hs,
    nonvanishingLocus_smul, nonvanishingLocus_map,
    nonvanishingLocus_trivializationGenerator, ← map_pow, X.basicOpen_res]
  refine ⟨⟨hxf, ?_⟩, hxf, hxV⟩
  rw [SetLike.mem_coe, X.mem_basicOpen _ _ hx, map_pow]
  exact ((X.mem_basicOpen _ _ hx).mp hxf).pow n

variable (M) in
/-- **Nonvanishing loci from a basic open.** Let `U` be a quasi-compact quasi-separated open of
`X` and `g` a function on `U`. For every section `t` of an invertible sheaf over the basic open
`X_g ⊆ U`, some section `s` over `U` satisfies `X_g ∩ X_s = X_t`. -/
theorem exists_basicOpen_inf_nonvanishingLocus_eq {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) (g : Γ(X, U)) (t : Γ(M, X.basicOpen g)) :
    ∃ s : Γ(M, U), X.basicOpen g ⊓ M.nonvanishingLocus s = M.nonvanishingLocus t := by
  have : M.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj ⟨M, ‹_›⟩
  obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hs⟩ := (M.isLocalizedModule_basicOpenRestrict_of_qcqs hU hU' g).surj t
  refine ⟨s, ?_⟩
  -- The restriction of `s` to `X_g` is `g ^ k • t`, and `X_t ⊆ X_g ⊆ X_{g ^ k}`.
  have h := congrArg M.nonvanishingLocus hs
  simp only [Submonoid.smul_def, basicOpen_smul_def, nonvanishingLocus_smul, X.basicOpen_res,
    basicOpenRestrict_apply, nonvanishingLocus_map] at h
  rw [← h, inf_eq_right.mpr (le_inf (nonvanishingLocus_le t) ?_)]
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using (nonvanishingLocus_le t).trans (X.basicOpen_le g)
  · rw [X.basicOpen_pow g hk]
    exact nonvanishingLocus_le t

variable (M) in
/-- **Extending a generating section from a basic open.** Let `U` be a quasi-compact
quasi-separated open of `X` and `g` a function on `U`. If a section of an invertible sheaf over the
basic open `X_g ⊆ U` does not vanish at `x`, then some section over `U` does not vanish at `x`
either. -/
theorem exists_mem_nonvanishingLocus_of_basicOpen {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) (g : Γ(X, U)) (t : Γ(M, X.basicOpen g)) {x : X}
    (hx : x ∈ M.nonvanishingLocus t) : ∃ s : Γ(M, U), x ∈ M.nonvanishingLocus s :=
  (M.exists_basicOpen_inf_nonvanishingLocus_eq hU hU' g t).imp fun _ hs ↦ (hs ▸ hx).2

variable (M) in
/-- **Finitely many nonvanishing loci cover a quasi-compact scheme.** If every point `x` of a
quasi-compact scheme lies in the nonvanishing locus of a chosen global section `t x`, then the
loci of finitely many of these sections already cover the scheme. -/
theorem exists_finset_iSup_nonvanishingLocus_eq_top [CompactSpace X] (t : X → Γ(M, ⊤))
    (ht : ∀ x, x ∈ M.nonvanishingLocus (t x)) :
    ∃ T : Finset X, ⨆ x : T, M.nonvanishingLocus (t x) = ⊤ := by
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (M.nonvanishingLocus (t x) : Set X)) (fun x ↦ (M.nonvanishingLocus (t x)).isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, ht x⟩
  refine ⟨T, top_unique fun x _ ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩

section Pullback

/-- **A section vanishes nowhere exactly where it is nonzero in the fibre.** A point `x` of `U`
lies in the nonvanishing locus of a section `s` over `U` exactly when the pullback of `s` along
`Spec κ(x) ⟶ X`, an element of the fibre `κ(x) ⊗ M_x`, is nonzero. -/
theorem mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero {U : X.Opens} (s : Γ(M, U)) {x : X}
    (hx : x ∈ U) :
    x ∈ M.nonvanishingLocus s ↔ Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) M U ⊤
      (fromSpecResidueField_preimage_eq_top x hx).ge s ≠ 0 := by
  have : M.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj ⟨M, ‹_›⟩
  have := Module.finite_of_finrank_eq_succ (finrank_stalk_of_isInvertible M x)
  rw [mem_nonvanishingLocus_iff_of_mem hx,
    TauCeti.IsLocalRing.span_singleton_eq_top_iff_one_tmul_ne_zero
      (Module.finrank_baseChange.trans (finrank_stalk_of_isInvertible M x)),
    ← one_smul (X.residueField x) (Scheme.Hom.pullbackSectionsLE _ M U ⊤ _ s),
    ← residueFieldPullbackSectionsEquiv_tmul_germ x M hx, LinearEquiv.map_ne_zero_iff]
  -- The two sides differ only in their residue field: `X.residueField x` is defined as the
  -- bundled `IsLocalRing.ResidueField (X.presheaf.stalk x)`, with its field and algebra structures
  -- inherited from it, and Mathlib has no lemma rewriting one into the other.
  rfl

/-- A line bundle has a section generating at all points of a finite discrete subset
of an affine open. -/
private theorem exists_subset_nonvanishingLocus_of_finite_of_isDiscrete
    {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U : X.Opens} (hU : IsAffineOpen U) {F : Set X} (hF : F.Finite) (hD : _root_.IsDiscrete F)
    (hFU : F ⊆ U) :
    ∃ s : Γ(M, U), F ⊆ M.nonvanishingLocus s := by
  classical
  let +nondep : Finite F := hF.to_subtype
  let +nondep := Fintype.ofFinite F
  have isolate (x : F) : ∃ a : Γ(X, U), x.val ∈ X.basicOpen a ∧
      ∀ y : F, y.val ∈ X.basicOpen a → y = x := by
    obtain ⟨W, hW, hWF⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hD x.val x.property
    have hxWF : x.val ∈ W ∩ F := by rw [hWF]; exact Set.mem_singleton _
    obtain ⟨a, ha, hx⟩ := hU.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x.val, hxWF.1⟩
      (hFU x.property)
    refine ⟨a, hx, fun y hy ↦ Subtype.ext ?_⟩
    have hy' : y.val ∈ W ∩ F := ⟨ha hy, y.property⟩
    rw [hWF] at hy'
    exact Set.mem_singleton_iff.mp hy'
  choose a ha hax using isolate
  choose b hb using fun x : F ↦ M.exists_mem_nonvanishingLocus_of_isAffineOpen hU
    (hFU x.property)
  refine ⟨∑ x : F, a x • b x, fun x hx ↦ ?_⟩
  let p : F := ⟨x, hx⟩
  let eval := (X.fromSpecResidueField x).pullbackSectionsLE M U ⊤
    (fromSpecResidueField_preimage_eq_top x (hFU hx)).ge
  have hnonzero (s : Γ(M, U)) :
      x ∈ M.nonvanishingLocus s ↔ eval s ≠ 0 :=
    M.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero s (hFU hx)
  apply (hnonzero _).2
  rw [map_sum, Finset.sum_eq_single p]
  · rw [← hnonzero, nonvanishingLocus_smul]
    exact ⟨ha p, hb p⟩
  · intro y _ hyp
    by_contra he
    have hm := (hnonzero _).mpr he
    rw [nonvanishingLocus_smul] at hm
    exact hyp (hax y p hm.1).symm
  · simp

variable (M) in
/-- A line bundle has a section generating at all points of a finite subset of an affine open. -/
theorem exists_subset_nonvanishingLocus_of_finite {U : X.Opens} (hU : IsAffineOpen U)
    {F : Set X} (hF : F.Finite) (hFU : F ⊆ U) :
    ∃ s : Γ(M, U), F ⊆ M.nonvanishingLocus s := by
  let := specializationOrder X
  let C : Set X := {x | Minimal (· ∈ F) x}
  have hCF : C ⊆ F := fun _ hx ↦ hx.prop
  have hC : C.Finite := hF.subset hCF
  have : T1Space C := t1Space_iff_specializes_imp_eq.mpr fun x y h ↦
    Subtype.ext (x.property.eq_of_ge y.property.prop (h.map continuous_subtypeVal))
  have : Finite C := hC.to_subtype
  have hD : _root_.IsDiscrete C :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨s, hs⟩ := exists_subset_nonvanishingLocus_of_finite_of_isDiscrete M hU hC hD
    (hCF.trans hFU)
  refine ⟨s, fun x hx ↦ ?_⟩
  obtain ⟨y, hyx, hy⟩ := Set.Finite.exists_le_maximal (α := Xᵒᵈ) hF hx
  exact Specializes.mem_open hyx (M.nonvanishingLocus s).isOpen (hs hy)

/-- **Generation survives subtracting a section vanishing at the point.** If `s` generates the
stalk of an invertible sheaf at `x` and `t` does not, then `s - t` generates the stalk at `x`. -/
theorem mem_nonvanishingLocus_sub {U : X.Opens} {s t : Γ(M, U)} {x : X}
    (hs : x ∈ M.nonvanishingLocus s) (ht : x ∉ M.nonvanishingLocus t) :
    x ∈ M.nonvanishingLocus (s - t) := by
  have hx := nonvanishingLocus_le s hs
  rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hx] at hs ht ⊢
  rw [map_sub, not_not.mp ht, sub_zero]
  exact hs

variable (M) in
/-- **Nilpotent multiples vanish at every point.** Let `X` be a scheme over `Spec S` and `J` an
ideal of `S` consisting of nilpotent elements. A section `t` of the invertible sheaf `M` over `W`
lying in `J • Γ(M, W)`, for the `S`-module structure given by
`AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor`, has empty nonvanishing
locus: its value in the fibre at every point of `W` is zero, although its germs need not be
zero. -/
theorem nonvanishingLocus_eq_bot_of_mem_smul_top {S : Type u} [CommRing S]
    [X.Over (Spec (.of S))] {J : Ideal S} (hJ : J ≤ _root_.nilradical S) {W : X.Opens} {t : Γ(M, W)}
    (ht : t ∈ (J • ⊤ : Submodule S (((sectionsBasePresheafFunctor S).obj M).obj (op W)))) :
    M.nonvanishingLocus t = ⊥ := by
  refine Submodule.smul_induction_on
    (p := fun t : ((sectionsBasePresheafFunctor S).obj M).obj (op W) ↦ M.nonvanishingLocus t = ⊥)
    ht (fun r hr t _ ↦ ?_) fun t t' h h' ↦ ?_
  · let φ := (X.baseRingToStructurePresheaf S).app (op W)
    have hb : X.basicOpen (φ r) = ⊥ :=
      X.basicOpen_eq_bot_of_isNilpotent W _ ((mem_nilradical.1 (hJ hr)).map φ.hom)
    rw [sectionsBasePresheafFunctor_obj_obj_smul]
    exact (nonvanishingLocus_smul (φ r) t).trans (by rw [hb, bot_inf_eq])
  · -- A point where `t + t'` vanishes nowhere, but `t'` vanishes, is one where `t` vanishes
    -- nowhere.
    refine eq_bot_iff.2 fun y hy ↦ ?_
    have h₁ : y ∉ M.nonvanishingLocus t' := by simp [h']
    have h₂ := (congrArg (y ∈ M.nonvanishingLocus ·) (add_sub_cancel_right t t')).mp
      (mem_nonvanishingLocus_sub hy h₁)
    rwa [h] at h₂

/-- **The nonvanishing locus of a pulled-back section is the preimage.** For a morphism
`g : Y ⟶ X` and a section `s` of the invertible sheaf `M` over `U`, the pullback of `s` to a
section of `g^* M` over `g⁻¹ U` has nonvanishing locus `g⁻¹ X_s`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_pullbackSections
    {Y : Scheme.{u}} (g : Y ⟶ X) {U : X.Opens} (s : Γ(M, U)) :
    ((pullback g).obj M).nonvanishingLocus (g.pullbackSections M U s) =
      g ⁻¹ᵁ M.nonvanishingLocus s := by
  ext y
  simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage]
  by_cases hy : g y ∈ U
  swap
  · exact iff_of_false
      (fun h ↦ hy ((g.mem_preimage (U := U) (x := y)).mp (nonvanishingLocus_le _ h)))
      (fun h ↦ hy (nonvanishingLocus_le _ h))
  have hyU : y ∈ g ⁻¹ᵁ U := (g.mem_preimage (U := U) (x := y)).mpr hy
  rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hyU,
    mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hy]
  let p := Y.fromSpecResidueField y
  let q := X.fromSpecResidueField (g y)
  let f := Spec.map (g.residueFieldMap y)
  have hp : ⊤ ≤ p ⁻¹ᵁ (g ⁻¹ᵁ U) :=
    (fromSpecResidueField_preimage_eq_top y hyU).ge
  have hq : ⊤ ≤ q ⁻¹ᵁ U := (fromSpecResidueField_preimage_eq_top (g y) hy).ge
  have hW : (⊤ : (Spec (Y.residueField y)).Opens) ≤ f ⁻¹ᵁ ⊤ := le_rfl
  have hc : p ≫ g = f ≫ q :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y).symm
  let e := (pullbackComp p g).app M ≪≫ (pullbackCongr hc).app M ≪≫
    ((pullbackComp f q).app M).symm
  -- Compare the two routes from the original section to its value over `κ(y)`.
  have he : e.hom.app ⊤ (p.pullbackSectionsLE _ (g ⁻¹ᵁ U) ⊤ hp
      (g.pullbackSections M U s)) =
      f.pullbackSectionsLE _ ⊤ ⊤ hW (q.pullbackSectionsLE M U ⊤ hq s) := by
    calc
      _ = ((pullbackComp f q).inv.app M).app ⊤
          (((pullbackCongr hc).hom.app M).app ⊤
            ((p ≫ g).pullbackSectionsLE M U ⊤ (hp.trans (Set.preimage_mono le_rfl)) s)) := by
        dsimp only [e, Iso.trans_hom, Iso.symm_hom]
        simp only [Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom, Iso.app_inv]
        have h := g.pullbackSectionsLE_comp_hom M U p (g ⁻¹ᵁ U) le_rfl hp s
        rw [g.pullbackSectionsLE_self M U s] at h
        exact congrArg (fun z ↦ ((pullbackComp f q).inv.app M).app ⊤
          (((pullbackCongr hc).hom.app M).app ⊤ z)) h
      _ = ((pullbackComp f q).inv.app M).app ⊤
          ((f ≫ q).pullbackSectionsLE M U ⊤ (hW.trans (Set.preimage_mono hq)) s) := by
        rw [Scheme.Hom.pullbackSectionsLE_congr]
      _ = _ := Scheme.Hom.pullbackSectionsLE_comp q M U f ⊤ hq hW s
  have hi : IsIso (homOfLE hW) :=
    homOfLE_isIso_of_eq _ (Scheme.Hom.preimage_top f).symm
  refine (map_ne_zero_iff (e.hom.app ⊤).hom
    (ConcreteCategory.bijective_of_isIso _).injective).symm.trans ?_
  rw [he]
  exact map_ne_zero_iff _ (f.pullbackSectionsLE_injective_of_isIso _ ⊤ ⊤ hW
    (f.pullbackSections_injective_of_field _))

/-- **A nowhere vanishing section pulls back to a nonzero section** along any morphism from a
nonempty scheme: the pullback vanishes nowhere either. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.pullbackSections_ne_zero_of_nonvanishingLocus_eq_top
    {Y : Scheme.{u}} [Nonempty Y] (g : Y ⟶ X) {s : Γ(M, ⊤)} (hs : M.nonvanishingLocus s = ⊤) :
    g.pullbackSections M ⊤ s ≠ 0 := by
  intro h
  have hh := g.nonvanishingLocus_pullbackSections s
  rw [h, nonvanishingLocus_zero, hs, Scheme.Hom.preimage_top] at hh
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (hh.symm ▸ Opens.mem_top y : y ∈ (⊥ : Y.Opens))

/-- The nonvanishing locus of a pulled-back section restricted to `V` is the intersection
of `V` with the preimage of the original nonvanishing locus. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_pullbackSectionsLE
    {Y : Scheme.{u}} (g : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (s : Γ(M, U)) :
    ((pullback g).obj M).nonvanishingLocus (g.pullbackSectionsLE M U V hV s) =
      V ⊓ g ⁻¹ᵁ M.nonvanishingLocus s := by
  rw [Scheme.Hom.pullbackSectionsLE_apply, nonvanishingLocus_map,
    Scheme.Hom.nonvanishingLocus_pullbackSections]

/-- The nonvanishing locus of the global pullback is the preimage of the original locus. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top
    {Y : Scheme.{u}} (g : Y ⟶ X) (s : Γ(M, ⊤)) :
    ((pullback g).obj M).nonvanishingLocus (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) =
      g ⁻¹ᵁ M.nonvanishingLocus s :=
  (g.nonvanishingLocus_pullbackSectionsLE (M := M) g.preimage_top.ge s).trans (top_inf_eq _)

/-- **Pullback of sections along a dominant morphism is injective** on a reduced scheme: a
nonzero section `s` of an invertible sheaf has a nonempty nonvanishing locus, which meets the dense
image of `g`, so the pullback of `s` vanishes nowhere on a nonempty open. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isDominant [IsReduced X]
    {Y : Scheme.{u}} (g : Y ⟶ X) [IsDominant g] (U : X.Opens) :
    Function.Injective (g.pullbackSections M U) := by
  refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_
  rw [← nonvanishingLocus_eq_bot_iff]
  by_contra h
  obtain ⟨x, hx⟩ := Opens.ne_bot_iff_nonempty _ |>.mp h
  obtain ⟨y, hy⟩ := g.denseRange.exists_mem_open (Opens.isOpen _) ⟨x, hx⟩
  have hy' : y ∈ ((pullback g).obj M).nonvanishingLocus (g.pullbackSections M U s) := by
    rwa [Scheme.Hom.nonvanishingLocus_pullbackSections]
  rw [hs, nonvanishingLocus_zero] at hy'
  exact hy'

/-- **Identified pullbacks of a section have the same nonvanishing preimages.** Let `f g : Y ⟶ X`
and let `φ : f^* M ≅ g^* M` carry the pullback of a global section `s` along `f` to its pullback
along `g`. Then `f⁻¹ X_s = g⁻¹ X_s`. For the action and the second projection of a descent datum,
this says that the nonvanishing locus of an invariant section is stable. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.preimage_nonvanishingLocus_eq_of_iso
    {Y : Scheme.{u}} (f g : Y ⟶ X) (φ : (pullback f).obj M ≅ (pullback g).obj M) {s : Γ(M, ⊤)}
    (hs : φ.hom.app ⊤ (f.pullbackSections M ⊤ s) = g.pullbackSections M ⊤ s) :
    f ⁻¹ᵁ M.nonvanishingLocus s = g ⁻¹ᵁ M.nonvanishingLocus s :=
  -- The open `f ⁻¹ᵁ ⊤` is `⊤` by definition (`Scheme.Hom.preimage_top`), so the pullback of `s`
  -- along `f` is a global section of `f^* M`, to which `φ` applies.
  calc f ⁻¹ᵁ M.nonvanishingLocus s
      = ((pullback f).obj M).nonvanishingLocus (f.pullbackSections M ⊤ s) :=
        (f.nonvanishingLocus_pullbackSections s).symm
    _ = ((pullback g).obj M).nonvanishingLocus (φ.hom.app ⊤ (f.pullbackSections M ⊤ s)) :=
        (nonvanishingLocus_hom_app φ _).symm
    _ = g ⁻¹ᵁ M.nonvanishingLocus s :=
        (congrArg _ hs).trans (g.nonvanishingLocus_pullbackSections s)

/-- A nonzero section of a line bundle over a field generates everywhere. -/
theorem nonvanishingLocus_eq_top_of_ne_zero_of_field {K : Type u} [Field K]
    {F : (Spec (.of K)).Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of K)) F]
    {s : Γ(F, ⊤)} (hs : s ≠ 0) : F.nonvanishingLocus s = ⊤ := by
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).not.mpr hs)
  -- The points of an affine spectrum are definitionally the points of the prime spectrum.
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx

end Pullback

section Restrict

variable {Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M : Y.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]

/-- **The nonvanishing locus of a restricted section is the preimage.** Along an open immersion
`f : X ⟶ Y`, a section `s` of `M` over `f(U)` restricts to a section of `M|_X` over `U`, whose
nonvanishing locus is `f⁻¹ Y_s`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_restrictAppIso_inv
    {U : X.Opens} (s : Γ(M, f ''ᵁ U)) :
    (M.restrict f).nonvanishingLocus ((M.restrictAppIso f U).inv s) =
      f ⁻¹ᵁ M.nonvanishingLocus s := by
  -- Under `M|_X ≅ f^* M`, the restricted section is the pullback of `s`, restricted to `U`.
  rw [← nonvanishingLocus_hom_app ((restrictFunctorIsoPullback f).app M), Iso.app_hom,
    restrictFunctorIsoPullback_hom_app_restrictAppIso_inv, Scheme.Hom.pullbackSectionsLE_apply,
    nonvanishingLocus_map, Scheme.Hom.nonvanishingLocus_pullbackSections]
  exact inf_eq_right.mpr ((Scheme.Hom.preimage_mono _ (nonvanishingLocus_le s)).trans
    (f.preimage_image_eq U).le)

end Restrict

section TensorProduct

variable {M N : X.Modules}

/-- **A tensor product of sections vanishes nowhere exactly on the intersection.** For invertible
sheaves `M` and `N` and sections `s` of `M` and `t` of `N` over the same open `U`, the section
`s ⊗ t` of `M ⊗ N` over `U` has nonvanishing locus `X_s ∩ X_t`. -/
@[simp]
theorem nonvanishingLocus_tmulRight
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (s : Γ(M, U)) (t : Γ(N, U)) :
    (M ⊗ N).nonvanishingLocus (tmulRight M t s) =
      M.nonvanishingLocus s ⊓ N.nonvanishingLocus t := by
  ext x
  by_cases hx : x ∈ U
  swap
  · exact iff_of_false (fun h ↦ hx (nonvanishingLocus_le _ h))
      (fun h ↦ hx (nonvanishingLocus_le _ h.1))
  -- At `x` the stalks of `M` and `N` are free of rank one, and the germ of `s ⊗ t` is `s_x ⊗ t_x`.
  obtain ⟨eM⟩ := nonempty_linearEquiv_stalk_of_isInvertible M x
  obtain ⟨eN⟩ := nonempty_linearEquiv_stalk_of_isInvertible N x
  rw [SetLike.mem_coe, SetLike.mem_coe, Opens.mem_inf,
    mem_nonvanishingLocus_iff_of_mem (M := M ⊗ N) hx,
    mem_nonvanishingLocus_iff_of_mem (M := M) hx, mem_nonvanishingLocus_iff_of_mem (M := N) hx,
    ← eM.symm.span_singleton_tmul_eq_top_iff eN.symm, ← tensorStalkEquiv_germ_tmulRight M s t hx]
  let e := TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x
  exact e.span_singleton_apply_eq_top_iff.symm

/-- **Sections of invertible sheaves on a reduced irreducible scheme have no zero divisors**: the
tensor product of nonzero sections is nonzero, because their nonvanishing loci are nonempty opens
of an irreducible space. -/
theorem tmulRight_ne_zero [IsReduced X] [IrreducibleSpace X]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {s : Γ(M, U)} {t : Γ(N, U)} (hs : s ≠ 0) (ht : t ≠ 0) :
    tmulRight M t s ≠ 0 := by
  rw [Ne, ← nonvanishingLocus_eq_bot_iff, nonvanishingLocus_tmulRight, ← Ne,
    Opens.ne_bot_iff_nonempty]
  rw [Ne, ← nonvanishingLocus_eq_bot_iff, ← Ne, Opens.ne_bot_iff_nonempty] at hs ht
  exact nonempty_preirreducible_inter (Opens.isOpen _) (Opens.isOpen _) hs ht

/-- Tensoring with a global section of an invertible sheaf is bijective on the sections
over every open contained in its nonvanishing locus. -/
theorem bijective_tensorWithSection_app {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] (F : X.Modules)
    (s : Γ(L, ⊤)) {V : X.Opens} (hV : V ≤ L.nonvanishingLocus s) :
    Function.Bijective ((tensorWithSection F s).app V) := by
  have hmul := (L.le_nonvanishingLocus_iff s V.leTop).mp hV
  have hb := F.bijective_tmulRight (L.presheaf.map V.leTop.op s) (fun W i ↦ by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact hmul W i)
  convert hb using 1
  ext t
  exact tensorWithSection_app_apply F s V t

/-- Tensoring with an everywhere generating global section is an isomorphism. -/
noncomputable def tensorWithSectionIsoOfNonvanishing {Z : Scheme.{u}} {K : Z.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z K] (F : Z.Modules) (t : Γ(K, ⊤))
    (ht : ⊤ ≤ K.nonvanishingLocus t) : F ≅ F ⊗ K :=
  @asIso Z.Modules _ _ _ (tensorWithSection F t) (Hom.isIso_iff_isIso_app.mpr fun _ ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_tensorWithSection_app F t (le_top.trans ht)))

/-- The forward map is tensoring with the given section. -/
@[simp]
theorem tensorWithSectionIsoOfNonvanishing_hom {Z : Scheme.{u}} {K : Z.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z K] (F : Z.Modules) (t : Γ(K, ⊤))
    (ht : ⊤ ≤ K.nonvanishingLocus t) :
    (tensorWithSectionIsoOfNonvanishing F t ht).hom = tensorWithSection F t :=
  (rfl)

end TensorProduct

section TensorPow

/-- **Positive powers of a section vanish nowhere exactly where the section does.** For a section
`s` of the invertible sheaf `M` over `U` and `k > 0`, the tensor power `sᵏ`, a section of the
`k`-th tensor power of `M`, has the same nonvanishing locus as `s`. -/
@[simp]
theorem nonvanishingLocus_tensorPowSection {U : X.Opens} (s : Γ(M, U)) {k : ℕ} (hk : 0 < k) :
    (TauCeti.tensorPow M k).nonvanishingLocus (tensorPowSection s k) = M.nonvanishingLocus s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add]
  induction n with
  | zero =>
    rw [tensorPowSection_succ, tensorPowSection_zero, ← rightUnitor_inv_app_eq_tmulRight]
    exact nonvanishingLocus_hom_app (ρ_ M).symm s
  | succ n ih =>
    rw [tensorPowSection_succ, nonvanishingLocus_tmulRight, ih (Nat.succ_pos _), inf_idem]

/-- **A product of sections of tensor powers vanishes nowhere exactly where both factors vanish
nowhere.** -/
@[simp]
theorem nonvanishingLocus_mulTensorPowSections {U : X.Opens} {m n : ℕ}
    (s : Γ(TauCeti.tensorPow M m, U)) (t : Γ(TauCeti.tensorPow M n, U)) :
    (TauCeti.tensorPow M (n + m)).nonvanishingLocus (mulTensorPowSections s t) =
      (TauCeti.tensorPow M m).nonvanishingLocus s ⊓
        (TauCeti.tensorPow M n).nonvanishingLocus t := by
  rw [mulTensorPowSections_def, nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight]

/-- **Sections of tensor powers on a reduced irreducible scheme have no zero divisors**: the
product of nonzero sections is nonzero (`tmulRight_ne_zero`). -/
theorem mulTensorPowSections_ne_zero [IsReduced X] [IrreducibleSpace X] {U : X.Opens} {m n : ℕ}
    {s : Γ(TauCeti.tensorPow M m, U)} {t : Γ(TauCeti.tensorPow M n, U)} (hs : s ≠ 0)
    (ht : t ≠ 0) : mulTensorPowSections s t ≠ 0 := by
  rw [mulTensorPowSections_def, Ne, ← nonvanishingLocus_eq_bot_iff, nonvanishingLocus_hom_app,
    nonvanishingLocus_eq_bot_iff]
  exact tmulRight_ne_zero hs ht

end TensorPow

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- Pullback of a nonzero section of a line bundle over a field generates everywhere. -/
theorem nonvanishingLocus_pullbackSections_eq_top_of_ne_zero_of_field
    {K : Type u} [Field K] {Z : Scheme.{u}} (q : Z ⟶ Spec (.of K))
    {F : (Spec (.of K)).Modules} [SheafOfModules.isInvertible (Spec (.of K)) F]
    [SheafOfModules.isInvertible Z ((Scheme.Modules.pullback q).obj F)]
    {s : Γ(F, ⊤)} (hs : s ≠ 0) :
    ((Scheme.Modules.pullback q).obj F).nonvanishingLocus (q.pullbackSections F ⊤ s) = ⊤ := by
  rw [q.nonvanishingLocus_pullbackSections,
    Scheme.Modules.nonvanishingLocus_eq_top_of_ne_zero_of_field hs, q.preimage_top]

variable {X Y : Scheme.{u}}

/-- If global sections pull back surjectively, any nonvanishing locus of a global section of
the pullback lies over the nonvanishing locus of a global section of the original bundle. -/
theorem exists_mapsTo_nonvanishingLocus_of_surjective_pullbackSectionsLE
    (g : Y ⟶ X) (L : InvertibleSheaf X)
    (hsurj : Function.Surjective (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge))
    (t : Γ(((InvertibleSheaf.pullback g).obj L).obj, ⊤)) :
    ∃ s : Γ(L.obj, ⊤), ∀ y : Y,
      y ∈ ((InvertibleSheaf.pullback g).obj L).obj.nonvanishingLocus t →
        g y ∈ L.obj.nonvanishingLocus s := by
  let c := eqToIso (InvertibleSheaf.pullback_obj_obj g L)
  obtain ⟨s, hs⟩ := hsurj (c.hom.app ⊤ t)
  refine ⟨s, fun y hy ↦ ?_⟩
  rw [← Scheme.Modules.nonvanishingLocus_hom_app c, ← hs,
    g.nonvanishingLocus_pullbackSectionsLE, top_inf_eq] at hy
  exact hy

/-- **Pullback of sections of a line bundle along a quasi-compact scheme-theoretically dominant
morphism is injective.** Along a quasi-compact scheme-theoretically dominant morphism
`g : Y ⟶ X`, pulling back sections of an invertible sheaf `M` over an open `U` of `X` to sections
of `g^* M` over `g⁻¹ U` is injective. -/
theorem pullbackSections_injective_of_isSchemeTheoreticallyDominant (g : Y ⟶ X) [QuasiCompact g]
    [IsSchemeTheoreticallyDominant g] (M : X.Modules) [SheafOfModules.isInvertible X M]
    (U : X.Opens) : Function.Injective (g.pullbackSections M U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M x
  refine ⟨V ⊓ U, inf_le_right, ⟨hxV, hx⟩, ?_⟩
  -- The basis section `e` of `M` over `V`, restricted to `V ⊓ U`, vanishes nowhere there, and
  -- `s = a • e` on `V ⊓ U` for a function `a`.
  let e := M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
    (Scheme.Modules.trivializationGenerator M t)
  have he : V ⊓ U ≤ M.nonvanishingLocus e := by
    simp [e]
  obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (M := M) he
    (M.presheaf.map (homOfLE inf_le_right).op s)
  dsimp only at ha
  rw [map_zero, ← ha]
  -- The pullback of `a` kills the pullback of `e`, which vanishes nowhere on `g⁻¹ (V ⊓ U)`; so
  -- it is zero, and `a = 0` because `g` is scheme-theoretically dominant.
  suffices a = 0 by simp [this]
  apply g.app_injective
  rw [map_zero]
  apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (M := (Scheme.Modules.pullback g).obj M) (s := g.pullbackSections M _ e)
    (by simpa using Scheme.Hom.preimage_mono g he)
  simp only [zero_smul]
  rw [← map_smulₛₗ (g.pullbackSections M _), ha, ← Scheme.Hom.pullbackSections_restrict, hs,
    map_zero]

section BaseChange

variable {T P : Scheme.{u}} {M : X.Modules} [SheafOfModules.isInvertible X M] {W : X.Opens}
  {i : P ⟶ X} {p : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}

/-- The pulled-back section generates somewhere exactly when the base change meets
the image of its nonvanishing locus. This criterion does not require reducedness. -/
theorem _root_.CategoryTheory.IsPullback.nonvanishingLocus_pullbackSections_ne_bot_iff
    (h : IsPullback i p f g) (s : Γ(M, W)) :
    ((Modules.pullback i).obj M).nonvanishingLocus (i.pullbackSections M W s) ≠ ⊥ ↔
      (f '' M.nonvanishingLocus s ∩ Set.range g).Nonempty := by
  rw [nonvanishingLocus_pullbackSections, Opens.ne_bot_iff_nonempty,
    ← Set.nonempty_preimage_iff, ← Scheme.image_preimage_eq_of_isPullback h,
    Set.image_nonempty, coe_preimage]

/-- If the base change meets the image of the nonvanishing locus, the pulled-back
section is nonzero, even when the new total space is nonreduced. -/
theorem _root_.CategoryTheory.IsPullback.pullbackSections_ne_zero
    (h : IsPullback i p f g) {s : Γ(M, W)}
    (hg : (f '' M.nonvanishingLocus s ∩ Set.range g).Nonempty) :
    i.pullbackSections M W s ≠ 0 := by
  rw [← h.nonvanishingLocus_pullbackSections_ne_bot_iff] at hg
  exact fun he ↦ hg (by rw [he, Modules.nonvanishingLocus_zero])

/-- When the pullback scheme is reduced, meeting the image of the nonvanishing locus
is also necessary for the pulled-back section to be nonzero. -/
theorem _root_.CategoryTheory.IsPullback.pullbackSections_ne_zero_iff [IsReduced P]
    (h : IsPullback i p f g) (s : Γ(M, W)) :
    i.pullbackSections M W s ≠ 0 ↔ (f '' M.nonvanishingLocus s ∩ Set.range g).Nonempty := by
  rw [← h.nonvanishingLocus_pullbackSections_ne_bot_iff]
  exact (Modules.nonvanishingLocus_eq_bot_iff _).not.symm

/-- Over an open `V` meeting the image of `f` where `f` is open, a nonzero section on
an integral scheme stays nonzero on every base change meeting some nonempty open
`U ≤ V`. In particular one may take any model of the fiber at any point of `U`. -/
theorem exists_open_pullbackSections_ne_zero [IsReduced X] [PreirreducibleSpace X]
    (f : X ⟶ Y) {V : Y.Opens} (hV : (f ⁻¹ᵁ V : Set X).Nonempty)
    (hf : IsOpenMap (f ∣_ V)) {s : Γ(M, W)} (hs : s ≠ 0) :
    ∃ U : Y.Opens, U ≤ V ∧ (U : Set Y).Nonempty ∧
      ∀ {T P : Scheme.{u}} {i : P ⟶ X} {p : P ⟶ T} {g : T ⟶ Y},
        IsPullback i p f g → ((U : Set Y) ∩ Set.range g).Nonempty →
          i.pullbackSections M W s ≠ 0 := by
  let D := M.nonvanishingLocus s
  have hD : (D : Set X).Nonempty :=
    (Opens.ne_bot_iff_nonempty _).mp ((Modules.nonvanishingLocus_eq_bot_iff s).not.mpr hs)
  have hopen : IsOpen ((V : Set Y) ∩ f '' D) := by
    rw [← V.range_ι, ← Set.image_preimage_eq_range_inter,
      ← Scheme.image_preimage_eq_of_isPullback (isPullback_morphismRestrict f V).flip]
    exact V.ι.isOpenEmbedding.isOpenMap _
      (hf _ (D.isOpen.preimage (f ⁻¹ᵁ V).ι.continuous))
  refine ⟨⟨_, hopen⟩, Set.inter_subset_left, ?_, ?_⟩
  · obtain ⟨x, hxV, hxD⟩ := nonempty_preirreducible_inter (f ⁻¹ᵁ V).isOpen D.isOpen hV hD
    exact ⟨f x, f.mem_preimage.mp hxV, x, hxD, rfl⟩
  · intro T P i p g h hg
    exact h.pullbackSections_ne_zero
      (hg.mono (Set.inter_subset_inter_left _ Set.inter_subset_right))

end BaseChange

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- A global section with full nonvanishing locus trivializes a line bundle. -/
theorem mk_eq_one_of_top_le_nonvanishingLocus {L : InvertibleSheaf X}
    (s : Γ(L.obj, ⊤)) (h : ⊤ ≤ L.obj.nonvanishingLocus s) : mk L = 1 :=
  letI := Scheme.Modules.isIso_unitHomEquivTop_symm_of_nonvanishingLocus_eq_top (top_unique h)
  mk_eq_one_iff.mpr ⟨(asIso (L.obj.unitHomEquivTop.symm s)).symm⟩

/-- If `L` is a line bundle of class `aⁿ` and `s` is a global section of `L`, then the restriction
of `a` to the nonvanishing locus `X_s` has trivial `n`-th power: `s` vanishes nowhere on `X_s`, so
it trivializes the restriction of `L`. -/
theorem pullback_nonvanishingLocus_ι_pow_eq_one {a : LineBundleClass X} {n : ℕ}
    {L : InvertibleSheaf X} (hL : LineBundleClass.mk L = a ^ n) (s : Γ(L.obj, ⊤)) :
    pullback (L.obj.nonvanishingLocus s).ι a ^ n = 1 := by
  let ι := (L.obj.nonvanishingLocus s).ι
  rw [← pullback_pow, ← hL, pullback_mk]
  exact mk_eq_one_of_top_le_nonvanishingLocus (ι.pullbackSections L.obj ⊤ s)
    ((ι.nonvanishingLocus_pullbackSections s).trans (Scheme.Opens.ι_preimage_self _)).ge

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open LineBundleClass

variable {X : Scheme.{u}}

/-- A section generating the sections over an affine open has full nonvanishing locus. -/
theorem nonvanishingLocus_eq_of_surjective_smul {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (e : Γ(L.obj, U))
    (he : Function.Surjective fun r : Γ(Y, U) ↦ r • e) :
    L.obj.nonvanishingLocus e = U := by
  refine le_antisymm (L.obj.nonvanishingLocus_le e) fun x hx ↦ ?_
  obtain ⟨s, hs⟩ := L.obj.exists_mem_nonvanishingLocus_of_isAffineOpen hU hx
  obtain ⟨r, rfl⟩ := he s
  rw [Scheme.Modules.nonvanishingLocus_smul] at hs
  exact (inf_le_right : Y.basicOpen r ⊓ _ ≤ _) hs

/-- **Powers of a section.** A section `s₀` of a line bundle `L₀` gives, in every line bundle
`L` of class `(mk L₀)ᵏ` with `k > 0`, a section with the same nonvanishing locus: the
`k`-fold tensor product `s₀ ⊗ ⋯ ⊗ s₀`, transported along an isomorphism. -/
theorem exists_nonvanishingLocus_eq_of_mk_eq_pow
    {L₀ L : InvertibleSheaf X} {k : ℕ} {U : X.Opens} (hk : 0 < k) (hL : mk L = mk L₀ ^ k)
    (s₀ : Γ(L₀.obj, U)) :
    ∃ s : Γ(L.obj, U), L.obj.nonvanishingLocus s = L₀.obj.nonvanishingLocus s₀ := by
  -- `L` is isomorphic to the monoidal tensor power `L₀^{⊗k}`, whose class is `(mk L₀)ᵏ`.
  have hclass : mk L = mk (TauCeti.tensorPow L₀ k) := by rw [mk_tensorPow, hL]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hclass
  let e' : L.obj ≅ TauCeti.tensorPow L₀.obj k := e ≪≫ eqToIso (tensorPow_obj L₀ k)
  refine ⟨e'.inv.app U (Scheme.Modules.tensorPowSection s₀ k), ?_⟩
  rw [← Iso.symm_hom, Scheme.Modules.nonvanishingLocus_hom_app,
    Scheme.Modules.nonvanishingLocus_tensorPowSection _ hk]

/-- The nonvanishing loci of the sections over `U` of a line bundle of trivial class are exactly the
basic open sets of the regular functions on `U`. -/
theorem range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = 1) (U : X.Opens) :
    Set.range (L.obj.nonvanishingLocus (U := U)) = Set.range (X.basicOpen (U := U)) := by
  -- The tensor unit `𝟙_ X.Modules` is by definition the structure sheaf `SheafOfModules.unit`.
  obtain ⟨e⟩ : Nonempty (L.obj ≅ SheafOfModules.unit X.ringCatSheaf) :=
    LineBundleClass.mk_eq_one_iff.mp hL
  rw [Scheme.Modules.range_nonvanishingLocus_eq_of_iso e U]
  exact congrArg Set.range (funext Scheme.Modules.nonvanishingLocus_unit)

/-- A line bundle is trivial exactly when it admits a nowhere vanishing global section. -/
theorem mk_eq_one_iff_exists_nonvanishingLocus_eq_top (L : InvertibleSheaf X) :
    mk L = 1 ↔ ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = ⊤ := by
  constructor
  · intro h
    have htop : (⊤ : X.Opens) ∈ Set.range (X.basicOpen (U := ⊤)) :=
      ⟨1, X.basicOpen_of_isUnit isUnit_one⟩
    rw [← range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one h ⊤] at htop
    exact htop
  · rintro ⟨s, hs⟩
    exact mk_eq_one_of_top_le_nonvanishingLocus s hs.ge

/-- **The restriction of a line bundle to an open is trivial exactly when the line bundle has a
section over that open vanishing nowhere on it.** -/
theorem pullback_ι_mk_eq_one_iff (L : InvertibleSheaf X) (V : X.Opens) :
    LineBundleClass.pullback V.ι (LineBundleClass.mk L) = 1 ↔
      ∃ t : Γ(L.obj, V), V ≤ L.obj.nonvanishingLocus t := by
  let i := eqToIso (InvertibleSheaf.pullback_obj_obj V.ι L)
  have hι (t : Γ(L.obj, V)) : ((Scheme.Modules.pullback V.ι).obj L.obj).nonvanishingLocus
      (V.ι.pullbackSectionsLE L.obj V ⊤ (by simp) t) = V.ι ⁻¹ᵁ L.obj.nonvanishingLocus t := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  rw [LineBundleClass.pullback_mk, mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ :=
      (Scheme.Modules.bijective_pullbackSectionsLE_ι L.obj V ⊤ rfl).surjective (i.hom.app ⊤ s)
    refine ⟨t, fun x hx ↦ ?_⟩
    have hx' : (⟨x, hx⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ L.obj.nonvanishingLocus t := by
      rw [← hι, ht, Scheme.Modules.nonvanishingLocus_hom_app, hs]
      exact TopologicalSpace.Opens.mem_top _
    simpa only [Scheme.Opens.ι_apply] using (V.ι.mem_preimage (x := ⟨x, hx⟩)).mp hx'
  · rintro ⟨t, ht⟩
    refine ⟨i.inv.app ⊤ (V.ι.pullbackSectionsLE L.obj V ⊤ (by simp) t), ?_⟩
    rw [← Iso.symm_hom, Scheme.Modules.nonvanishingLocus_hom_app, hι, eq_top_iff]
    rintro ⟨x, hx⟩ -
    refine (V.ι.mem_preimage (x := ⟨x, hx⟩)).mpr ?_
    simpa only [Scheme.Opens.ι_apply] using ht hx

/-- When the global functions on `X` form a field, for instance on an integral scheme universally
closed over a field, a global section of a line bundle of trivial class vanishes either everywhere
or nowhere. -/
theorem nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one (hX : IsField Γ(X, ⊤))
    {L : InvertibleSheaf X} (hL : LineBundleClass.mk L = 1) (s : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus s = ⊥ ∨ L.obj.nonvanishingLocus s = ⊤ := by
  obtain ⟨r, hr⟩ : L.obj.nonvanishingLocus s ∈ Set.range (X.basicOpen (U := ⊤)) := by
    rw [← range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one hL ⊤]
    exact ⟨s, rfl⟩
  let := hX.toField
  rw [← hr]
  obtain rfl | hr₀ := eq_or_ne r 0
  · exact Or.inl (X.basicOpen_zero ⊤)
  · exact Or.inr (X.basicOpen_of_isUnit hr₀.isUnit)

/-- A line bundle of trivial class on a nonempty scheme has a nonzero global section. -/
theorem exists_ne_zero_of_mk_eq_one [Nonempty X] {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = 1) : ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  obtain ⟨s, hs⟩ : X.basicOpen (1 : Γ(X, ⊤)) ∈ Set.range (L.obj.nonvanishingLocus (U := ⊤)) := by
    rw [range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one hL ⊤]
    exact ⟨1, rfl⟩
  refine ⟨s, fun h0 ↦ ?_⟩
  rw [h0, Scheme.Modules.nonvanishingLocus_zero, X.basicOpen_of_isUnit isUnit_one] at hs
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty ⊤).mpr ⟨Classical.arbitrary X, True.intro⟩
    hs.symm

/-- **Triviality from sections of a line bundle and of its inverse.** On an integral scheme whose
global functions form a field, for instance an integral scheme proper over a field, a line bundle
`L` is trivial exactly when both `L` and a line bundle `L'` of the inverse class have nonzero
global sections. -/
theorem mk_eq_one_iff_exists_ne_zero_of_isField [IsIntegral X] (hX : IsField Γ(X, ⊤))
    {L L' : InvertibleSheaf X} (h : LineBundleClass.mk L * LineBundleClass.mk L' = 1) :
    LineBundleClass.mk L = 1 ↔ (∃ s : Γ(L.obj, ⊤), s ≠ 0) ∧ ∃ t : Γ(L'.obj, ⊤), t ≠ 0 := by
  refine ⟨fun hL ↦ ⟨exists_ne_zero_of_mk_eq_one hL,
    exists_ne_zero_of_mk_eq_one (by simpa [hL] using h)⟩, fun ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ ?_⟩
  -- The product `s ⊗ t` is a nonzero section of a line bundle of trivial class, so it vanishes
  -- nowhere, and neither does `s`.
  have hLL' : LineBundleClass.mk (L ⊗ L') = 1 := by rw [mk_tensorObj, h]
  rcases nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one hX hLL'
    (Scheme.Modules.tmulRight L.obj t s) with h0 | h1
  · exact absurd ((Scheme.Modules.nonvanishingLocus_eq_bot_iff _).mp h0)
      (Scheme.Modules.tmulRight_ne_zero hs ht)
  · have h2 : L.obj.nonvanishingLocus s ⊓ L'.obj.nonvanishingLocus t = ⊤ :=
      (Scheme.Modules.nonvanishingLocus_tmulRight s t).symm.trans h1
    exact mk_eq_one_of_top_le_nonvanishingLocus s (h2.ge.trans inf_le_left)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
