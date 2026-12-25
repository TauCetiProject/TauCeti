/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Stable
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Genus

/-!
# Semistable and stable families of curves

Let `X` be a prestable curve over an algebraically closed field `K`
(`TauCeti.AlgebraicGeometry.PrestableFamily`): a proper connected curve with at worst nodes. Its
arithmetic genus is `dim_K H¹(X, 𝒪_X)`. Its irreducible components and their nodes are recorded
by the dual graph `AlgebraicGeometry.Scheme.dualGraph`, whose vertices are the components of the
normalization, of genus the genus of the normalized component. A rational tail is a vertex of
genus zero carrying one branch of a node, and a rational bridge one of genus zero carrying two
branches, neither from a self-node (`TauCeti.DualGraph.IsRationalTail` and
`TauCeti.DualGraph.IsRationalBridge`). Following the Stacks Project, `X` is

* **semistable** (`AlgebraicGeometry.Scheme.IsSemistableCurve`) when its arithmetic genus is at
  least one and it has no rational tails;
* **stable** (`AlgebraicGeometry.Scheme.IsStableCurve`) when its arithmetic genus is at least two
  and it has neither rational tails nor rational bridges.

A prestable family `f : X ⟶ S` is a **semistable family**
(`TauCeti.AlgebraicGeometry.SemistableFamily`), respectively a **stable family**
(`TauCeti.AlgebraicGeometry.StableFamily`), when the fibre `X ×_S Spec Ω` at every geometric
point `x : Spec Ω ⟶ S`, with `Ω` algebraically closed, is a semistable, respectively stable, curve
over `Ω`. Genus and components are thus tested after
extending the residue field to an algebraic closure, never on the components visible over a
residue field that is not algebraically closed.

The curve predicates are stated over algebraically closed fields only. The dual graph is defined
over any separably closed field, but over one that is not perfect a regular component of the
normalization can acquire a singularity after extension to the algebraic closure, so the genera of
its vertices need not be the geometric ones.

Both curve predicates are invariant under isomorphism over `K` and under extension of
algebraically closed fields: the dual graph does not change
(`AlgebraicGeometry.Scheme.dualGraphIsoOfIso` and `CategoryTheory.IsPullback.dualGraphIso`), and
neither does the dimension of `H¹(X, 𝒪_X)`. A prestable family is semistable, respectively stable,
exactly when it is so as a pointed family without markings, so the results on pointed families of
`TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Stable` apply. Hence the family predicates
are stable under base change, invariant under isomorphism, and descend along surjective base
change. Over an
algebraically closed field `K`, a prestable curve is a semistable or stable family over `Spec K`
exactly when it is a semistable or stable curve. A smooth curve has no nodes, so it has neither
rational tails nor bridges: a smooth prestable family is semistable or stable exactly when its
geometric fibres have arithmetic genus at least one or at least two.

The arithmetic genus is written `Module.finrank K H¹(X, 𝒪_X)` rather than `Scheme.genus`, which
needs `H¹(X, 𝒪_X)` to be finite-dimensional as an instance; the two agree whenever it is
(`AlgebraicGeometry.Scheme.genus_def`). The lower bounds on the genus imply finite-dimensionality,
since `Module.finrank` vanishes on infinite-dimensional spaces. Comparing these predicates with
the log-canonical degrees of the dual graph (`TauCeti.DualGraph.IsSemistable` and
`TauCeti.DualGraph.IsStable`) goes through the genus formula `pₐ(X) = Σ_v g_v + b₁`
(`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus_dualGraph`): a prestable curve is semistable,
respectively stable, exactly when its dual graph without markings is.

## Main definitions

* `AlgebraicGeometry.Scheme.IsSemistableCurve` and `AlgebraicGeometry.Scheme.IsStableCurve`:
  semistable and stable prestable curves over an algebraically closed field.
* `TauCeti.AlgebraicGeometry.SemistableFamily` and `TauCeti.AlgebraicGeometry.StableFamily`:
  prestable families whose geometric fibres are semistable, respectively stable, curves.

## Main results

* `TauCeti.AlgebraicGeometry.isPullback_fiber`: the fibre of a prestable family along a morphism
  is the pullback of the family.
* `AlgebraicGeometry.Scheme.isSemistableCurve_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isStableCurve_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSemistableCurve_iff_of_isPullback` and
  `AlgebraicGeometry.Scheme.isStableCurve_iff_of_isPullback`: invariance under isomorphism and
  under extension of algebraically closed fields.
* `AlgebraicGeometry.Scheme.isSemistableCurve_iff_of_smoothLocus_eq_top` and
  `AlgebraicGeometry.Scheme.isStableCurve_iff_of_smoothLocus_eq_top`: a smooth curve is
  semistable, respectively stable, exactly when its genus is at least one, respectively two.
* `AlgebraicGeometry.Scheme.isSemistableCurve_iff_isSemistable_dualGraph` and
  `AlgebraicGeometry.Scheme.isStableCurve_iff_isStable_dualGraph`: a prestable curve is
  semistable, respectively stable, exactly when its dual graph without markings is.
* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.isSemistable_iff_semistableFamily_toBase` and
  `TauCeti.AlgebraicGeometry.PointedPrestableFamily.isStable_iff_stableFamily_toBase`: a pointed
  family without markings is semistable, respectively stable, exactly when its structure morphism
  is a semistable, respectively stable, family.
* `TauCeti.AlgebraicGeometry.SemistableFamily.isStableUnderBaseChange` and
  `TauCeti.AlgebraicGeometry.StableFamily.isStableUnderBaseChange`: stability under base change.
* `TauCeti.AlgebraicGeometry.SemistableFamily.of_isPullback_of_surjective` and
  `TauCeti.AlgebraicGeometry.StableFamily.of_isPullback_of_surjective`: descent along a surjective
  base change.
* `TauCeti.AlgebraicGeometry.semistableFamily_iff_isSemistableCurve` and
  `TauCeti.AlgebraicGeometry.stableFamily_iff_isStableCurve`: over an algebraically closed field,
  the family predicates are the curve predicates.
* `TauCeti.AlgebraicGeometry.semistableFamily_iff_of_smooth` and
  `TauCeti.AlgebraicGeometry.stableFamily_iff_of_smooth`: smooth families.

## References

* [The Stacks Project, Section 109.21, Semistable curves](https://stacks.math.columbia.edu/tag/0E6X)
* [The Stacks Project, Section 109.22, Stable curves](https://stacks.math.columbia.edu/tag/0E73)
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), 75–109, Definition 1.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Semistable and stable curves over an algebraically closed field -/

section Curve

variable (X : Scheme.{u}) (K : Type u) [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- A prestable curve `X` over an algebraically closed field `K` is **semistable** when its
arithmetic genus `dim_K H¹(X, 𝒪_X)` is at least one and its dual graph has no rational tails, that
is, no smooth rational component meets the rest of the curve in a single point. -/
def IsSemistableCurve : Prop :=
  1 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
    ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v

/-- A prestable curve `X` over an algebraically closed field `K` is **stable** when its arithmetic
genus `dim_K H¹(X, 𝒪_X)` is at least two and its dual graph has neither rational tails nor
rational bridges, that is, no smooth rational component meets the rest of the curve in one point
or in two. -/
def IsStableCurve : Prop :=
  2 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
    ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v ∧
      ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalBridge v

/-- Restatement of the definition of a semistable curve. -/
theorem isSemistableCurve_iff :
    X.IsSemistableCurve K ↔
      1 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
        ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v :=
  Iff.rfl

/-- Restatement of the definition of a stable curve. -/
theorem isStableCurve_iff :
    X.IsStableCurve K ↔
      2 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
        ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v ∧
          ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalBridge v :=
  Iff.rfl

variable {X K}

/-- A stable curve is semistable. -/
theorem IsStableCurve.isSemistableCurve (h : X.IsStableCurve K) : X.IsSemistableCurve K :=
  ⟨one_le_two.trans h.1, fun v ↦ (h.2 v).1⟩

/-! ### Invariance under isomorphism -/

variable {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of K))]
  (e : X ≅ Y) (he : e.hom ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K))

include he in
/-- **Semistability is invariant under isomorphism** of prestable curves over `K`. -/
theorem isSemistableCurve_iff_of_iso : X.IsSemistableCurve K ↔ Y.IsSemistableCurve K := by
  have : e.hom.IsOver (Spec (.of K)) := ⟨he⟩
  let I := dualGraphIsoOfIso (K := K) e he (ι := Empty) Empty.elim Empty.elim (fun i ↦ i.elim)
  rw [isSemistableCurve_iff, isSemistableCurve_iff, e.hom.finrank_cohomology_trivial_of_isIso K 1]
  exact and_congr_right' <| I.vertexEquiv.forall_congr fun _ ↦
    not_congr I.isRationalTail_vertexEquiv_iff.symm

include he in
/-- **Stability is invariant under isomorphism** of prestable curves over `K`. -/
theorem isStableCurve_iff_of_iso : X.IsStableCurve K ↔ Y.IsStableCurve K := by
  have : e.hom.IsOver (Spec (.of K)) := ⟨he⟩
  let I := dualGraphIsoOfIso (K := K) e he (ι := Empty) Empty.elim Empty.elim (fun i ↦ i.elim)
  rw [isStableCurve_iff, isStableCurve_iff, e.hom.finrank_cohomology_trivial_of_isIso K 1]
  exact and_congr_right' <| I.vertexEquiv.forall_congr fun _ ↦
    and_congr (not_congr I.isRationalTail_vertexEquiv_iff.symm)
      (not_congr I.isRationalBridge_vertexEquiv_iff.symm)

end Curve

/-! ### Invariance under extension of algebraically closed fields -/

section FieldExtension

variable {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra K L]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
  [PrestableFamily (X ↘ Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of L))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))))

include H in
/-- **Semistability is invariant under extension of algebraically closed fields.** If `Y` is the
base change of a prestable curve `X` over `K` to an algebraically closed extension `L`, then `Y` is
semistable exactly when `X` is. -/
theorem isSemistableCurve_iff_of_isPullback : Y.IsSemistableCurve L ↔ X.IsSemistableCurve K := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K))
  rw [isSemistableCurve_iff, isSemistableCurve_iff, finrank_cohomology_trivial_eq_of_isPullback H]
  exact and_congr_right' <| H.dualGraphIso.vertexEquiv.forall_congr fun _ ↦
    not_congr H.dualGraphIso.isRationalTail_vertexEquiv_iff.symm

include H in
/-- **Stability is invariant under extension of algebraically closed fields.** If `Y` is the base
change of a prestable curve `X` over `K` to an algebraically closed extension `L`, then `Y` is
stable exactly when `X` is. -/
theorem isStableCurve_iff_of_isPullback : Y.IsStableCurve L ↔ X.IsStableCurve K := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K))
  rw [isStableCurve_iff, isStableCurve_iff, finrank_cohomology_trivial_eq_of_isPullback H]
  exact and_congr_right' <| H.dualGraphIso.vertexEquiv.forall_congr fun _ ↦
    and_congr (not_congr H.dualGraphIso.isRationalTail_vertexEquiv_iff.symm)
      (not_congr H.dualGraphIso.isRationalBridge_vertexEquiv_iff.symm)

end FieldExtension

/-! ### Smooth curves -/

section Smooth

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- **A smooth curve is semistable exactly when its genus is at least one**: it has no rational
tails. -/
theorem isSemistableCurve_iff_of_smoothLocus_eq_top (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    X.IsSemistableCurve K ↔
      1 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  refine (isSemistableCurve_iff X K).trans (and_iff_left fun v hv ↦ ?_)
  have := X.valence_dualGraph_eq_zero_of_smoothLocus_eq_top Empty.elim hs v
  rw [DualGraph.isRationalTail_iff] at hv
  omega

/-- **A smooth curve is stable exactly when its genus is at least two**: it has neither rational
tails nor rational bridges. -/
theorem isStableCurve_iff_of_smoothLocus_eq_top (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    X.IsStableCurve K ↔
      2 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  refine (isStableCurve_iff X K).trans (and_iff_left fun v ↦ ?_)
  have := X.valence_dualGraph_eq_zero_of_smoothLocus_eq_top Empty.elim hs v
  rw [DualGraph.isRationalTail_iff, DualGraph.isRationalBridge_iff]
  omega

end Smooth

/-! ### Stability of the dual graph -/

section DualGraph

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))] {ι : Type*} [Fintype ι] [IsEmpty ι]
  (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- **A prestable curve is semistable exactly when its dual graph is.** For a prestable curve `X`
over an algebraically closed field and its dual graph without markings, indexed by any empty
type: `X` has arithmetic genus at least one and no rational tails exactly when every vertex of the
graph has nonnegative log-canonical degree `2g_v - 2 + val(v)`. -/
theorem isSemistableCurve_iff_isSemistable_dualGraph :
    X.IsSemistableCurve K ↔ (X.dualGraph p).IsSemistable := by
  rw [← DualGraph.isSemistable_reindex_equiv_iff _ (Equiv.equivOfIsEmpty Empty ι),
    X.dualGraph_reindex_of_isEmpty p _ Empty.elim, DualGraph.isSemistable_iff_of_isEmpty,
    ← X.genus_eq_arithmeticGenus_dualGraph, Scheme.genus_def, isSemistableCurve_iff]

/-- **A prestable curve is stable exactly when its dual graph is.** For a prestable curve `X`
over an algebraically closed field and its dual graph without markings, indexed by any empty
type: `X` has arithmetic genus at least two and neither rational tails nor rational bridges
exactly when every vertex of the graph has positive log-canonical degree `2g_v - 2 + val(v)`. -/
theorem isStableCurve_iff_isStable_dualGraph :
    X.IsStableCurve K ↔ (X.dualGraph p).IsStable := by
  rw [← DualGraph.isStable_reindex_equiv_iff _ (Equiv.equivOfIsEmpty Empty ι),
    X.dualGraph_reindex_of_isEmpty p _ Empty.elim, DualGraph.isStable_iff_of_isEmpty,
    ← X.genus_eq_arithmeticGenus_dualGraph, Scheme.genus_def, isStableCurve_iff]

end DualGraph

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

variable {X S T P : Scheme.{u}}

/-! ### Semistable and stable families -/

/-- A **semistable family** is a prestable family `f : X ⟶ S` whose geometric fibres are
semistable curves: for every algebraically closed field `Ω` and every geometric point
`x : Spec Ω ⟶ S`, the fibre `X ×_S Spec Ω` has arithmetic genus at least one and no rational
tails. -/
class SemistableFamily (f : X ⟶ S) : Prop extends PrestableFamily f where
  /-- Every geometric fibre is a semistable curve. -/
  isSemistableCurve_fiber (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsSemistableCurve Ω

/-- A **stable family** is a prestable family `f : X ⟶ S` whose geometric fibres are stable
curves: for every algebraically closed field `Ω` and every geometric point `x : Spec Ω ⟶ S`, the
fibre `X ×_S Spec Ω` has arithmetic genus at least two and neither rational tails nor rational
bridges. -/
class StableFamily (f : X ⟶ S) : Prop extends PrestableFamily f where
  /-- Every geometric fibre is a stable curve. -/
  isStableCurve_fiber (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsStableCurve Ω

/-- A prestable family is semistable exactly when its geometric fibres are semistable curves. -/
theorem semistableFamily_iff (f : X ⟶ S) [PrestableFamily f] :
    SemistableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsSemistableCurve Ω :=
  ⟨fun h ↦ h.isSemistableCurve_fiber, fun h ↦ ⟨h⟩⟩

/-- A prestable family is stable exactly when its geometric fibres are stable curves. -/
theorem stableFamily_iff (f : X ⟶ S) [PrestableFamily f] :
    StableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsStableCurve Ω :=
  ⟨fun h ↦ h.isStableCurve_fiber, fun h ↦ ⟨h⟩⟩

/-- A stable family is semistable. -/
instance StableFamily.semistableFamily (f : X ⟶ S) [StableFamily f] : SemistableFamily f :=
  ⟨fun Ω _ _ x ↦ (StableFamily.isStableCurve_fiber Ω x).isSemistableCurve⟩

/-- The fibre of a prestable family `f` along `x : T ⟶ S` is the pullback of `f` along `x`, with
the first projection to `X` and its structure morphism to `T`. -/
theorem isPullback_fiber (f : X ⟶ S) [PrestableFamily f] (x : T ⟶ S) :
    IsPullback (P := ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total)
      (Limits.pullback.fst f x)
      (((PointedPrestableFamily.ofPrestableFamily f).pullback x).total ↘ T) f x :=
  -- The total space of the fibre is `Limits.pullback f x` and its structure morphism is the
  -- second projection (`PointedPrestableFamily.pullback_total`,
  -- `PointedPrestableFamily.pullback_toBase` and
  -- `PointedPrestableFamily.ofPrestableFamily_toBase`).
  IsPullback.of_hasPullback f x

/-! ### Pointed families without markings -/

/-- **Without markings, a stable pointed family is a stable family**: a pointed prestable family
`P` with no markings is stable exactly when its structure morphism `P.toBase` is a stable family. -/
theorem PointedPrestableFamily.isStable_iff_stableFamily_toBase (P : PointedPrestableFamily S 0) :
    P.IsStable ↔ StableFamily P.toBase := by
  rw [stableFamily_iff, isStable_iff]
  -- The fibres on both sides have the same total space by definition (`pullback_total`).
  exact forall₄_congr fun _ _ _ _ ↦ (Scheme.isStableCurve_iff_isStable_dualGraph _).symm

/-- **Without markings, a semistable pointed family is a semistable family**: a pointed prestable
family `P` with no markings is semistable exactly when its structure morphism `P.toBase` is a
semistable family. -/
theorem PointedPrestableFamily.isSemistable_iff_semistableFamily_toBase
    (P : PointedPrestableFamily S 0) : P.IsSemistable ↔ SemistableFamily P.toBase := by
  rw [semistableFamily_iff, isSemistable_iff]
  -- The fibres on both sides have the same total space by definition (`pullback_total`).
  exact forall₄_congr fun _ _ _ _ ↦ (Scheme.isSemistableCurve_iff_isSemistable_dualGraph _).symm

/-- A prestable family `f`, regarded as a pointed family with no markings, is stable exactly when
`f` is a stable family. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.isStable_ofPrestableFamily_iff (f : X ⟶ S)
    [PrestableFamily f] : (PointedPrestableFamily.ofPrestableFamily f).IsStable ↔ StableFamily f :=
  -- `(ofPrestableFamily f).toBase` is `f` by definition (`ofPrestableFamily_toBase`).
  PointedPrestableFamily.isStable_iff_stableFamily_toBase _

/-- A prestable family `f`, regarded as a pointed family with no markings, is semistable exactly
when `f` is a semistable family. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.isSemistable_ofPrestableFamily_iff (f : X ⟶ S)
    [PrestableFamily f] :
    (PointedPrestableFamily.ofPrestableFamily f).IsSemistable ↔ SemistableFamily f :=
  -- `(ofPrestableFamily f).toBase` is `f` by definition (`ofPrestableFamily_toBase`).
  PointedPrestableFamily.isSemistable_iff_semistableFamily_toBase _

/-! ### Fibres at geometric points -/

section Fiber

variable {f : X ⟶ S} [PrestableFamily f] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  {x : Spec (.of Ω) ⟶ S} {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))]
  [PrestableFamily (Y ↘ Spec (.of Ω))] {g : Y ⟶ X}

/-- The fibre of a prestable family at a geometric point is semistable exactly when any pullback
of the family along the point is. -/
theorem isSemistableCurve_fiber_iff_of_isPullback (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsSemistableCurve Ω ↔
      Y.IsSemistableCurve Ω :=
  (Scheme.isSemistableCurve_iff_of_iso (H.isoIsPullback _ _ (isPullback_fiber f x))
    (H.isoIsPullback_hom_snd _ _ (isPullback_fiber f x))).symm

/-- The fibre of a prestable family at a geometric point is stable exactly when any pullback of
the family along the point is. -/
theorem isStableCurve_fiber_iff_of_isPullback (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsStableCurve Ω ↔
      Y.IsStableCurve Ω :=
  (Scheme.isStableCurve_iff_of_iso (H.isoIsPullback _ _ (isPullback_fiber f x))
    (H.isoIsPullback_hom_snd _ _ (isPullback_fiber f x))).symm

end Fiber

/-! ### Base change -/

section BaseChange

variable {fst : P ⟶ X} {snd : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- **Semistable families are stable under base change.** -/
theorem SemistableFamily.of_isPullback (h : IsPullback fst snd f g) [SemistableFamily f] :
    SemistableFamily snd := by
  have := PrestableFamily.of_isPullback h
  exact snd.isSemistable_ofPrestableFamily_iff.mp <|
    h.ofPrestableFamilyIsoPullback.isSemistablePointedPrestableFamily_iff.mpr <|
      (f.isSemistable_ofPrestableFamily_iff.mpr ‹_›).pullback g

/-- **Stable families are stable under base change.** -/
theorem StableFamily.of_isPullback (h : IsPullback fst snd f g) [StableFamily f] :
    StableFamily snd := by
  have := PrestableFamily.of_isPullback h
  exact snd.isStable_ofPrestableFamily_iff.mp <|
    h.ofPrestableFamilyIsoPullback.isStablePointedPrestableFamily_iff.mpr <|
      (f.isStable_ofPrestableFamily_iff.mpr ‹_›).pullback g

/-- Semistable families are stable under base change. -/
instance SemistableFamily.isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @SemistableFamily.{u} where
  of_isPullback h hf := by
    have := hf
    exact SemistableFamily.of_isPullback h

/-- Stable families are stable under base change. -/
instance StableFamily.isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @StableFamily.{u} where
  of_isPullback h hf := by
    have := hf
    exact StableFamily.of_isPullback h

/-- Semistable families are invariant under isomorphisms of arrows. -/
instance SemistableFamily.respectsIso : MorphismProperty.RespectsIso @SemistableFamily.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Stable families are invariant under isomorphisms of arrows. -/
instance StableFamily.respectsIso : MorphismProperty.RespectsIso @StableFamily.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- The base change of a semistable family along any morphism is semistable. -/
instance SemistableFamily.pullback_snd (f : X ⟶ S) (g : T ⟶ S) [SemistableFamily f] :
    SemistableFamily (Limits.pullback.snd f g) :=
  of_isPullback (.of_hasPullback f g)

/-- The base change of a semistable family along any morphism is semistable. -/
instance SemistableFamily.pullback_fst (f : X ⟶ S) (g : T ⟶ S) [SemistableFamily g] :
    SemistableFamily (Limits.pullback.fst f g) :=
  of_isPullback (IsPullback.of_hasPullback f g).flip

/-- The base change of a stable family along any morphism is stable. -/
instance StableFamily.pullback_snd (f : X ⟶ S) (g : T ⟶ S) [StableFamily f] :
    StableFamily (Limits.pullback.snd f g) :=
  of_isPullback (.of_hasPullback f g)

/-- The base change of a stable family along any morphism is stable. -/
instance StableFamily.pullback_fst (f : X ⟶ S) (g : T ⟶ S) [StableFamily g] :
    StableFamily (Limits.pullback.fst f g) :=
  of_isPullback (IsPullback.of_hasPullback f g).flip

end BaseChange

/-! ### Descent along surjective base change -/

section Descent

variable {fst : P ⟶ X} {snd : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- **Semistability descends along surjective base change.** If the base change `snd` of a
prestable family `f` along a surjective morphism `g` is a semistable family, so is `f`. -/
theorem SemistableFamily.of_isPullback_of_surjective [PrestableFamily f]
    (h : IsPullback fst snd f g) [Surjective g] [SemistableFamily snd] : SemistableFamily f :=
  f.isSemistable_ofPrestableFamily_iff.mp <|
    (PointedPrestableFamily.isSemistable_pullback_iff_of_surjective _ g).mp <|
      h.ofPrestableFamilyIsoPullback.isSemistablePointedPrestableFamily_iff.mp <|
        snd.isSemistable_ofPrestableFamily_iff.mpr ‹_›

/-- **Stability descends along surjective base change.** If the base change `snd` of a prestable
family `f` along a surjective morphism `g` is a stable family, so is `f`. -/
theorem StableFamily.of_isPullback_of_surjective [PrestableFamily f]
    (h : IsPullback fst snd f g) [Surjective g] [StableFamily snd] : StableFamily f :=
  f.isStable_ofPrestableFamily_iff.mp <|
    (PointedPrestableFamily.isStable_pullback_iff_of_surjective _ g).mp <|
      h.ofPrestableFamilyIsoPullback.isStablePointedPrestableFamily_iff.mp <|
        snd.isStable_ofPrestableFamily_iff.mpr ‹_›

/-- A prestable family is semistable exactly when its base change along a surjective morphism
is. -/
theorem semistableFamily_pullback_snd_iff (f : X ⟶ S) [PrestableFamily f] (g : T ⟶ S)
    [Surjective g] : SemistableFamily (Limits.pullback.snd f g) ↔ SemistableFamily f :=
  ⟨fun _ ↦ .of_isPullback_of_surjective (.of_hasPullback f g), fun _ ↦ inferInstance⟩

/-- A prestable family is stable exactly when its base change along a surjective morphism is. -/
theorem stableFamily_pullback_snd_iff (f : X ⟶ S) [PrestableFamily f] (g : T ⟶ S)
    [Surjective g] : StableFamily (Limits.pullback.snd f g) ↔ StableFamily f :=
  ⟨fun _ ↦ .of_isPullback_of_surjective (.of_hasPullback f g), fun _ ↦ inferInstance⟩

end Descent

/-! ### Families over an algebraically closed field -/

section Field

variable (X) (K : Type u) [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- **Over an algebraically closed field, a semistable family is a semistable curve.** -/
theorem semistableFamily_iff_isSemistableCurve :
    SemistableFamily (X ↘ Spec (.of K)) ↔ X.IsSemistableCurve K :=
  -- `(ofPrestableFamily (X ↘ Spec K)).total` is `X` by definition (`ofPrestableFamily_total`).
  (X ↘ Spec (.of K)).isSemistable_ofPrestableFamily_iff.symm.trans <|
    (PointedPrestableFamily.isSemistable_iff_isSemistable_dualGraph _).trans
      (Scheme.isSemistableCurve_iff_isSemistable_dualGraph _).symm

/-- **Over an algebraically closed field, a stable family is a stable curve.** -/
theorem stableFamily_iff_isStableCurve :
    StableFamily (X ↘ Spec (.of K)) ↔ X.IsStableCurve K :=
  -- `(ofPrestableFamily (X ↘ Spec K)).total` is `X` by definition (`ofPrestableFamily_total`).
  (X ↘ Spec (.of K)).isStable_ofPrestableFamily_iff.symm.trans <|
    (PointedPrestableFamily.isStable_iff_isStable_dualGraph _).trans
      (Scheme.isStableCurve_iff_isStable_dualGraph _).symm

end Field

/-! ### Smooth families -/

section Smooth

variable (f : X ⟶ S) [PrestableFamily f] [Smooth f]

/-- The geometric fibres of a smooth family are smooth. -/
private theorem smoothLocus_fiber_eq_top (Ω : Type u) [Field Ω] (x : Spec (.of Ω) ⟶ S) :
    (((PointedPrestableFamily.ofPrestableFamily f).pullback x).total ↘ Spec (.of Ω)).smoothLocus =
      ⊤ :=
  have : Smooth (((PointedPrestableFamily.ofPrestableFamily f).pullback x).total ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_fiber f x) inferInstance
  Scheme.Hom.smoothLocus_eq_top _

/-- **A smooth prestable family is semistable exactly when its geometric fibres have arithmetic
genus at least one.** -/
theorem semistableFamily_iff_of_smooth :
    SemistableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      1 ≤ Module.finrank Ω (Cohomology (InvertibleSheaf.trivial
        ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total).obj 1) := by
  rw [semistableFamily_iff]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦
    Scheme.isSemistableCurve_iff_of_smoothLocus_eq_top (smoothLocus_fiber_eq_top f Ω x)

/-- **A smooth prestable family is stable exactly when its geometric fibres have arithmetic genus
at least two.** -/
theorem stableFamily_iff_of_smooth :
    StableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      2 ≤ Module.finrank Ω (Cohomology (InvertibleSheaf.trivial
        ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total).obj 1) := by
  rw [stableFamily_iff]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦
    Scheme.isStableCurve_iff_of_smoothLocus_eq_top (smoothLocus_fiber_eq_top f Ω x)

end Smooth

end TauCeti.AlgebraicGeometry
