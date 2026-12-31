/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.DualGraph.Forget

/-!
# Stable and semistable pointed families of curves

Let `P` be an `n`-pointed prestable family over a scheme `S`
(`TauCeti.AlgebraicGeometry.PointedPrestableFamily`): a prestable family `X ⟶ S` with `n`
sections through the smooth locus, pairwise disjoint. At a geometric point `x : Spec Ω ⟶ S`, with
`Ω` algebraically closed, its fibre is an `n`-pointed prestable curve over `Ω`, and the dual graph
of that curve (`TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraph`) records for every
component `E` of the normalization its genus `g_E`, the number `val(E)` of its points over nodes
and the number `n(E)` of its marked points. The **log-canonical degree** of `E` is
`2g_E - 2 + val(E) + n(E)`, the degree on `E` of the dualizing sheaf twisted by the marked points.

It is positive unless `E` is rational with at most two special points, or of genus one with none;
these are the components with infinitely many automorphisms fixing the special points. For families
without markings see `TauCeti.AlgebraicGeometry.Curves.Stability`.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.IsStable`: the family `P` is **stable** when
  every component of every geometric fibre has positive log-canonical degree.
* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.IsSemistable`: the family `P` is
  **semistable** when none has negative log-canonical degree.

## Main results

* `CategoryTheory.Iso.isStablePointedPrestableFamily_iff` and
  `CategoryTheory.Iso.isSemistablePointedPrestableFamily_iff`: invariance under isomorphism.

In the namespace `TauCeti.AlgebraicGeometry.PointedPrestableFamily`:

* `IsStable.pullback` and `IsSemistable.pullback`: stability under base change.
* `isStable_pullback_iff_of_surjective` and `isSemistable_pullback_iff_of_surjective`: the
  conditions can be tested after a surjective base change.
* `isStable_iff_isStable_dualGraph` and `isSemistable_iff_isSemistable_dualGraph`: over an
  algebraically closed field, they are the conditions on the dual graph of the curve.
* `isStable_reindex_equiv_iff` and `isSemistable_reindex_equiv_iff`: independence of the order of
  the markings.
* `IsStable.of_reindex` and `IsSemistable.of_reindex`: a family which is stable, respectively
  semistable, after forgetting some markings is itself stable, respectively semistable: adding
  markings preserves both conditions.
* `IsStable.isSemistable_reindex`: forgetting any one marking of a stable `(n + 1)`-pointed
  family leaves a semistable `n`-pointed family.
* `IsStable.two_mul_finrank_cohomology_sub_two_add_pos` and
  `IsSemistable.two_mul_finrank_cohomology_sub_two_add_nonneg`: an `n`-pointed prestable curve of
  arithmetic genus `g` over a field has `2g - 2 + n > 0` if stable, `2g - 2 + n ≥ 0` if semistable.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), 75–109, Definition 1.1.
* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, Definition 1.1, for stable pointed curves.
* [The Stacks Project, Section 109.22, Stable curves](https://stacks.math.columbia.edu/tag/0E73)
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedPrestableFamily

variable {S T : Scheme.{u}} {m n : ℕ}

/-! ### Stable and semistable pointed families -/

/-- An `n`-pointed prestable family is **stable** when the dual graph of each of its geometric
fibres, with its markings, is stable: for every algebraically closed field `Ω` and every point
`x : Spec Ω ⟶ S`, every component `E` of the normalization of the fibre at `x` has
`2g_E - 2 + val(E) + n(E) > 0`, where `val(E)` counts its points over nodes and `n(E)` its
marked points. -/
def IsStable (P : PointedPrestableFamily S n) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
    (P.pullback x).dualGraph.IsStable

/-- An `n`-pointed prestable family is **semistable** when the dual graph of each of its geometric
fibres, with its markings, is semistable: for every algebraically closed field `Ω` and every
point `x : Spec Ω ⟶ S`, every component `E` of the normalization of the fibre at `x` has
`2g_E - 2 + val(E) + n(E) ≥ 0`. -/
def IsSemistable (P : PointedPrestableFamily S n) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
    (P.pullback x).dualGraph.IsSemistable

/-- Restatement of the definition of a stable pointed family. -/
theorem isStable_iff (P : PointedPrestableFamily S n) :
    P.IsStable ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      (P.pullback x).dualGraph.IsStable := Iff.rfl

/-- Restatement of the definition of a semistable pointed family. -/
theorem isSemistable_iff (P : PointedPrestableFamily S n) :
    P.IsSemistable ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      (P.pullback x).dualGraph.IsSemistable := Iff.rfl

variable {P Q : PointedPrestableFamily S n}

/-- A stable pointed family is semistable. -/
theorem IsStable.isSemistable (h : P.IsStable) : P.IsSemistable :=
  fun Ω _ _ x ↦ (h Ω x).isSemistable

/-- **Stability of pointed families is invariant under isomorphism.** -/
theorem _root_.CategoryTheory.Iso.isStablePointedPrestableFamily_iff (e : P ≅ Q) :
    P.IsStable ↔ Q.IsStable :=
  forall_dualGraph_pullback_iff_of_iso (fun G ↦ G.IsStable) (fun f ↦ f.isStable_iff) e

/-- **Semistability of pointed families is invariant under isomorphism.** -/
theorem _root_.CategoryTheory.Iso.isSemistablePointedPrestableFamily_iff (e : P ≅ Q) :
    P.IsSemistable ↔ Q.IsSemistable :=
  forall_dualGraph_pullback_iff_of_iso (fun G ↦ G.IsSemistable) (fun f ↦ f.isSemistable_iff) e

/-- **Stable pointed families are stable under base change**: the base change of a stable
pointed family along any morphism `b : T ⟶ S` is stable. -/
theorem IsStable.pullback (h : P.IsStable) (b : T ⟶ S) : (P.pullback b).IsStable :=
  forall_dualGraph_pullback_pullback (fun G ↦ G.IsStable) (fun f ↦ f.isStable_iff) h b

/-- **Semistable pointed families are stable under base change**: the base change of a semistable
pointed family along any morphism `b : T ⟶ S` is semistable. -/
theorem IsSemistable.pullback (h : P.IsSemistable) (b : T ⟶ S) : (P.pullback b).IsSemistable :=
  forall_dualGraph_pullback_pullback (fun G ↦ G.IsSemistable) (fun f ↦ f.isSemistable_iff) h b

variable (P)

/-- **Stability of a pointed family can be tested after a surjective base change**: for
surjective `b : T ⟶ S`, the base change of `P` along `b` is stable exactly when `P` is. -/
theorem isStable_pullback_iff_of_surjective (b : T ⟶ S) [Surjective b] :
    (P.pullback b).IsStable ↔ P.IsStable :=
  ⟨forall_dualGraph_pullback_of_surjective (fun G ↦ G.IsStable) (fun f ↦ f.isStable_iff) b,
    fun h ↦ h.pullback b⟩

/-- **Semistability of a pointed family can be tested after a surjective base change**: for
surjective `b : T ⟶ S`, the base change of `P` along `b` is semistable exactly when `P` is. -/
theorem isSemistable_pullback_iff_of_surjective (b : T ⟶ S) [Surjective b] :
    (P.pullback b).IsSemistable ↔ P.IsSemistable :=
  ⟨forall_dualGraph_pullback_of_surjective (fun G ↦ G.IsSemistable) (fun f ↦ f.isSemistable_iff)
    b, fun h ↦ h.pullback b⟩

/-- **Over an algebraically closed field, a pointed prestable curve is stable exactly when its
dual graph is.** -/
theorem isStable_iff_isStable_dualGraph {K : Type u} [Field K] [IsAlgClosed K]
    (P : PointedPrestableFamily (Spec (.of K)) n) : P.IsStable ↔ P.dualGraph.IsStable :=
  P.forall_dualGraph_pullback_iff_of_isAlgClosed (fun G ↦ G.IsStable) fun f ↦ f.isStable_iff

/-- **Over an algebraically closed field, a pointed prestable curve is semistable exactly when
its dual graph is.** -/
theorem isSemistable_iff_isSemistable_dualGraph {K : Type u} [Field K] [IsAlgClosed K]
    (P : PointedPrestableFamily (Spec (.of K)) n) : P.IsSemistable ↔ P.dualGraph.IsSemistable :=
  P.forall_dualGraph_pullback_iff_of_isAlgClosed (fun G ↦ G.IsSemistable) fun f ↦ f.isSemistable_iff

/-- Stability of a pointed family does not depend on the order of the markings. -/
@[simp]
theorem isStable_reindex_equiv_iff (e : Fin m ≃ Fin n) :
    (P.reindex e.toEmbedding).IsStable ↔ P.IsStable :=
  forall₄_congr fun _ _ _ x ↦ by simp [reindex_pullback]

/-- Semistability of a pointed family does not depend on the order of the markings. -/
@[simp]
theorem isSemistable_reindex_equiv_iff (e : Fin m ≃ Fin n) :
    (P.reindex e.toEmbedding).IsSemistable ↔ P.IsSemistable :=
  forall₄_congr fun _ _ _ x ↦ by simp [reindex_pullback]

variable {P} in
/-- **Adding markings preserves stability.** A pointed prestable family which is stable after
forgetting the markings outside the image of `e : Fin m ↪ Fin n` is stable. -/
theorem IsStable.of_reindex {e : Fin m ↪ Fin n} (h : (P.reindex e).IsStable) : P.IsStable :=
  (isStable_iff P).mpr fun Ω _ _ x ↦ by
    have := (isStable_iff _).mp h Ω x
    rw [reindex_pullback, dualGraph_reindex] at this
    exact this.of_reindex e.injective

variable {P} in
/-- **Adding markings preserves semistability.** A pointed prestable family which is semistable
after forgetting the markings outside the image of `e : Fin m ↪ Fin n` is semistable. -/
theorem IsSemistable.of_reindex {e : Fin m ↪ Fin n} (h : (P.reindex e).IsSemistable) :
    P.IsSemistable :=
  (isSemistable_iff P).mpr fun Ω _ _ x ↦ by
    have := (isSemistable_iff _).mp h Ω x
    rw [reindex_pullback, dualGraph_reindex] at this
    exact this.of_reindex e.injective

/-- **Forgetting one marking of a stable pointed family leaves a semistable one**: if an
`(n + 1)`-pointed prestable family is stable, its reindexing along any embedding
`e : Fin n ↪ Fin (n + 1)`, which forgets the one marking not in the range of `e`, is
semistable. -/
theorem IsStable.isSemistable_reindex {P : PointedPrestableFamily S (n + 1)} (h : P.IsStable)
    (e : Fin n ↪ Fin (n + 1)) : (P.reindex e).IsSemistable := fun Ω _ _ x ↦ by
  rw [reindex_pullback, dualGraph_reindex]
  exact (h Ω x).isSemistable_reindex_of_card_eq_succ e.injective (by simp)

/-- **The numerical range of pointed stability.** A stable `n`-pointed prestable curve over a field
`K` has `2g - 2 + n > 0`, where `g = dim_K H¹` of its structure sheaf is its arithmetic genus. -/
theorem IsStable.two_mul_finrank_cohomology_sub_two_add_pos {K : Type u} [Field K]
    {P : PointedPrestableFamily (Spec (.of K)) n} (h : P.IsStable) :
    0 < 2 * (finrank K (Cohomology (InvertibleSheaf.trivial P.total).obj 1) : ℤ) - 2 + n := by
  have hpos := (h (AlgebraicClosure K) (Spec.map
    (CommRingCat.ofHom (algebraMap K _)))).two_mul_arithmeticGenus_sub_two_add_card_pos
  rwa [arithmeticGenus_dualGraph_pullback, Fintype.card_fin] at hpos

/-- A semistable `n`-pointed prestable curve over a field `K` has `2g - 2 + n ≥ 0`, where
`g = dim_K H¹` of its structure sheaf is its arithmetic genus. -/
theorem IsSemistable.two_mul_finrank_cohomology_sub_two_add_nonneg {K : Type u} [Field K]
    {P : PointedPrestableFamily (Spec (.of K)) n} (h : P.IsSemistable) :
    0 ≤ 2 * (finrank K (Cohomology (InvertibleSheaf.trivial P.total).obj 1) : ℤ) - 2 + n := by
  have hnn := (h (AlgebraicClosure K) (Spec.map
    (CommRingCat.ofHom (algebraMap K _)))).two_mul_arithmeticGenus_sub_two_add_card_nonneg
  rwa [arithmeticGenus_dualGraph_pullback, Fintype.card_fin] at hnn

end PointedPrestableFamily

end TauCeti.AlgebraicGeometry
