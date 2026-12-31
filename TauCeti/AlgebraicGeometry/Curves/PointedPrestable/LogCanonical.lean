/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.LogCanonical
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Stable

/-!
# Line bundles with the log-canonical degrees on a pointed family of curves

Let `P` be an `n`-pointed prestable family `X ⟶ S`. This file studies the line-bundle classes `b`
on `X` whose restriction to every geometric fibre has the log-canonical degrees: on a component `E`
of the normalization of the fibre, `b` has degree `2 g(E) - 2 + val(E) + n(E)`, where `g(E)` is the
genus of `E`, `val(E)` the number of its points over nodes and `n(E)` the number of its marked
points. The relative dualizing sheaf of `X` over `S` twisted by the markings is such a class.

A class of this kind is relatively ample exactly when the family is stable, and it has nonnegative
degrees on the geometric fibres exactly when the family is semistable. More precisely, its ample
locus is the set of the points of `S` over which the geometric fibre is stable.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.HasLogCanonicalDegrees`: a line-bundle class on
  the total space has the log-canonical degrees on every geometric fibre.

## Main results

* `CategoryTheory.Iso.hasLogCanonicalDegreesPointedPrestableFamily_iff`: the condition is invariant
  under isomorphisms of pointed families.

In the namespace `TauCeti.AlgebraicGeometry.PointedPrestableFamily.HasLogCanonicalDegrees`:

* `pullback`: the condition is stable under base change.
* `isRelativelyAmple_iff_isStable`: such a class is relatively ample if and only if the family is
  stable.
* `forall_nonneg_iff_isSemistable`: its degrees on the geometric fibres are nonnegative if and only
  if the family is semistable.
* `mem_ampleLocus_iff_isStable`: a geometric point lies in its ample locus if and only if the fibre
  is stable.

The last criterion is the case of a pointed family of a statement about a single fibre of a proper
morphism of finite presentation,
`AlgebraicGeometry.Scheme.HasLogCanonicalDegrees.mem_ampleLocus_iff_isStable`.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), Theorem 1.2, pp. 77–78, and its corollary: the relative dualizing
  sheaf of a stable family is relatively ample.
* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, §1: the same for pointed families.
* [The Stacks Project, Tag 0E6Y](https://stacks.math.columbia.edu/tag/0E6Y) and
  [Tag 0E74](https://stacks.math.columbia.edu/tag/0E74): the relative dualizing sheaf of
  semistable and of stable families without markings.
* `Curves/Degree/GeometricComponents.lean`: the proof of `isRelativelyAmple_iff_isStable` follows
  that of `isRelativelyAmple_iff_forall_irreducibleComponents_intersectionNumber_pos` there, in the
  namespace `TauCeti.AlgebraicGeometry.LineBundleClass`, the criterion by the degrees on the
  irreducible components of the geometric fibres.
* `Curves/PointedPrestable/DualGraph.lean`: the proofs of the invariance under isomorphism and under
  base change adapt those of `PointedPrestableFamily.forall_dualGraph_pullback_iff_of_iso` and
  `PointedPrestableFamily.forall_dualGraph_pullback_pullback`, which carry a condition on the dual
  graphs of the geometric fibres along an isomorphism and a base change.

The mathematical sources treat the relative dualizing sheaf, twisted by the markings. Here the
statements are made for every class with the same degrees on the components of the geometric fibres,
because these degrees are all that the proof uses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.PointedPrestableFamily

variable {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)

/-- A line-bundle class `b` on the total space of an `n`-pointed prestable family `P` over `S`
**has the log-canonical degrees** if its restriction to the fibre of `P` at every geometric point
`x : Spec Ω ⟶ S`, with `Ω` algebraically closed, has the log-canonical degrees: its degree on every
component `E` of the normalization of the fibre is `2 g(E) - 2 + val(E) + n(E)`. -/
def HasLogCanonicalDegrees (b : LineBundleClass P.total) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
    (P.pullback x).total.HasLogCanonicalDegrees (P.pullback x).markingPoint
      (LineBundleClass.pullback (Limits.pullback.fst P.toBase x) b)

/-- Restatement of the definition of a line-bundle class with the log-canonical degrees on a pointed
prestable family. -/
theorem hasLogCanonicalDegrees_iff (b : LineBundleClass P.total) :
    P.HasLogCanonicalDegrees b ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
        (P.pullback x).total.HasLogCanonicalDegrees (P.pullback x).markingPoint
          (LineBundleClass.pullback (Limits.pullback.fst P.toBase x) b) :=
  Iff.rfl

variable {P}

/-- Let `ε : P ≅ Q` be an isomorphism of pointed prestable curves over a separably closed
field, `p` and `q` morphisms from their total spaces to `X` and `Y`, and `g : X ⟶ Y` a morphism
compatible with them. For a line-bundle class `b` on `Y`, the class `q^* b` has the log-canonical
degrees on `Q` if and only if `p^* g^* b` has them on `P`. -/
private theorem hasLogCanonicalDegrees_total_iff_of_iso {K : Type u} [Field K] [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (ε : P ≅ Q) {X Y : Scheme.{u}}
    {p : P.total ⟶ X} {q : Q.total ⟶ Y} {g : X ⟶ Y} (h : ε.hom.hom ≫ q = p ≫ g)
    (b : LineBundleClass Y) :
    Q.total.HasLogCanonicalDegrees Q.markingPoint (LineBundleClass.pullback q b) ↔
      P.total.HasLogCanonicalDegrees P.markingPoint
        (LineBundleClass.pullback p (LineBundleClass.pullback g b)) := by
  rw [LineBundleClass.pullback_comp, ← h, ← LineBundleClass.pullback_comp]
  exact P.total.hasLogCanonicalDegrees_iff_of_iso (K := K) (Y := Q.total) _ (asIso ε.hom.hom)
    ε.hom.hom_comp_toBase _ ε.hom.hom_markingPoint _

/-- **The log-canonical degrees are invariant under isomorphism.** Let `e : P ≅ Q` be an isomorphism
of pointed prestable families over `S`. A line-bundle class `b` on `Q` has the log-canonical degrees
if and only if `e^* b` has them on `P`. -/
theorem _root_.CategoryTheory.Iso.hasLogCanonicalDegreesPointedPrestableFamily_iff
    {Q : PointedPrestableFamily S n} (e : P ≅ Q) (b : LineBundleClass Q.total) :
    Q.HasLogCanonicalDegrees b ↔
      P.HasLogCanonicalDegrees (LineBundleClass.pullback e.hom.hom b) := by
  rw [hasLogCanonicalDegrees_iff, hasLogCanonicalDegrees_iff]
  -- `(pullbackFunctor x).obj P` is the fibre `P.pullback x` by definition (`pullbackFunctor_obj`).
  exact forall₄_congr fun Ω _ _ x ↦ hasLogCanonicalDegrees_total_iff_of_iso
    (P := P.pullback x) (Q := Q.pullback x) ((pullbackFunctor x).mapIso e)
    (isPullback_pullbackMap_hom x e.hom).w.symm b

variable {b : LineBundleClass P.total}

namespace HasLogCanonicalDegrees

/-- **The log-canonical degrees are stable under base change.** If a line-bundle class `b` on a
pointed prestable family `P` over `S` has the log-canonical degrees, so does its pullback to the
base change of `P` along a morphism `g : T ⟶ S`. -/
theorem pullback (h : P.HasLogCanonicalDegrees b) {T : Scheme.{u}} (g : T ⟶ S) :
    (P.pullback g).HasLogCanonicalDegrees
      (LineBundleClass.pullback (Limits.pullback.fst P.toBase g) b) := by
  rw [hasLogCanonicalDegrees_iff] at h ⊢
  intro Ω _ _ y
  -- The fibre of the base change at `y` is the fibre of `P` at `y ≫ g`.
  let e := P.pullbackCompIso g y
  have he : e.hom.hom ≫ Limits.pullback.fst P.toBase (y ≫ g) =
      Limits.pullback.fst (P.pullback g).toBase y ≫ Limits.pullback.fst P.toBase g := by
    rw [pullbackCompIso_hom_hom]
    exact pullbackLeftPullbackSndIso_hom_fst _ _ _
  exact (hasLogCanonicalDegrees_total_iff_of_iso e he b).mp (h Ω (y ≫ g))

/-- **The ample locus of a class with the log-canonical degrees is the stable locus.** Let `b` be a
line-bundle class with the log-canonical degrees on a pointed prestable family `P` over `S`, and
`x : Spec Ω ⟶ S` a geometric point, with `Ω` algebraically closed. The image of `x` lies in the
ample locus of `b` if and only if the dual graph of the fibre of `P` at `x` is stable. -/
theorem mem_ampleLocus_iff_isStable (h : P.HasLogCanonicalDegrees b) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω)) :
    x t ∈ LineBundleClass.ampleLocus P.toBase b ↔ (P.pullback x).dualGraph.IsStable :=
  (P.hasLogCanonicalDegrees_iff b |>.mp h Ω x).mem_ampleLocus_iff_isStable
    (IsPullback.of_hasPullback P.toBase x) t

/-- **A class with the log-canonical degrees is relatively ample exactly on stable families.** Let
`b` be a line-bundle class with the log-canonical degrees on a pointed prestable family `P` over a
scheme `S`. Then `b` is ample relative to `S` if and only if `P` is stable. -/
theorem isRelativelyAmple_iff_isStable (h : P.HasLogCanonicalDegrees b) :
    b.IsRelativelyAmple P.toBase ↔ P.IsStable := by
  rw [← LineBundleClass.ampleLocus_eq_top_iff, isStable_iff]
  refine ⟨fun htop Ω _ _ x ↦ ?_, fun hP ↦ top_unique fun s _ ↦ ?_⟩
  · exact (h.mem_ampleLocus_iff_isStable x default).mp (htop ▸ TopologicalSpace.Opens.mem_top _)
  · rw [← S.fromSpecAlgebraicClosure_apply s default]
    exact (h.mem_ampleLocus_iff_isStable _ _).mpr (hP _ _)

/-- **A class with the log-canonical degrees has nonnegative degrees exactly on semistable
families.** Let `b` be a line-bundle class with the log-canonical degrees on a pointed prestable
family `P` over a scheme `S`. Then `b` has nonnegative degree on every component of the
normalization of every geometric fibre if and only if `P` is semistable. -/
theorem forall_nonneg_iff_isSemistable (h : P.HasLogCanonicalDegrees b) :
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S)
      (v : irreducibleComponents ((P.pullback x).total.singularLocus Ω).blowup),
        0 ≤ LineBundleClass.intersectionNumber Ω
          (((P.pullback x).total.blowupComponent v).ι ≫
            ((P.pullback x).total.singularLocus Ω).blowupToBase)
          (LineBundleClass.pullback (Limits.pullback.fst P.toBase x) b)) ↔ P.IsSemistable := by
  rw [hasLogCanonicalDegrees_iff] at h
  rw [isSemistable_iff]
  exact forall₄_congr fun Ω _ _ x ↦ (h Ω x).forall_nonneg_iff_isSemistable

end HasLogCanonicalDegrees

end TauCeti.AlgebraicGeometry.PointedPrestableFamily
