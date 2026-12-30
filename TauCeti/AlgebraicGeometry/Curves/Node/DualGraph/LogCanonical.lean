/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Ample
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# Line bundles with the log-canonical degrees on a prestable curve

Let `X` be a prestable curve over a separably closed field `K`, with finitely many marked points `p`
in its smooth locus, and let `ν : X^ν ⟶ X` be its normalization, the blowup of its singular
subscheme. This file studies the line-bundle classes `a` on `X` whose pullback to every component
`w` of `X^ν` has the degree

`2 g(w) - 2 + val(w) + n(w)`,

the log-canonical degree of `w` in the dual graph of `X`. Here `g(w)` is the genus of `w`, `val(w)`
the number of its points over nodes, and `n(w)` the number of indices `i` such that the point of
`X^ν` over `p i` lies on `w`, so that a point marked several times counts with multiplicity. The
marked points are arbitrary points of the smooth locus. If they are all `K`-rational, the dualizing
sheaf of `X` twisted by the divisor `∑ i, p i` has these degrees, and the statements about it that
depend only on its degrees hold for all such classes.

A line bundle on a prestable curve is ample exactly when its degrees on the components of the
normalization are positive. So a class with the log-canonical degrees is ample if and only if the
dual graph of `X` with the markings `p` is stable, and it has nonnegative degrees if and only if
this graph is semistable. These are conditions on the graph only: the marked points may coincide,
and three equal markings on the projective line give a stable graph. When the marked points are
distinct and `K`-rational, they are the stability and semistability of the pointed curve.

The same holds at one fibre of a proper morphism `f : X ⟶ S` of finite presentation. Suppose that
the fibre `Y` at a point `x : Spec Ω ⟶ S` with values in a separably closed field is a prestable
curve with finitely many marked points in its smooth locus, and that a class `a` on `X` has the
log-canonical degrees on `Y`. Then the image of `x` lies in the ample locus of `a` if and only if
the dual graph of `Y` is stable. The markings need not extend to sections of `f`, and nothing is
assumed on the other fibres.

## Main definitions

* `AlgebraicGeometry.Scheme.HasLogCanonicalDegrees`: a line-bundle class on `X` has the
  log-canonical degrees.

## Main results

* `AlgebraicGeometry.Scheme.HasLogCanonicalDegrees.isAmple_iff_isStable`: such a class is ample if
  and only if the dual graph is stable.
* `AlgebraicGeometry.Scheme.HasLogCanonicalDegrees.forall_nonneg_iff_isSemistable`: its degrees are
  nonnegative if and only if the dual graph is semistable.
* `AlgebraicGeometry.Scheme.hasLogCanonicalDegrees_iff_of_iso`: invariance of the condition under
  isomorphisms of pointed prestable curves.
* `AlgebraicGeometry.Scheme.HasLogCanonicalDegrees.mem_ampleLocus_iff_isStable`: the criterion at
  one fibre of a proper morphism of finite presentation.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), Theorem 1.2, pp. 77–78: the dualizing sheaf of a stable curve has
  positive degree on every component, and is ample.
* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, §1: the same for pointed curves and the dualizing
  sheaf twisted by the marked points.
* A. Grothendieck, *EGA IV₃*, 9.6.4, for the ample locus of a proper morphism of finite
  presentation.
* `Curves/Degree/GeometricComponents.lean`: the proof of the criterion at one fibre follows that of
  `mem_ampleLocus_iff_forall_irreducibleComponents_intersectionNumber_pos` there, in the namespace
  `TauCeti.AlgebraicGeometry.LineBundleClass`, the criterion by the degrees on the irreducible
  components of the fibre.

The first two sources treat the dualizing sheaf. Here the statements are for any line-bundle class
with its degrees, and they are equivalences.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] [IsSepClosed K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))] {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

section Fintype

variable [Fintype ι]

/-- A line-bundle class `a` on a prestable curve `X` over a separably closed field, with finitely
many marked points `p` in its smooth locus, not necessarily distinct, **has the log-canonical
degrees** if its degree on every component `w` of the normalization of `X` is the log-canonical
degree `2 g(w) - 2 + val(w) + n(w)` of `w` in the dual graph of `X`, where `n(w)` is the number of
indices `i` such that the point of the normalization over `p i` lies on `w`. -/
def HasLogCanonicalDegrees (a : LineBundleClass X) : Prop :=
  ∀ w : (X.dualGraph p).Vertex, LineBundleClass.intersectionNumber K
    ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase) a =
      (X.dualGraph p).logCanonicalDegree w

/-- Restatement of the definition of a line-bundle class with the log-canonical degrees. -/
theorem hasLogCanonicalDegrees_iff (a : LineBundleClass X) :
    X.HasLogCanonicalDegrees p a ↔ ∀ w : (X.dualGraph p).Vertex,
      LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase) a =
          (X.dualGraph p).logCanonicalDegree w :=
  Iff.rfl

variable {X p} {a : LineBundleClass X}

/-- **A class with the log-canonical degrees is ample exactly when the dual graph is stable.** Let
`a` be a line-bundle class with the log-canonical degrees on a prestable curve `X` over a separably
closed field, with finitely many marked points `p` in its smooth locus, not necessarily distinct.
Then `a` is ample if and only if the dual graph of `X` with the markings `p` is stable. -/
theorem HasLogCanonicalDegrees.isAmple_iff_isStable (h : X.HasLogCanonicalDegrees p a) :
    a.IsAmple ↔ (X.dualGraph p).IsStable := by
  rw [hasLogCanonicalDegrees_iff] at h
  rw [X.isAmple_iff_forall_blowupComponent_intersectionNumber_pos (K := K), DualGraph.isStable_iff,
    ← (X.dualGraphVertexEquiv p).forall_congr_right]
  simp only [h]

/-- **A class with the log-canonical degrees has nonnegative degrees exactly when the dual graph is
semistable.** Let `a` be a line-bundle class with the log-canonical degrees on a prestable curve `X`
over a separably closed field, with finitely many marked points `p` in its smooth locus, not
necessarily distinct. Then `a` has nonnegative degree on every component of the normalization of `X`
if and only if the dual graph of `X` with the markings `p` is semistable. -/
theorem HasLogCanonicalDegrees.forall_nonneg_iff_isSemistable (h : X.HasLogCanonicalDegrees p a) :
    (∀ v : irreducibleComponents (X.singularLocus K).blowup,
      0 ≤ LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) a) ↔
      (X.dualGraph p).IsSemistable := by
  rw [hasLogCanonicalDegrees_iff] at h
  rw [DualGraph.isSemistable_iff, ← (X.dualGraphVertexEquiv p).forall_congr_right]
  simp only [h]

end Fintype

/-! ### Invariance under isomorphism -/

variable {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of K))]
  (e : X ≅ Y) (he : e.hom ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K))
  (q : ι → (Y ↘ Spec (.of K)).smoothLocus) (hpq : ∀ i, e.hom (p i : X) = q i)

include he hpq in
/-- **The condition is invariant under isomorphism.** Let `e : X ≅ Y` be an isomorphism over a
separably closed field `K` of prestable curves over `K` that carries finitely many marked points `p`
in the smooth locus of `X` to marked points `q` in that of `Y`. A line-bundle class `a` on `Y` has
the log-canonical degrees if and only if `e^* a` has them on `X`. -/
theorem hasLogCanonicalDegrees_iff_of_iso [Fintype ι] (a : LineBundleClass Y) :
    Y.HasLogCanonicalDegrees q a ↔
      X.HasLogCanonicalDegrees p (LineBundleClass.pullback e.hom a) := by
  let f := dualGraphIsoOfIso e he p q hpq
  rw [hasLogCanonicalDegrees_iff, hasLogCanonicalDegrees_iff, ← f.vertexEquiv.forall_congr_right]
  exact forall_congr' fun w ↦ by
    rw [intersectionNumber_blowupComponent_dualGraphIsoOfIso, f.logCanonicalDegree_vertexEquiv]

/-! ### The ample locus at one fibre -/

/-- **The ample locus at a point where the fibre has the log-canonical degrees.** Let `f : X ⟶ S` be
proper and of finite presentation, and let `Y` be the fibre of `f` along a point `x : Spec Ω ⟶ S`
with values in a separably closed field `Ω`. Suppose that `Y` is a prestable curve over `Ω`, with
finitely many marked points `p` in its smooth locus, not necessarily distinct, and that the pullback
to `Y` of a line-bundle class `a` on `X` has the log-canonical degrees; nothing is assumed on the
other fibres. Then the image of `x` lies in the ample locus of `a` if and only if the dual graph of
`Y` with the markings `p` is stable. -/
theorem HasLogCanonicalDegrees.mem_ampleLocus_iff_isStable
    {S X Y : Scheme.{u}} {f : X ⟶ S} [IsProper f] [LocallyOfFinitePresentation f]
    {a : LineBundleClass X} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Y.Over (Spec (.of Ω))]
    [PrestableFamily (Y ↘ Spec (.of Ω))] {ι : Type v} [Fintype ι]
    {p : ι → (Y ↘ Spec (.of Ω)).smoothLocus} {g : Y ⟶ X} {x : Spec (.of Ω) ⟶ S}
    (h : Y.HasLogCanonicalDegrees p (LineBundleClass.pullback g a))
    (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) (t : Spec (.of Ω)) :
    x t ∈ LineBundleClass.ampleLocus f a ↔ (Y.dualGraph p).IsStable := by
  rw [← h.isAmple_iff_isStable, LineBundleClass.mem_ampleLocus,
    ← LineBundleClass.isAmple_pullback_fiberι_iff_of_isPullback H a t,
    LineBundleClass.isAmple_pullback_iff_of_isIso]

end AlgebraicGeometry.Scheme
