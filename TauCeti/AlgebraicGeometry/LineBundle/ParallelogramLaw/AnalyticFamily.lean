/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.HomogeneousCoordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.FiberProduct
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.HomogeneousCoordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.FiberProduct
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group

/-!
# The parallelogram law along analytic families of points

Let `A` be a group scheme over a commutative ring `k`, let `𝕜` be a nontrivially normed field
that is a `k`-algebra, for instance `k = 𝕜 = ℂ`, and let `N` be a line bundle on `A` whose class
satisfies the parallelogram law (`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw`).
Choose a vector `v g` of homogeneous coordinates of every `𝕜`-point `g` of `A` for sections `s i`
of `N`. Read on `A × A` in homogeneous coordinates
(`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.exists_isHomogeneousCoordinates`),
the law gives a line bundle on `A × A` for which both the products
`v (g h) k * v (g / h) l * v 1 m ^ 2` and the squares `(v g i * v h j) ^ 2` are homogeneous
coordinates of the point `(g, h)`. So the two systems fit together after the first is multiplied
by a number `C (g, h) ≠ 0`. Along a pair of analytic families of points `φ` and `ψ`, the quotient
of the two is analytic at every parameter `w` where the denominator `v (φ w) i * v (ψ w) j` does
not vanish
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`).
This is the functional equation behind the factor of automorphy of a line bundle with the
parallelogram law along a uniformisation.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.exists_ne_zero_analyticAt_mul_div`:
  for a line bundle with the parallelogram law, a function `C` without zeros on pairs of
  `𝕜`-points such that, for families `φ` and `ψ` analytic at `w` with `v (φ w) i ≠ 0` and
  `v (ψ w) j ≠ 0`, the quotient
  `C (φ, ψ) * (v (φ ψ) k * v (φ / ψ) l * v 1 m ^ 2) / (v φ i * v ψ j) ^ 2` is analytic at `w`.

## References

* D. Mumford, *Abelian varieties*, Section 6.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw

open SchemePointTopology

universe u

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {A : Over (Spec (.of k))} [GrpObj A] {N : InvertibleSheaf A.left} {I : Type*}
  {s : I → Γ(N.obj, ⊤)}

/-- **The parallelogram law along analytic families.** Let `N` be a line bundle on a group scheme
`A` over a commutative ring `k` whose class satisfies the parallelogram law, let `𝕜` be a
nontrivially normed field that is a `k`-algebra, and let `v g` be a vector of homogeneous
coordinates of every `𝕜`-point `g` of `A` for sections `s i` of `N`. There is a function `C`
without zeros on pairs of `𝕜`-points, independent of the parameter space, such that, for
families `φ` and `ψ` of `𝕜`-points on any normed space over `𝕜`, analytic at `w`, and
indices with `v (φ w) i ≠ 0` and `v (ψ w) j ≠ 0`, the function
`C (φ, ψ) * (v (φ ψ) k * v (φ / ψ) l * v 1 m ^ 2) / (v φ i * v ψ j) ^ 2` is analytic at `w`. -/
theorem exists_ne_zero_analyticAt_mul_div
    (hN : (LineBundleClass.mk N).ParallelogramLaw) {v : Points (R := 𝕜) A.hom → I → 𝕜}
    (hv : ∀ g : Points (R := 𝕜) A.hom, g.val.IsHomogeneousCoordinates N.obj s fun i ↦
      (Scheme.ΓSpecIso (.of 𝕜)).inv (v g i)) :
    ∃ C : Points (R := 𝕜) A.hom → Points (R := 𝕜) A.hom → 𝕜, (∀ g h, C g h ≠ 0) ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
        (φ ψ : V → Points (R := 𝕜) A.hom) (w : V), IsAnalyticFamilyAt φ w →
        IsAnalyticFamilyAt ψ w → ∀ i j k l m : I, v (φ w) i ≠ 0 → v (ψ w) j ≠ 0 →
          AnalyticAt 𝕜 (fun p ↦ C (φ p) (ψ p) *
            (v (φ p * ψ p) k * v (φ p / ψ p) l * v 1 m ^ 2) / (v (φ p) i * v (ψ p) j) ^ 2) w := by
  obtain ⟨Q, σ, τ, hQ⟩ := hN.exists_isHomogeneousCoordinates s (fst A A) (snd A A)
  let hP := IsPullback.of_hasPullback A.hom A.hom
  let pair : Points (R := 𝕜) A.hom × Points (R := 𝕜) A.hom → Points (R := 𝕜) (A ⊗ A).hom :=
    (pointsProdEquivOfIsPullback (R := 𝕜) hP (Over.tensorObj_hom A A).symm).symm
  have h₁ (p) : map (fst A A).left (Over.w _) (pair p) = p.1 :=
    map_fst_pointsProdEquivOfIsPullback_symm hP _ p
  have h₂ (p) : map (snd A A).left (Over.w _) (pair p) = p.2 :=
    map_snd_pointsProdEquivOfIsPullback_symm hP _ (Over.w (snd A A)) p
  have key (m : A ⊗ A ⟶ A) (p) (g) (hg : map m.left (Over.w m) (pair p) = g) :
      ((pair p).val ≫ m.left).IsHomogeneousCoordinates N.obj s fun i ↦
        (Scheme.ΓSpecIso (.of 𝕜)).inv (v g i) := by
    subst hg
    simpa only [map_val] using hv (map m.left (Over.w m) (pair p))
  have hq (p) := hQ (pair p).val
    (key _ p (p.1 * p.2) (by rw [map_mul_left, h₁, h₂]))
    (key _ p (p.1 / p.2) (by rw [map_div_left, h₁, h₂]))
    (key _ p 1 (map_one_left _)) (key _ p p.1 (h₁ p)) (key _ p p.2 (h₂ p))
  choose u hu using fun p ↦ (hq p).2.exists_units_sumElim (hq p).1
  refine ⟨fun g h ↦ (Scheme.ΓSpecIso (.of 𝕜)).hom (u (g, h)),
    fun g h ↦ ((u (g, h)).isUnit.map (Scheme.ΓSpecIso (.of 𝕜)).hom.hom).ne_zero,
    fun {V} _ _ φ ψ w hφ hψ i j k l m hi hj ↦ ?_⟩
  have hpair : IsAnalyticFamilyAt (fun p ↦ pair (φ p, ψ p)) w :=
    (isAnalyticFamilyAt_iff_of_isPullback hP (Over.tensorObj_hom A A).symm
      (Over.w (snd A A))).2 ⟨(funext fun z ↦ h₁ (φ z, ψ z)) ▸ hφ,
        (funext fun z ↦ h₂ (φ z, ψ z)) ▸ hψ⟩
  let W (p : V) : (I × I) ⊕ ((I × I) × I) → 𝕜 :=
    Sum.elim (fun r ↦ (v (φ p) r.1 * v (ψ p) r.2) ^ 2) fun r ↦
      (Scheme.ΓSpecIso (.of 𝕜)).hom (u (φ p, ψ p)) *
        (v (φ p * ψ p) r.1.1 * v (φ p / ψ p) r.1.2 * v 1 r.2 ^ 2)
  have hW (p : V) : (pair (φ p, ψ p)).val.IsHomogeneousCoordinates Q.obj (Sum.elim τ σ) fun r ↦
      (Scheme.ΓSpecIso (.of 𝕜)).inv (W p r) := by
    convert hu (φ p, ψ p) using 1
    funext r
    rcases r with r | r <;> simp [W]
  exact hpair.analyticAt_div_of_isHomogeneousCoordinates hW (i := .inl (i, j))
    (pow_ne_zero 2 (mul_ne_zero hi hj)) (.inr ((k, l), m))

end TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw
