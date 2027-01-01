/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Moduli
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Bidegree
import TauCeti.Geometry.Symplectic.Floer.Compactness.MinimalArea.Moduli
import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea

/-!
# Compactness of the moduli spaces of the ruling classes of `S² × S²`

Let `A = [S² × pt]` and `B = [pt × S²]` be the two ruling classes of the equal-area `S² × S²`, with
the split form `σ = pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, where `S² = OnePoint ℂ` is the Riemann
sphere. For an arbitrary almost complex structure `J` tamed by `σ`, this file proves that the
one-marked moduli spaces of `J`-holomorphic spheres of the classes `A` and `B` consist of simple
spheres (`TauCeti.isSimpleSphere_of_mk_mem_bidegreeMarkedSphereModuli`) and are compact
(`TauCeti.isCompact_bidegreeMarkedSphereModuli`). For the product structure compactness is known
from the explicit description of the spheres
(`TauCeti.isCompact_bidegreeMarkedSphereModuli_prod_one_zero`).

Moreover, let the structures `J q` be `C²` jointly in the point and a parameter `q` in an open
subset `U` of a finite-dimensional space, and tame for `q` in a compact set `K ⊆ U`. Then the total
space of the moduli spaces of the `J q`, `q ∈ K`, is compact
(`TauCeti.isCompact_setOf_mem_bidegreeMarkedSphereModuli`). Through such families Gromov continues
the two rulings of the product structure to every tame structure
(`TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Existence`).

A sphere of the class `m A + n B` has area `(m + n) a`
(`TauCeti.sphereIntegral_prod_smul_fubiniStudyForm_eq`), so a nonconstant `J`-holomorphic sphere,
whose area is positive, has area at least `a`
(`TauCeti.le_sphereIntegral_prod_smul_fubiniStudyForm`); both are proved in
`TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve`. The classes `m A + n B` with `m + n = 1`
are thus those of minimal area `a`, and the space of all `J`-holomorphic spheres of area `a` is
compact (`TauCeti.SmoothTwoForm.isCompact_areaMarkedSphereModuli`). Unlike in `S² × T`, the area
does not determine the class. But the bidegree `(m, n)` is a locally constant function on the space
of one-marked unparametrized spheres (`TauCeti.isLocallyConstant_markedSphereBidegree`), so the
spheres of each class form a closed subset of this compact space
(`TauCeti.bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter`).

## Main results

* `TauCeti.bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter`: the spheres of bidegree
  `(m, n)` are the spheres of area `m a + n b`, for the split form
  `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`, on which the bidegree function is `(m, n)`.
* `TauCeti.isCompact_setOf_mem_bidegreeMarkedSphereModuli`: compactness for `m + n = 1` over a
  compact set of parameters, for a jointly `C²` family of structures tame there.
* `TauCeti.isCompact_bidegreeMarkedSphereModuli`: compactness for `m + n = 1` and one tame
  structure.
* `TauCeti.pos_of_mk_mem_bidegreeMarkedSphereModuli`: if a moduli space of bidegree `(m, n)` is not
  empty, then the area `(m + n) a` is positive; for the ruling classes, `a` is positive.
* `TauCeti.isSimpleSphere_of_mk_mem_bidegreeMarkedSphereModuli`: the spheres of these moduli spaces
  are simple.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §1.5 and §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4 (the rulings of `S² × S²`).
-/

public section

open Function Set
open scoped ContDiff Manifold MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The moduli spaces of the ruling classes -/

section Moduli

/-- **The moduli space of bidegree `(m, n)` inside that of area `m a + n b`.** For every almost
complex structure `J` on `S² × S²`, the one-marked `J`-holomorphic spheres of bidegree `(m, n)` are
those of area `m a + n b` for the split form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` at which the
locally constant function `TauCeti.markedSphereBidegree` takes the value `(m, n)`. -/
theorem bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)) (a b : ℝ)
    (m n : ℤ) :
    bidegreeMarkedSphereModuli J m n =
      ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)).areaMarkedSphereModuli J
        (m * a + n * b) ∩ markedSphereBidegree ⁻¹' {(m, n)} := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  rw [mk_mem_bidegreeMarkedSphereModuli_iff, mem_inter_iff, mem_preimage, mem_singleton_iff,
    SmoothTwoForm.mk_mem_areaMarkedSphereModuli_iff (isClosed_prod_smul_fubiniStudyForm a b),
    and_assoc, and_assoc]
  refine and_congr_right fun hu ↦ and_congr_right fun _ ↦ ?_
  rw [markedSphereBidegree_mk_of_contMDiff hu, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  refine (sphereIntegral_prod_smul_fubiniStudyForm_eq a b hu).trans ?_
  rw [h.1, h.2]

variable {a : ℝ} {m n : ℤ}

/-- **Compactness of the moduli spaces of the ruling classes over a compact family.** Let `J q` be
almost complex structures on `S² × S²` which are `C²` jointly in the point and a parameter `q` in an
open subset `U` of a finite-dimensional space, and tamed by the equal-area split form
`pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` for `q` in a compact set `K ⊆ U`. For `m + n = 1`, such as the
ruling classes `(1, 0)` and `(0, 1)`, the space of pairs of `q ∈ K` and a one-marked unparametrized
`J q`-holomorphic sphere of bidegree `(m, n)` is compact. -/
theorem isCompact_setOf_mem_bidegreeMarkedSphereModuli {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {J : Q → SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {U K : Set Q} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (fun q : Q × (ℂ × ℂ) ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) α).target))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hJt : ∀ q ∈ K,
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames (J q))
    (hmn : m + n = 1) :
    IsCompact {q : Q × MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) |
      q.1 ∈ K ∧ q.2 ∈ bidegreeMarkedSphereModuli (J q.1) m n} := by
  have hmn' : (m : ℝ) * a + n * a = a := by
    rw [← add_mul, ← Int.cast_add, hmn, Int.cast_one, one_mul]
  have harea := SmoothTwoForm.isCompact_setOf_mem_areaMarkedSphereModuli
    (isClosed_prod_smul_fubiniStudyForm a a) hU hJ hK hKU hJt fun q hq _ hv hhol hnc ↦
      le_sphereIntegral_prod_smul_fubiniStudyForm (hJt q hq) hv hhol hnc
  -- The spheres of bidegree `(m, n)` form a closed subset of the space of spheres of area `a`.
  convert harea.inter_right ((isLocallyConstant_markedSphereBidegree.isClosed_fiber (m, n)).preimage
    continuous_snd) using 1
  ext q
  simp only [bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter _ a a, hmn', mem_inter_iff,
    mem_preimage, mem_ofPred_eq, mem_singleton_iff, and_assoc]

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}

/-- **Compactness of the moduli spaces of the ruling classes.** For every almost complex structure
`J` on `S² × S²` tamed by the equal-area split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` and
`m + n = 1`, the space of one-marked unparametrized `J`-holomorphic spheres of bidegree `(m, n)` is
compact. The bidegrees `(1, 0)` and `(0, 1)` are the ruling classes `[S² × pt]` and
`[pt × S²]`. -/
theorem isCompact_bidegreeMarkedSphereModuli
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hmn : m + n = 1) : IsCompact (bidegreeMarkedSphereModuli J m n) := by
  rw [bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter J a a, ← add_mul, ← Int.cast_add,
    hmn, Int.cast_one, one_mul]
  exact (SmoothTwoForm.isCompact_areaMarkedSphereModuli (isClosed_prod_smul_fubiniStudyForm a a) hJ
    fun _ hv hhol hnc ↦ le_sphereIntegral_prod_smul_fubiniStudyForm hJ hv hhol hnc).inter_right
      (isLocallyConstant_markedSphereBidegree.isClosed_fiber (m, n))

/-- The split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` has integral `(m + n) a` over a
pseudoholomorphic sphere of bidegree `(m, n)`. -/
private theorem sphereIntegral_eq_of_mk_mem
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) :
    sphereIntegral ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).val
      (u OnePoint.infty) (HomotopyGroup.map
        ⟨u, (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).1.continuous⟩ rfl
          (Quotient.mk _ riemannSphereSquare)) = ((m + n : ℤ) : ℝ) * a := by
  obtain ⟨hs, -, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  have harea := sphereIntegral_prod_smul_fubiniStudyForm_eq a a hs
  rwa [hm, hn, ← add_mul, ← Int.cast_add] at harea

/-- If an almost complex structure `J` on `S² × S²` is tamed by the split form
`pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` and there is a `J`-holomorphic sphere of bidegree `(m, n)`, then
its area `(m + n) a` is positive. For the ruling classes, `m + n = 1`, this says `0 < a`. -/
theorem pos_of_mk_mem_bidegreeMarkedSphereModuli
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) : 0 < ((m + n : ℤ) : ℝ) * a := by
  obtain ⟨y, y', hy⟩ := u.exists_apply_ne
  obtain ⟨hs, hhol, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  exact (hJ.sphereIntegral_pos (isClosed_prod_smul_fubiniStudyForm a a) hs hhol
    fun h ↦ hy (h y y')).trans_eq (sphereIntegral_eq_of_mk_mem hu)

/-- **The spheres of the ruling classes are simple.** Let `J` be an almost complex structure on
`S² × S²` tamed by the equal-area split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let
`m + n = 1`. A `J`-holomorphic sphere of bidegree `(m, n)`, such as one of the ruling classes
`(1, 0)` and `(0, 1)`, does not factor through a holomorphic map of the Riemann sphere to itself of
degree greater than one. -/
theorem isSimpleSphere_of_mk_mem_bidegreeMarkedSphereModuli
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hmn : m + n = 1) {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) : IsSimpleSphere u := by
  have hpos := pos_of_mk_mem_bidegreeMarkedSphereModuli hJ hu
  have harea := sphereIntegral_eq_of_mk_mem (a := a) hu
  rw [hmn, Int.cast_one, one_mul] at hpos harea
  exact SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt hJ
    (isClosed_prod_smul_fubiniStudyForm a a)
    (fun _ hv hvh hnc ↦ le_sphereIntegral_prod_smul_fubiniStudyForm hJ hv hvh hnc)
    (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).1 (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).2.1
    u.exists_apply_ne (by rw [harea]; linarith)

end Moduli

end TauCeti
