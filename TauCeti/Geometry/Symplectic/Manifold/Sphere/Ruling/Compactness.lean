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
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Simple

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
the two rulings of the product structure to every tame structure.

A sphere of the class `m A + n B` has area `(m + n) a`
(`TauCeti.sphereIntegral_prod_smul_fubiniStudyForm_eq`), so a nonconstant `J`-holomorphic sphere,
whose area is positive, has area at least `a`
(`TauCeti.le_sphereIntegral_prod_smul_fubiniStudyForm`). The classes `m A + n B` with `m + n = 1`
are thus those of minimal area `a`, and the space of all `J`-holomorphic spheres of area `a` is
compact (`TauCeti.SmoothTwoForm.isCompact_areaMarkedSphereModuli`). Unlike in `S² × T`, the area
does not determine the class. But the bidegree `(m, n)` is a locally constant function on the space
of one-marked unparametrized spheres (`TauCeti.isLocallyConstant_markedSphereBidegree`), so the
spheres of each class form a closed subset of this compact space
(`TauCeti.bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter`).

## Main results

* `TauCeti.le_sphereIntegral_prod_smul_fubiniStudyForm`: for a tame `J`, a nonconstant
  `J`-holomorphic sphere in equal-area `S² × S²` has area at least `a`.
* `TauCeti.bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter`: the spheres of bidegree
  `(m, n)` are the spheres of area `(m + n) a` on which the bidegree function is `(m, n)`.
* `TauCeti.isCompact_setOf_mem_bidegreeMarkedSphereModuli`: compactness for `m + n = 1` over a
  compact set of parameters, for a jointly `C²` family of structures tame there.
* `TauCeti.isCompact_bidegreeMarkedSphereModuli`: compactness for `m + n = 1` and one tame
  structure.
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

/-! ### Areas of spheres in `S² × S²` -/

section Area

/-- The split form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` on `S² × S²` is closed. -/
theorem isClosed_prod_smul_fubiniStudyForm (a b : ℝ) :
    ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)).IsClosed :=
  SmoothTwoForm.isClosed_prod_of_finrank_le (by simp [Complex.finrank_real_complex])
    (by simp [Complex.finrank_real_complex]) _ _

/-- **The area of the class of a sphere in `S² × S²`.** For a smooth map `u : S² → S² × S²`, the
integral of the split form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` over the class `u_*[S²] ∈ π₂` is
`deg(pr₁ ∘ u) a + deg(pr₂ ∘ u) b`. -/
theorem sphereIntegral_prod_smul_fubiniStudyForm_eq (a b : ℝ)
    {u : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u) :
    sphereIntegral ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)).val
        (u OnePoint.infty) (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u) * a +
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.snd ∘ u) * b := by
  rw [← integralTopForm_mpullback_eq_sphereIntegral (isClosed_prod_smul_fubiniStudyForm a b) hu,
    ← SmoothForm.coe_mpullback u hu]
  exact integralTopForm_mpullback_prod_smul_fubiniStudyForm_eq_degree_mul_add_degree_mul _ hu a b

/-- **The minimal area of pseudoholomorphic spheres in equal-area `S² × S²`.** For an almost complex
structure `J` on `S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, a smooth
`J`-holomorphic sphere which is not constant has area at least `a`. The spheres of the ruling
classes `[S² × pt]` and `[pt × S²]` have area `a`. -/
theorem le_sphereIntegral_prod_smul_fubiniStudyForm {a : ℝ}
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    {u : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u)
    (hnc : ¬ ∀ z z', u z = u z') :
    a ≤ sphereIntegral
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).val
      (u OnePoint.infty) (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  have hσ := isClosed_prod_smul_fubiniStudyForm a a
  -- The area is positive, since the split form tames `J` and `u` is not constant.
  have hpos := (hJ.sphereIntegral_nonneg hσ hu hhol).lt_of_ne
    fun h ↦ hnc ((hJ.sphereIntegral_eq_zero_iff hσ hu hhol).1 h.symm)
  rw [← integralTopForm_mpullback_eq_sphereIntegral hσ hu, ← SmoothForm.coe_mpullback u hu]
    at hpos ⊢
  exact le_integralTopForm_mpullback_prod_smul_fubiniStudyForm _ hu hpos

end Area

/-! ### The moduli spaces of the ruling classes -/

section Moduli

/-- **The moduli space of bidegree `(m, n)` inside that of area `(m + n) a`.** For every almost
complex structure `J` on `S² × S²`, the one-marked `J`-holomorphic spheres of bidegree `(m, n)` are
those of area `(m + n) a` for the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` at which the
locally constant function `TauCeti.markedSphereBidegree` takes the value `(m, n)`. -/
theorem bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)) (a : ℝ)
    (m n : ℤ) :
    bidegreeMarkedSphereModuli J m n =
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).areaMarkedSphereModuli J
        ((m + n) * a) ∩ markedSphereBidegree ⁻¹' {(m, n)} := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  rw [mk_mem_bidegreeMarkedSphereModuli_iff, mem_inter_iff, mem_preimage, mem_singleton_iff,
    SmoothTwoForm.mk_mem_areaMarkedSphereModuli_iff (isClosed_prod_smul_fubiniStudyForm a a),
    and_assoc, and_assoc]
  refine and_congr_right fun hu ↦ and_congr_right fun _ ↦ ?_
  rw [markedSphereBidegree_mk_of_contMDiff hu, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  refine (sphereIntegral_prod_smul_fubiniStudyForm_eq a a hu).trans ?_
  rw [h.1, h.2, add_mul]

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
  have hmn' : ((m : ℝ) + n) * a = a := by rw [← Int.cast_add, hmn, Int.cast_one, one_mul]
  have harea := SmoothTwoForm.isCompact_setOf_mem_areaMarkedSphereModuli
    (isClosed_prod_smul_fubiniStudyForm a a) hU hJ hK hKU hJt fun q hq _ hv hhol hnc ↦
      le_sphereIntegral_prod_smul_fubiniStudyForm (hJt q hq) hv hhol hnc
  -- The spheres of bidegree `(m, n)` form a closed subset of the space of spheres of area `a`.
  convert harea.inter_right ((isLocallyConstant_markedSphereBidegree.isClosed_fiber (m, n)).preimage
    continuous_snd) using 1
  ext q
  simp only [bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter _ a, hmn', mem_inter_iff,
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
  rw [bidegreeMarkedSphereModuli_eq_areaMarkedSphereModuli_inter J a, ← Int.cast_add, hmn,
    Int.cast_one, one_mul]
  exact (SmoothTwoForm.isCompact_areaMarkedSphereModuli (isClosed_prod_smul_fubiniStudyForm a a) hJ
    fun _ hv hhol hnc ↦ le_sphereIntegral_prod_smul_fubiniStudyForm hJ hv hhol hnc).inter_right
      (isLocallyConstant_markedSphereBidegree.isClosed_fiber (m, n))

/-- **The spheres of the ruling classes are simple.** Let `J` be an almost complex structure on
`S² × S²` tamed by the equal-area split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let
`m + n = 1`. A `J`-holomorphic sphere of bidegree `(m, n)`, such as one of the ruling classes
`(1, 0)` and `(0, 1)`, does not factor through a holomorphic map of the Riemann sphere to itself of
degree greater than one. -/
theorem isSimpleSphere_of_mk_mem_bidegreeMarkedSphereModuli
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hmn : m + n = 1) {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) : IsSimpleSphere u := by
  have hσ := isClosed_prod_smul_fubiniStudyForm a a
  obtain ⟨hs, hhol, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  have harea := sphereIntegral_prod_smul_fubiniStudyForm_eq a a hs
  rw [hm, hn, ← add_mul, ← Int.cast_add, hmn, Int.cast_one, one_mul] at harea
  -- The area `a` is positive, so it is less than twice the minimal area `a`.
  have hpos : 0 < a := by
    rw [← harea]
    refine (hJ.sphereIntegral_nonneg hσ hs hhol).lt_of_ne fun h ↦ ?_
    obtain ⟨y, y', hy⟩ := u.exists_apply_ne
    exact hy ((hJ.sphereIntegral_eq_zero_iff hσ hs hhol).1 h.symm y y')
  exact SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt hσ hpos
    (fun _ hv hvh hnc ↦ le_sphereIntegral_prod_smul_fubiniStudyForm hJ hv hvh hnc) hs hhol
    u.exists_apply_ne (by rw [harea]; linarith)

end Moduli

end TauCeti
