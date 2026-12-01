/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere.RiemannSphere
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface

/-!
# The energy of a pseudoholomorphic sphere is the area of its class

Let `X` be a compact boundaryless manifold with a closed two-form `form` and an almost complex
structure `J`, and let `u : OnePoint ℂ → X` be a smooth map of the Riemann sphere which is
pseudoholomorphic for the complex structure of the sphere and `J`. By the energy identity its energy
is its symplectic area `∫_{S²} u^* form`
(`TauCeti.SmoothTwoForm.energy_eq_integralTopForm_mpullback`), and the area of a map of the
Riemann sphere is the integral of `form` over its class `u_*[S²]` in `π₂(X, u ∞)`
(`TauCeti.integralTopForm_mpullback_eq_sphereIntegral`). So the energy of a pseudoholomorphic
sphere depends only on its class (`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`): it is the
symplectic area `ω(A)` of the class `A = u_*[S²]`, and by
`TauCeti.integralTopForm_mpullback_eq_apply_singularHomologyFunctor_map` it is the value on the
homology class of `u` of any homological period of `form`. This is what makes the energy of
pseudoholomorphic spheres in a fixed class uniformly bounded, the input to Gromov compactness.

When `form` tames `J`, the energy is nonnegative and vanishes only for constant maps, so the same
holds for the area of the class of a pseudoholomorphic sphere
(`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`,
`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`): a class containing a nonconstant
pseudoholomorphic sphere has positive area. In particular, if `form` integrates to zero over every
sphere, every pseudoholomorphic sphere is constant.

Precomposing a smooth sphere `v` with a smooth map `f` of the Riemann sphere to itself multiplies
its area by the mapping degree of `f` (`TauCeti.SmoothTwoForm.sphereIntegral_comp_eq_degree_mul`),
by the degree formula `∫ f^* β = deg(f) ∫ β` applied to `β = v^* form`. For a holomorphic `f` the
degree is the number of preimages of a point counted with multiplicities
(`MDifferentiable.degree_reindex_complexManifoldOrientation_of_ne`).

Let `a` bound from below the areas of the nonconstant pseudoholomorphic spheres, for instance
`a = σ(A)` for a class `A` of minimal area among the classes of nonconstant `J`-spheres. Two
nonconstant spheres of a finite family have total area at least `2 a`, so if the areas of finitely
many pseudoholomorphic spheres add up to less than `2 a`, at most one of them is not constant, and
then its area is the total area (`TauCeti.sphereIntegral_eq_sum_of_sum_sphereIntegral_lt`); if
moreover the total area is positive, exactly one is not constant
(`TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt`).

## Main results

* `TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`: the energy of a pseudoholomorphic sphere is
  the integral of `form` over its class in `π₂`.
* `TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`,
  `TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`: for a taming form the class of a
  pseudoholomorphic sphere has nonnegative area, zero exactly when the sphere is constant.
* `TauCeti.SmoothTwoForm.sphereIntegral_comp_eq_degree_mul`: the area of `v ∘ f` is the degree of
  `f` times the area of `v`.
* `TauCeti.sphereIntegral_eq_sum_of_sum_sphereIntegral_lt`,
  `TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt`: in a family of pseudoholomorphic
  spheres of total area in `(0, 2 a)`, exactly one sphere is not constant, and it carries all the
  area.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (Lemma 2.2.1: the energy of a pseudoholomorphic
  sphere is the symplectic area of its homology class).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] [T2Space X]
  {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {u : OnePoint ℂ → X}

/-- **The energy of a pseudoholomorphic sphere is the area of its class.** For a closed two-form
`form` on a compact boundaryless manifold `X` and a smooth map `u : OnePoint ℂ → X`,
pseudoholomorphic for the complex structure of the Riemann sphere and an almost complex structure
`J` on `X`, the energy of `u` is the integral of `form` over the class `u_*[S²] ∈ π₂(X, u ∞)` of
the image of the standard sphere `TauCeti.riemannSphereSquare`. -/
theorem energy_eq_sphereIntegral (hform : form.IsClosed) (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) :
    form.energy J (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) u =
      sphereIntegral form.val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  (energy_eq_integralTopForm_mpullback hhol.isPseudoholomorphicAt).trans
    (integralTopForm_mpullback_eq_sphereIntegral hform hu)

/-- **Pseudoholomorphic spheres have classes of nonnegative area.** If a closed two-form `form`
on a compact boundaryless manifold tames `J`, the integral of `form` over the class
`u_*[S²] ∈ π₂(X, u ∞)` of a smooth pseudoholomorphic map `u : OnePoint ℂ → X` is nonnegative. -/
theorem Tames.sphereIntegral_nonneg (htame : form.Tames J) (hform : form.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) :
    0 ≤ sphereIntegral form.val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  energy_eq_sphereIntegral hform hu hhol ▸ htame.energy_nonneg
    (SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)

/-- **Pseudoholomorphic spheres of zero area are constant.** If a closed two-form `form` on a
compact boundaryless manifold tames `J`, the integral of `form` over the class
`u_*[S²] ∈ π₂(X, u ∞)` of a smooth pseudoholomorphic map `u : OnePoint ℂ → X` vanishes exactly
when `u` is constant. -/
theorem Tames.sphereIntegral_eq_zero_iff (htame : form.Tames J) (hform : form.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) :
    sphereIntegral form.val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 ↔
      ∀ z z', u z = u z' := by
  have ho :=
    SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold
      (N := OnePoint ℂ) ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)
  rw [← energy_eq_sphereIntegral hform hu hhol]
  refine ⟨htame.apply_eq_of_energy_eq_zero ho (hu.of_le (by simp)), fun h ↦ ?_⟩
  refine (htame.energy_eq_zero_iff ho (hu.of_le (by simp))).2 fun z ↦ ?_
  rw [show u = fun _ ↦ u OnePoint.infty from funext fun z' ↦ h z' OnePoint.infty]
  exact mfderiv_const

/-- **The area of a sphere precomposed with a map of degree `d` is `d` times its area.** For a
closed two-form `form` on a compact boundaryless manifold, a smooth map `v : OnePoint ℂ → X` and a
smooth map `f` of the Riemann sphere to itself, the integral of `form` over the class of `v ∘ f`
is the mapping degree of `f`, for the orientation of the complex structure, times its integral
over the class of `v`. -/
theorem sphereIntegral_comp_eq_degree_mul (hform : form.IsClosed) {v : OnePoint ℂ → X}
    (hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v) {f : OnePoint ℂ → OnePoint ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    sphereIntegral form.val ((v ∘ f) OnePoint.infty)
        (HomotopyGroup.map ⟨v ∘ f, (hv.comp hf).continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) f *
      sphereIntegral form.val (v OnePoint.infty)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  rw [← integralTopForm_mpullback_eq_sphereIntegral hform (hv.comp hf),
    ← integralTopForm_mpullback_eq_sphereIntegral hform hv, ← SmoothForm.coe_mpullback,
    ← SmoothForm.coe_mpullback]
  exact integralTopForm_mpullback_comp_eq_degree_mul _ _ hf hf.continuous.isProperMap hv form

end SmoothTwoForm

/-! ### Families of spheres of total area less than twice a minimal area -/

section Family

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] [T2Space X]
  {σ : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {a : ℝ}
  {ι : Type*} [Fintype ι] {u : ι → OnePoint ℂ → X} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ (u i))
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    J (u i))
  (htame : σ.Tames J) (hσ : σ.IsClosed)
  (ha : ∀ (w : OnePoint ℂ → X) (hw : ContMDiff 𝓘(ℝ, ℂ) I ∞ w),
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w →
      (¬ ∀ z z', w z = w z') →
        a ≤ sphereIntegral σ.val (w OnePoint.infty)
          (HomotopyGroup.map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧))
  (hlt : ∑ i, sphereIntegral σ.val (u i OnePoint.infty)
    (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) < 2 * a)
include hhol htame hσ ha hlt

/-- In a family of pseudoholomorphic spheres of total area less than `2 a`, if `u i` is not
constant, every other sphere has area zero. -/
private theorem sphereIntegral_eq_zero_of_sum_sphereIntegral_lt {i : ι}
    (hi : ¬ ∀ z z', u i z = u i z') {j : ι} (hji : j ≠ i) :
    sphereIntegral σ.val (u j OnePoint.infty)
      (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 := by
  classical
  have h0 (k : ι) := htame.sphereIntegral_nonneg hσ (hu k) (hhol k)
  refine (htame.sphereIntegral_eq_zero_iff hσ (hu j) (hhol j)).2 (not_not.1 fun hj ↦ ?_)
  -- Two nonconstant spheres `u i` and `u j` already have total area at least `2 a`.
  have hpair : sphereIntegral σ.val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) +
      sphereIntegral σ.val (u j OnePoint.infty)
        (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) ≤
      ∑ k, sphereIntegral σ.val (u k OnePoint.infty)
        (HomotopyGroup.map ⟨u k, (hu k).continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (Finset.subset_univ _)
      fun k _ _ ↦ h0 k
    rwa [Finset.sum_pair hji.symm] at h
  linarith [ha _ (hu i) (hhol i) hi, ha _ (hu j) (hhol j) hj]

/-- **A nonconstant sphere of a family of total area less than `2 a` carries all the area.** Let
`a` bound from below the areas of the nonconstant pseudoholomorphic spheres for an almost complex
structure `J` tamed by a closed two-form `σ`. If the areas of finitely many smooth pseudoholomorphic
spheres `u i` add up to less than `2 a`, then a nonconstant `u i` has area the total area: the
other spheres are constant. -/
theorem sphereIntegral_eq_sum_of_sum_sphereIntegral_lt {i : ι}
    (hi : ¬ ∀ z z', u i z = u i z') :
    sphereIntegral σ.val (u i OnePoint.infty)
        (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      ∑ j, sphereIntegral σ.val (u j OnePoint.infty)
        (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ hji ↦
    sphereIntegral_eq_zero_of_sum_sphereIntegral_lt hu hhol htame hσ ha hlt hi hji).symm

/-- **Exactly one sphere of a family of total area in `(0, 2 a)` is not constant.** Let `a` bound
from below the areas of the nonconstant pseudoholomorphic spheres for an almost complex structure
`J` tamed by a closed two-form `σ`. If the areas of finitely many smooth pseudoholomorphic spheres
`u i` add up to a positive number less than `2 a`, as for the components of a genus-zero stable map
in a class of minimal area `a`, then exactly one `u i` is not constant. -/
theorem existsUnique_not_forall_eq_of_sum_sphereIntegral_lt
    (hpos : 0 < ∑ i, sphereIntegral σ.val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    ∃! i, ¬ ∀ z z', u i z = u i z' := by
  -- Some sphere has nonzero area, so it is not constant.
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hnc : ¬ ∀ z z', u i z = u i z' :=
    fun h ↦ hi ((htame.sphereIntegral_eq_zero_iff hσ (hu i) (hhol i)).2 h)
  refine ⟨i, hnc, fun j hj ↦ not_not.1 fun hji ↦ hj <|
    (htame.sphereIntegral_eq_zero_iff hσ (hu j) (hhol j)).1
      (sphereIntegral_eq_zero_of_sum_sphereIntegral_lt hu hhol htame hσ ha hlt hnc hji)⟩

end Family

end TauCeti
