/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
public import TauCeti.Geometry.Manifold.Projectivization.HolomorphicSphere
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Unitary

/-!
# Holomorphic spheres in complex projective space and the line class

The Fubini–Study form `ω_FS` of `CPⁿ⁺¹` (`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`) has
area `1` on the class of a line
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_lineClass`), and the line class
generates `π₂(CPⁿ⁺¹) ≅ ℤ`. This file draws the consequences for the areas of sphere classes and of
holomorphic spheres.

* **Areas of sphere classes.** At every base point `[v]`, the area of a class is its image under
  the isomorphism `π₂(CPⁿ⁺¹, [v]) ≃ ℤ` of the Hopf fibration
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt`). At
  `[e₁]` this holds because every class is a power of the line class; a unitary matrix carrying
  `[e₁]` to `[v]` preserves both the area
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_homotopyGroupMap_smul`) and the
  isomorphism with `ℤ` (`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt_homotopyGroupMap_smul`). So
  at every base point the area of a sphere class is an integer
  (`TauCeti.ComplexProjectiveSpace.exists_sphereIntegral_fubiniStudyForm_eq_intCast`) and a sphere
  class is determined by its area
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_injective`). In particular a
  class is carried to the line class along a path exactly when its area is `1`
  (`TauCeti.ComplexProjectiveSpace.homotopyGroupTransport_eq_lineClass_iff`).
* **Holomorphic spheres.** The form `ω_FS` is compatible with the standard complex structure of
  `CPⁿ⁺¹`, so the class of a holomorphic sphere `u : OnePoint ℂ → CPⁿ⁺¹` has area its energy,
  which is nonnegative and vanishes only for constant `u`
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_zero_iff`). Hence the area
  of a holomorphic sphere is a natural number
  (`TauCeti.ComplexProjectiveSpace.exists_sphereIntegral_fubiniStudyForm_eq_natCast`), at least
  `1` when the sphere is not constant
  (`TauCeti.ComplexProjectiveSpace.one_le_sphereIntegral_fubiniStudyForm`).
* **The line class is indecomposable.** If the areas of finitely many holomorphic spheres add up
  to `1`, exactly one of them is not constant
  (`TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one`), and
  it has area `1`
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_of_sum_eq_one`), so it
  represents the line class. Since a class is determined by its area, this applies to the
  components of a genus-zero stable map in the line class of `CPⁿ⁺¹`: the classes of its
  components add up to the line class, so exactly one component is not constant, and that
  component represents the line class itself.
* **Spheres of area one are lines.** A continuous map `u` of the Riemann sphere to `CPⁿ⁺¹` given,
  through `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, by polynomials of degree at
  most `d` without common zero and with nonzero coefficient vector of `X^d` has area `d`
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_polynomial`, stated for
  `TauCeti.RiemannSurface.polynomialSphere` as
  `TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere`): the
  class of a polynomial sphere is `d` times the generator, and the area of a class is its degree.
  Every holomorphic sphere is polynomial (`TauCeti.RiemannSurface.exists_polynomial_eq_mk`, applied
  through the biholomorphism `TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization` of the
  two models of projective space), so a holomorphic sphere has area `1` exactly when it is
  a line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, read through the
  identification `OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)`
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`). A line has area `1`
  whether or not it is given as a holomorphic map
  (`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_of_eq_map`).

Together, the last two items say that the one nonconstant component of a genus-zero stable map in
the line class of `CPⁿ⁺¹` is a line, the other components being constant. This is the description
of these stable maps on which the regularity of the moduli space of lines and the count of lines
through two points rest; stable maps themselves are not formalized here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (Lemma 2.2.1: the energy of a holomorphic sphere
  is the symplectic area of its class).
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Section 10
  (stable maps of degree one to projective space and the quantum cohomology of `ℙʳ`).
-/

public section

open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### Areas of sphere classes -/

/-- **The line class has Fubini–Study area `1`.** It is the class of
`TauCeti.ComplexProjectiveSpace.lineSquare n`, of area `1`, carried to `[e₁]` by the identity. -/
theorem sphereIntegral_fubiniStudyForm_lineClass :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) (affineUnitVector 1 0))
      (lineClass n) = 1 := by
  rw [← pi2MulEquivInt_symm_ofAdd_one]
  exact sphereIntegral_fubiniStudyForm_pi2MulEquivInt_symm_ofAdd_one

/-- At the base point `[e₁] = mk (n + 1) (affineUnitVector 1 0)` the area of a class is its
degree: every class is a power of the line class, of area `1`, and the area is additive. -/
private theorem sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt_affineUnitVector
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) (mk (n + 1) (affineUnitVector 1 0))) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) (affineUnitVector 1 0)) a =
      Multiplicative.toAdd (pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero a) := by
  set e := pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero
  set k := Multiplicative.toAdd (e a)
  have ha : a = lineClass n ^ k := by
    simp [k, e, ← pi2MulEquivInt_symm_ofAdd_one, ← map_zpow, ← ofAdd_zsmul]
  simpa [sphereIntegralHom_apply, sphereIntegral_fubiniStudyForm_lineClass, ← ha] using
    map_zsmul (sphereIntegralHom (mk (n + 1) (affineUnitVector 1 0))
      (isSmoothForm_fubiniStudyForm (n + 1)) (mextDeriv_fubiniStudyForm (n + 1))) k
      (Additive.ofMul (lineClass n))

/-- **The area of a sphere class of `CPⁿ⁺¹` is its degree.** At every base point `[v]`, for a unit
vector `v` of `ℂⁿ⁺²`, the integral of the Fubini–Study form over a class of `π₂(CPⁿ⁺¹, [v])` is its
image in `ℤ` under the isomorphism `TauCeti.ComplexProjectiveSpace.pi2MulEquivInt v` of the Hopf
fibration. -/
theorem sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) (mk (n + 1) v)) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) v) a =
      Multiplicative.toAdd (pi2MulEquivInt v n.add_one_ne_zero a) := by
  -- A unitary matrix `A` carries `[e₁]` to `[v]`. It preserves both the area and the degree, so
  -- the statement at `[v]` is the statement at `[e₁]`.
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℂ (Fin (n + 2)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 2)))
    (affineUnitVector 1 0) v
  obtain ⟨A, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective g
  have hb : A⁻¹ • mk (n + 1)
      (Matrix.UnitaryGroup.toLinearIsometryEquiv A • affineUnitVector 1 0) =
        mk (n + 1) (affineUnitVector 1 0) := by
    rw [← smul_mk, inv_smul_smul]
  rw [← HomotopyGroup.map_map_of_comp_eq_id ⟨(A • ·), continuous_const_smul A⟩
      ⟨(A⁻¹ • ·), continuous_const_smul A⁻¹⟩ hb (smul_mk A _)
      (ContinuousMap.ext fun x ↦ smul_inv_smul A x) a,
    sphereIntegral_fubiniStudyForm_homotopyGroupMap_smul, pi2MulEquivInt_homotopyGroupMap_smul,
    sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt_affineUnitVector]

/-- **Sphere classes of `CPⁿ⁺¹` have integral area.** At every base point `x`, the integral of the
Fubini–Study form over a class of `π₂(CPⁿ⁺¹, x)` is an integer. -/
theorem exists_sphereIntegral_fubiniStudyForm_eq_intCast {x : ComplexProjectiveSpace (n + 1)}
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) x) :
    ∃ k : ℤ, sphereIntegral (fubiniStudyForm (n + 1)).val x a = k := by
  obtain ⟨v, rfl⟩ := mk_surjective (n + 1) x
  exact ⟨_, sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt v a⟩

/-- **A sphere class of `CPⁿ⁺¹` is determined by its area.** At every base point `x`, the integral
of the Fubini–Study form is injective on `π₂(CPⁿ⁺¹, x)`. -/
theorem sphereIntegral_fubiniStudyForm_injective (x : ComplexProjectiveSpace (n + 1)) :
    Function.Injective (sphereIntegral (fubiniStudyForm (n + 1)).val x) := by
  obtain ⟨v, rfl⟩ := mk_surjective (n + 1) x
  intro a b hab
  rw [sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt,
    sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt, Int.cast_inj] at hab
  exact (pi2MulEquivInt _ _).injective (Multiplicative.toAdd.injective hab)

/-- **The classes of area one are the line class.** A class of `π₂(CPⁿ⁺¹, x)` is carried to the
line class `TauCeti.ComplexProjectiveSpace.lineClass n` along a path from `x` to its base point
exactly when its Fubini–Study area is `1`. -/
theorem homotopyGroupTransport_eq_lineClass_iff {x : ComplexProjectiveSpace (n + 1)}
    (γ : Path x (mk (n + 1) (affineUnitVector 1 0))) (a : π_ 2 (ComplexProjectiveSpace (n + 1)) x) :
    homotopyGroupTransport γ a = lineClass n ↔
      sphereIntegral (fubiniStudyForm (n + 1)).val x a = 1 := by
  rw [← sphereIntegral_homotopyGroupTransport (isSmoothForm_fubiniStudyForm (n + 1))
    (mextDeriv_fubiniStudyForm (n + 1)) γ a]
  refine ⟨fun h ↦ h ▸ sphereIntegral_fubiniStudyForm_lineClass, fun h ↦ ?_⟩
  exact sphereIntegral_fubiniStudyForm_injective _
    (h.trans sphereIntegral_fubiniStudyForm_lineClass.symm)

/-! ### Holomorphic spheres -/

section Holomorphic

attribute [local instance] Complex.finrank_real_complex_fact

variable {u : OnePoint ℂ → ComplexProjectiveSpace (n + 1)}

/-- **Holomorphic spheres in `CPⁿ⁺¹` of area zero are constant.** The Fubini–Study area of the
class `u_*[S²]` of a smooth holomorphic map `u` of the Riemann sphere to `CPⁿ⁺¹` vanishes exactly
when `u` is constant. -/
theorem sphereIntegral_fubiniStudyForm_eq_zero_iff
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 ↔
      ∀ z z', u z = u z' :=
  compatible_fubiniStudyForm.tames.sphereIntegral_eq_zero_iff
    isSymplectic_fubiniStudyForm.isClosed hu hhol

/-- **Holomorphic spheres in `CPⁿ⁺¹` have area a natural number.** The Fubini–Study area of the
class `u_*[S²]` of a smooth holomorphic map `u` of the Riemann sphere to `CPⁿ⁺¹` is a natural
number. -/
theorem exists_sphereIntegral_fubiniStudyForm_eq_natCast
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u) :
    ∃ k : ℕ, sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = k := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = k :=
    exists_sphereIntegral_fubiniStudyForm_eq_intCast _
  have h0 := compatible_fubiniStudyForm.tames.sphereIntegral_nonneg
    (isSymplectic_fubiniStudyForm (n := n + 1)).isClosed hu hhol
  rw [hk, Int.cast_nonneg_iff] at h0
  exact ⟨k.toNat, by rw [hk, ← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩

/-- **Nonconstant holomorphic spheres in `CPⁿ⁺¹` have area at least one.** The Fubini–Study area
of the class `u_*[S²]` of a smooth holomorphic map `u` of the Riemann sphere to `CPⁿ⁺¹` is at
least `1` unless `u` is constant. -/
theorem one_le_sphereIntegral_fubiniStudyForm
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u)
    (hnc : ¬ ∀ z z', u z = u z') :
    1 ≤ sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨k, hk⟩ := exists_sphereIntegral_fubiniStudyForm_eq_natCast hu hhol
  have h0 : k ≠ 0 := by
    rintro rfl
    exact hnc ((sphereIntegral_fubiniStudyForm_eq_zero_iff hu hhol).1 (by rw [hk, Nat.cast_zero]))
  rw [hk, Nat.one_le_cast]
  exact Nat.one_le_iff_ne_zero.2 h0

end Holomorphic

/-! ### Families of holomorphic spheres of total area one -/

section Family

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι : Type*} [Fintype ι] {u : ι → OnePoint ℂ → ComplexProjectiveSpace (n + 1)}
  (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (u i))
  (hhol : ∀ i, IsPseudoholomorphic
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
      (ComplexProjectiveSpace (n + 1))) (u i))
include hu hhol

/-- The areas `kᵢ` of a family of holomorphic spheres of total area one, read in `ℕ`: exactly one
of them is `1`, and the others vanish. -/
private theorem exists_eq_one_and_forall_ne_eq_zero
    (hsum : ∑ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1) :
    ∃ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
        (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1 ∧
      ∀ j ≠ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u j OnePoint.infty)
        (HomotopyGroup.map ⟨u j, (hu j).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 := by
  classical
  choose k hk using fun i ↦ exists_sphereIntegral_fubiniStudyForm_eq_natCast (hu i) (hhol i)
  simp_rw [hk] at hsum ⊢
  rw [← Nat.cast_sum, Nat.cast_eq_one] at hsum
  -- Some area is nonzero, hence it is the whole sum `1`, and the others vanish.
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := k)
    (by rw [hsum]; exact one_ne_zero)
  have hrest := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)
  rw [hsum] at hrest
  have hki : k i = 1 := by omega
  rw [hki, add_eq_left, Finset.sum_eq_zero_iff] at hrest
  exact ⟨i, by rw [hki, Nat.cast_one], fun j hj ↦ by
    rw [hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), Nat.cast_zero]⟩

/-- **Exactly one sphere of a family of total area one is not constant.** If the Fubini–Study
areas of finitely many smooth holomorphic maps `uᵢ` of the Riemann sphere to `CPⁿ⁺¹` add up to
`1`, as for the components of a genus-zero stable map in the line class, exactly one `uᵢ` is not
constant. -/
theorem existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one
    (hsum : ∑ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1) :
    ∃! i, ¬ ∀ z z', u i z = u i z' := by
  have hzero (j : ι) := sphereIntegral_fubiniStudyForm_eq_zero_iff (hu j) (hhol j)
  obtain ⟨i, hi, hj⟩ := exists_eq_one_and_forall_ne_eq_zero hu hhol hsum
  refine ⟨i, fun h ↦ one_ne_zero (hi.symm.trans ((hzero i).2 h)), fun j hnc ↦ ?_⟩
  by_contra hji
  exact hnc ((hzero j).1 (hj j hji))

/-- **The nonconstant sphere of a family of total area one has area one.** If the Fubini–Study
areas of finitely many smooth holomorphic maps `uᵢ` of the Riemann sphere to `CPⁿ⁺¹` add up to
`1`, a nonconstant `uᵢ` has area `1`: by
`TauCeti.ComplexProjectiveSpace.homotopyGroupTransport_eq_lineClass_iff`, it represents the line
class. -/
theorem sphereIntegral_fubiniStudyForm_eq_one_of_sum_eq_one
    (hsum : ∑ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1)
    {i : ι} (hi : ¬ ∀ z z', u i z = u i z') :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1 := by
  -- Every sphere other than the one of area `1` has area `0`, so it is constant.
  obtain ⟨j, hj, h0⟩ := exists_eq_one_and_forall_ne_eq_zero hu hhol hsum
  by_cases hij : i = j
  · exact hij ▸ hj
  · exact absurd ((sphereIntegral_fubiniStudyForm_eq_zero_iff (hu i) (hhol i)).1 (h0 i hij)) hi

end Family

/-! ### Spheres of area one are lines -/

section Line

open Polynomial

/-- **The area of a polynomial sphere is its degree.** Let `u : ℂℙ¹ → CPⁿ⁺¹` be a continuous map
from the Riemann sphere given by polynomials `P₀, …, Pₙ₊₁` of degree at most `d` without common
zero, `u z = [P₀(z) : ⋯ : Pₙ₊₁(z)]` at `z ∈ ℂ` and `u ∞ = [p_d]` for the nonzero vector `p_d` of
their coefficients of `X^d`, the points of `CPⁿ⁺¹` read as lines through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. Then the Fubini–Study area of the
class `u_*[S²]` is `d`. -/
theorem sphereIntegral_fubiniStudyForm_eq_of_polynomial {P : Fin (n + 2) → ℂ[X]} {d : ℕ}
    (hdeg : ∀ j, (P j).natDegree ≤ d) {u : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    (hinf : ∃ h : (fun j ↦ (P j).coeff d) ≠ 0,
      homeomorphProjectivization (n + 1) (u OnePoint.infty) = Projectivization.mk ℂ _ h)
    (hfin : ∀ z : ℂ, ∃ h : (fun j ↦ (P j).eval z) ≠ 0,
      homeomorphProjectivization (n + 1) (u z) = Projectivization.mk ℂ _ h) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = d := by
  -- Read the class at a base point `[v]` with `v` a unit vector, where the area is the degree of
  -- the Hopf fibration, which is `d` on a polynomial sphere.
  obtain ⟨v, hv⟩ := mk_surjective (n + 1) (u OnePoint.infty)
  have hbase : ∀ x (hx : u OnePoint.infty = x),
      sphereIntegral (fubiniStudyForm (n + 1)).val x
          (HomotopyGroup.map u hx ⟦riemannSphereSquare⟧) =
        sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
          (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) := by
    rintro x rfl
    rfl
  rw [← hbase _ hv.symm, sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt,
    pi2MulEquivInt_map_riemannSphereSquare_of_polynomial n.add_one_ne_zero hdeg hinf hfin v
      hv.symm, toAdd_ofAdd, Int.cast_natCast]

/-- **The area of a polynomial sphere is its degree.** If a continuous map `u` of the Riemann
sphere to `CPⁿ⁺¹` is the polynomial sphere `TauCeti.RiemannSurface.polynomialSphere P d hc hP`
of polynomials `P₀, …, Pₙ₊₁` of degree at most `d`, read through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, then the Fubini–Study area of the
class `u_*[S²]` is `d`. -/
theorem sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere {P : Fin (n + 2) → ℂ[X]}
    {d : ℕ} {hc : (fun j ↦ (P j).coeff d) ≠ 0} {hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0}
    (hdeg : ∀ j, (P j).natDegree ≤ d) {u : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      RiemannSurface.polynomialSphere P d hc hP x) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = d :=
  sphereIntegral_fubiniStudyForm_eq_of_polynomial hdeg
    ⟨hc, by rw [hu, RiemannSurface.polynomialSphere_infty]⟩
    fun z ↦ ⟨hP z, by rw [hu, RiemannSurface.polynomialSphere_coe]⟩

/-- **Lines have area one.** If a continuous map `u` of the Riemann sphere to `CPⁿ⁺¹` is the line
`[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, read through the identifications
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`, then the Fubini–Study area of the class `u_*[S²]` is `1`. -/
theorem sphereIntegral_fubiniStudyForm_eq_one_of_eq_map
    {u : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Function.Injective A)
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = 1 := by
  -- `u` is the polynomial sphere of the linear polynomials `A e₀ X + A e₁`.
  set P : Fin (n + 2) → ℂ[X] := fun j ↦ C (A ![1, 0] j) * X + C (A ![0, 1] j) with hP
  have hne {x : Fin 2 → ℂ} (hx : x ≠ 0) : A x ≠ 0 :=
    fun h ↦ hx ((injective_iff_map_eq_zero A).1 hA x h)
  have hcoeff : (fun j ↦ (P j).coeff 1) = A ![1, 0] := by
    ext j
    simp [hP]
  have heval (z : ℂ) : (fun j ↦ (P j).eval z) = A ![z, 1] := by
    have hz : ![z, 1] = z • ![1, 0] + ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hz, map_add, map_smul]
    ext j
    simp only [hP, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinf : ∃ h : (fun j ↦ (P j).coeff 1) ≠ 0,
      homeomorphProjectivization (n + 1) (u OnePoint.infty) = Projectivization.mk ℂ _ h := by
    refine ⟨by rw [hcoeff]; exact hne (by simp), ?_⟩
    rw [hu, OnePoint.equivProjectivization_apply_infinity, Projectivization.map_mk]
    exact congr(Projectivization.mk ℂ $hcoeff.symm _)
  have hfin (z : ℂ) : ∃ h : (fun j ↦ (P j).eval z) ≠ 0,
      homeomorphProjectivization (n + 1) (u z) = Projectivization.mk ℂ _ h := by
    refine ⟨by rw [heval]; exact hne (by simp), ?_⟩
    rw [hu, OnePoint.equivProjectivization_apply_coe, Projectivization.map_mk]
    exact congr(Projectivization.mk ℂ $((heval z).symm) _)
  rw [sphereIntegral_fubiniStudyForm_eq_of_polynomial (fun _ ↦ natDegree_linear_le) hinf hfin,
    Nat.cast_one]

attribute [local instance] Complex.finrank_real_complex_fact

/-- **Holomorphic spheres of area one are lines.** A holomorphic map `u` of the Riemann
sphere to `CPⁿ⁺¹` has Fubini–Study area `1`, that is, represents the line class, exactly when it
is a line: the map `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, read through the
identifications `OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. -/
theorem sphereIntegral_fubiniStudyForm_eq_one_iff {u : OnePoint ℂ → ComplexProjectiveSpace (n + 1)}
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, (isPseudoholomorphic_ofComplexManifold_iff.1 hhol).continuous⟩ rfl
          ⟦riemannSphereSquare⟧) = 1 ↔
      ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Function.Injective A),
        ∀ x, homeomorphProjectivization (n + 1) (u x) =
          Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  have hmd := isPseudoholomorphic_ofComplexManifold_iff.1 hhol
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hline⟩ ↦
    sphereIntegral_fubiniStudyForm_eq_one_of_eq_map (u := ⟨u, hmd.continuous⟩) hA hline⟩
  -- Read in the projectivization, `u` is holomorphic, hence given by polynomials of some degree
  -- `d`. Its area is `d`, so `d = 1`, and a polynomial sphere of degree one is a line.
  have hhol' :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (homeomorphProjectivization (n + 1) ∘ u) :=
    ((contMDiff_homeomorphProjectivization 1).mdifferentiable one_ne_zero).comp hmd
  obtain ⟨d, P, hdeg, hinf, hfin⟩ := RiemannSurface.exists_polynomial_eq_mk hhol'
  have hd : d = 1 := Nat.cast_eq_one.1 <|
    (sphereIntegral_fubiniStudyForm_eq_of_polynomial (u := ⟨u, hmd.continuous⟩) hdeg hinf
      hfin).symm.trans h
  subst hd
  obtain ⟨hc, hinf⟩ := hinf
  obtain ⟨A, hA, -, hline⟩ :=
    RiemannSurface.exists_injective_eq_map_of_natDegree_le_one hdeg hc hinf hfin
  exact ⟨A, hA, hline⟩

end Line

end TauCeti.ComplexProjectiveSpace
