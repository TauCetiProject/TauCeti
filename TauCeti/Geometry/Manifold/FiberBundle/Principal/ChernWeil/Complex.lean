/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Transgression

/-!
# Complex Chern–Weil classes and their comparison with the real ones

For a connection form `A` on a principal `G`-bundle over `B` and a complex-valued invariant
polynomial `f` of degree `k`, the Chern–Weil form of `f` is a closed complex-valued form. Its class
in de Rham cohomology with complex coefficients is
`TauCeti.PrincipalBundle.IsConnectionForm.complexChernWeilClass`; as in the real case it does not
depend on the connection
(`TauCeti.PrincipalBundle.IsConnectionForm.complexChernWeilClass_eq`).

**Comparison.** A real-valued invariant polynomial `f` can be viewed as complex-valued, and then its
complex Chern–Weil class is the image of the real one under `H(B; ℝ) → H(B; ℂ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.complexChernWeilClass_ofReal`). More generally, let `C`
be a connection form on a `K`-bundle which extends `A` along a homomorphism `ρ : G → K`, that is
`Φ^* C = dρ ∘ A`. The main example is the complexification of a real vector bundle, with `ρ` the
inclusion of `GL_n(ℝ)` in `GL_n(ℂ)`. If a complex-valued polynomial `c` on the Lie algebra of `K` is
real on that of `G`, `c(dρ X) = a(X)`, then the complex class of `c` is the image of the real class
of `a` (`TauCeti.PrincipalBundle.IsConnectionForm.complexChernWeilClass_eq_ofReal`).

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.complexChernWeilClass`: the complex de Rham class of the
  Chern–Weil form of a complex-valued invariant polynomial.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG] {k : ℕ}
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}
  {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}

/-- The Chern–Weil form of a complex-valued invariant polynomial is a closed complex-valued form. -/
theorem chernWeilForm_mem_complexClosedForms (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G ℂ k) :
    hA.chernWeilForm hβ f ∈ complexClosedForms IB B (2 * k) :=
  (mem_complexClosedForms IB _).2
    ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (hA.isClosed_chernWeilForm f))

/-- The **complex Chern–Weil class** of a complex-valued invariant polynomial `f` of degree `k`: the
class of its Chern–Weil form in the de Rham cohomology of the base with complex coefficients. It
does not depend on `A` (`TauCeti.PrincipalBundle.IsConnectionForm.complexChernWeilClass_eq`). -/
def complexChernWeilClass (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) :
    Lie.invariantPolynomials IG G ℂ k →ₗ[ℝ] complexDeRhamCohomology IB B (2 * k) where
  toFun f := complexDeRhamCohomology.mk IB (2 * k)
    ⟨hA.chernWeilForm hβ f, hA.chernWeilForm_mem_complexClosedForms f⟩
  map_add' f f' := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add (hA.chernWeilForm hβ) f f'))
  map_smul' r f := by
    refine Eq.trans (congrArg _ (Subtype.ext ((map_smul (hA.chernWeilForm hβ) r f).trans ?_)))
      ((map_smul (complexDeRhamCohomology.mk IB (M := B) (2 * k)) (algebraMap ℝ ℂ r) _).trans
        (algebraMap_smul ℂ r _))
    exact (algebraMap_smul ℂ r (hA.chernWeilForm hβ f)).symm

theorem complexChernWeilClass_apply (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G ℂ k) :
    hA.complexChernWeilClass hβ f = complexDeRhamCohomology.mk IB (2 * k)
      ⟨hA.chernWeilForm hβ f, hA.chernWeilForm_mem_complexClosedForms f⟩ := (rfl)

/-- **The complex Chern–Weil class does not depend on the connection.** -/
theorem complexChernWeilClass_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    hA.complexChernWeilClass (k := k) hβ = hA'.complexChernWeilClass hβ := by
  refine LinearMap.ext fun f ↦ ?_
  rw [complexChernWeilClass_apply, complexChernWeilClass_apply, ← sub_eq_zero, ← map_sub,
    complexDeRhamCohomology.mk_eq_zero_iff]
  cases k with
  | zero =>
    rw [complexExactForms_zero, Submodule.mem_bot]
    refine sub_eq_zero.2 (Subtype.ext ?_)
    exact (hA.chernWeilForm_zero_val f).trans (hA'.chernWeilForm_zero_val f).symm
  | succ k =>
    -- The degree `2 * (k + 1)` is `2 * k + 1 + 1` by definition.
    exact (complexExactForms_succ IB (M := B) (2 * k + 1)).ge
      ⟨_, (complexMextDerivₗ_apply IB (2 * k + 1) _).trans
        (mextDerivₗ_chernWeilTransgression (hβ := hβ) hA' hA f)⟩

/-- **Real and complex Chern–Weil classes**: the complex class of a real-valued invariant
polynomial is the image of its real class. -/
@[simp]
theorem complexChernWeilClass_ofReal (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G ℝ k) :
    hA.complexChernWeilClass hβ (Lie.invariantPolynomialMapCoeff Complex.ofRealCLM f) =
      complexDeRhamCohomology.ofReal IB (2 * k) (hA.chernWeilClass hβ f) := by
  rw [complexChernWeilClass_apply, chernWeilClass_apply, complexDeRhamCohomology.ofReal_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [closedForms.coe_ofReal]
  exact hA.chernWeilForm_invariantPolynomialMapCoeff Complex.ofRealCLM f

/-! ### Extensions of the structure group -/

section Extension

variable {K : Type*} {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
  [LieGroup IK ∞ K] [ContMDiffFiberBundle ∞ K R IB IK] [IK.Boundaryless] [FiniteDimensional ℝ EK]
  {C : SmoothForm (IB.prod IK) (ManifoldTotalSpace K R) EK 1} {βK : EK →L[ℝ] EK →L[ℝ] EK}
  {hβK : ∀ a b : GroupLieAlgebra IK K, βK a b = ⁅a, b⁆}
  {ρ : ContMDiffMonoidMorphism IG IK ∞ G K} {Φ : ManifoldTotalSpace G P → ManifoldTotalSpace K R}
  {hΦ : ContMDiff (IB.prod IG) (IB.prod IK) ∞ Φ}

/-- **Real and complex Chern–Weil forms of an extension.** Let the connection form `C` extend `A`
along `ρ : G → K`, `Φ^* C = dρ ∘ A`, as for the complexification of a real vector bundle. If the
complex-valued invariant polynomial `c` takes the real values `c(dρ X) = a(X)`, then its Chern–Weil
form is the real form of `a`, viewed with complex values. -/
theorem chernWeilForm_eq_mapCoeff_ofReal (hA : IsConnectionForm A) (hC : IsConnectionForm C)
    (hΦp : ∀ x, proj K R (Φ x) = proj G P x)
    (hΦC : SmoothForm.mpullback Φ hΦ C = SmoothForm.mapCoeff (F := EG) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap IG IK) A)
    (c : Lie.invariantPolynomials IK K ℂ k) (a : Lie.invariantPolynomials IG G ℝ k)
    (hc : ∀ X : EG, c.val (fun _ ↦ ρ.toMonoidHom.groupLieAlgebraMap IG IK X) =
      (a.val fun _ ↦ X : ℝ)) :
    hC.chernWeilForm hβK c =
      SmoothForm.mapCoeff Complex.ofRealCLM (hA.chernWeilForm hβ a) := by
  rw [hC.chernWeilForm_eq_of_eq_mapCoeff hA hβ ρ hΦ hΦp hΦC,
    ← chernWeilForm_invariantPolynomialMapCoeff]
  refine congrArg _ (Lie.invariantPolynomials_ext fun X ↦ ?_)
  rw [Lie.invariantPolynomialComap_apply, hc X, Lie.invariantPolynomialMapCoeff_apply,
    Complex.ofRealCLM_apply]

/-- **Real and complex Chern–Weil classes of an extension**: under the hypotheses of
`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_eq_mapCoeff_ofReal`, the complex class of
`c` is the image of the real class of `a`. -/
theorem complexChernWeilClass_eq_ofReal (hA : IsConnectionForm A) (hC : IsConnectionForm C)
    (hΦp : ∀ x, proj K R (Φ x) = proj G P x)
    (hΦC : SmoothForm.mpullback Φ hΦ C = SmoothForm.mapCoeff (F := EG) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap IG IK) A)
    (c : Lie.invariantPolynomials IK K ℂ k) (a : Lie.invariantPolynomials IG G ℝ k)
    (hc : ∀ X : EG, c.val (fun _ ↦ ρ.toMonoidHom.groupLieAlgebraMap IG IK X) =
      (a.val fun _ ↦ X : ℝ)) :
    hC.complexChernWeilClass hβK c =
      complexDeRhamCohomology.ofReal IB (2 * k) (hA.chernWeilClass hβ a) := by
  rw [complexChernWeilClass_apply, chernWeilClass_apply, complexDeRhamCohomology.ofReal_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [closedForms.coe_ofReal]
  exact hA.chernWeilForm_eq_mapCoeff_ofReal hC hΦp hΦC c a hc

end Extension

end TauCeti.PrincipalBundle.IsConnectionForm
