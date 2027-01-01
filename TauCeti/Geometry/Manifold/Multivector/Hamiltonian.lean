/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Schouten
public import TauCeti.RingTheory.Poisson.Lie

/-!
# The Poisson algebra of a Poisson manifold and its Hamiltonian homomorphism

Let `π` be a Poisson bivector field on a finite-dimensional Hausdorff real manifold `M`, so that
`[π, π] = 0`. Its bracket `{f, g} = π(df, dg)` on smooth functions is then a Poisson bracket in the
algebraic sense (`TauCeti.MultivectorField.IsPoisson.toPoissonBracket`): bilinear, alternating, a
derivation in each argument and satisfying the Jacobi identity. Hence the smooth functions form a
Lie algebra over `ℝ`, `TauCeti.PoissonBracket.Lie`, with bracket `⁅f, g⁆ = {f, g}`.

The vector field `π♯df`, with `(π♯df)(g) = {f, g}`, depends on `f` through a Lie algebra
homomorphism to the smooth vector fields with their Lie bracket
(`TauCeti.MultivectorField.IsPoisson.hamiltonianLieHom`): by the Jacobi identity,
`π♯d{f, g} = [π♯df, π♯dg]`
(`TauCeti.MultivectorField.IsPoisson.sharp_mvfderivDerivation_poissonBracket`). Its kernel is the
centre of the Lie algebra of functions, which consists of the Casimir functions, those with
`{f, ·} = 0` (`TauCeti.MultivectorField.IsPoisson.ker_hamiltonianLieHom`).

Two pointwise consequences of the Jacobi identity: `π♯df` and `π♯dg` have vanishing Lie bracket at
the critical points of `{f, g}` (`TauCeti.MultivectorField.IsPoisson.mlieBracket_sharp_eq_zero`),
and `{c, {f, g}}` vanishes at the common critical points of `{c, f}` and `{c, g}`
(`TauCeti.MultivectorField.IsPoisson.poissonBracket_poissonBracket_apply_eq_zero`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapters 1 and 2 (Hamiltonian vector
  fields and Casimir functions).
-/

public section

noncomputable section

open Manifold VectorField
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {π : MultivectorField I M 2}

namespace IsPoisson

/-! ### The Poisson algebra of smooth functions -/

/-- The **Poisson bracket of smooth functions** of a Poisson bivector field `π`: the bracket
`{f, g} = π(df, dg)`, as a Poisson bracket on the `ℝ`-algebra of smooth functions. The Jacobi
identity holds because `[π, π] = 0`. -/
def toPoissonBracket (hπ : π.IsPoisson) : PoissonBracket ℝ C^∞⟮I, M; ℝ⟯ :=
  .ofBilinear
    (LinearMap.mk₂ ℝ π.poissonBracket (fun f f' g ↦ π.poissonBracket_add_left f f' g)
      (fun c f g ↦ π.poissonBracket_smul_left f g c)
      (fun f g g' ↦ π.poissonBracket_add_right f g g')
      (fun c f g ↦ π.poissonBracket_smul_right f g c))
    (fun f ↦ by rw [LinearMap.mk₂_apply, poissonBracket_self])
    (fun f g h ↦ by rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, LinearMap.mk₂_apply,
      poissonBracket_mul_right])
    (fun f g h ↦ by simp only [LinearMap.mk₂_apply, hπ.jacobi f g h])

/-- The Poisson bracket of a Poisson bivector field `π` is `{f, g} = π(df, dg)`. -/
@[simp]
theorem toPoissonBracket_apply (hπ : π.IsPoisson) (f g : C^∞⟮I, M; ℝ⟯) :
    hπ.toPoissonBracket f g = π.poissonBracket f g := by
  rw [toPoissonBracket, PoissonBracket.ofBilinear_apply, LinearMap.mk₂_apply]

/-! ### The Hamiltonian homomorphism -/

/-- **The Hamiltonian vector fields of a Poisson bivector field preserve brackets:**
`π♯d{f, g} = [π♯df, π♯dg]`. Tested on a function `h`, this is the Jacobi identity
`{{f, g}, h} = {f, {g, h}} - {g, {f, h}}`. -/
theorem sharp_mvfderivDerivation_poissonBracket (hπ : π.IsPoisson) (f g : C^∞⟮I, M; ℝ⟯) :
    π.sharp (mvfderivDerivation I M (π.poissonBracket f g)) =
      (LieAlgebroid.tangent I M).bracket (π.sharp (mvfderivDerivation I M f))
        (π.sharp (mvfderivDerivation I M g)) := by
  refine vectorFieldDerivation_injective (Derivation.ext fun h ↦ ContMDiffMap.ext fun x ↦ ?_)
  have hX (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      vectorFieldDerivation X h x = (LieAlgebroid.tangent I M).anchorDeriv X h x := by
    simp
  -- The Jacobi identity in the form `{{f, g}, h} = {f, {g, h}} - {g, {f, h}}`.
  have hJ := congr($(hπ.toPoissonBracket.map_apply f g) h)
  simp only [Derivation.commutator_apply, toPoissonBracket_apply] at hJ
  simp only [hX, LieAlgebroid.tangent_anchorDeriv_bracket, anchorDeriv_sharp_mvfderivDerivation, hJ]

/-- The Hamiltonian vector fields `π♯df` and `π♯dg` have vanishing Lie bracket at the critical
points of `{f, g}`. -/
theorem mlieBracket_sharp_eq_zero (hπ : π.IsPoisson) {f g : C^∞⟮I, M; ℝ⟯} {x : M}
    (h : mvfderiv I (π.poissonBracket f g) x = 0) :
    mlieBracket I (π.sharp (mvfderivDerivation I M f)) (π.sharp (mvfderivDerivation I M g)) x =
      0 := by
  rw [← LieAlgebroid.tangent_bracket_apply, ← hπ.sharp_mvfderivDerivation_poissonBracket]
  exact π.sharp_mvfderivDerivation_apply_eq_zero h

/-- By the Jacobi identity, `{c, {f, g}}` vanishes at the common critical points of `{c, f}` and
`{c, g}`. -/
theorem poissonBracket_poissonBracket_apply_eq_zero (hπ : π.IsPoisson) {c f g : C^∞⟮I, M; ℝ⟯}
    {x : M} (hf : mvfderiv I (π.poissonBracket c f) x = 0)
    (hg : mvfderiv I (π.poissonBracket c g) x = 0) :
    π.poissonBracket c (π.poissonBracket f g) x = 0 := by
  have h (k : C^∞⟮I, M; ℝ⟯) {l : C^∞⟮I, M; ℝ⟯} (hl : mvfderiv I l x = 0) :
      π.poissonBracket k l x = 0 := by
    rw [poissonBracket_apply, hl]
    exact (π x).map_coord_zero 1 rfl
  have hJ := congr($(hπ.jacobi c f g) x)
  rw [← π.poissonBracket_skew g c, poissonBracket_neg_right] at hJ
  simpa only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_neg, Pi.neg_apply, h f hg,
    h g hf, neg_zero, add_zero, ContMDiffMap.coe_zero, Pi.zero_apply] using hJ

/-- The **Hamiltonian homomorphism** of a Poisson bivector field `π`: the map `f ↦ π♯df` from the
Lie algebra of smooth functions under the Poisson bracket to the Lie algebra of smooth vector
fields, the sections of the tangent Lie algebroid. -/
def hamiltonianLieHom (hπ : π.IsPoisson) :
    hπ.toPoissonBracket.Lie →ₗ⁅ℝ⁆ (LieAlgebroid.tangent I M).Sections where
  toLinearMap := ((LieAlgebroid.tangent I M).sectionsEquiv.symm.restrictScalars ℝ).toLinearMap ∘ₗ
    (π.sharp.restrictScalars ℝ) ∘ₗ (mvfderivDerivation I M).toLinearMap ∘ₗ
      hπ.toPoissonBracket.toLie.symm.toLinearMap
  map_lie' {x y} := (LieAlgebroid.tangent I M).sectionsEquiv.injective <| by
    obtain ⟨f, rfl⟩ := hπ.toPoissonBracket.toLie.surjective x
    obtain ⟨g, rfl⟩ := hπ.toPoissonBracket.toLie.surjective y
    simp [LieAlgebroid.sectionsEquiv_lie, hπ.sharp_mvfderivDerivation_poissonBracket]

/-- The Hamiltonian homomorphism sends a smooth function `f` to the vector field `π♯df`. -/
@[simp]
theorem sectionsEquiv_hamiltonianLieHom_toLie (hπ : π.IsPoisson) (f : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).sectionsEquiv
        (hπ.hamiltonianLieHom (hπ.toPoissonBracket.toLie f)) =
      π.sharp (mvfderivDerivation I M f) := by
  rw [← LieHom.coe_toLinearMap]
  simp [hamiltonianLieHom]

/-- The vector field `π♯df` differentiates a smooth function `g` to `(π♯df)(g) = {f, g}`. -/
@[simp]
theorem hamiltonianLieHom_toLie_lie (hπ : π.IsPoisson) (f g : C^∞⟮I, M; ℝ⟯) :
    ⁅hπ.hamiltonianLieHom (hπ.toPoissonBracket.toLie f), g⁆ = π.poissonBracket f g := by
  rw [LieAlgebroid.Sections.lie_def, sectionsEquiv_hamiltonianLieHom_toLie,
    anchorDeriv_sharp_mvfderivDerivation]

/-- **The kernel of the Hamiltonian homomorphism is the centre** of the Lie algebra of smooth
functions: `π♯df = 0` exactly when `f` is a Casimir function, one whose Poisson bracket with every
smooth function vanishes. -/
theorem ker_hamiltonianLieHom (hπ : π.IsPoisson) :
    hπ.hamiltonianLieHom.ker = LieAlgebra.center ℝ hπ.toPoissonBracket.Lie := by
  ext x
  obtain ⟨f, rfl⟩ := hπ.toPoissonBracket.toLie.surjective x
  rw [LieHom.mem_ker, PoissonBracket.toLie_mem_center_iff,
    ← map_eq_zero_iff _ (LieAlgebroid.tangent I M).sectionsEquiv.injective,
    sectionsEquiv_hamiltonianLieHom_toLie, sharp_mvfderivDerivation_eq_zero_iff]
  simp only [toPoissonBracket_apply]

end IsPoisson

end TauCeti.MultivectorField
