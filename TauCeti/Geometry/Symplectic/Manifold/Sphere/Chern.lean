/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Chern
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# The classes `[S² × pt]` and `[pt × S²]` have first Chern number `2`

Let `σ` be a fiberwise nondegenerate two-form on the Riemann sphere `S² = OnePoint ℂ` taming its
complex structure, for instance `a • ω_FS` for `a > 0`, and let `τ` be a fiberwise nondegenerate
two-form on a manifold `M`. In the product `S² × M`, with the product form `pr₁^*σ + pr₂^*τ`, the
class `[S² × pt]` of the standard sphere `TauCeti.riemannSphereSquare` at height `m`, the image of
the sphere under `z ↦ (z, m)`, has first Chern number `2`
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const_riemannSphereSquare`),
and so does the class `[pt × S²]` in `M × S²`
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_const_prodMk_riemannSphereSquare`).
The standard sphere carries the complex orientation.

Indeed the first Chern number of a product on a sphere of one factor is that of the factor
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const`), and the first Chern
number of the Riemann sphere is `2` for every two-form taming its complex structure
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_apply_mk_riemannSphereSquare`).

For `σ = a • ω_FS` this is the value of `c₁` on the class `A = [S² × pt]` of `S²(a) × T²ⁿ⁻²` in
Gromov's proof of the nonsqueezing theorem, and on the two ruling classes of `S²(a) × S²(b)`
(`TauCeti.firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const`,
`TauCeti.firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk`). With it, the unparametrized
spheres of such a class in a product of dimension `2n` have the expected dimension
`2n + 2 c₁ - 6 = 2n - 2`, and the one-marked ones the dimension `2n` of the target.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const_riemannSphereSquare`:
  `c₁[S² × pt] = 2` in `S² × M`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_const_prodMk_riemannSphereSquare`:
  `c₁[pt × S²] = 2` in `M × S²`.
* `TauCeti.firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const`,
  `TauCeti.firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk`: the case `σ = a • ω_FS`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §0.3.A (nonsqueezing).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a surface by clutching).
-/

public section

open scoped ContDiff Manifold Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

variable {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [T2Space M] [SigmaCompactSpace M] {τ : SmoothTwoForm I' M}

namespace SmoothTwoForm.IsNondegenerate

open SmoothAlmostComplexStructure

variable {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}

/-- **The class `[S² × pt]` has first Chern number `2`.** Let `σ` be a nondegenerate two-form on
the Riemann sphere taming its complex structure, and `τ` a nondegenerate two-form on `M`. For the
product form on `S² × M`, the image of the standard sphere under `z ↦ (z, m)` has first Chern
number `2`. -/
theorem firstChernHom_prod_map_prodMk_const_riemannSphereSquare (hσ : σ.IsNondegenerate)
    (hJ : σ.Tames (ofComplexManifold ℂ (OnePoint ℂ))) (hτ : τ.IsNondegenerate) (m : M) :
    (hσ.prod hτ).firstChernHom (OnePoint.infty, m)
        (.ofMul (HomotopyGroup.map ⟨(·, m), continuous_id.prodMk continuous_const⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  (hσ.firstChernHom_prod_map_prodMk_const hτ _ m _).trans
    (hσ.firstChernHom_apply_mk_riemannSphereSquare hJ)

/-- **The class `[pt × S²]` has first Chern number `2`.** Let `τ` be a nondegenerate two-form on
`M`, and `σ` a nondegenerate two-form on the Riemann sphere taming its complex structure. For the
product form on `M × S²`, the image of the standard sphere under `z ↦ (m, z)` has first Chern
number `2`. -/
theorem firstChernHom_prod_map_const_prodMk_riemannSphereSquare (hτ : τ.IsNondegenerate)
    (hσ : σ.IsNondegenerate) (hJ : σ.Tames (ofComplexManifold ℂ (OnePoint ℂ))) (m : M) :
    (hτ.prod hσ).firstChernHom (m, OnePoint.infty)
        (.ofMul (HomotopyGroup.map ⟨(m, ·), continuous_const.prodMk continuous_id⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  (hτ.firstChernHom_prod_map_const_prodMk hσ m _ _).trans
    (hσ.firstChernHom_apply_mk_riemannSphereSquare hJ)

end SmoothTwoForm.IsNondegenerate

variable {a : ℝ}

/-- In `S²(a) × M`, with `a > 0` times the Fubini–Study form on the sphere, the class `[S² × pt]`
of the standard sphere at height `m` has first Chern number `2`. -/
theorem firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const (ha : 0 < a)
    (hτ : τ.IsNondegenerate) (m : M) :
    ((OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne').prod hτ).firstChernHom
        (OnePoint.infty, m)
        (.ofMul (HomotopyGroup.map ⟨(·, m), continuous_id.prodMk continuous_const⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const_riemannSphereSquare
    (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne')
    (OnePoint.compatible_fubiniStudyForm.tames.smul ha) hτ m

/-- In `M × S²(a)`, with `a > 0` times the Fubini–Study form on the sphere, the class `[pt × S²]`
of the standard sphere at the point `m` has first Chern number `2`. -/
theorem firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk (ha : 0 < a)
    (hτ : τ.IsNondegenerate) (m : M) :
    (hτ.prod (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne')).firstChernHom
        (m, OnePoint.infty)
        (.ofMul (HomotopyGroup.map ⟨(m, ·), continuous_const.prodMk continuous_id⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  hτ.firstChernHom_prod_map_const_prodMk_riemannSphereSquare
    (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne')
    (OnePoint.compatible_fubiniStudyForm.tames.smul ha) m

end TauCeti
