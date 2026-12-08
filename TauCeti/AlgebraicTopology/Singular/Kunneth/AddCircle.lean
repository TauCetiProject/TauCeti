/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sphere
import TauCeti.AlgebraicTopology.Cohomology.AddCircle

/-!
# The homology of `(ℝ / pℤ) × B`

For `p > 0`, a point `s₀` of the circle `ℝ / pℤ` and any space `B`, the integral homology of
`(ℝ / pℤ) × B` splits as

`H_{1+n}((ℝ / pℤ) × B; ℤ) ≃ H_{1+n}(B; ℤ) × Hₙ(B; ℤ)`,

the inverse of `(a, c) ↦ (s₀, ·)_* a + [ℝ / pℤ] × c`, where
`[ℝ / pℤ] = AddCircle.fundamentalClass p` is the circuit class
(`TopCat.singularHomologyAddCircleProdEquiv`). Torsion of `B` is kept. This is the homology
counterpart of the decomposition of the cohomology of `(ℝ / pℤ) × Y`
(`TopCat.singularCohomologyAddCircleProdSlantEquiv`), and it is the case `d = 0` of the splitting
for a sphere factor (`TopCat.singularHomologySphereProdEquiv`), carried along a homeomorphism of the
unit circle with `ℝ / pℤ` that sends the standard generator of `H₁(S¹; ℤ)` to the circuit class
(`AddCircle.exists_iso_sphere`).

Consequently:

* the first component of the inverse is the projection to `B`
  (`TopCat.fst_singularHomologyAddCircleProdEquiv_symm_apply`);
* crossing with the circuit class, `c ↦ [ℝ / pℤ] × c`, is injective
  (`TopCat.injective_singularHomologyCrossBilinear_addCircleFundamentalClass`);
* its image consists of the classes whose projection to `B` vanishes
  (`TopCat.mem_range_singularHomologyCrossBilinear_addCircleFundamentalClass_iff`).

For a mapping torus `B = Y_φ` and `n = 1`, the cross map `H₁(Y_φ; ℤ) → H₂((ℝ / pℤ) × Y_φ; ℤ)`,
which sends the class of a closed orbit to the class of its orbit torus, is therefore injective,
torsion classes included; so a series of curve counts indexed by `H₂` of the suspension that is
supported on cross classes determines its coefficients indexed by `H₁(Y_φ; ℤ)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace TopCat

variable {p : ℝ} [Fact (0 < p)] (B : Type) [TopologicalSpace B]

/-- The map `(a, c) ↦ (s₀, ·)_* a + [ℝ / pℤ] × c` is bijective: it is the splitting for the unit
circle (`TopCat.bijective_singularHomologySphereProdMap`) followed by a homeomorphism
`S¹ × B ≃ₜ (ℝ / pℤ) × B` carrying the standard generator to the circuit class. -/
private lemma bijective_coprod_singularHomologyMap_singularHomologyCrossBilinear
    (s₀ : AddCircle p) (n : ℕ) :
    Function.Bijective (LinearMap.coprod
      (ContinuousMap.singularHomologyMap ℤ (1 + n)
        ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)))
      (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
        (AddCircle.fundamentalClass p))) := by
  obtain ⟨e, he⟩ := AddCircle.exists_iso_sphere p
  let h : (sphere.{0} 1 × B) ≃ₜ (AddCircle p × B) := (homeoOfIso e).prodCongr (Homeomorph.refl B)
  have hcomp : LinearMap.coprod
      (ContinuousMap.singularHomologyMap ℤ (1 + n)
        ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)))
      (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
        (AddCircle.fundamentalClass p)) =
      ContinuousMap.singularHomologyMap ℤ (1 + n) h.toContinuousMap ∘ₗ
        singularHomologySphereProdMap ℤ B (e.inv s₀) n := by
    ext x
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inl,
        LinearMap.coprod_apply, map_zero, add_zero, singularHomologySphereProdMap_apply]
      rw [← ContinuousMap.singularHomologyMap_comp]
      congr 2
      ext b
      · exact (ConcreteCategory.congr_hom e.inv_hom_id s₀).symm
      · rfl
    · -- `he` is stated through the singular homology functor with coefficients `𝟙_ (ModuleCat ℤ)`,
      -- which is `ModuleCat.of ℤ ℤ` by definition, so it is the statement for the induced map
      -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`, proved by `rfl`)
      have he' : ContinuousMap.singularHomologyMap ℤ 1 e.hom.hom
          (singularHomologyTopCatSphereGenerator ℤ 0) = AddCircle.fundamentalClass p := he
      have hnat := singularHomologyCrossBilinear_naturality ℤ e.hom (𝟙 (of B)) 1 n (1 + n) rfl
        (singularHomologyTopCatSphereGenerator ℤ 0) x
      rw [hom_id, ContinuousMap.singularHomologyMap_id, he'] at hnat
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inr,
        LinearMap.coprod_apply, map_zero, zero_add, singularHomologySphereProdMap_apply]
      exact hnat.symm
  rw [hcomp]
  exact (h.toHomotopyEquiv.bijective_singularHomologyMap ℤ (1 + n)).comp
    (bijective_singularHomologySphereProdMap ℤ B _ n)

/-- **The Künneth splitting of `H_{1+n}((ℝ / pℤ) × B; ℤ)`**: for a point `s₀` of the circle, the
map `(a, c) ↦ (s₀, ·)_* a + [ℝ / pℤ] × c` is an isomorphism
`H_{1+n}(B; ℤ) × Hₙ(B; ℤ) ≃ H_{1+n}((ℝ / pℤ) × B; ℤ)`, torsion of `B` included, where
`[ℝ / pℤ] = AddCircle.fundamentalClass p` is the circuit class. -/
def singularHomologyAddCircleProdEquiv (s₀ : AddCircle p) (n : ℕ) :
    (((singularChains ℤ).obj (of B)).homology (1 + n) ×
        ((singularChains ℤ).obj (of B)).homology n) ≃+
      ((singularChains ℤ).obj (of (AddCircle p × B))).homology (1 + n) :=
  AddEquiv.ofBijective (LinearMap.coprod
      (ContinuousMap.singularHomologyMap ℤ (1 + n)
        ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)))
      (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
        (AddCircle.fundamentalClass p)))
    (bijective_coprod_singularHomologyMap_singularHomologyCrossBilinear B s₀ n)

variable {B} in
@[simp]
theorem singularHomologyAddCircleProdEquiv_apply (s₀ : AddCircle p) {n : ℕ}
    (x : ((singularChains ℤ).obj (of B)).homology (1 + n) ×
      ((singularChains ℤ).obj (of B)).homology n) :
    singularHomologyAddCircleProdEquiv B s₀ n x =
      ContinuousMap.singularHomologyMap ℤ (1 + n)
          ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)) x.1 +
        singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
          (AddCircle.fundamentalClass p) x.2 := by
  rw [singularHomologyAddCircleProdEquiv, AddEquiv.ofBijective_apply, LinearMap.coprod_apply]

variable {B} in
/-- The first component of the inverse of the splitting is the projection to `B`. -/
@[simp]
theorem fst_singularHomologyAddCircleProdEquiv_symm_apply (s₀ : AddCircle p) {n : ℕ}
    (y : ((singularChains ℤ).obj (of (AddCircle p × B))).homology (1 + n)) :
    ((singularHomologyAddCircleProdEquiv B s₀ n).symm y).1 =
      ContinuousMap.singularHomologyMap ℤ (1 + n) (ContinuousMap.snd : C(AddCircle p × B, B))
        y := by
  conv_rhs => rw [← (singularHomologyAddCircleProdEquiv B s₀ n).apply_symm_apply y]
  rw [singularHomologyAddCircleProdEquiv_apply, map_add,
    singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero ℤ rfl one_ne_zero, add_zero,
    ← ContinuousMap.singularHomologyMap_comp]
  exact (ContinuousMap.singularHomologyMap_id _).symm

/-- **Crossing with the circuit class is injective**: `c ↦ [ℝ / pℤ] × c` is an injective map
`Hₙ(B; ℤ) → H_{1+n}((ℝ / pℤ) × B; ℤ)`, torsion classes included. For a mapping torus `B = Y_φ` and
`n = 1` this is the injectivity of the cross map `H₁(Y_φ; ℤ) → H₂((ℝ / pℤ) × Y_φ; ℤ)`. -/
theorem injective_singularHomologyCrossBilinear_addCircleFundamentalClass (n : ℕ) :
    Function.Injective (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
      (AddCircle.fundamentalClass p)) := by
  have key (c : ((singularChains ℤ).obj (of B)).homology n) :
      singularHomologyAddCircleProdEquiv B (0 : AddCircle p) n (0, c) =
        singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
          (AddCircle.fundamentalClass p) c := by
    rw [singularHomologyAddCircleProdEquiv_apply, map_zero, zero_add]
  intro c c' h
  exact congrArg Prod.snd
    ((singularHomologyAddCircleProdEquiv B 0 n).injective ((key c).trans (h.trans (key c').symm)))

variable {B} in
/-- **The cross products with the circuit class are the classes killed by the projection**: a
class of `H_{1+n}((ℝ / pℤ) × B; ℤ)` is `[ℝ / pℤ] × c` for some `c ∈ Hₙ(B; ℤ)` exactly when its image
in `H_{1+n}(B; ℤ)` vanishes. -/
theorem mem_range_singularHomologyCrossBilinear_addCircleFundamentalClass_iff {n : ℕ}
    (y : ((singularChains ℤ).obj (of (AddCircle p × B))).homology (1 + n)) :
    y ∈ LinearMap.range (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
        (AddCircle.fundamentalClass p)) ↔
      ContinuousMap.singularHomologyMap ℤ (1 + n) (ContinuousMap.snd : C(AddCircle p × B, B)) y =
        0 := by
  refine ⟨?_, fun h ↦ ⟨((singularHomologyAddCircleProdEquiv B 0 n).symm y).2, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero ℤ rfl one_ne_zero _ c
  · rw [← fst_singularHomologyAddCircleProdEquiv_symm_apply (B := B) 0] at h
    conv_rhs => rw [← (singularHomologyAddCircleProdEquiv B 0 n).apply_symm_apply y,
      singularHomologyAddCircleProdEquiv_apply, h, map_zero, zero_add]

end TopCat
