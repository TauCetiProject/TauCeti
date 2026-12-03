/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.AlgebraicTopology.Cohomology.InsertionForm
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.CircleProduct
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber

/-!
# The Seiberg–Witten wall class of a symplectic suspension with `b₁ = 1`

On a closed oriented four-manifold `X`, the wall-crossing formula of Seiberg–Witten theory with
`b₁(X) > 0` involves the class

`u = ½ Σ_(i<j) ⟨l ⌣ αᵢ ⌣ αⱼ, [X]⟩ νᵢ νⱼ`

on the Picard torus, where `l` is the first Chern class of the determinant line of the `Spinᶜ`
structure, `α₁, …, α_b` is a basis of `H¹(X; ℤ)` and `ν₁, …, ν_b` the dual coordinates. Its
coefficients are the values of the integral alternating form
`TauCeti.HomologicalOrientation.halfCupInsertionForm`, `(a, b) ↦ ⟨l ⌣ a ⌣ b, [X]⟩ / 2`, which is
defined when `l` is characteristic for the cup pairing.

This file computes `u` for the labels of a symplectic suspension, in the notation of
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber`. Let `φ` be an area-preserving
diffeomorphism of a closed connected oriented surface of genus `g` whose mapping torus `Y_φ` has
`b₁(Y_φ) = 1`, and let `X = (ℝ / ℤ)_s × Y_φ`. Then `H¹(X; ℤ)` has the basis `aₛ = [ds]`,
`aₜ = [dt]`, and the class `t = [ds ∧ dt]` is the cup product `aₛ ⌣ aₜ`. With a lift `v` of the
fibre class, `v · t = 1`, `t · t = 0`, the canonical class `κ = (2g - 2) v` and a label
`e = a v + c t`, both modulo torsion, the determinant class `l = 2e - κ` gives

`⟨l ⌣ aₛ ⌣ aₜ, [X]⟩ = l · t = 2q`,  `q = a + 1 - g`

(`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_apply_eq`). Since an alternating
form on a free module of rank two is determined by its value on a basis, the wall class is

`u = q νₛ νₜ`

(`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_eq_smul_det`): the half insertion
form is `q` times the determinant form of the basis `(aₛ, aₜ)`. Explicitly
`(x, y) ↦ q (νₛ(x) νₜ(y) - νₜ(x) νₛ(y))`
(`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_apply`), and `u` vanishes exactly
when `q = 0` (`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_eq_zero_iff`).

The order `(aₛ, aₜ)` is the order of the product homology orientation `e₀ ∧ i[ds] ∧ i[dt] ∧ e₊`.
The half insertion form needs `l = 2e - κ` to be characteristic for the cup pairing. For an
abstract four-manifold `f : N → X` this, the cup pairing values `t · t = 0` and `v · t = 1`, the
cup product `aₛ ⌣ aₜ = t` and the coordinates of `e` and `κ` are hypotheses. Torsion is retained,
since `e` and `κ` are only assumed to agree with their coordinate expressions up to elements of
finite order.

**The product `(ℝ / pℤ) × Y_φ`.** For the product itself the topological hypotheses are theorems.
Let `φ` be a homeomorphism of a closed connected surface `F` with `det (1 - φ_*) ≠ 0` on
`H₁(F; ℤ)`, let `[Y_φ] = u_*[N₃]_ℤ` be the fundamental class carried by a homeomorphism
`u : N₃ ≃ₜ Y_φ` from a closed oriented three-manifold, and let `f : N → (ℝ / pℤ) × Y_φ` be a
closed oriented four-manifold with `f_*[N]_ℤ = [ℝ / pℤ] × [Y_φ]`. This holds for `N = (ℝ / pℤ) × N₃`
with the product of the orientation of the circle whose fundamental class is the circuit class
`[ℝ / pℤ]` and the orientation of `N₃`, and `f = 𝟙 × u`
(`AddCircle.map_prodMap_intFundamentalClass_prod`). Through
`TauCeti.HomologicalOrientation.cupPairing_apply_eq_singularCupPairing` the cup pairing against
`f_*[N]` is then the pairing against `[ℝ / pℤ] × [Y_φ]` computed in
`TauCeti.AlgebraicTopology.Cohomology.AddCircle`. So:

* the cup pairing is even (`TauCeti.SmoothMappingTorus.even_cupPairing_self_addCircleProd`), hence
  `l = 2e - κ` is characteristic whenever `κ = (2g - 2) v` modulo torsion
  (`TauCeti.SmoothMappingTorus.isCharacteristic_two_smul_sub`);
* for the basis `(aₛ, aₜ) = ([ds], [dt])` of `H¹((ℝ / pℤ) × Y_φ; ℤ)`
  (`TauCeti.MappingTorus.integralBasisAddCircleProd`) and `t = aₛ ⌣ aₜ`, `t · t = 0`
  (`TauCeti.SmoothMappingTorus.cupPairing_integralCup_integralBasisAddCircleProd_self`) and
  `pr₂^* v · t = ⟨v ⌣ [dt], [Y_φ]⟩`
  (`TauCeti.SmoothMappingTorus.cupPairing_snd_integralCup_integralBasisAddCircleProd`).

For `v` pairing to one with the fibre class, `⟨v ⌣ [dt], [Y_φ]⟩ = ±1`
(`TauCeti.MappingTorus.singularCupPairing_baseClass_eq_one_or_eq_neg_one`), and reversing the
orientation of `N₃` changes the sign. In the orientation where it is `1`, the wall class of the
product is `u = q νₛ νₜ` with only the coordinates of `e` and `κ` as hypotheses
(`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_addCircleProd_eq_smul_det`).

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1`, and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158.
-/

public section

namespace TauCeti

namespace SmoothMappingTorus

open HomologicalOrientation

section General

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : Module.finrank ℝ E = n)
  {X : Type} [TopologicalSpace X] (f : C(N, X)) (h : 2 + 2 = n)
  {v t e κ : (TopCat.of X).integralCohomology 2} {a c g : ℤ}
  (hl : (o.cupPairing hn f 2 h).IsCharacteristic ((2 : ℤ) • e - κ))
  (ht : o.cupPairing hn f 2 h t t = 0) (hvt : o.cupPairing hn f 2 h v t = 1)
  (he : IsOfFinAddOrder (e - (a • v + c • t))) (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v))
include ht hvt he hκ

/-- **The wall class on the product pair.** Let `l = 2e - κ` with `e = a v + c t` and
`κ = (2g - 2) v` modulo torsion, `l` characteristic for the cup pairing, `v · t = 1` and
`t · t = 0`. If `t = aₛ ⌣ aₜ`, the half insertion form of `l` takes the value `q = a + 1 - g` on
`(aₛ, aₜ)`: `⟨l ⌣ aₛ ⌣ aₜ, f_*[N]⟩ / 2 = q`. -/
theorem halfCupInsertionForm_two_smul_sub_apply_eq
    {aₛ aₜ : (TopCat.of X).integralCohomology 1}
    (hst : (TopCat.of X).integralCup 1 1 2 rfl aₛ aₜ = t) :
    o.halfCupInsertionForm hn f h ((2 : ℤ) • e - κ) hl ![aₛ, aₜ] =
      a + 1 - g := by
  have h2 := o.two_mul_halfCupInsertionForm_apply hn f h hl ![aₛ, aₜ]
  rw [cupInsertionForm_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    hst, apply_two_smul_sub_right_eq ht hvt he hκ] at h2
  linarith

/-- **The wall class is `q νₛ νₜ`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_apply_eq`, for a basis `b` of
`H¹(X; ℤ)` with `b 0 ⌣ b 1 = t`, the half insertion form of `l = 2e - κ` is `q = a + 1 - g` times
the determinant form of `b`. -/
theorem halfCupInsertionForm_two_smul_sub_eq_smul_det
    (b : Module.Basis (Fin 2) ℤ ((TopCat.of X).integralCohomology 1))
    (hst : (TopCat.of X).integralCup 1 1 2 rfl (b 0) (b 1) = t) :
    o.halfCupInsertionForm hn f h ((2 : ℤ) • e - κ) hl =
      (a + 1 - g) • b.det := by
  rw [AlternatingMap.eq_smul_basis_det b (o.halfCupInsertionForm hn f h _ _)]
  congr 1
  have hb : (⇑b : Fin 2 → _) = ![b 0, b 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hb]
  exact halfCupInsertionForm_two_smul_sub_apply_eq o hn f h hl ht hvt he hκ hst

/-- **Coordinates of the wall class.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_eq_smul_det`, with `νₛ` and `νₜ`
the coordinates of the basis `b`, the half insertion form of `l = 2e - κ` is
`(x, y) ↦ q (νₛ(x) νₜ(y) - νₜ(x) νₛ(y))`, `q = a + 1 - g`. -/
theorem halfCupInsertionForm_two_smul_sub_apply
    (b : Module.Basis (Fin 2) ℤ ((TopCat.of X).integralCohomology 1))
    (hst : (TopCat.of X).integralCup 1 1 2 rfl (b 0) (b 1) = t)
    (x y : (TopCat.of X).integralCohomology 1) :
    o.halfCupInsertionForm hn f h ((2 : ℤ) • e - κ) hl ![x, y] =
      (a + 1 - g) * (b.coord 0 x * b.coord 1 y - b.coord 1 x * b.coord 0 y) := by
  rw [halfCupInsertionForm_two_smul_sub_eq_smul_det o hn f h hl ht hvt he hκ b hst,
    smul_apply, smul_eq_mul, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Module.Basis.coord_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **Vanishing of the wall class.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_eq_smul_det`, the half insertion
form of `l = 2e - κ` vanishes exactly when `q = a + 1 - g` does. -/
theorem halfCupInsertionForm_two_smul_sub_eq_zero_iff
    (b : Module.Basis (Fin 2) ℤ ((TopCat.of X).integralCohomology 1))
    (hst : (TopCat.of X).integralCup 1 1 2 rfl (b 0) (b 1) = t) :
    o.halfCupInsertionForm hn f h ((2 : ℤ) • e - κ) hl = 0 ↔ a + 1 - g = 0 := by
  rw [halfCupInsertionForm_two_smul_sub_eq_smul_det o hn f h hl ht hvt he hκ b hst]
  refine ⟨fun h0 ↦ ?_, fun hq ↦ by rw [hq, zero_smul]⟩
  simpa [Module.Basis.det_self] using congrArg (fun F ↦ F b) h0

end General

/-! ### The product `(ℝ / pℤ) × Y_φ` -/

section Product

open CategoryTheory MonoidalCategory AlgebraicTopology MappingTorus
open scoped TensorProduct

/- Cohomology and homology with unit coefficients are taken with the `ℤ`-linear structure
`ModuleCat.instLinear` of a category of modules, as in `TopCat.singularCupPairing`. -/
attribute [local instance 1100] ModuleCat.instLinear

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F) (p : ℝ) [Fact (0 < p)]
  {N₃ E₃ : Type} [TopologicalSpace N₃] [T2Space N₃] [CompactSpace N₃] [NormedAddCommGroup E₃]
  [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] [ChartedSpace E₃ N₃]
  (o₃ : HomologicalOrientation N₃ E₃ 3) (hn₃ : Module.finrank ℝ E₃ = 3)
  (u : N₃ ≃ₜ MappingTorus φ)

variable {N E₄ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] [ChartedSpace E₄ N]
  (o : HomologicalOrientation N E₄ 4) (hn : Module.finrank ℝ E₄ = 4)
  (f : C(N, ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ) : TopCat.{0}) : Type)))
  (hf : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hn) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p))
        (TopCat.of (MappingTorus φ)) 1 3 4 rfl (AddCircle.fundamentalClass p)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨u, u.continuous⟩)).hom (o₃.intFundamentalClass hn₃)))
include hf

omit [Fact (0 < p)] in
/-- The hypothesis on `f_*[N]_ℤ`, with the cross product written as in
`TopCat.singularCupPairing_addCircle_singularHomologyCross`. -/
private lemma map_intFundamentalClass_eq_singularHomologyCross :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hn) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
        (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
        (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
          (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
          (AddCircle.fundamentalClass p ⊗ₜ
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom ⟨u, u.continuous⟩)).hom (o₃.intFundamentalClass hn₃))) :=
  hf.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)

/-- **The cup pairing of `(ℝ / pℤ) × Y_φ` is even.** For a closed oriented four-manifold
`f : N → (ℝ / pℤ) × Y_φ` with `f_*[N]_ℤ = [ℝ / pℤ] × [Y_φ]`, every class `x ∈ H²` has even
square `⟨x ⌣ x, f_*[N]⟩`. -/
theorem even_cupPairing_self_addCircleProd
    (x : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomology 2) :
    Even (o.cupPairing hn f 2 rfl x x) := by
  rw [HomologicalOrientation.cupPairing_apply_eq_singularCupPairing,
    map_intFundamentalClass_eq_singularHomologyCross φ p o₃ hn₃ u o hn f hf]
  exact TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross _ _

section Integral

/- Pullbacks of integral classes are taken in integral cohomology, which carries the `ℤ`-linear
structure `CategoryTheory.Linear.preadditiveIntLinear`. -/
attribute [local instance 1200] Linear.preadditiveIntLinear

variable [PathConnectedSpace F]
  [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)

/-- **`t · t = 0` on `(ℝ / pℤ) × Y_φ`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.even_cupPairing_self_addCircleProd`, the cup product `t = aₛ ⌣ aₜ` of
the basis `([ds], [dt])` of `H¹((ℝ / pℤ) × Y_φ; ℤ)` has square zero. -/
theorem cupPairing_integralCup_integralBasisAddCircleProd_self :
    o.cupPairing hn f 2 rfl
        ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1))
        ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1)) = 0 := by
  rw [HomologicalOrientation.cupPairing_apply_eq_singularCupPairing,
    map_intFundamentalClass_eq_singularHomologyCross φ p o₃ hn₃ u o hn f hf,
    integralCohomologyEquiv_integralCup_integralBasisAddCircleProd]
  exact TopCat.singularCupPairing_fst_snd_fst_snd_addCircle_singularHomologyCross _ _ _

/-- **`pr₂^* v · t = ⟨v ⌣ [dt], [Y_φ]⟩` on `(ℝ / pℤ) × Y_φ`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.even_cupPairing_self_addCircleProd`, a class `v ∈ H²(Y_φ; ℤ)` pulled
back to the product pairs with `t = aₛ ⌣ aₜ` as `v ⌣ [dt]` does with `[Y_φ] = u_*[N₃]_ℤ`. -/
theorem cupPairing_snd_integralCup_integralBasisAddCircleProd
    (v : (TopCat.of (MappingTorus φ)).integralCohomology 2) :
    o.cupPairing hn f 2 rfl
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of (MappingTorus φ))) 2 v)
        ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1)) =
      (TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 1) (n := 3) rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨u, u.continuous⟩)).hom (o₃.intFundamentalClass hn₃))
        ((TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2 v) (baseClass φ) := by
  rw [HomologicalOrientation.cupPairing_apply_eq_singularCupPairing,
    map_intFundamentalClass_eq_singularHomologyCross φ p o₃ hn₃ u o hn f hf,
    TopCat.integralCohomologyEquiv_naturality,
    integralCohomologyEquiv_integralCup_integralBasisAddCircleProd]
  exact TopCat.singularCupPairing_snd_fst_snd_addCircle_singularHomologyCross _ _ _

/-- **The wall class of `(ℝ / pℤ) × Y_φ` is `q νₛ νₜ`.** Let `f : N → (ℝ / pℤ) × Y_φ` be a closed
oriented four-manifold with `f_*[N]_ℤ = [ℝ / pℤ] × [Y_φ]`, and let `v ∈ H²(Y_φ; ℤ)` with
`⟨v ⌣ [dt], [Y_φ]⟩ = 1`. Write `t = aₛ ⌣ aₜ` for the basis `(aₛ, aₜ) = ([ds], [dt])` of
`H¹((ℝ / pℤ) × Y_φ; ℤ)`. If `e = a v + c t` and `κ = (2g - 2) v` modulo torsion, then `l = 2e - κ`
is characteristic for the cup pairing and its half insertion form is `q = a + 1 - g` times the
determinant form of the basis. -/
theorem halfCupInsertionForm_two_smul_sub_addCircleProd_eq_smul_det
    {v : (TopCat.of (MappingTorus φ)).integralCohomology 2}
    {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomology 2}
    {a c g : ℤ}
    (hY : (TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 1) (n := 3) rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨u, u.continuous⟩)).hom (o₃.intFundamentalClass hn₃))
        ((TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2 v) (baseClass φ) = 1)
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 2 v +
      c • (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1))))
    (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 2
        v)) :
    o.halfCupInsertionForm hn f rfl ((2 : ℤ) • e - κ)
        (isCharacteristic_two_smul_sub (even_cupPairing_self_addCircleProd φ p o₃ hn₃ u o hn f hf)
          hκ) =
      (a + 1 - g) • (integralBasisAddCircleProd φ p hdet).det :=
  halfCupInsertionForm_two_smul_sub_eq_smul_det o hn f rfl _
    (cupPairing_integralCup_integralBasisAddCircleProd_self φ p o₃ hn₃ u o hn f hf hdet)
    ((cupPairing_snd_integralCup_integralBasisAddCircleProd φ p o₃ hn₃ u o hn f hf hdet v).trans hY)
    he hκ _ rfl

end Integral

end Product

end SmoothMappingTorus

end TauCeti
