/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

/-!
# The cup pairing on the middle cohomology of a compact oriented manifold

Let `N` be a compact oriented `n`-manifold with a continuous map `f : N → X`, and let `k + k = n`.
The **cup pairing** `TauCeti.HomologicalOrientation.cupPairing` is the integral bilinear form

`(x, y) ↦ ⟨x ⌣ y, f_*[N]⟩`

on `Hᵏ(X; ℤ)`, built from the integral cup product `TopCat.integralCup` and the evaluation
`TauCeti.HomologicalOrientation.evalFundamentalClass` on the image of the fundamental class. For
`f = id` and `n = 4`, `k = 2` it is the intersection form of the four-manifold `N`. By graded
commutativity it is symmetric when `k` is even (`TauCeti.HomologicalOrientation.isSymm_cupPairing`).

If `a` has odd degree, the cup square `(a ⌣ c) ⌣ (a ⌣ c)` has order at most two
(`TopCat.integralCup_integralCup_add_self_eq_zero_of_odd`), so its pairing with `f_*[N]` is an
integer `y` with `y + y = 0`, and hence vanishes
(`TauCeti.HomologicalOrientation.cupPairing_integralCup_self_eq_zero`). Consequently a
characteristic class `w` of the cup pairing (`LinearMap.BilinForm.IsCharacteristic`, so that
`⟨w ⌣ x, f_*[N]⟩ ≡ ⟨x ⌣ x, f_*[N]⟩` modulo `2` for every `x`) pairs evenly with every such
product: `⟨w ⌣ a ⌣ c, f_*[N]⟩ ∈ 2ℤ`
(`TauCeti.HomologicalOrientation.two_dvd_cupPairing_integralCup`).

The cup pairing is computed in the model `TopCat.integralCohomology` of integral cohomology, with
chains in `ULift ℤ`. Through the comparison `TopCat.integralCohomologyEquiv` with the cohomology
with unit coefficients, it is the cup pairing `TopCat.singularCupPairing` against the integral
fundamental class `f_*[N]_ℤ` (`TauCeti.HomologicalOrientation.intFundamentalClass`)
(`TauCeti.HomologicalOrientation.cupPairing_apply_eq_singularCupPairing`), the model in which
cup pairings of products, such as those of `(ℝ / pℤ) × Y` against `[ℝ / pℤ] × y`, are computed.
In particular, for a compact oriented four-manifold `f : N → (ℝ / pℤ) × Y` with
`f_*[N]_ℤ = [ℝ / pℤ] × y` for some `y ∈ H₃(Y; ℤ)`, the cup pairing on `H²` is even
(`TauCeti.HomologicalOrientation.even_cupPairing_self_addCircleProd`).

On a closed oriented four-manifold, the first Chern class `l = c₁(L)` of the determinant line of a
`Spinᶜ` structure is characteristic for the intersection form. For degree-one classes `a` and `b`
the integer `⟨l ⌣ a ⌣ b, [X]⟩` is therefore even; its half is the integral alternating form
`TauCeti.HomologicalOrientation.halfCupInsertionForm` of
`TauCeti.AlgebraicTopology.Cohomology.InsertionForm`, which enters the Seiberg–Witten
wall-crossing formula for `b₂⁺ = 1`.

## Main definitions

* `TauCeti.HomologicalOrientation.cupPairing`: the bilinear form `(x, y) ↦ ⟨x ⌣ y, f_*[N]⟩` on
  `Hᵏ(X; ℤ)`, `k + k = n`.

## Main results

* `TauCeti.HomologicalOrientation.isSymm_cupPairing`: the cup pairing is symmetric in even degree.
* `TauCeti.HomologicalOrientation.cupPairing_apply_eq_singularCupPairing`: the cup pairing is the
  cup pairing with unit coefficients against `f_*[N]_ℤ`.
* `TauCeti.HomologicalOrientation.even_cupPairing_self_addCircleProd`: against a class
  `f_*[N]_ℤ = [ℝ / pℤ] × y`, the cup pairing of `(ℝ / pℤ) × Y` on `H²` is even.
* `TauCeti.HomologicalOrientation.cupPairing_integralCup_self_eq_zero`:
  `⟨(a ⌣ c) ⌣ (a ⌣ c), f_*[N]⟩ = 0` for `a` of odd degree.
* `TauCeti.HomologicalOrientation.two_dvd_cupPairing_integralCup`: a characteristic class `w`
  has `⟨w ⌣ (a ⌣ c), f_*[N]⟩` even for `a` of odd degree.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.2 and 3.3.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1`, and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti

namespace HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : Module.finrank ℝ E = n)
  {X : Type} [TopologicalSpace X]

/-- **The cup pairing** of a compact oriented `n`-manifold `f : N → X` on `Hᵏ(X; ℤ)`, `k + k = n`:
the integral bilinear form `(x, y) ↦ ⟨x ⌣ y, f_*[N]⟩`. For `f = id` and `k = 2`, `n = 4` it is the
intersection form of a four-manifold. -/
def cupPairing (f : C(N, X)) (k : ℕ) (h : k + k = n) :
    LinearMap.BilinForm ℤ ((TopCat.of X).integralCohomology k) :=
  LinearMap.mk₂ ℤ
    (fun x y ↦ o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f
      ((TopCat.of X).integralCup k k n h x y))
    (fun x x' y ↦ by simp) (fun c x y ↦ by simp) (fun x y y' ↦ by simp) (fun c x y ↦ by simp)

/-- The value of the cup pairing, `⟨x ⌣ y, f_*[N]⟩`. -/
theorem cupPairing_apply (f : C(N, X)) (k : ℕ) (h : k + k = n)
    (x y : (TopCat.of X).integralCohomology k) :
    o.cupPairing hn f k h x y =
      o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f ((TopCat.of X).integralCup k k n h x y) :=
  (rfl)

/- Cohomology with unit coefficients, the target of `TopCat.integralCohomologyEquiv`, is taken with
the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **Evaluation on `f_*[N]` with unit coefficients**: for an integral class `c ∈ Hⁿ(X; ℤ)`,
`⟨c, f_*[N]⟩` is the Kronecker pairing of its image under `TopCat.integralCohomologyEquiv` with
the integral fundamental class `f_*[N]_ℤ`. -/
theorem evalFundamentalClass_eq_singularKronecker_integralCohomologyEquiv (f : C(N, X))
    (c : (TopCat.of X).integralCohomology n) :
    o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f c =
      ((TopCat.of X).singularKronecker ℤ n ((TopCat.of X).integralCohomologyEquiv n c)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (o.intFundamentalClass hn)) := by
  -- The two changes of chain coefficients `ULift ℤ ≅ ℤ` are mutually inverse.
  have hid : uliftIntIso.hom ≫ integralCoeffIso.inv = 𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ)) := by
    ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    rw [uliftIntIso_hom_apply, integralCoeffIso_inv_apply]
  have h := congrArg (fun φ ↦ (φ.app (TopCat.of X)).hom (o.mapFundamentalClass hn f))
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map_comp uliftIntIso.hom integralCoeffIso.inv)
  simp only [hid, CategoryTheory.Functor.map_id, NatTrans.id_app, ModuleCat.hom_id,
    LinearMap.id_apply, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [TopCat.singularKronecker_integralCohomologyEquiv, ModuleCat.hom_comp, LinearMap.comp_apply,
    evalFundamentalClass_apply]
  exact congrArg _ (h.trans (congrArg _ (o.map_uliftIntIso_mapFundamentalClass hn f)))

/-- **The cup pairing with unit coefficients**: through `TopCat.integralCohomologyEquiv`, the cup
pairing `⟨x ⌣ y, f_*[N]⟩` is the cup pairing `TopCat.singularCupPairing` against the integral
fundamental class `f_*[N]_ℤ`. -/
theorem cupPairing_apply_eq_singularCupPairing (f : C(N, X)) (k : ℕ) (h : k + k = n)
    (x y : (TopCat.of X).integralCohomology k) :
    o.cupPairing hn f k h x y =
      (TopCat.of X).singularCupPairing ℤ h
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (o.intFundamentalClass hn))
        ((TopCat.of X).integralCohomologyEquiv k x)
        ((TopCat.of X).integralCohomologyEquiv k y) := by
  rw [cupPairing_apply, evalFundamentalClass_eq_singularKronecker_integralCohomologyEquiv,
    TopCat.integralCohomologyEquiv_integralCup, TopCat.singularCupPairing_apply]

/- Cohomology and homology with unit coefficients are taken with the `ℤ`-linear structure
`ModuleCat.instLinear` of a category of modules, as in `TopCat.singularCupPairing`. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **The cup pairing of `(ℝ / pℤ) × Y` is even.** For a compact oriented four-manifold
`f : N → (ℝ / pℤ) × Y` with `f_*[N]_ℤ = [ℝ / pℤ] × y` for a class `y ∈ H₃(Y; ℤ)`, every class
`x ∈ H²((ℝ / pℤ) × Y; ℤ)` has even square `⟨x ⌣ x, f_*[N]⟩`. -/
theorem even_cupPairing_self_addCircleProd (o : HomologicalOrientation N E 4)
    (hn : Module.finrank ℝ E = 4) {p : ℝ} [Fact (0 < p)] {Y : TopCat.{0}}
    (f : C(N, ((TopCat.of (AddCircle p) ⊗ Y : TopCat.{0}) : Type)))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hf : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hn) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) Y 1 3 4 rfl
        (AddCircle.fundamentalClass p) y)
    (x : (TopCat.of (AddCircle p) ⊗ Y).integralCohomology 2) :
    Even (o.cupPairing hn f 2 rfl x x) := by
  rw [cupPairing_apply_eq_singularCupPairing,
    hf.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)]
  exact TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross _ _

/-- The cup pairing is symmetric in even degree, since `y ⌣ x = (-1)^(k k) x ⌣ y`. -/
theorem isSymm_cupPairing (f : C(N, X)) {k : ℕ} (hk : Even k) (h : k + k = n) :
    (o.cupPairing hn f k h).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  rw [cupPairing_apply, cupPairing_apply, (TopCat.of X).integralCup_gradedComm h h x y,
    (hk.mul_right k).neg_one_pow, one_zsmul]

/-- **The cup square of a product with an odd factor pairs to zero**: if `a` has odd degree, then
`⟨(a ⌣ c) ⌣ (a ⌣ c), f_*[N]⟩ = 0`. -/
theorem cupPairing_integralCup_self_eq_zero (f : C(N, X)) {p q k : ℕ} (hp : Odd p)
    (hk : p + q = k) (h : k + k = n) (a : (TopCat.of X).integralCohomology p)
    (c : (TopCat.of X).integralCohomology q) :
    o.cupPairing hn f k h ((TopCat.of X).integralCup p q k hk a c)
      ((TopCat.of X).integralCup p q k hk a c) = 0 := by
  have h2 := congrArg (o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f)
    ((TopCat.of X).integralCup_integralCup_add_self_eq_zero_of_odd hp hk h a c)
  rw [map_add, map_zero] at h2
  -- `ℤ` is torsion free, so an integer `y` with `y + y = 0` vanishes.
  have hy (y : ℤ) (hy : y + y = 0) : y = 0 := by omega
  exact hy _ h2

/-- **Characteristic classes pair evenly with products having an odd factor**: if `w` is
characteristic for the cup pairing and `a` has odd degree, then `⟨w ⌣ (a ⌣ c), f_*[N]⟩` is even.
For the first Chern class `l` of a `Spinᶜ` structure on a closed oriented four-manifold and
degree-one classes `a`, `c`, this is the evenness of `⟨l ⌣ a ⌣ c, [X]⟩`. -/
theorem two_dvd_cupPairing_integralCup (f : C(N, X)) {p q k : ℕ} (hp : Odd p)
    (hk : p + q = k) (h : k + k = n) {w : (TopCat.of X).integralCohomology k}
    (hw : (o.cupPairing hn f k h).IsCharacteristic w) (a : (TopCat.of X).integralCohomology p)
    (c : (TopCat.of X).integralCohomology q) :
    2 ∣ o.cupPairing hn f k h w ((TopCat.of X).integralCup p q k hk a c) := by
  simpa [o.cupPairing_integralCup_self_eq_zero hn f hp hk h a c] using
    LinearMap.BilinForm.isCharacteristic_iff.1 hw ((TopCat.of X).integralCup p q k hk a c)

end HomologicalOrientation

end TauCeti
