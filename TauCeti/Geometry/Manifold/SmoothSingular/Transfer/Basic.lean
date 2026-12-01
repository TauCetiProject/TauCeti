/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Homotopy

import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Manifold.SmoothSingular.ChainMap

/-!
# Transfer of smooth singular chain homotopy equivalences

Let `M` and `N` be manifolds (possibly with boundary or corners) and let `j : N → M` and
`r : M → N` be smooth maps. Given a smooth-chain homotopy `r_* ≫ j_* ~ id` and a topological
homotopy `j ∘ r ~ id_M`, any chain homotopy equivalence `eN` from the smooth singular chains of `N`
to the continuous singular chains of `N` whose forward map is the subcomplex inclusion transfers to
a chain homotopy equivalence on `M` with forward map the subcomplex inclusion and inverse
`r_* ≫ eN.inv ≫ j_*` (`ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract`).

When `j ∘ r` is joined to `id_M` by a jointly smooth map `Φ : ℝ × M → M` with `Φ (0, x) = j (r x)`
and `Φ (1, x) = x`, the smooth prism operator (`ContMDiff.smoothSingularChainHomotopyOfRealProd`)
and the topological prism of `TauCeti.homotopyOfRealProd` supply both homotopy witnesses, yielding
`ContMDiff.smoothSingularChainHomotopyEquivOfRetract`. Subtracting the stationary prism ensures
that on the identity retract (`j = id`, `r = id`) both transferred inverse homotopies agree
componentwise with `eN` once the input homotopies are trivial (`∀ p q, hsm.hom p q = 0` and
`∀ q, htop q = q.2` for `smoothSingularChainHomotopyEquivOfHomotopyRetract`, or the stationary
homotopy `Φ (t, x) = x` for `smoothSingularChainHomotopyEquivOfRetract`). No homotopy between
`r ∘ j` and `id_N` is used: `N` need only dominate `M`, as happens when `N` is the boundaryless
interior of a manifold with boundary or corners deformed inward along an inward semiflow.

The chain transfer itself, together with uniqueness and naturality of homotopy inverses up to
chain homotopy, requires only a preadditive coefficient category with coproducts
(`[Preadditive C]`, `[HasCoproducts.{u} C]`): any two homotopy inverses of the same chain map
are chain homotopic (`HomotopyEquiv.homotopyInv`), and the homotopy inverse is natural up to chain
homotopy (`HomotopyEquiv.invNaturality`, combined with
`TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι`), so the transferred homotopy inverse is
independent up to chain homotopy of the auxiliary manifold `N`, the maps `j` and `r`, the
homotopies, and the inverse `eN.inv`. In degrees `n` where the relevant complexes have homology
(`HasHomology n`, for instance under `[CategoryWithHomology C]`), any two homotopy inverses of the
same chain map induce the same homology isomorphism (`HomotopyEquiv.toHomologyIso_eq_of_homotopy`),
and the resulting homology isomorphism is natural with respect to smooth maps
(`HomotopyEquiv.homologyMap_comp_toHomologyIso_inv` and
`TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι`).

When the coefficient category is `k`-linear (`[Linear k C]`), dual cochain transfer for
`Hom(-, Y)` is obtained by applying `HomotopyEquiv.linearYonedaFunctorMap`. Concrete
inward-domination transfer on the closed half-line `[0, ∞)` is in
`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.HalfLine`, and the obstruction showing that
without `j ∘ r ~ id_M` the transferred-inverse formula `r_* ≫ s ≫ j_*` can fail is in
`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction` (with the circle counterexample in
`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Circle`).

## Main definitions and results

* `ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract`: core transfer of a
  smooth-to-singular chain homotopy equivalence from `N` to `M` along `j : N → M` and `r : M → N`
  from independent smooth-chain and topological domination homotopies.
* `ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyHomInvId_hom`,
  `ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyInvHomId_hom`: component
  equations for both inverse homotopies of `smoothSingularChainHomotopyEquivOfHomotopyRetract`.
* `ContMDiff.smoothSingularChainHomotopyEquivOfRetract`: specialization when the domination homotopy
  is given by a jointly smooth map `Φ : ℝ × M → M` from `j ∘ r` to `id_M`.
* `ContMDiff.smoothSingularChainHomotopyEquivOfRetract_homotopyHomInvId_hom`,
  `ContMDiff.smoothSingularChainHomotopyEquivOfRetract_homotopyInvHomId_hom`: component
  equations for both inverse homotopies of `smoothSingularChainHomotopyEquivOfRetract`.
* `ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyHomInvId_hom`,
  `ContMDiff.smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyInvHomId_hom`: on the
  identity retract, both transferred inverse homotopies reduce componentwise to those of `eN` under
  `∀ p q, hsm.hom p q = 0` and `∀ q, htop q = q.2`, respectively.
* `ContMDiff.smoothSingularChainHomotopyEquivOfRetract_id_homotopyHomInvId_hom`,
  `ContMDiff.smoothSingularChainHomotopyEquivOfRetract_id_homotopyInvHomId_hom`: on the identity
  retract with the stationary homotopy `Φ (t, x) = x`, both transferred inverse homotopies reduce
  componentwise to those of `eN`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 9, Theorems 9.24–9.26 (inward
  flowouts and homotopy equivalence with the interior), and Chapter 18, Theorem 18.7 (smooth
  singular homology).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Simplicial Topology
open scoped Manifold ContDiff

universe u

section Retract

open TauCeti

namespace ContMDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]

/-- **Core transfer of smooth-chain homotopy equivalences along a domination.** Given smooth maps
`j : N → M` and `r : M → N`, a smooth-chain homotopy `hsm : r_* ≫ j_* ~ 𝟙`, and a topological
homotopy `htop : j ∘ r ~ 𝟙`, any chain homotopy equivalence `eN` from smooth to continuous singular
chains on `N` whose forward map is the subcomplex inclusion transfers to `M` with forward map the
subcomplex inclusion and inverse `r_* ≫ eN.inv ≫ j_*`. The topological prism witness is normalized
by subtracting the stationary prism so that on the identity retract a pointwise stationary `htop`
(`∀ q, htop q = q.2`) recovers `eN.homotopyInvHomId` componentwise, while vanishing components
`∀ p q, hsm.hom p q = 0` recover `eN.homotopyHomInvId` componentwise. -/
def smoothSingularChainHomotopyEquivOfHomotopyRetract {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  eN.ofHomotopyRetract (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    hsm
    ((Homotopy.ofEq (by rw [← Functor.map_comp, ← Functor.map_comp])).trans
      (((htop.toSSet.chainComplexMap R).trans
        ((TopCat.Homotopy.toSSet (TopCat.Homotopy.refl (𝟙 (TopCat.of M)))).chainComplexMap
          R).symm).trans
        (Homotopy.ofEq (by
          rw [TopCat.toSSet.map_id]
          exact ((SSet.chainComplexFunctor C).obj R).map_id _))))
    (.ofEq (by rw [heN, chainComplexMap_smoothSingularSubcomplexMap_ι hj R]))
    (.ofEq (by rw [heN, (chainComplexMap_smoothSingularSubcomplexMap_ι hr R).symm]))

/-- The forward map of `smoothSingularChainHomotopyEquivOfHomotopyRetract` is the inclusion of
smooth singular chains into continuous singular chains on `M`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R :=
  HomotopyEquiv.ofHomotopyRetract_hom _ _ _ _ _ _

/-- The homotopy inverse of `smoothSingularChainHomotopyEquivOfHomotopyRetract` pushes continuous
singular chains of `M` forward by `r`, applies `eN.inv` on `N`, and pushes smooth singular chains
of `N` forward by `j`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_inv {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).inv =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R ≫
        eN.inv ≫ SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R :=
  HomotopyEquiv.ofHomotopyRetract_inv _ _ _ _ _ _

/-- Components of the `hom ≫ inv ~ 𝟙` homotopy of
`smoothSingularChainHomotopyEquivOfHomotopyRetract`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyHomInvId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyHomInvId.hom
        p q =
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R).f p ≫
          eN.homotopyHomInvId.hom p q ≫
          (SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R).f q +
        hsm.hom p q := by
  simp [smoothSingularChainHomotopyEquivOfHomotopyRetract]

/-- Components of the `inv ≫ hom ~ 𝟙` homotopy of
`smoothSingularChainHomotopyEquivOfHomotopyRetract`, including the subtracted stationary
topological prism. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_homotopyInvHomId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyInvHomId.hom
        p q =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R).f p ≫
          eN.homotopyInvHomId.hom p q ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨j, hj.continuous⟩)) R).f q +
        ((htop.toSSet.chainComplexMap R).hom p q -
          ((TopCat.Homotopy.toSSet (TopCat.Homotopy.refl (𝟙 (TopCat.of M)))).chainComplexMap
            R).hom p q) := by
  simp [smoothSingularChainHomotopyEquivOfHomotopyRetract, sub_eq_add_neg]

/-- On the identity retract (`j = id`, `r = id`), if `hsm` has zero homotopy components, the
`hom ≫ inv ~ 𝟙` homotopy of `smoothSingularChainHomotopyEquivOfHomotopyRetract` agrees
componentwise with `eN.homotopyHomInvId`. -/
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyHomInvId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M)) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap id hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap id hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨id, hr.continuous⟩ ≫ TopCat.ofHom ⟨id, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hhsm : ∀ p q, hsm.hom p q = 0) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyHomInvId.hom
        p q =
      eN.homotopyHomInvId.hom p q := by
  simp [smoothSingularSubcomplexMap_id, hhsm]

/-- On the identity retract (`j = id`, `r = id`), if `htop` is pointwise stationary
(`htop q = q.2`), the `inv ≫ hom ~ 𝟙` homotopy of
`smoothSingularChainHomotopyEquivOfHomotopyRetract` agrees componentwise with
`eN.homotopyInvHomId`. -/
theorem smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyInvHomId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M)) (R : C)
    (hsm : Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap id hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap id hj) R) (𝟙 _))
    (htop : TopCat.Homotopy
      (TopCat.ofHom ⟨id, hr.continuous⟩ ≫ TopCat.ofHom ⟨id, hj.continuous⟩) (𝟙 (TopCat.of M)))
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hhtop : ∀ q, htop q = q.2) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R hsm htop eN heN).homotopyInvHomId.hom
        p q =
      eN.homotopyInvHomId.hom p q := by
  have hr_id : TopCat.ofHom ⟨id, hr.continuous⟩ = 𝟙 (TopCat.of M) := rfl
  have hid : TopCat.ofHom ⟨id, hr.continuous⟩ ≫ TopCat.ofHom ⟨id, hj.continuous⟩ =
      𝟙 (TopCat.of M) :=
    Category.id_comp _
  have hhom := TopCat.Homotopy.toSSet_chainComplexMap_hom_eq R hid rfl htop
    (TopCat.Homotopy.refl (𝟙 (TopCat.of M))) hhtop
  simp [hr_id, hhom]

private def homotopySmoothDomination {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C) :
    Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R) (𝟙 _) :=
  let hsm₀ :=
    (contMDiff_snd (I := 𝓘(ℝ)) (J := I) (M := ℝ) (N := M)).smoothSingularChainHomotopyOfRealProd
      (f := id) (g := id) (fun _ ↦ rfl) (fun _ ↦ rfl) R
  (Homotopy.ofEq (by
    rw [← Functor.map_comp, ← smoothSingularSubcomplexMap_comp hj hr])).trans
    (((hΦ.smoothSingularChainHomotopyOfRealProd (f := j ∘ r) (g := id) hΦ₀ hΦ₁ R).trans
      hsm₀.symm).trans
      (Homotopy.ofEq (by simp [smoothSingularSubcomplexMap_id])))

private theorem homotopySmoothDomination_hom_eq_zero
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = x) (hΦ₁ : ∀ x, Φ (1, x) = x)
    (hΦ_stat : ∀ t x, Φ (t, x) = x) (R : C) (p q : ℕ) :
    (homotopySmoothDomination hj hr hΦ hΦ₀ hΦ₁ R).hom p q = 0 := by
  have hΦ_eq : Φ = Prod.snd := funext fun x ↦ hΦ_stat x.1 x.2
  subst hΦ_eq
  simp [homotopySmoothDomination]

/-- **Transfer of smooth-chain homotopy equivalences along a smooth domination.** Given smooth maps
`j : N → M` and `r : M → N` and a smooth homotopy `Φ : ℝ × M → M` from `j ∘ r` to `id_M`, any
chain homotopy equivalence `eN` from the smooth singular chains of `N` to the continuous singular
chains of `N` whose forward map is the subcomplex inclusion transfers to a chain homotopy
equivalence on `M` with forward map the subcomplex inclusion and inverse `r_* ≫ eN.inv ≫ j_*`.
No homotopy between `r ∘ j` and `id_N` is required. -/
def smoothSingularChainHomotopyEquivOfRetract {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  hj.smoothSingularChainHomotopyEquivOfHomotopyRetract hr R
    (homotopySmoothDomination hj hr hΦ hΦ₀ hΦ₁ R)
    (homotopyOfRealProd hΦ.continuous hΦ₀ hΦ₁)
    eN heN

/-- The forward map of `smoothSingularChainHomotopyEquivOfRetract` is the inclusion of smooth
singular chains into continuous singular chains on `M`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_hom {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_hom hj hr R _ _ eN heN

/-- The homotopy inverse of `smoothSingularChainHomotopyEquivOfRetract` pushes continuous singular
chains of `M` forward by `r`, applies `eN.inv` on `N`, and pushes smooth singular chains of `N`
forward by `j`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_inv {j : N → M} (hj : ContMDiff J I ∞ j)
    {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).inv =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R ≫
        eN.inv ≫ SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_inv hj hr R _ _ eN heN

/-- Components of the `hom ≫ inv ~ 𝟙` homotopy of `smoothSingularChainHomotopyEquivOfRetract`,
including the subtracted stationary smooth prism. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_homotopyHomInvId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyHomInvId.hom p q =
      (SSet.chainComplexMap (smoothSingularSubcomplexMap r hr) R).f p ≫
          eN.homotopyHomInvId.hom p q ≫
          (SSet.chainComplexMap (smoothSingularSubcomplexMap j hj) R).f q +
        ((hΦ.smoothSingularChainHomotopyOfRealProd (f := j ∘ r) (g := id) hΦ₀ hΦ₁ R).hom p q -
          ((contMDiff_snd (I := 𝓘(ℝ)) (J := I) (M := ℝ)
            (N := M)).smoothSingularChainHomotopyOfRealProd
              (f := id) (g := id) (fun _ ↦ rfl) (fun _ ↦ rfl) R).hom p q) := by
  simp [smoothSingularChainHomotopyEquivOfRetract, homotopySmoothDomination, sub_eq_add_neg]

/-- Components of the `inv ≫ hom ~ 𝟙` homotopy of `smoothSingularChainHomotopyEquivOfRetract`,
including the subtracted stationary topological prism. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfRetract_homotopyInvHomId_hom {j : N → M}
    (hj : ContMDiff J I ∞ j) {r : M → N} (hr : ContMDiff I J ∞ r) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = j (r x)) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex J N : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyInvHomId.hom p q =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨r, hr.continuous⟩)) R).f p ≫
          eN.homotopyInvHomId.hom p q ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨j, hj.continuous⟩)) R).f q +
        (((TopCat.Homotopy.toSSet
            (homotopyOfRealProd
              (f := TopCat.Hom.hom
                (TopCat.ofHom ⟨r, hr.continuous⟩ ≫ TopCat.ofHom ⟨j, hj.continuous⟩))
              (g := TopCat.Hom.hom (𝟙 (TopCat.of M))) hΦ.continuous hΦ₀ hΦ₁)).chainComplexMap
            R).hom p q -
          ((TopCat.Homotopy.toSSet (TopCat.Homotopy.refl (𝟙 (TopCat.of M)))).chainComplexMap
            R).hom p q) := by
  simp [smoothSingularChainHomotopyEquivOfRetract, sub_eq_add_neg]

/-- On the identity retract (`j = id`, `r = id`) with the stationary homotopy `Φ (t, x) = x`, the
`hom ≫ inv ~ 𝟙` homotopy of `smoothSingularChainHomotopyEquivOfRetract` agrees componentwise with
`eN.homotopyHomInvId`. -/
theorem smoothSingularChainHomotopyEquivOfRetract_id_homotopyHomInvId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = x) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hΦ_stat : ∀ t x, Φ (t, x) = x) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyHomInvId.hom p q =
      eN.homotopyHomInvId.hom p q :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyHomInvId_hom hj hr R _ _ eN heN
    (homotopySmoothDomination_hom_eq_zero hj hr hΦ hΦ₀ hΦ₁ hΦ_stat R) p q

/-- On the identity retract (`j = id`, `r = id`) with the stationary homotopy `Φ (t, x) = x`, the
`inv ≫ hom ~ 𝟙` homotopy of `smoothSingularChainHomotopyEquivOfRetract` agrees componentwise with
`eN.homotopyInvHomId`. -/
theorem smoothSingularChainHomotopyEquivOfRetract_id_homotopyInvHomId_hom
    (hj : ContMDiff I I ∞ (id : M → M)) (hr : ContMDiff I I ∞ (id : M → M))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    (hΦ₀ : ∀ x, Φ (0, x) = x) (hΦ₁ : ∀ x, Φ (1, x) = x) (R : C)
    (eN : HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R))
    (heN : eN.hom = SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (hΦ_stat : ∀ t x, Φ (t, x) = x) (p q : ℕ) :
    (hj.smoothSingularChainHomotopyEquivOfRetract hr hΦ hΦ₀ hΦ₁ R eN heN).homotopyInvHomId.hom p q =
      eN.homotopyInvHomId.hom p q :=
  smoothSingularChainHomotopyEquivOfHomotopyRetract_id_homotopyInvHomId_hom hj hr R _ _ eN heN
    (fun q ↦ (homotopyOfRealProd_apply hΦ.continuous hΦ₀ hΦ₁ q).trans (hΦ_stat q.1 q.2)) p q

end ContMDiff

end Retract
