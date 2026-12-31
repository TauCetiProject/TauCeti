/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Homology.ShortComplex.Limit

/-!
# The Milnor sequence of a tower of complexes of modules

A *tower of complexes* is a functor `C : ℕᵒᵖ ⥤ HomologicalComplex (ModuleCat R) c`, a sequence of
complexes `C₀ ← C₁ ← C₂ ← ⋯` of `R`-modules of an arbitrary shape `c`. In each degree `i` its terms
form a tower of modules `C.term i`, and the differentials form morphisms of towers. Applying
`ModuleTower.lim` degreewise gives the *limit complex* `C.limComplex`, which with its projections is
a limit of `C` (`ComplexTower.isLimitLimComplexCone`), and applying `ModuleTower.Product` gives the
*product complex* `C.productComplex`. The shift maps `δ(x)ₙ = xₙ - φₙ(xₙ₊₁)` form a chain map of the
product complex whose kernel is the limit complex. When the shift is surjective in every degree,
equivalently `lim¹` of every tower of terms vanishes (for instance when every transition map
`Cₙ₊₁ → Cₙ` is surjective, `ModuleTower.shift_surjective`, or every tower of terms is
Mittag-Leffler, `ModuleTower.shift_surjective_of_isMittagLeffler`),

`0 → lim C → ∏ₙ Cₙ → ∏ₙ Cₙ → 0`

is a short exact sequence of complexes (`ComplexTower.shortComplex_shortExact`). Products of
modules are exact, so the homology of the product complex is the product of the homologies
(`ComplexTower.productHomologyEquiv`), and the shift acts on it as the shift of the tower of
homology modules `C.homology i`. For a tower whose shift is surjective in every degree, the long
exact homology sequence then splits into the **Milnor sequences**: for every pair of degrees
`i, j` with `c.Rel i j`,

`0 → lim¹ Hᵢ(Cₙ) → Hⱼ(lim C) → lim Hⱼ(Cₙ) → 0`

is exact (`ComplexTower.limOneToHomology_injective`,
`ComplexTower.exact_limOneToHomology_homologyToLim`, `ComplexTower.homologyToLim_surjective`).
The map `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is induced by the projections `lim C → Cₙ`, and the map
`lim¹ Hᵢ(Cₙ) → Hⱼ(lim C)` is induced by the connecting map of the short exact sequence above.

For cochain complexes indexed by `ℤ` and `i = k - 1`, `j = k`, this is the cochain sequence
`0 → lim¹ H^(k-1)(Cₙ) → H^k(lim C) → lim H^k(Cₙ) → 0`; for chain complexes indexed by `ℕ` and
`i = j + 1`, it is the chain sequence `0 → lim¹ H_(j+1)(Cₙ) → H_j(lim C) → lim H_j(Cₙ) → 0`.
When, in addition to the degreewise surjectivity of the shift, `lim¹ Hᵢ(Cₙ)` vanishes, for
instance when the tower of homology modules is Mittag-Leffler
(`ModuleTower.subsingleton_limOne_of_isMittagLeffler`), the map `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is
therefore bijective (`ComplexTower.homologyToLim_bijective`). If no differential reaches degree
`j`, the map `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is injective with no `lim¹` hypothesis
(`ComplexTower.homologyToLim_injective_of_forall_not_rel`).

The same sequences hold for the point of any limit cone `s` over the tower, with the map
`Hⱼ(s.pt) → lim Hⱼ(Cₙ)` induced by its legs (`ComplexTower.coneHomologyToLim`,
`ComplexTower.limOneToConeHomology`, `ComplexTower.exact_limOneToConeHomology_coneHomologyToLim`).

Consequently, if a cone over a tower whose shift is surjective in every degree has legs that, in
each degree, induce isomorphisms on homology for arbitrarily large `n`, then the induced map into
any limit of the tower is a quasi-isomorphism (`ComplexTower.quasiIso_lift`): the towers of homology
modules receive cofinally surjective morphisms from constant towers, so the `lim¹` terms of the
Milnor sequences vanish.

## Main declarations

* `TauCeti.ComplexTower`: towers of complexes of `R`-modules of shape `c`.
* `TauCeti.ComplexTower.limComplex`, `TauCeti.ComplexTower.isLimitLimComplexCone`: the limit
  complex, a limit of the tower.
* `TauCeti.ComplexTower.productComplex`, `TauCeti.ComplexTower.productComplexShift`: the product
  complex and the shift chain map.
* `TauCeti.ComplexTower.shortComplex_shortExact`: `0 → lim C → ∏ₙ Cₙ → ∏ₙ Cₙ → 0` is short
  exact for towers whose shift is surjective in every degree.
* `TauCeti.ComplexTower.productHomologyEquiv`: the homology of the product complex is the product
  of the homologies, compatibly with the shifts.
* `TauCeti.ComplexTower.homologyToLim`, `TauCeti.ComplexTower.limOneToHomology`: the two maps of
  the Milnor sequence.
* `TauCeti.ComplexTower.limOneToHomology_injective`,
  `TauCeti.ComplexTower.exact_limOneToHomology_homologyToLim`,
  `TauCeti.ComplexTower.homologyToLim_surjective`: exactness of the Milnor sequence for towers
  whose shift is surjective in every degree.
* `TauCeti.ComplexTower.homologyToLim_bijective`: `Hⱼ(lim C) ≅ lim Hⱼ(Cₙ)` when, in addition,
  `lim¹ Hᵢ(Cₙ)` vanishes.
* `TauCeti.ComplexTower.coneHomologyToLim`, `TauCeti.ComplexTower.limOneToConeHomology`: the maps
  of the Milnor sequence for the point of a limit cone over the tower.
* `TauCeti.ComplexTower.quasiIsoAt_π_app_of_subsingleton_limOne`,
  `TauCeti.ComplexTower.quasiIsoAt_π_app_of_epi`: the projection from a limit of the tower to `Cₙ`
  is an isomorphism on degree-`j` homology if the transitions from `n` on are, and if `lim¹` of the
  homology in the degrees preceding `j` vanishes, for instance because the transitions are
  eventually epimorphisms there.
* `TauCeti.ComplexTower.quasiIsoAt_lift_of_subsingleton_limOne`,
  `TauCeti.ComplexTower.quasiIso_lift`: a cone whose legs are, in each degree, isomorphisms on
  homology at arbitrarily large indices induces a quasi-isomorphism into any limit of the tower.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
* C. A. Weibel, *An introduction to homological algebra*, Theorem 3.5.8.
* [Stacks: More on Algebra, Lemma 15.88.10, Tag 07KY](https://stacks.math.columbia.edu/tag/07KY)
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits Opposite

universe v u w

/-- A tower of complexes of `R`-modules of shape `c`: a functor `ℕᵒᵖ ⥤ HomologicalComplex`, given by
complexes `Cₙ` and chain maps `Cₙ₊₁ → Cₙ`. -/
abbrev ComplexTower (R : Type u) [Ring R] {ι : Type w} (c : ComplexShape ι) :=
  ℕᵒᵖ ⥤ HomologicalComplex (ModuleCat.{v} R) c

namespace ComplexTower

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι} (C : ComplexTower.{v} R c)

section Complexes

/-- The tower of degree-`i` terms of a tower of complexes. -/
abbrev term (i : ι) : ModuleTower.{v} R :=
  C ⋙ HomologicalComplex.eval _ c i

/-- The tower of degree-`i` homology modules of a tower of complexes. -/
abbrev homology (i : ι) : ModuleTower.{v} R :=
  C ⋙ HomologicalComplex.homologyFunctor _ c i

/-- The differentials `Cₙ^i → Cₙ^j` of a tower of complexes, as a morphism of towers. -/
def dTower (i j : ι) : C.term i ⟶ C.term j :=
  Functor.whiskerLeft C (HomologicalComplex.dNatTrans _ c i j)

/-- The component of `dTower i j` at level `n` is the differential `d i j` of the `n`-th complex. -/
@[simp]
theorem dTower_app (i j : ι) (n : ℕᵒᵖ) : (C.dTower i j).app n = (C.obj n).d i j :=
  (rfl)

/-- Consecutive differentials of a tower of complexes compose to zero. -/
theorem dTower_comp_dTower (i j k : ι) : C.dTower i j ≫ C.dTower j k = 0 := by
  ext n : 2
  simp

/-- The differential between degrees not related by the complex shape vanishes. -/
theorem dTower_eq_zero {i j : ι} (h : ¬c.Rel i j) : C.dTower i j = 0 := by
  ext n : 2
  simp [(C.obj n).shape i j h]

/-- The transition maps of the tower of homology modules are the maps induced on homology by the
transition chain maps of the tower. -/
theorem homology_transition (i : ι) (n : ℕ) :
    (C.homology i).transition n =
      (HomologicalComplex.homologyMap (C.map (homOfLE (Nat.le_succ n)).op) i).hom := by
  rw [ModuleTower.transition_def]
  -- The homology functor sends `C.map` to `homologyMap`, by definition of the composite functor.
  rfl

/-- The limit complex of a tower of complexes: in degree `i`, the limit of the tower of degree-`i`
terms, with the differential induced by the differentials of the tower. -/
@[expose]
def limComplex : HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (C.term i).lim
  d i j := ModuleCat.ofHom (ModuleTower.limMap (C.dTower i j))
  shape i j h := by
    rw [C.dTower_eq_zero h, ModuleTower.limMap_zero, ModuleCat.ofHom_zero]
  d_comp_d' i j k _ _ := by
    rw [← ModuleCat.ofHom_comp, ← ModuleTower.limMap_comp, dTower_comp_dTower,
      ModuleTower.limMap_zero, ModuleCat.ofHom_zero]

/-- The degree-`i` term of the limit complex is the limit of the degree-`i` terms. -/
@[simp]
theorem limComplex_X (i : ι) : C.limComplex.X i = ModuleCat.of R (C.term i).lim :=
  (rfl)

/-- The differential of the limit complex is the map induced on limits by the differentials of the
tower. -/
-- Not `@[simp]`: the right-hand side lives on `(C.term i).lim`, which agrees with the carrier of
-- `C.limComplex.X i` only after unfolding `limComplex`, so the tower simp set cannot fire after
-- rewriting; use `limComplex_d_hom_apply` instead.
theorem limComplex_d_hom (i j : ι) :
    (C.limComplex.d i j).hom = ModuleTower.limMap (C.dTower i j) :=
  (rfl)

/-- The differential of the limit complex acts coordinatewise on the projections to the tower.
Not tagged `@[simp]`: `simp` rewrites the codomain of `limπ` to `(C.obj (op n)).X j`, so the
left-hand side is not in simp normal form. -/
theorem limComplex_d_hom_apply (i j : ι) (x : C.limComplex.X i) (n : ℕ) :
    (C.term j).limπ n ((C.limComplex.d i j).hom x) =
      (C.obj (op n)).d i j ((C.term i).limπ n x) :=
  LinearMap.congr_fun (ModuleTower.limπ_comp_limMap (C.dTower i j) n) x

/-- The product complex of a tower of complexes: in degree `i`, the product of the degree-`i`
terms, with the product of the differentials. -/
@[expose]
def productComplex : HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (C.term i).Product
  d i j := ModuleCat.ofHom (ModuleTower.productMap (C.dTower i j))
  shape i j h := by
    rw [C.dTower_eq_zero h, ModuleTower.productMap_zero, ModuleCat.ofHom_zero]
  d_comp_d' i j k _ _ := by
    rw [← ModuleCat.ofHom_comp, ← ModuleTower.productMap_comp, dTower_comp_dTower,
      ModuleTower.productMap_zero, ModuleCat.ofHom_zero]

/-- The degree-`i` term of the product complex is the product of the degree-`i` terms. -/
@[simp]
theorem productComplex_X (i : ι) : C.productComplex.X i = ModuleCat.of R (C.term i).Product :=
  (rfl)

/-- The differential of the product complex is the map induced on products by the differentials of
the tower. -/
-- Not `@[simp]`: the right-hand side lives on `(C.term i).Product`, which agrees with the carrier
-- of `C.productComplex.X i` only after unfolding `productComplex`, so the tower simp set cannot
-- fire after rewriting; use `productComplex_d_hom_apply` instead.
theorem productComplex_d_hom (i j : ι) :
    (C.productComplex.d i j).hom = ModuleTower.productMap (C.dTower i j) :=
  (rfl)

/-- The differential of the product complex acts coordinatewise. -/
@[simp]
theorem productComplex_d_hom_apply (i j : ι) (x : C.productComplex.X i) (n : ℕ) :
    (C.productComplex.d i j).hom x n = (C.obj (op n)).d i j (x n) :=
  ModuleTower.productMap_apply (C.dTower i j) x n

/-- The inclusion of the limit complex into the product complex. -/
def limComplexι : C.limComplex ⟶ C.productComplex where
  f i := ModuleCat.ofHom (C.term i).lim.subtype
  comm' i j _ := by
    ext x : 2
    exact (ModuleTower.coe_limMap_apply (C.dTower i j) x).symm

/-- The degree-`i` component of the inclusion of the limit complex into the product complex is the
subtype inclusion of the limit. -/
@[simp]
theorem limComplexι_f_hom (i : ι) : (C.limComplexι.f i).hom = (C.term i).lim.subtype :=
  (rfl)

/-- The shift maps `δ(x)ₙ = xₙ - φₙ(xₙ₊₁)` of the towers of terms, as a chain map of the product
complex. -/
def productComplexShift : C.productComplex ⟶ C.productComplex where
  f i := ModuleCat.ofHom (C.term i).shift
  comm' i j _ := by
    ext x : 2
    exact (ModuleTower.shift_natural_apply (C.dTower i j) x).symm

/-- The degree-`i` component of the shift map on the product complex is the shift map on the
degree-`i` product. -/
@[simp]
theorem productComplexShift_f_hom (i : ι) : (C.productComplexShift.f i).hom = (C.term i).shift :=
  (rfl)

/-- The projection of the product complex onto the complex `Cₙ`. -/
def productComplexπ (n : ℕ) : C.productComplex ⟶ C.obj (op n) where
  f i := ModuleCat.ofHom (LinearMap.proj n)
  comm' i j _ := by
    ext x : 2
    exact (ModuleTower.productMap_apply (C.dTower i j) x n).symm

/-- The degree-`i` component of the `n`-th projection of the product complex is the coordinate
projection `LinearMap.proj n`. -/
@[simp]
theorem productComplexπ_f_hom (n : ℕ) (i : ι) :
    ((C.productComplexπ n).f i).hom = LinearMap.proj n :=
  (rfl)

/-- The projection of the limit complex onto the complex `Cₙ`. -/
def limComplexπ (n : ℕ) : C.limComplex ⟶ C.obj (op n) where
  f i := ModuleCat.ofHom ((C.term i).limπ n)
  comm' i j _ := ModuleCat.hom_ext (ModuleTower.limπ_comp_limMap (C.dTower i j) n).symm

/-- The degree-`i` component of the `n`-th projection of the limit complex is the projection
`limπ n` of the degree-`i` limit. -/
@[simp]
theorem limComplexπ_f_hom (n : ℕ) (i : ι) :
    ((C.limComplexπ n).f i).hom = (C.term i).limπ n :=
  (rfl)

/-- The inclusion of the limit complex into the product complex followed by the `n`-th projection is
the `n`-th projection of the limit complex. -/
@[reassoc (attr := simp)]
theorem limComplexι_comp_productComplexπ (n : ℕ) :
    C.limComplexι ≫ C.productComplexπ n = C.limComplexπ n := by
  ext i : 2
  exact LinearMap.ext fun (x : (C.term i).lim) ↦ ((C.term i).limπ_apply n x).symm

/-- The shift followed by the projection to `Cₙ` is the difference of the projections to `Cₙ`
and to `Cₙ₊₁`, the latter followed by the transition `Cₙ₊₁ → Cₙ`. -/
theorem productComplexShift_comp_productComplexπ (n : ℕ) :
    C.productComplexShift ≫ C.productComplexπ n =
      C.productComplexπ n - C.productComplexπ (n + 1) ≫ C.map (homOfLE (Nat.le_succ n)).op := by
  ext i : 2
  simp only [HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply, ModuleCat.hom_comp,
    ModuleCat.hom_sub, productComplexShift_f_hom, productComplexπ_f_hom]
  refine LinearMap.ext fun (x : (C.term i).Product) ↦ ((C.term i).shift_apply x n).trans ?_
  rw [ModuleTower.transition_def]
  exact (LinearMap.sub_apply (LinearMap.proj n)
    (((C.map (homOfLE (Nat.le_succ n)).op).f i).hom ∘ₗ LinearMap.proj (n + 1)) x).symm

/-- The projections of the limit complex are compatible with the maps of the tower. -/
@[reassoc (attr := simp)]
theorem limComplexπ_comp_map {n k : ℕ} (f : op k ⟶ op n) :
    C.limComplexπ k ≫ C.map f = C.limComplexπ n := by
  ext i : 2
  exact (congrArg (· ∘ₗ (C.term i).limπ k) ((C.term i).map_hom_eq_transitionOfLE f)).trans
    ((C.term i).transitionOfLE_comp_limπ _)

/-- The limit complex, with its projections onto the complexes `Cₙ`, as a cone over the tower. -/
@[expose, implicit_reducible]
def limComplexCone : Cone C where
  pt := C.limComplex
  π := NatTrans.ofOpSequence (fun n ↦ C.limComplexπ n) fun n ↦ by
    simp

/-- The cone point of the limit cone is the limit complex. -/
@[simp]
theorem limComplexCone_pt : C.limComplexCone.pt = C.limComplex :=
  (rfl)

/-- The component of the limit cone at level `n` is the `n`-th projection of the limit complex. -/
@[simp]
theorem limComplexCone_π_app (n : ℕ) : C.limComplexCone.π.app (op n) = C.limComplexπ n :=
  (rfl)

/-- The limit complex, with its projections, is a limit of the tower of complexes. -/
def isLimitLimComplexCone : IsLimit C.limComplexCone :=
  HomologicalComplex.isLimitOfEval _ _ fun i ↦
    IsLimit.ofIsoLimit (C.term i).isLimitLimCone <| Cone.ext (Iso.refl _) fun ⟨n⟩ ↦
      ModuleCat.hom_ext ((C.term i).limCone_π_app n)

end Complexes

section ShortExact

/-- The sequence of complexes `lim C → ∏ₙ Cₙ → ∏ₙ Cₙ` formed by the inclusion and the shift. -/
@[expose, implicit_reducible, simps]
def shortComplex : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c) :=
  ShortComplex.mk C.limComplexι C.productComplexShift <| by
    ext i : 2
    exact (ModuleTower.exact_lim_subtype_shift (C.term i)).linearMap_comp_eq_zero

variable {C} (hC : ∀ i, Function.Surjective (C.term i).shift)

include hC in
/-- **The product-complex short exact sequence.** If the shift of a tower of complexes is
surjective in every degree, for instance if every transition map is surjective in every degree,
then `0 → lim C → ∏ₙ Cₙ → ∏ₙ Cₙ → 0`, formed by the inclusion and the shift, is a short exact
sequence of complexes. -/
theorem shortComplex_shortExact : C.shortComplex.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (ModuleTower.exact_lim_subtype_shift (C.term i))
      mono_f := (ModuleCat.mono_iff_injective _).2 (C.term i).lim.injective_subtype
      epi_g := (ModuleCat.epi_iff_surjective _).2 (hC i) }

end ShortExact

section ProductHomology

/-- The product complex, with its projections, is a product of the complexes `Cₙ`. -/
def isLimitProductComplexFan :
    IsLimit (Fan.mk C.productComplex C.productComplexπ : Fan fun n ↦ C.obj (op n)) :=
  HomologicalComplex.isLimitOfEval _ _ fun i ↦
    (isLimitMapConeFanMkEquiv _ _ _).symm <|
      IsLimit.ofIsoLimit (ModuleCat.productConeIsLimit fun n ↦ (C.obj (op n)).X i)
        (Cone.ext (Iso.refl _) fun _ ↦
          -- The two legs are the projection `LinearMap.proj n`, in the same carrier.
          (rfl))

/-- **Homology of the product complex.** The degree-`i` homology of the product complex is the
product of the degree-`i` homology modules of the complexes `Cₙ`, through the maps induced by the
projections; see `productHomologyEquiv_apply`. -/
def productHomologyEquiv (i : ι) :
    C.productComplex.homology i ≃ₗ[R] (C.homology i).Product :=
  (IsLimit.conePointUniqueUpToIso
    (isLimitFanMkObjOfIsLimit (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) c i) _ _
      C.isLimitProductComplexFan)
    (ModuleCat.productConeIsLimit fun n ↦ (C.obj (op n)).homology i)).toLinearEquiv

/-- The degree-`i` homology of the product complex maps to the product of the homologies,
componentwise by the maps induced by the projections. -/
@[simp]
theorem productHomologyEquiv_apply (i : ι) (x : C.productComplex.homology i) (n : ℕ) :
    C.productHomologyEquiv i x n = HomologicalComplex.homologyMap (C.productComplexπ n) i x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitFanMkObjOfIsLimit (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) c i) _ _
      C.isLimitProductComplexFan)
    (ModuleCat.productConeIsLimit fun n ↦ (C.obj (op n)).homology i) ⟨n⟩)) x

/-- On homology, the projections of the product complex intertwine the shift chain map with the
shift of the tower of homology modules. -/
theorem productHomologyEquiv_homologyMap_productComplexShift (i : ι)
    (x : C.productComplex.homology i) :
    C.productHomologyEquiv i (HomologicalComplex.homologyMap C.productComplexShift i x) =
      (C.homology i).shift (C.productHomologyEquiv i x) := by
  funext n
  have h : HomologicalComplex.homologyMap C.productComplexShift i ≫
      HomologicalComplex.homologyMap (C.productComplexπ n) i =
        HomologicalComplex.homologyMap (C.productComplexπ n) i -
          HomologicalComplex.homologyMap (C.productComplexπ (n + 1)) i ≫
            HomologicalComplex.homologyMap (C.map (homOfLE (Nat.le_succ n)).op) i := by
    rw [← HomologicalComplex.homologyMap_comp, productComplexShift_comp_productComplexπ,
      HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_comp]
  rw [productHomologyEquiv_apply, ModuleTower.shift_apply, productHomologyEquiv_apply,
    productHomologyEquiv_apply, homology_transition]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- On homology, the projections of the product complex restrict to those of the limit
complex. -/
theorem productHomologyEquiv_homologyMap_limComplexι (i : ι) (x : C.limComplex.homology i)
    (n : ℕ) :
    C.productHomologyEquiv i (HomologicalComplex.homologyMap C.limComplexι i x) n =
      HomologicalComplex.homologyMap (C.limComplexπ n) i x := by
  rw [productHomologyEquiv_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    limComplexι_comp_productComplexπ]

end ProductHomology

section Milnor

/-- The map `Hⱼ(lim C) → lim Hⱼ(Cₙ)` of the Milnor sequence, induced by the projections of the
limit complex onto the complexes `Cₙ`. -/
def homologyToLim (j : ι) : C.limComplex.homology j →ₗ[R] (C.homology j).lim :=
  (C.homology j).limLift (fun n ↦ (HomologicalComplex.homologyMap (C.limComplexπ n) j).hom)
    fun n ↦ by
      have h : HomologicalComplex.homologyMap (C.limComplexπ (n + 1)) j ≫
          HomologicalComplex.homologyMap (C.map (homOfLE (Nat.le_succ n)).op) j =
            HomologicalComplex.homologyMap (C.limComplexπ n) j := by
        rw [← HomologicalComplex.homologyMap_comp, limComplexπ_comp_map]
      rw [homology_transition]
      exact congrArg ModuleCat.Hom.hom h

/-- The `n`-th component of the image of a class in the homology of the limit complex is the class
induced by the `n`-th projection. -/
@[simp]
theorem coe_homologyToLim_apply (j : ι) (x : C.limComplex.homology j) (n : ℕ) :
    (C.homologyToLim j x : (C.homology j).Product) n =
      HomologicalComplex.homologyMap (C.limComplexπ n) j x :=
  ModuleTower.coe_limLift_apply (C.homology j) _ _ x n

/-- The map `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is the map induced by the inclusion into the product
complex, read in the product of the homologies. -/
theorem coe_homologyToLim (j : ι) (x : C.limComplex.homology j) :
    (C.homologyToLim j x : (C.homology j).Product) =
      C.productHomologyEquiv j (HomologicalComplex.homologyMap C.limComplexι j x) :=
  funext fun n ↦ (C.coe_homologyToLim_apply j x n).trans
    (C.productHomologyEquiv_homologyMap_limComplexι j x n).symm

/-- If no differential reaches degree `j`, then `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is injective: homology in
degree `j` is the module of cycles, and the cycles of the limit complex embed in the limit of the
cycles. -/
theorem homologyToLim_injective_of_forall_not_rel {j : ι} (hj : ∀ i, ¬c.Rel i j) :
    Function.Injective (C.homologyToLim j) := by
  -- No differential reaches degree `j`, so homology in degree `j` is the module of cycles.
  have hπ (K : HomologicalComplex (ModuleCat.{v} R) c) :
      Function.Bijective (K.homologyπ j) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (K.isIso_homologyπ _ j rfl (K.shape _ _ (hj _)))
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (hπ _).2 x
  -- The cycle `y` is killed by every projection, hence is zero in the limit.
  have hy (n : ℕ) : (C.limComplexπ n).f j (C.limComplex.iCycles j y) = 0 := by
    have h : (C.obj (op n)).homologyπ j (HomologicalComplex.cyclesMap (C.limComplexπ n) j y) =
        0 := by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
        ConcreteCategory.comp_apply, ← coe_homologyToLim_apply, hx, ZeroMemClass.coe_zero,
        Pi.zero_apply]
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.cyclesMap_i,
      ConcreteCategory.comp_apply, (injective_iff_map_eq_zero _).1 (hπ _).1 _ h, map_zero]
  have : C.limComplex.iCycles j y = 0 :=
    Subtype.ext (funext fun n ↦ (ModuleTower.limπ_apply _ n _).symm.trans (hy n))
  rw [(injective_iff_map_eq_zero _).1 ((ModuleCat.mono_iff_injective _).1 inferInstance) _ this,
    map_zero]

variable {C} (hC : ∀ i, Function.Surjective (C.term i).shift)

/-- The connecting map of the product-complex short exact sequence, as a linear map between the
homology of the product complex and of the limit complex. -/
private def connecting {i j : ι} (hij : c.Rel i j) :
    C.productComplex.homology i →ₗ[R] C.limComplex.homology j :=
  ((C.shortComplex_shortExact hC).δ i j hij).hom

private theorem connecting_homologyMap_productComplexShift {i j : ι} (hij : c.Rel i j)
    (y : C.productComplex.homology i) :
    connecting hC hij (HomologicalComplex.homologyMap C.productComplexShift i y) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((C.shortComplex_shortExact hC).comp_δ i j hij)) y

/-- Exactness of the homology sequence at the source of the connecting map. -/
private theorem exact_homologyMap_productComplexShift_connecting {i j : ι} (hij : c.Rel i j) :
    Function.Exact (HomologicalComplex.homologyMap C.productComplexShift i).hom
      (connecting hC hij) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((C.shortComplex_shortExact hC).homology_exact₃ i j hij)

/-- Exactness of the homology sequence at the homology of the limit complex. -/
private theorem exact_connecting_homologyMap_limComplexι {i j : ι} (hij : c.Rel i j) :
    Function.Exact (connecting hC hij) (HomologicalComplex.homologyMap C.limComplexι j).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((C.shortComplex_shortExact hC).homology_exact₁ i j hij)

include hC in
/-- Exactness of the homology sequence at the homology of the product complex. -/
private theorem exact_homologyMap_limComplexι_productComplexShift (j : ι) :
    Function.Exact (HomologicalComplex.homologyMap C.limComplexι j).hom
      (HomologicalComplex.homologyMap C.productComplexShift j).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((C.shortComplex_shortExact hC).homology_exact₂ j)

/-- The image of the shift of the tower of homology modules is killed by the connecting map. -/
private theorem range_shift_le_ker {i j : ι} (hij : c.Rel i j) :
    LinearMap.range (C.homology i).shift ≤
      LinearMap.ker (connecting hC hij ∘ₗ (C.productHomologyEquiv i).symm.toLinearMap) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := (C.productHomologyEquiv i).surjective x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← productHomologyEquiv_homologyMap_productComplexShift, LinearEquiv.symm_apply_apply]
  exact connecting_homologyMap_productComplexShift hC hij y

/-- The map `lim¹ Hᵢ(Cₙ) → Hⱼ(lim C)` of the Milnor sequence, for `c.Rel i j`: the connecting map
of the product-complex short exact sequence, read on the product of the homologies, descends to
the cokernel `lim¹` of the shift. -/
def limOneToHomology {i j : ι} (hij : c.Rel i j) :
    (C.homology i).limOne →ₗ[R] C.limComplex.homology j :=
  (LinearMap.range (C.homology i).shift).liftQ
    (connecting hC hij ∘ₗ (C.productHomologyEquiv i).symm.toLinearMap)
    (range_shift_le_ker hC hij)

/-- The class of a family of homology classes is sent to the connecting map of the corresponding
homology class of the product complex. -/
@[simp]
theorem limOneToHomology_mk {i j : ι} (hij : c.Rel i j) (x : (C.homology i).Product) :
    C.limOneToHomology hC hij (Submodule.Quotient.mk x) =
      (C.shortComplex_shortExact hC).δ i j hij ((C.productHomologyEquiv i).symm x) := by
  rw [limOneToHomology, Submodule.liftQ_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    connecting]

/-- **Exactness of the Milnor sequence at `lim¹`.** For a tower whose shift is surjective in
every degree, the map `lim¹ Hᵢ(Cₙ) → Hⱼ(lim C)` is injective. -/
theorem limOneToHomology_injective {i j : ι} (hij : c.Rel i j) :
    Function.Injective (C.limOneToHomology hC hij) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.mem_ker, limOneToHomology, Submodule.liftQ_apply, LinearMap.comp_apply] at hz
  -- The class of `x` in the product complex is killed by the connecting map, hence is the image
  -- of a class under the shift.
  obtain ⟨y, hy⟩ := (exact_homologyMap_productComplexShift_connecting hC hij _).1 hz
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨C.productHomologyEquiv i y, ?_⟩
  rw [← productHomologyEquiv_homologyMap_productComplexShift]
  exact (C.productHomologyEquiv i).eq_symm_apply.1 hy

/-- **Exactness of the Milnor sequence at `Hⱼ(lim C)`.** For a tower whose shift is surjective
in every degree, the image of `lim¹ Hᵢ(Cₙ) → Hⱼ(lim C)` is the kernel of
`Hⱼ(lim C) → lim Hⱼ(Cₙ)`. -/
theorem exact_limOneToHomology_homologyToLim {i j : ι} (hij : c.Rel i j) :
    Function.Exact (C.limOneToHomology hC hij) (C.homologyToLim j) := by
  -- `homologyToLim` is the inclusion into the product complex followed by the isomorphism
  -- `productHomologyEquiv`, and `limOneToHomology` has the same image as the connecting map.
  have hrange : Set.range (C.limOneToHomology hC hij) = Set.range (connecting hC hij) := by
    rw [← LinearMap.coe_range, ← LinearMap.coe_range, limOneToHomology, Submodule.range_liftQ,
      LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  intro x
  simpa [hrange, Subtype.ext_iff, coe_homologyToLim] using
    exact_connecting_homologyMap_limComplexι hC hij x

include hC in
/-- **Exactness of the Milnor sequence at `lim Hⱼ(Cₙ)`.** For a tower whose shift is surjective
in every degree, the map `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is surjective. -/
theorem homologyToLim_surjective (j : ι) : Function.Surjective (C.homologyToLim j) := by
  intro y
  -- The homology class of the product complex corresponding to `y` is killed by the shift, hence
  -- comes from the limit complex.
  have hy : HomologicalComplex.homologyMap C.productComplexShift j
      ((C.productHomologyEquiv j).symm y) = 0 := by
    apply (C.productHomologyEquiv j).injective
    rw [productHomologyEquiv_homologyMap_productComplexShift, LinearEquiv.apply_symm_apply,
      map_zero]
    exact LinearMap.mem_ker.1 (by rw [← ModuleTower.lim_eq_ker]; exact y.property)
  obtain ⟨x, hx⟩ := (exact_homologyMap_limComplexι_productComplexShift hC j _).1 hy
  refine ⟨x, Subtype.ext ?_⟩
  rw [coe_homologyToLim]
  exact (C.productHomologyEquiv j).eq_symm_apply.1 hx

include hC in
/-- If the shift of every tower of terms is surjective and `lim¹ Hᵢ(Cₙ)` vanishes, for instance
when the tower of degree-`i` homology modules is Mittag-Leffler, then `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is
bijective. -/
theorem homologyToLim_bijective {i j : ι} (hij : c.Rel i j)
    [Subsingleton (C.homology i).limOne] : Function.Bijective (C.homologyToLim j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, homologyToLim_surjective hC j⟩
  obtain ⟨y, rfl⟩ := (exact_limOneToHomology_homologyToLim hC hij x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

include hC in
/-- If the shift is surjective in every degree and `lim¹ Hᵢ(Cₙ)` vanishes for every `i` followed
by `j`, then `Hⱼ(lim C) → lim Hⱼ(Cₙ)` is bijective. -/
theorem homologyToLim_bijective_of_subsingleton_limOne (j : ι)
    (h : ∀ i, c.Rel i j → Subsingleton (C.homology i).limOne) :
    Function.Bijective (C.homologyToLim j) := by
  by_cases hc : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hc
    have := h i hij
    exact homologyToLim_bijective hC hij
  · exact ⟨C.homologyToLim_injective_of_forall_not_rel fun i hij ↦ hc ⟨i, hij⟩,
      homologyToLim_surjective hC j⟩

end Milnor

section ConeHomology

variable {C}

/-- The maps induced on homology by the legs of a cone over a tower of complexes are compatible
with the transitions of the tower of homology modules. -/
theorem transition_comp_homologyMap_π (s : Cone C) (j : ι) (n : ℕ) :
    (C.homology j).transition n ∘ₗ (HomologicalComplex.homologyMap (s.π.app (op (n + 1))) j).hom =
      (HomologicalComplex.homologyMap (s.π.app (op n)) j).hom := by
  rw [homology_transition]
  exact congrArg ModuleCat.Hom.hom ((HomologicalComplex.homologyMap_comp _ _ j).symm.trans
    (congrArg (HomologicalComplex.homologyMap · j) (s.w (homOfLE (Nat.le_succ n)).op)))

/-- The Milnor map composed with the map induced on homology by a comparison `φ : s.pt ⟶ lim C`
of a cone `s` is the map into `lim Hⱼ(Cₙ)` induced by the legs of `s`. -/
theorem homologyToLim_comp_homologyMap (s : Cone C) (φ : s.pt ⟶ C.limComplex)
    (hφ : ∀ n : ℕ, φ ≫ C.limComplexπ n = s.π.app (op n)) (j : ι) :
    C.homologyToLim j ∘ₗ (HomologicalComplex.homologyMap φ j).hom =
      (C.homology j).limLift
        (fun n ↦ (HomologicalComplex.homologyMap (s.π.app (op n)) j).hom)
        (transition_comp_homologyMap_π s j) := by
  refine (C.homology j).lim_hom_ext fun n ↦ LinearMap.ext fun x ↦ ?_
  have h := congrArg (fun g : s.pt ⟶ C.obj (op n) ↦ (HomologicalComplex.homologyMap g j).hom x)
    (hφ n)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ModuleTower.limπ_apply,
    coe_homologyToLim_apply, h]
  -- The legs are passed explicitly: the stated family lands in `Hⱼ(Cₙ)`, which equals the tower
  -- term `(C.homology j).obj (op n)` only definitionally, so unification cannot infer it.
  exact (LinearMap.congr_fun ((C.homology j).limπ_comp_limLift
    (fun n ↦ (HomologicalComplex.homologyMap (s.π.app (op n)) j).hom)
    (transition_comp_homologyMap_π s j) n) x).symm

end ConeHomology

section Cone

variable {C} (s : Cone C)

/-- The map `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` induced by the legs of a cone `s` over a tower of complexes.
For the limit cone it is the map `ComplexTower.homologyToLim` of the Milnor sequence. -/
def coneHomologyToLim (j : ι) : s.pt.homology j →ₗ[R] (C.homology j).lim :=
  (C.homology j).limLift (fun n ↦ (HomologicalComplex.homologyMap (s.π.app (op n)) j).hom)
    (transition_comp_homologyMap_π s j)

/-- The components of the map `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` are the maps induced by the legs of `s`. -/
theorem limπ_coneHomologyToLim (j : ι) (n : ℕ) (x : s.pt.homology j) :
    (C.homology j).limπ n (C.coneHomologyToLim s j x) =
      HomologicalComplex.homologyMap (s.π.app (op n)) j x :=
  LinearMap.congr_fun ((C.homology j).limπ_comp_limLift _ (transition_comp_homologyMap_π s j) n) x

/-- The `n`-th component of the image of a class under `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` is the class
induced by the `n`-th leg of `s`. -/
@[simp]
theorem coe_coneHomologyToLim_apply (j : ι) (x : s.pt.homology j) (n : ℕ) :
    (C.coneHomologyToLim s j x : (C.homology j).Product) n =
      HomologicalComplex.homologyMap (s.π.app (op n)) j x :=
  ModuleTower.coe_limLift_apply (C.homology j) _ _ x n

/-- The maps `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` are compatible with morphisms of cones. -/
theorem coneHomologyToLim_comp_homologyMap {s t : Cone C} (φ : s.pt ⟶ t.pt)
    (hφ : ∀ n : ℕ, φ ≫ t.π.app (op n) = s.π.app (op n)) (j : ι) :
    C.coneHomologyToLim t j ∘ₗ (HomologicalComplex.homologyMap φ j).hom =
      C.coneHomologyToLim s j := by
  refine (C.homology j).lim_hom_ext fun n ↦ LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, limπ_coneHomologyToLim,
    limπ_coneHomologyToLim, ← hφ n, HomologicalComplex.homologyMap_comp]
  rfl

variable {s} (hs : IsLimit s)

/-- For a limit cone `s`, the map `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` is the Milnor map of the limit complex,
after identifying `s.pt` with the limit complex. -/
theorem coneHomologyToLim_eq (j : ι) :
    C.coneHomologyToLim s j = C.homologyToLim j ∘ₗ
      (HomologicalComplex.homologyMap (hs.conePointUniqueUpToIso C.isLimitLimComplexCone).hom
        j).hom :=
  -- `ComplexTower.homologyToLim_comp_homologyMap` states the right side as the `limLift` that
  -- defines `coneHomologyToLim`.
  (homologyToLim_comp_homologyMap s _
    (fun n ↦ hs.conePointUniqueUpToIso_hom_comp C.isLimitLimComplexCone (op n)) j).symm

variable (hC : ∀ i, Function.Surjective (C.term i).shift)

/-- The map `lim¹ Hᵢ(Cₙ) → Hⱼ(s.pt)` of the Milnor sequence of a limit cone `s`, for `c.Rel i j`:
the map `ComplexTower.limOneToHomology`, after identifying the limit complex with `s.pt`. -/
def limOneToConeHomology {i j : ι} (hij : c.Rel i j) :
    (C.homology i).limOne →ₗ[R] s.pt.homology j :=
  (HomologicalComplex.homologyMap (hs.conePointUniqueUpToIso C.isLimitLimComplexCone).inv j).hom ∘ₗ
    C.limOneToHomology hC hij

/-- **Exactness of the Milnor sequence of a limit cone at `lim¹`.** For a tower whose shift is
surjective in every degree, the map `lim¹ Hᵢ(Cₙ) → Hⱼ(s.pt)` is injective. -/
theorem limOneToConeHomology_injective {i j : ι} (hij : c.Rel i j) :
    Function.Injective (C.limOneToConeHomology hs hC hij) :=
  ((HomologicalComplex.homologyMapIso (hs.conePointUniqueUpToIso C.isLimitLimComplexCone)
    j).toLinearEquiv.symm.injective).comp (limOneToHomology_injective hC hij)

/-- **Exactness of the Milnor sequence of a limit cone at `Hⱼ(s.pt)`.** The image of
`lim¹ Hᵢ(Cₙ) → Hⱼ(s.pt)` is the kernel of `Hⱼ(s.pt) → lim Hⱼ(Cₙ)`. -/
theorem exact_limOneToConeHomology_coneHomologyToLim {i j : ι} (hij : c.Rel i j) :
    Function.Exact (C.limOneToConeHomology hs hC hij) (C.coneHomologyToLim s j) := by
  let e := (HomologicalComplex.homologyMapIso
    (hs.conePointUniqueUpToIso C.isLimitLimComplexCone) j).toLinearEquiv
  refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl R _)
    (e₂ := e.symm) (e₃ := LinearEquiv.refl R _) (LinearMap.ext fun _ ↦ rfl) ?_
    (exact_limOneToHomology_homologyToLim hC hij)
  rw [coneHomologyToLim_eq hs]
  exact LinearMap.ext fun x ↦ congrArg (C.homologyToLim j) (e.apply_symm_apply x)

include hs hC in
/-- **Exactness of the Milnor sequence of a limit cone at `lim Hⱼ(Cₙ)`.** For a tower whose shift
is surjective in every degree, the map `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` is surjective. -/
theorem coneHomologyToLim_surjective (j : ι) : Function.Surjective (C.coneHomologyToLim s j) := by
  rw [coneHomologyToLim_eq hs, LinearMap.coe_comp]
  exact (homologyToLim_surjective hC j).comp
    (HomologicalComplex.homologyMapIso (hs.conePointUniqueUpToIso C.isLimitLimComplexCone)
      j).toLinearEquiv.surjective

include hs hC in
/-- If `lim¹ Hᵢ(Cₙ)` vanishes for every `i` followed by `j`, the map `Hⱼ(s.pt) → lim Hⱼ(Cₙ)` of a
limit cone is bijective. -/
theorem coneHomologyToLim_bijective_of_subsingleton_limOne (j : ι)
    (h : ∀ i, c.Rel i j → Subsingleton (C.homology i).limOne) :
    Function.Bijective (C.coneHomologyToLim s j) := by
  rw [coneHomologyToLim_eq hs, LinearMap.coe_comp]
  exact (homologyToLim_bijective_of_subsingleton_limOne hC j h).comp
    (HomologicalComplex.homologyMapIso (hs.conePointUniqueUpToIso C.isLimitLimComplexCone)
      j).toLinearEquiv.bijective

include hs hC in
/-- **Projections of a limit with eventually invertible homology.** Let `s` be a limit cone over a
tower of complexes `C` whose shift is surjective in every degree. Suppose that the transitions of
`C` induce isomorphisms on homology in degree `j` from the index `n` on, and that `lim¹ Hᵢ(Cₙ)`
vanishes for every `i` with `c.Rel i j`, for instance because the tower of the `Hᵢ(Cₙ)` is
Mittag-Leffler. Then the projection `s.pt → Cₙ` induces an isomorphism on degree-`j` homology. -/
theorem quasiIsoAt_π_app_of_subsingleton_limOne (j : ι) {n : ℕ}
    (hj : ∀ k, n ≤ k → QuasiIsoAt (C.map (homOfLE (Nat.le_succ k)).op) j)
    (hi : ∀ i, c.Rel i j → Subsingleton (C.homology i).limOne) :
    QuasiIsoAt (s.π.app (op n)) j := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  -- the tower of homology modules in degree `j` is constant from `n` on
  have hπ := (C.homology j).limπ_bijective_of_le fun k hk ↦ by
    rw [homology_transition]
    exact (ConcreteCategory.isIso_iff_bijective _).1
      ((quasiIsoAt_iff_isIso_homologyMap _ _).1 (hj k hk))
  have h := hπ.comp (coneHomologyToLim_bijective_of_subsingleton_limOne hs hC j hi)
  rwa [show _ ∘ _ = _ from funext (C.limπ_coneHomologyToLim s j n)] at h

include hs hC in
/-- `TauCeti.ComplexTower.quasiIsoAt_π_app_of_subsingleton_limOne` when, in the degrees `i` with
`c.Rel i j`, the transitions of `C` induce epimorphisms on homology from some index on. -/
theorem quasiIsoAt_π_app_of_epi (j : ι) {n : ℕ}
    (hj : ∀ k, n ≤ k → QuasiIsoAt (C.map (homOfLE (Nat.le_succ k)).op) j)
    (hi : ∀ i, c.Rel i j → ∃ N, ∀ k, N ≤ k →
      Epi (HomologicalComplex.homologyMap (C.map (homOfLE (Nat.le_succ k)).op) i)) :
    QuasiIsoAt (s.π.app (op n)) j :=
  quasiIsoAt_π_app_of_subsingleton_limOne hs hC j hj fun i hij ↦ by
    obtain ⟨N, hN⟩ := hi i hij
    refine (C.homology i).subsingleton_limOne_of_surjective_of_le N fun k hk ↦ ?_
    rw [homology_transition]
    exact (ModuleCat.epi_iff_surjective _).1 (hN k hk)

include hC in
/-- Let `s` be a limit cone over a tower of complexes `C` whose shift is surjective in every degree,
and let `t` be a cone over `C` whose legs `t.pt → Cₙ` induce isomorphisms on degree-`j` homology for
arbitrarily large `n`. If `lim¹ Hᵢ(Cₙ)` vanishes for every `i` with `c.Rel i j`, then the induced
map `t.pt → s.pt` is an isomorphism on degree-`j` homology. -/
theorem quasiIsoAt_lift_of_subsingleton_limOne (t : Cone C) (j : ι)
    (hj : ∀ m, ∃ n, m ≤ n ∧ QuasiIsoAt (t.π.app (op n)) j)
    (hi : ∀ i, c.Rel i j → Subsingleton (C.homology i).limOne) : QuasiIsoAt (hs.lift t) j := by
  have hbij (n : ℕ) (h : QuasiIsoAt (t.π.app (op n)) j) :
      Function.Bijective (HomologicalComplex.homologyMap (t.π.app (op n)) j).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap _ _).1 h)
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  -- The map `Hⱼ(t.pt) → lim Hⱼ(Cₙ)` is bijective, and factors through that of the limit cone `s`.
  obtain ⟨N, -, hN⟩ := hj 0
  have h : Function.Bijective (C.coneHomologyToLim t j) :=
    (C.homology j).limLift_bijective _ (transition_comp_homologyMap_π t j) (hbij N hN).1
      fun m ↦ (hj m).imp fun n hn ↦ ⟨hn.1, (hbij n hn.2).2⟩
  rw [← coneHomologyToLim_comp_homologyMap (hs.lift t) (fun n ↦ hs.fac t (op n)) j,
    LinearMap.coe_comp] at h
  exact ((coneHomologyToLim_bijective_of_subsingleton_limOne hs hC j hi).of_comp_iff' _).1 h

include hC in
/-- **Quasi-isomorphisms into the limit of a tower of complexes.** Let `s` be a limit cone over a
tower of complexes `C` whose shift is surjective in every degree, for instance one whose
transitions are surjective in every degree. If `t` is a cone over `C` whose legs `t.pt → Cₙ` induce
isomorphisms on the degree-`j` homology for arbitrarily large `n`, for every `j`, then the induced
map `t.pt → s.pt` is a quasi-isomorphism. -/
theorem quasiIso_lift (t : Cone C)
    (ht : ∀ j m, ∃ n, m ≤ n ∧ QuasiIsoAt (t.π.app (op n)) j) : QuasiIso (hs.lift t) := by
  refine (quasiIso_iff _).2 fun j ↦
    quasiIsoAt_lift_of_subsingleton_limOne hs hC t j (ht j) fun i _ ↦ ?_
  -- The legs of `t` give a cofinally surjective morphism from a constant tower to the tower of
  -- degree-`i` homology modules, so the `lim¹` of the latter vanishes.
  let u := (HomologicalComplex.homologyFunctor _ c i).mapCone t
  have := ModuleTower.subsingleton_limOne_const u.pt
  exact (ModuleTower.limOneMap_surjective_of_cofinal (g := u.π) fun m ↦
    (ht i m).imp fun n hn ↦ ⟨hn.1, ((ConcreteCategory.isIso_iff_bijective _).1
      ((quasiIsoAt_iff_isIso_homologyMap _ _).1 hn.2)).2⟩).subsingleton

end Cone

end ComplexTower

end TauCeti
