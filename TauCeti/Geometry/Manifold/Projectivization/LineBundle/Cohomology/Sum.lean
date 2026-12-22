/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Čech cohomology of the split bundles `⨁ₗ 𝒪(k l)` on complex projective space

For a finite family of integers `k : κ → ℤ`, the split bundle `⨁ₗ 𝒪(k l)` on `ℂℙⁿ`
(`Projectivization.twistSumCore k`) is glued along diagonal transition functions, so its
holomorphic sections are families of holomorphic sections of the summands `𝒪(k l)`. This file
makes this precise on sheaves and passes it to Čech cohomology:

* the projections onto the summands and the inclusions of the summands
  (`Projectivization.twistSumSectionProj`, `Projectivization.twistSumSectionSingle`) exhibit the
  sheaf of holomorphic sections of `⨁ₗ 𝒪(k l)` as the biproduct of the sheaves of holomorphic
  sections of the `𝒪(k l)` (`Projectivization.twistSumSectionBiconeIsBilimit`);
* since Čech cohomology is an additive functor of the sheaf, in every degree `p` the cohomology
  `Hᵖ(ℂℙⁿ, ⨁ₗ 𝒪(k l))` is the biproduct of the `Hᵖ(ℂℙⁿ, 𝒪(k l))`
  (`Projectivization.twistSumCechIso`), and it vanishes exactly when every summand does
  (`Projectivization.isZero_holomorphicSectionCechCohomology_twistSumCore_iff`).

On the projective line this gives `H¹(ℂℙ¹, ⨁ₗ 𝒪(k l)) = 0` as soon as every `k l ≥ -1`
(`Projectivization.isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le`), from
the vanishing for a single line bundle
(`Projectivization.isZero_holomorphicSectionCechCohomology_one_twistCore_of_neg_one_le`). This is
the cohomological form of the regularity of a holomorphic sphere `u` whose pulled-back tangent
bundle splits as `u* TX ≅ ⨁ₗ 𝒪(aₗ)` with all `aₗ ≥ -1`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §29.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, Lemma 10, for the vanishing of `H¹(ℙ¹, u* T_X)`.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {n : ℕ} {κ : Type} [Fintype κ] (k : κ → ℤ)

/-! ### Sheaves of holomorphic sections -/

/-- The projection of the sheaf of holomorphic sections of `⨁ₗ 𝒪(k l)` onto the sheaf of
holomorphic sections of the summand `𝒪(k l)`, taking the component `l` of a section. -/
def twistSumSectionProj (l : κ) :
    holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber ⟶
      holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) ℂ (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber :=
  holomorphicSectionSheaf.homOfLinearMap (fun _ ↦ LinearMap.proj l)
    (contMDiff_twistSumCore_apply k l)

@[simp]
theorem twistSumSectionProj_app_apply (l : κ) {U : (Opens (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))))ᵒᵖ}
    (s : (holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber).obj.obj U) (x : ↥(unop U)) :
    (twistSumSectionProj k l).hom.app U s x = (s x : κ → ℂ) l :=
  holomorphicSectionSheaf.homOfLinearMap_app_apply _ _ s x

section

variable [DecidableEq κ]

/-- The inclusion of the sheaf of holomorphic sections of the summand `𝒪(k l)` into the sheaf of
holomorphic sections of `⨁ₗ 𝒪(k l)`, placing a section in the component `l`. -/
def twistSumSectionSingle (l : κ) :
    holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) ℂ (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber ⟶
      holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
  holomorphicSectionSheaf.homOfLinearMap (fun _ ↦ LinearMap.single ℂ (fun _ : κ ↦ ℂ) l)
    (contMDiff_twistSumCore_single k l)

@[simp]
theorem twistSumSectionSingle_app_apply (l : κ)
    {U : (Opens (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))))ᵒᵖ}
    (s : (holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber).obj.obj U) (x : ↥(unop U)) :
    ((twistSumSectionSingle k l).hom.app U s x : κ → ℂ) = Pi.single l (s x : ℂ) :=
  holomorphicSectionSheaf.homOfLinearMap_app_apply _ _ s x

/-- The inclusion of a summand followed by the projection onto the same summand is the
identity. -/
@[reassoc (attr := simp)]
theorem twistSumSectionSingle_twistSumSectionProj (l : κ) :
    twistSumSectionSingle (n := n) k l ≫ twistSumSectionProj k l = 𝟙 _ := by
  refine holomorphicSectionSheaf.hom_ext fun _ s x ↦ ?_
  simp only [holomorphicSectionSheaf.comp_hom_app_apply, twistSumSectionProj_app_apply,
    twistSumSectionSingle_app_apply, holomorphicSectionSheaf.id_hom_app_apply]
  exact Pi.single_eq_same (M := fun _ : κ ↦ ℂ) l (s x)

/-- The inclusion of a summand followed by the projection onto another summand is zero. -/
theorem twistSumSectionSingle_twistSumSectionProj_of_ne {l l' : κ} (h : l ≠ l') :
    twistSumSectionSingle (n := n) k l ≫ twistSumSectionProj k l' = 0 := by
  refine holomorphicSectionSheaf.hom_ext fun _ s x ↦ ?_
  simp only [holomorphicSectionSheaf.comp_hom_app_apply, twistSumSectionProj_app_apply,
    twistSumSectionSingle_app_apply, holomorphicSectionSheaf.zero_hom_app_apply]
  exact Pi.single_eq_of_ne' (M := fun _ : κ ↦ ℂ) h (s x)

/-- The projections onto the summands followed by the inclusions of the summands add up to the
identity of the sheaf of holomorphic sections of `⨁ₗ 𝒪(k l)`. -/
theorem sum_twistSumSectionProj_twistSumSectionSingle :
    ∑ l, twistSumSectionProj (n := n) k l ≫ twistSumSectionSingle k l = 𝟙 _ := by
  refine holomorphicSectionSheaf.hom_ext fun _ s x ↦ ?_
  simp only [holomorphicSectionSheaf.sum_hom_app_apply, holomorphicSectionSheaf.comp_hom_app_apply,
    twistSumSectionProj_app_apply, twistSumSectionSingle_app_apply,
    holomorphicSectionSheaf.id_hom_app_apply]
  exact Finset.univ_sum_single (s x : κ → ℂ)

variable (n)

/-- The sheaf of holomorphic sections of `⨁ₗ 𝒪(k l)` on `ℂℙⁿ`, with the projections onto and the
inclusions of the sheaves of holomorphic sections of the summands `𝒪(k l)`, as a bicone. -/
-- Exposed so that the cone point and the legs are visibly the sheaf of sections of the sum and the
-- maps `twistSumSectionProj` and `twistSumSectionSingle`, as stated by the lemmas below.
@[expose]
def twistSumSectionBicone :
    Bicone fun l ↦
      holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) ℂ (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber :=
  Bicone.mk
    (holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber)
    (twistSumSectionProj k) (twistSumSectionSingle k) fun l l' ↦ by
      split_ifs with h
      · subst h
        simp
      · exact twistSumSectionSingle_twistSumSectionProj_of_ne k h

@[simp]
theorem twistSumSectionBicone_pt :
    (twistSumSectionBicone n k).pt =
      holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ) (κ → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber :=
  (rfl)

@[simp]
theorem twistSumSectionBicone_π (l : κ) :
    (twistSumSectionBicone n k).π l = twistSumSectionProj k l :=
  (rfl)

@[simp]
theorem twistSumSectionBicone_ι (l : κ) :
    (twistSumSectionBicone n k).ι l = twistSumSectionSingle k l :=
  (rfl)

/-- **Sections of a split bundle.** The sheaf of holomorphic sections of `⨁ₗ 𝒪(k l)` is the
biproduct of the sheaves of holomorphic sections of the summands `𝒪(k l)`. -/
def twistSumSectionBiconeIsBilimit : (twistSumSectionBicone n k).IsBilimit :=
  isBilimitOfTotal _ (sum_twistSumSectionProj_twistSumSectionSingle k)

/-! ### Čech cohomology -/

/-- The Čech cohomology `Hᵖ(ℂℙⁿ, ⨁ₗ 𝒪(k l))`, with the maps induced by the projections onto and
the inclusions of the summands, as a bicone over the cohomologies `Hᵖ(ℂℙⁿ, 𝒪(k l))`: the image of
`Projectivization.twistSumSectionBicone` under Čech cohomology. -/
-- Exposed so that the cone point is visibly the cohomology of the split bundle: otherwise the legs
-- cannot be stated as the maps induced by the sheaf-level projections and inclusions below.
@[expose]
def twistSumCechBicone (p : ℕ) :
    Bicone fun l ↦ holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber p :=
  (sheafToPresheaf _ _ ⋙
    Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) (ModuleCat.{0} ℂ) p).mapBicone
      (twistSumSectionBicone n k)

@[simp]
theorem twistSumCechBicone_pt (p : ℕ) :
    (twistSumCechBicone n k p).pt = holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber p :=
  (rfl)

@[simp]
theorem twistSumCechBicone_π (p : ℕ) (l : κ) :
    (twistSumCechBicone n k p).π l =
      (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) (ModuleCat.{0} ℂ) p).map
        (twistSumSectionProj k l).hom :=
  (rfl)

@[simp]
theorem twistSumCechBicone_ι (p : ℕ) (l : κ) :
    (twistSumCechBicone n k p).ι l =
      (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) (ModuleCat.{0} ℂ) p).map
        (twistSumSectionSingle k l).hom :=
  (rfl)

/-- **Additivity.** In every degree, the Čech cohomology of `⨁ₗ 𝒪(k l)` is the biproduct of the
Čech cohomologies of the summands `𝒪(k l)`, since Čech cohomology is an additive functor of the
sheaf and so preserves the biproduct `Projectivization.twistSumSectionBiconeIsBilimit`. -/
def twistSumCechBiconeIsBilimit (p : ℕ) : (twistSumCechBicone n k p).IsBilimit :=
  isBilimitOfPreserves _ (twistSumSectionBiconeIsBilimit n k)

/-- The Čech cohomology `Hᵖ(ℂℙⁿ, ⨁ₗ 𝒪(k l))` is isomorphic to the biproduct `⨁` of the
cohomologies `Hᵖ(ℂℙⁿ, 𝒪(k l))`. -/
def twistSumCechIso (p : ℕ) :
    holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber p ≅
      ⨁ fun l ↦ holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
        (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber p :=
  biproduct.uniqueUpToIso _ (twistSumCechBiconeIsBilimit n k p)

/-- The component `l` of the isomorphism `Projectivization.twistSumCechIso` is the map induced
on cohomology by the projection onto the summand `𝒪(k l)`. -/
@[reassoc (attr := simp)]
theorem twistSumCechIso_hom_π (p : ℕ) (l : κ) :
    (twistSumCechIso n k p).hom ≫ biproduct.π _ l =
      (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) (ModuleCat.{0} ℂ) p).map
        (twistSumSectionProj k l).hom :=
  biproduct.lift_π _ l

/-- The inverse of the isomorphism `Projectivization.twistSumCechIso` restricted to the summand
`l` is the map induced on cohomology by the inclusion of the summand `𝒪(k l)`. -/
@[reassoc (attr := simp)]
theorem ι_twistSumCechIso_inv (p : ℕ) (l : κ) :
    biproduct.ι _ l ≫ (twistSumCechIso n k p).inv =
      (Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) (ModuleCat.{0} ℂ) p).map
        (twistSumSectionSingle k l).hom :=
  biproduct.ι_desc _ l

end

/-- Cohomology of a split holomorphic bundle on `ℂℙⁿ` is finite-dimensional in every degree
in which the cohomology of each summand is finite-dimensional. -/
instance (q : ℕ)
    [∀ i, FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) (k i)).Fiber q)] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber q) := by
  classical
  have := ModuleCat.finite_biproduct fun i ↦ holomorphicSectionCechCohomology
    𝓘(ℂ, Fin n → ℂ) ℂ (twistCore (𝕜 := ℂ) (n := n) (k i)).Fiber q
  exact Module.Finite.equiv (twistSumCechIso n k q).symm.toLinearEquiv

/-- In every degree, the dimension of the cohomology of a split holomorphic bundle on
`ℂℙⁿ` is the sum of the dimensions of the summand cohomologies when these are finite. -/
theorem finrank_holomorphicSectionCechCohomology_twistSumCore (q : ℕ)
    [∀ i, FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) (k i)).Fiber q)] :
    Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber q) =
        ∑ i, Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
          (twistCore (𝕜 := ℂ) (n := n) (k i)).Fiber q) := by
  classical
  rw [(twistSumCechIso n k q).toLinearEquiv.finrank_eq, ModuleCat.finrank_biproduct]

variable {k}

/-- **The cohomology of a split bundle vanishes exactly when that of every summand does.** The
Čech cohomology `Hᵖ(ℂℙⁿ, ⨁ₗ 𝒪(k l))` is zero if and only if every `Hᵖ(ℂℙⁿ, 𝒪(k l))` is zero,
since it is their biproduct (`Projectivization.twistSumCechBiconeIsBilimit`). -/
theorem isZero_holomorphicSectionCechCohomology_twistSumCore_iff (p : ℕ) :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber p) ↔
      ∀ l, IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
        (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber p) := by
  classical
  exact (twistSumCechBiconeIsBilimit n k p).isZero_pt_iff

/-- The Čech cohomology of `⨁ₗ 𝒪(k l)` in degree `p` vanishes when the cohomology of every
summand `𝒪(k l)` in degree `p` does. -/
theorem isZero_holomorphicSectionCechCohomology_twistSumCore {p : ℕ}
    (h : ∀ l, IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) (k l)).Fiber p)) :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber p) := by
  classical
  exact (twistSumCechBiconeIsBilimit n k p).isLimit.isZero_pt (Functor.isZero _ fun j ↦ h j.as)

/-- **`H¹(ℂℙ¹, ⨁ₗ 𝒪(k l)) = 0` when every `k l ≥ -1`.** The first Čech cohomology of the sheaf
of holomorphic sections of the split bundle `⨁ₗ 𝒪(k l)` on the complex projective line vanishes
as soon as every twist `k l` is at least `-1`. -/
theorem isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le
    (hk : ∀ l, -1 ≤ k l) :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1) :=
  isZero_holomorphicSectionCechCohomology_twistSumCore fun l ↦
    isZero_holomorphicSectionCechCohomology_one_twistCore_of_neg_one_le (k l) (hk l)

variable (k)

/-- Projection onto the summands of degree at most `-2` identifies their biproduct
in first cohomology with the entire first cohomology of the split bundle. -/
def twistSumCechOneIso :
    holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (κ → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1 ≅
      ⨁ Subtype.restrict (fun i ↦ k i < -1) (fun i ↦
        holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
          (twistCore (𝕜 := ℂ) (n := 1) (k i)).Fiber 1) := by
  classical
  refine twistSumCechIso 1 k 1 ≪≫ ?_
  exact (biproductSubtypeIsoOfIsZero _ (fun i ↦ k i < -1) fun i hi ↦
    isZero_holomorphicSectionCechCohomology_one_twistCore_of_neg_one_le _ (le_of_not_gt hi)).symm

/-- The component in a surviving summand is the cohomology map induced by projection
onto that summand. -/
@[reassoc (attr := simp)]
theorem twistSumCechOneIso_hom_π (i : {i // k i < -1}) :
    (twistSumCechOneIso k).hom ≫ biproduct.π _ i =
        (Topology.cechCohomology _ (ModuleCat.{0} ℂ) 1).map
          (twistSumSectionProj (n := 1) k i.val).hom := by
  classical
  simp [twistSumCechOneIso]

open Classical in
/-- Inclusion of a surviving summand followed by the inverse splitting is induced by
its inclusion into the split bundle. -/
@[reassoc (attr := simp)]
theorem ι_twistSumCechOneIso_inv (i : {i // k i < -1}) :
    biproduct.ι _ i ≫ (twistSumCechOneIso k).inv =
      (Topology.cechCohomology _ (ModuleCat.{0} ℂ) 1).map
        (twistSumSectionSingle (n := 1) k i.val).hom := by
  classical
  simp [twistSumCechOneIso]

end Projectivization
