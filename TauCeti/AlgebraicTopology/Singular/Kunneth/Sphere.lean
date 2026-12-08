/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence

/-!
# The homology of a product with a sphere

Let `E` be a real normed space of dimension `d + 1`, so that its unit sphere `S = sphere 0 1` is a
`d`-sphere, and let `B` be any space. This file describes the singular homology of `S × B` in
terms of that of `B`, with coefficients in any object of an abelian category with coproducts:
there are short exact sequences

`0 ⟶ Hₘ₊₁(B × E, B × (E ∖ {0})) ⟶ Hₘ(B × (E ∖ {0})) ⟶ Hₘ(B × E) ⟶ 0`

(`TauCeti.shortExact_singularHomology_prodThomPair`), in which `B × (E ∖ {0})` is homotopy
equivalent to `S × B` (`TauCeti.prodThomPairPuncturedHomotopyEquivSphere`), `B × E` to `B`,
and the relative term is `H_{m-d}(B)` (`TauCeti.prodThomPairSingularHomologyIso`). The
sequence is the long exact sequence of the Thom pair of the product bundle `B × E → B`, which
breaks up because `b ↦ (b, x)` is a section of the punctured bundle for every `x ≠ 0`.

Read on `S × B`, for a point `x` of the sphere:

* the inclusion `B → S × B`, `b ↦ (x, b)`, is an isomorphism on `Hₘ` exactly when
  `H_{m-d}(B)` vanishes (`TauCeti.isIso_singularHomologyMap_prodMk_sphere_iff`), and always for
  `m < d` (`TauCeti.isIso_singularHomologyMap_prodMk_sphere_of_lt`);
* `Hₘ(S × B)` vanishes exactly when `Hₘ(B)` and `H_{m-d}(B)` do
  (`TauCeti.isZero_singularHomology_sphere_prod_iff`), and for `m < d` exactly when `Hₘ(B)`
  does (`TauCeti.isZero_singularHomology_sphere_prod_iff_of_lt`).

The sequences split, through the section, which is the Künneth formula
`Hₘ(Sᵈ × B) ≅ Hₘ(B) ⊕ H_{m-d}(B)` for a sphere factor, with no hypothesis on the coefficients or
on `B`. With coefficients in a commutative ring `k`, the last section packages this splitting
through the Künneth theorem: for a point `x₀` of `Sᵈ⁺¹` and the standard generator `γ` of
`H_{d+1}(Sᵈ⁺¹; k)`, the map

`H_{d+1+n}(B; k) × Hₙ(B; k) → H_{d+1+n}(Sᵈ⁺¹ × B; k)`,  `(a, c) ↦ (x₀, ·)_* a + γ × c`

is an isomorphism (`TopCat.singularHomologySphereProdEquiv`), whose inverse has first component the
projection to `B`. In particular `c ↦ γ × c` is injective
(`TopCat.injective_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator`), and its
image consists of the classes whose projection to `B` vanishes
(`TopCat.mem_range_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator_iff`). The
case of the circle `ℝ / pℤ` is in `TauCeti.AlgebraicTopology.Singular.Kunneth.AddCircle`.

When `Hₘ(B)` vanishes, the connecting morphism gives `Hₘ(S × B) ≅ H_{m-d}(B)`
(`TauCeti.singularHomologySphereProdIso`). For the unit circle the same vanishing and isomorphism
criteria are `TauCeti.isZero_singularHomology_circle_prod_succ_iff` and
`TauCeti.isIso_singularHomologyMap_prodMk_const_one_succ_iff`, through the Wang sequence of a
mapping torus. These are the forms in which the homology of a space weakly equivalent to a product
with a sphere, such as the loop space of a quaternionic projective space, is computed.

## Main results

* `TauCeti.isIso_singularHomologyMap_prodMk_sphere_iff`: `H_{n+d}(B) → H_{n+d}(S × B)` is an
  isomorphism if and only if `Hₙ(B) = 0`.
* `TauCeti.isZero_singularHomology_sphere_prod_iff`: `H_{n+d}(S × B) = 0` if and only if
  `H_{n+d}(B) = 0` and `Hₙ(B) = 0`.
* `TauCeti.not_isZero_singularHomology_sphere_prod`: `H_{n+d}(S × B) ≠ 0` when `Hₙ(B) ≠ 0`.
* `TauCeti.singularHomologySphereProdIso`: `H_{n+d}(S × B) ≅ Hₙ(B)` when `H_{n+d}(B) = 0`.
* `TopCat.singularHomologySphereProdEquiv`: the splitting
  `H_{d+1+n}(B; k) × Hₙ(B; k) ≃ H_{d+1+n}(Sᵈ⁺¹ × B; k)`, `(a, c) ↦ (x₀, ·)_* a + γ × c`, over any
  commutative ring `k`.
* `TopCat.injective_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator`: the
  cross product with `γ` is injective.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B, the Künneth formula, and Section 4.D, the Thom
  isomorphism of a product bundle.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {B : Type w} [TopologicalSpace B] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homotopy equivalence `B × (E ∖ {0}) ≃ₕ S × B` as a morphism of `TopCat`. -/
private abbrev puncturedHom : (prodThomPair B E).snd ⟶ TopCat.of (sphere (0 : E) 1 × B) :=
  TopCat.ofHom (prodThomPairPuncturedHomotopyEquivSphere B E).toFun

/-- The section at a point `x` of the unit sphere, followed by the homotopy equivalence with
`S × B`, is the inclusion `b ↦ (x, b)`. -/
private lemma prodThomPairPuncturedSection_comp_puncturedHom (x : sphere (0 : E) 1) :
    prodThomPairPuncturedSection B (x : E) (ne_zero_of_mem_unit_sphere x) ≫ puncturedHom =
      TopCat.ofHom ((ContinuousMap.const B x).prodMk (ContinuousMap.id B)) := by
  ext b : 1
  refine Prod.ext (Subtype.ext ?_) ?_
  · -- Radial projection fixes the points of the unit sphere.
    refine (coe_prodThomPairPuncturedHomotopyEquivSphere_apply_fst _).trans ?_
    refine (congrArg (fun y : E ↦ ‖y‖⁻¹ • y)
      (congrArg Prod.snd (prodThomPairPuncturedSection_apply _ _ b))).trans ?_
    simp [norm_eq_of_mem_sphere x]
  · exact (prodThomPairPuncturedHomotopyEquivSphere_apply_snd _).trans
      (congrArg Prod.fst (prodThomPairPuncturedSection_apply _ _ b))

variable (B) in
/-- The inclusion `b ↦ (x, b)` at a point of the unit sphere is an isomorphism on `Hₘ` exactly
when the inclusion `B × (E ∖ {0}) → B × E` is. -/
private lemma isIso_singularHomologyMap_prodMk_sphere_iff_isIso (x : sphere (0 : E) 1)
    (m : ℕ) :
    IsIso (((singularHomologyFunctor A m).obj R).map
        (TopCat.ofHom ((ContinuousMap.const B x).prodMk (ContinuousMap.id B)))) ↔
      IsIso (((singularHomologyFunctor A m).obj R).map (prodThomPair B E).map) := by
  have : IsIso (((singularHomologyFunctor A m).obj R).map (puncturedHom (B := B) (E := E))) :=
    (prodThomPairPuncturedHomotopyEquivSphere B E).isIso_homologyMap R m
  have hs := isIso_singularHomologyMap_prodThomPairPuncturedSection_comp_map R B (x : E)
    (ne_zero_of_mem_unit_sphere x) m
  rw [Functor.map_comp] at hs
  rw [← prodThomPairPuncturedSection_comp_puncturedHom x, Functor.map_comp, isIso_comp_right_iff]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (((singularHomologyFunctor A m).obj R).map
      (prodThomPairPuncturedSection B (x : E) (ne_zero_of_mem_unit_sphere x))) _,
    fun h ↦ IsIso.of_isIso_comp_right _ (((singularHomologyFunctor A m).obj R).map
      (prodThomPair B E).map)⟩

variable {R} (B) in
/-- `Hₘ(S × B)` vanishes exactly when `Hₘ(B)` and `Hₘ₊₁(B × E, B × (E ∖ {0}))` do. -/
private lemma isZero_singularHomology_sphere_prod_iff_isZero [Nontrivial E] (m : ℕ) :
    IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of (sphere (0 : E) 1 × B))) ↔
      IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of B)) ∧
        IsZero ((prodThomPair B E).singularHomology R (m + 1)) := by
  have hS := shortExact_singularHomology_prodThomPair R B E m
  rw [← ((prodThomPairPuncturedHomotopyEquivSphere B E).singularHomologyIso R m).isZero_iff,
    ← ((ContinuousMap.HomotopyEquiv.prodContractible B E).singularHomologyIso R m).isZero_iff]
  -- The middle term of a short exact sequence vanishes exactly when the outer two do.
  exact ⟨fun h ↦ ⟨@IsZero.of_epi _ _ _ _ _ _ hS.epi_g h,
      @IsZero.of_mono _ _ _ _ _ _ hS.mono_f h⟩,
    fun ⟨h₃, h₁⟩ ↦ hS.exact.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)⟩

variable {d : ℕ}

/-- **The inclusion `B → S × B` at a point of a `d`-sphere is an isomorphism on `H_{n+d}` exactly
when `Hₙ(B)` vanishes.** Here `S` is the unit sphere of a real normed space of dimension `d + 1`,
the inclusion is `b ↦ (x, b)`, and the coefficients lie in any abelian category with
coproducts. -/
theorem isIso_singularHomologyMap_prodMk_sphere_iff (hE : finrank ℝ E = d + 1)
    (x : sphere (0 : E) 1) {n m : ℕ} (h : n + d = m) :
    IsIso (((singularHomologyFunctor A m).obj R).map
        (TopCat.ofHom ((ContinuousMap.const B x).prodMk (ContinuousMap.id B)))) ↔
      IsZero (((singularHomologyFunctor A n).obj R).obj (TopCat.of B)) := by
  have := Module.finite_of_finrank_eq_succ hE
  have := Module.nontrivial_of_finrank_eq_succ hE
  exact (isIso_singularHomologyMap_prodMk_sphere_iff_isIso R B x m).trans
    (((shortExact_singularHomology_prodThomPair R B E m).isIso_g_iff).trans
      (prodThomPairSingularHomologyIso R B E n (m + 1) (by omega)).isZero_iff)

/-- **Below the dimension of the sphere, the inclusion `B → S × B` at a point is an isomorphism
on homology**: for `m < d` and `S` the unit sphere of a real normed space of dimension `d + 1`,
`b ↦ (x, b)` induces `Hₘ(B) ≅ Hₘ(S × B)`. -/
theorem isIso_singularHomologyMap_prodMk_sphere_of_lt (hE : finrank ℝ E = d + 1)
    (x : sphere (0 : E) 1) {m : ℕ} (hm : m < d) :
    IsIso (((singularHomologyFunctor A m).obj R).map
      (TopCat.ofHom ((ContinuousMap.const B x).prodMk (ContinuousMap.id B)))) := by
  have := Module.finite_of_finrank_eq_succ hE
  have := Module.nontrivial_of_finrank_eq_succ hE
  exact (isIso_singularHomologyMap_prodMk_sphere_iff_isIso R B x m).2
    (((shortExact_singularHomology_prodThomPair R B E m).isIso_g_iff).2
      (isZero_singularHomology_prodThomPair R B E (by omega)))

/-- **`H_{n+d}(S × B)` vanishes exactly when `H_{n+d}(B)` and `Hₙ(B)` do**, for `S` the unit
sphere of a real normed space of dimension `d + 1`, with coefficients in any abelian category with
coproducts. -/
theorem isZero_singularHomology_sphere_prod_iff (hE : finrank ℝ E = d + 1) {n m : ℕ}
    (h : n + d = m) :
    IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of (sphere (0 : E) 1 × B))) ↔
      IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of B)) ∧
        IsZero (((singularHomologyFunctor A n).obj R).obj (TopCat.of B)) := by
  have := Module.finite_of_finrank_eq_succ hE
  have := Module.nontrivial_of_finrank_eq_succ hE
  rw [isZero_singularHomology_sphere_prod_iff_isZero,
    (prodThomPairSingularHomologyIso R B E n (m + 1) (by omega)).isZero_iff]

/-- **Below the dimension of the sphere, `Hₘ(S × B)` vanishes exactly when `Hₘ(B)` does**, for
`m < d` and `S` the unit sphere of a real normed space of dimension `d + 1`. -/
theorem isZero_singularHomology_sphere_prod_iff_of_lt (hE : finrank ℝ E = d + 1) {m : ℕ}
    (hm : m < d) :
    IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of (sphere (0 : E) 1 × B))) ↔
      IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of B)) := by
  have := Module.finite_of_finrank_eq_succ hE
  have := Module.nontrivial_of_finrank_eq_succ hE
  rw [isZero_singularHomology_sphere_prod_iff_isZero,
    and_iff_left (isZero_singularHomology_prodThomPair R B E (by omega))]

/-- **`H_{n+d}(S × B)` does not vanish when `Hₙ(B)` does not**, for `S` the unit sphere of a real
normed space of dimension `d + 1`. With `n = 0`, `B` nonempty and nonzero coefficients
(`TauCeti.not_isZero_singularHomology_zero`), for `B = S¹ = S` this is the nonvanishing of the
first homology of the torus. -/
theorem not_isZero_singularHomology_sphere_prod (hE : finrank ℝ E = d + 1) {n m : ℕ}
    (h : n + d = m) (hB : ¬IsZero (((singularHomologyFunctor A n).obj R).obj (TopCat.of B))) :
    ¬IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of (sphere (0 : E) 1 × B))) := by
  rw [isZero_singularHomology_sphere_prod_iff R hE h]
  exact fun h' ↦ hB h'.2

/-- **`H_{n+d}(S × B) ≅ Hₙ(B)` when `H_{n+d}(B)` vanishes**, for `S` the unit sphere of a real
normed space `E` of dimension `d + 1`, with coefficients in any abelian category with coproducts.
It is the inverse of the connecting morphism `H_{n+d+1}(B × E, B × (E ∖ {0})) ⟶ H_{n+d}(B × (E ∖
{0}))` of the Thom pair of the product bundle, which is an isomorphism because the next term
`H_{n+d}(B × E) ≅ H_{n+d}(B)` vanishes, read on `S × B` through the homotopy equivalence
`B × (E ∖ {0}) ≃ S × B` and followed by the Thom isomorphism with `Hₙ(B)`. -/
def singularHomologySphereProdIso (hE : finrank ℝ E = d + 1) {n m : ℕ} (h : n + d = m)
    (hB : IsZero (((singularHomologyFunctor A m).obj R).obj (TopCat.of B))) :
    ((singularHomologyFunctor A m).obj R).obj (TopCat.of (sphere (0 : E) 1 × B)) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of B) :=
  have := Module.finite_of_finrank_eq_succ hE
  have := Module.nontrivial_of_finrank_eq_succ hE
  have hδ := (shortExact_singularHomology_prodThomPair R B E m).isIso_f_iff.2
    (hB.of_iso ((ContinuousMap.HomotopyEquiv.prodContractible B E).singularHomologyIso R m))
  ((prodThomPairPuncturedHomotopyEquivSphere B E).singularHomologyIso R m).symm ≪≫
    (@asIso _ _ _ _ ((prodThomPair B E).singularHomologyδ R (m + 1) m) hδ).symm ≪≫
    prodThomPairSingularHomologyIso R B E n (m + 1) (by omega)

end TauCeti

/-! ### The splitting with coefficients in a commutative ring

With coefficients in a commutative ring `k`, the Künneth theorem for a factor with free homology
(`TopCat.isIso_singularHomologyKunneth_of_flat`) packages the splitting of the homology of a product
with a sphere explicitly, through the standard generator `γ` of `H_{d+1}(Sᵈ⁺¹; k)`
(`TauCeti.singularHomologyTopCatSphereGenerator`). -/

namespace TopCat

open MonoidalCategory TauCeti TensorProduct

section Splitting

variable (k : Type w) [CommRing k] (B : Type w) [TopologicalSpace B] {d : ℕ}

/-- The map `Hₘ(B; k) × Hₙ(B; k) → Hₘ(Sᵈ⁺¹ × B; k)`, `m = d + 1 + n`, of the Künneth splitting
for a sphere factor: `(a, c) ↦ (x₀, ·)_* a + γ × c`, where `x₀` is a point of the sphere and `γ`
its standard generator (`TauCeti.singularHomologyTopCatSphereGenerator`). -/
def singularHomologySphereProdMap (x₀ : sphere.{w} (d + 1)) (n : ℕ) :
    (((singularChains k).obj (of B)).homology (d + 1 + n) ×
        ((singularChains k).obj (of B)).homology n) →ₗ[k]
      ((singularChains k).obj (of (sphere.{w} (d + 1) × B))).homology (d + 1 + n) :=
  LinearMap.coprod
    (ContinuousMap.singularHomologyMap k (d + 1 + n)
      ((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)))
    (singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) (d + 1) n (d + 1 + n) rfl
      (singularHomologyTopCatSphereGenerator k d))

variable {B} in
/-- The splitting map sends `(a, c)` to `(x₀, ·)_* a + γ × c`. -/
@[simp]
theorem singularHomologySphereProdMap_apply (x₀ : sphere.{w} (d + 1)) {n : ℕ}
    (x : ((singularChains k).obj (of B)).homology (d + 1 + n) ×
      ((singularChains k).obj (of B)).homology n) :
    singularHomologySphereProdMap k B x₀ n x =
      ContinuousMap.singularHomologyMap k (d + 1 + n)
          ((ContinuousMap.const B x₀).prodMk (ContinuousMap.id B)) x.1 +
        singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) (d + 1) n (d + 1 + n) rfl
          (singularHomologyTopCatSphereGenerator k d) x.2 := by
  rw [singularHomologySphereProdMap, LinearMap.coprod_apply]

variable {B} in
/-- The projection to `B` recovers the first component of the splitting. -/
theorem singularHomologyMap_snd_singularHomologySphereProdMap (x₀ : sphere.{w} (d + 1)) {n : ℕ}
    (x : ((singularChains k).obj (of B)).homology (d + 1 + n) ×
      ((singularChains k).obj (of B)).homology n) :
    ContinuousMap.singularHomologyMap k (d + 1 + n)
        (ContinuousMap.snd : C(sphere.{w} (d + 1) × B, B))
        (singularHomologySphereProdMap k B x₀ n x) = x.1 := by
  have h := singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero k
    (A := sphere.{w} (d + 1)) (B := B) (rfl : d + 1 + n = d + 1 + n) (by omega)
    (singularHomologyTopCatSphereGenerator k d) x.2
  rw [singularHomologySphereProdMap_apply, map_add, ← ContinuousMap.singularHomologyMap_comp]
  -- `h` is stated for the homology of `of (sphere (d + 1))`, which is that of `sphere (d + 1)`
  -- up to the structure eta of `TopCat`, so it is used through `exact` rather than `rw`
  exact (congrArg (_ + ·) h).trans ((add_zero _).trans (ContinuousMap.singularHomologyMap_id x.1))

/-- The homology of a sphere is free, hence flat, which is the hypothesis of the Künneth theorem
`TopCat.isIso_singularHomologyKunneth_of_flat`. -/
private lemma flat_singularHomology_sphere :
    ∀ p, Module.Flat k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1))) := fun p ↦
  -- the instance is given explicitly: instance search does not see through `𝟙_ (ModuleCat k)`
  @Module.Flat.of_free _ _ _ _ _ (ModuleCat.free_singularHomology_sphere (ModuleCat.of k k) _ p)

/-- A linear functional on `H_{d+1}(Sᵈ⁺¹; k)` with value `1` on the standard generator. -/
private lemma exists_linearMap_singularHomologyTopCatSphereGenerator_eq_one :
    ∃ f : ((singularChains k).obj (sphere.{w} (d + 1))).homology (d + 1) →ₗ[k] k,
      f (singularHomologyTopCatSphereGenerator k d) = 1 := by
  let E := ((reducedSingularHomologySuccIso (ModuleCat.of k k) d).app (sphere.{w} (d + 1))).symm ≪≫
    reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (d + 1)
  refine ⟨E.hom.hom, ?_⟩
  have h : E.inv (1 : k) = singularHomologyTopCatSphereGenerator k d := by
    simp [E, singularHomologyTopCatSphereGenerator_def, reducedSingularHomologyι_succ_app]
  rw [← h]
  exact E.inv_hom_id_apply (1 : k)

/-- The cross product with the generator of the sphere through the Künneth map: it is the
summand inclusion of `γ ⊗ c`, followed by the Künneth map and the unitor `k ⊗ k ≅ k`. -/
private lemma singularHomologyCrossBilinear_eq_singularHomologyKunneth (n : ℕ)
    (c : ((singularChains k).obj (of B)).homology n) :
    singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) (d + 1) n (d + 1 + n) rfl
        (singularHomologyTopCatSphereGenerator k d) c =
      ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + n)).map (λ_ (𝟙_ _)).hom).app _
        (singularHomologyKunneth (sphere.{w} (d + 1)) (of B) (𝟙_ (ModuleCat.{w} k)) (𝟙_ _)
          (d + 1 + n)
          (GradedObject.Monoidal.ιTensorObj
            (fun p ↦ ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj
              (sphere.{w} (d + 1)))
            (fun q ↦ ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj (of B))
            (d + 1) n (d + 1 + n) rfl (singularHomologyTopCatSphereGenerator k d ⊗ₜ c))) := by
  refine (singularHomologyCrossBilinear_apply k _ _ _ _ _ _ _ _).trans ?_
  exact (ConcreteCategory.congr_hom (ι_singularHomologyKunneth_assoc (sphere.{w} (d + 1)) (of B)
    (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) (d + 1 + n) (d + 1) n rfl
    (((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + n)).map (λ_ (𝟙_ _)).hom).app _))
    (singularHomologyTopCatSphereGenerator k d ⊗ₜ c)).symm

/-- **Crossing with the generator of a sphere is injective**: for the standard generator `γ` of
`H_{d+1}(Sᵈ⁺¹; k)`, the cross product `c ↦ γ × c` from `Hₙ(B; k)` to `H_{d+1+n}(Sᵈ⁺¹ × B; k)` is
injective, over any commutative ring `k` and for any space `B`, torsion classes included. -/
theorem injective_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator (n : ℕ) :
    Function.Injective
      (singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) (d + 1) n (d + 1 + n) rfl
        (singularHomologyTopCatSphereGenerator k d)) := by
  have := flat_singularHomology_sphere k (d := d)
  have := isIso_singularHomologyKunneth_of_flat (sphere.{w} (d + 1)) (of B)
    (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) (d + 1 + n)
  obtain ⟨f, hf⟩ := exists_linearMap_singularHomologyTopCatSphereGenerator_eq_one k (d := d)
  intro c c' h
  rw [singularHomologyCrossBilinear_eq_singularHomologyKunneth,
    singularHomologyCrossBilinear_eq_singularHomologyKunneth] at h
  have h' : (singularHomologyTopCatSphereGenerator k d ⊗ₜ[k] c :
      ((singularChains k).obj (sphere.{w} (d + 1))).homology (d + 1) ⊗[k]
        ((singularChains k).obj (of B)).homology n) =
      singularHomologyTopCatSphereGenerator k d ⊗ₜ[k] c' :=
    -- peel off, from the outside in, the unitor map (an isomorphism), the Künneth map (an
    -- isomorphism by flatness, `TopCat.isIso_singularHomologyKunneth_of_flat`) and the summand
    -- inclusion `GradedObject.Monoidal.ιTensorObj` of a coproduct; each is mono, so injective
    have hu := (ModuleCat.mono_iff_injective _).1 inferInstance h
    have hK := (ModuleCat.mono_iff_injective _).1 inferInstance hu
    (ModuleCat.mono_iff_injective _).1 inferInstance hK
  have key : ∀ x : ((singularChains k).obj (of B)).homology n,
      TensorProduct.lid k _ (TensorProduct.map f LinearMap.id
        ((singularHomologyTopCatSphereGenerator k d :
          ((singularChains k).obj (sphere.{w} (d + 1))).homology (d + 1)) ⊗ₜ[k] x)) = x := by
    intro x
    exact (congrArg (TensorProduct.lid k _) (TensorProduct.map_tmul f LinearMap.id _ x)).trans
      (by rw [TensorProduct.lid_tmul, hf, one_smul, LinearMap.id_apply])
  exact (key c).symm.trans ((congrArg (fun t ↦ TensorProduct.lid k _
    (TensorProduct.map f LinearMap.id t)) h').trans (key c'))

variable {B} in
/-- Every cross product of a class of the sphere with a class of `B` lies in the image of the
splitting map: a class of degree zero of the sphere is a multiple of the class of `x₀`, a class of
degree `d + 1` is a multiple of `γ`, and there are no other classes. -/
private lemma singularHomologyCrossBilinear_mem_range_singularHomologySphereProdMap
    (x₀ : sphere.{w} (d + 1)) (n p q : ℕ) (h : p + q = d + 1 + n)
    (a : ((singularChains k).obj (sphere.{w} (d + 1))).homology p)
    (b : ((singularChains k).obj (of B)).homology q) :
    singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) p q (d + 1 + n) h a b ∈
      LinearMap.range (singularHomologySphereProdMap k B x₀ n) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- the constant map at `x₀` fixes `a`, and its product with the identity of `B` factors
    -- through the projection to `B` followed by the slice at `x₀`
    obtain rfl : q = d + 1 + n := by omega
    let c : sphere.{w} (d + 1) ⟶ sphere.{w} (d + 1) := ofHom (ContinuousMap.const _ x₀)
    -- the functor statement with coefficients `ModuleCat.of k k` is by definition the statement
    -- for the induced map (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`)
    have hc : ContinuousMap.singularHomologyMap k 0 c.hom a = a :=
      congrArg (fun φ ↦ φ.hom a) (singularHomology₀_map_eq_id_of_pathConnectedSpace
        (C := ModuleCat.{w} k) (ModuleCat.of k k) c)
    have hnat := singularHomologyCrossBilinear_naturality k c (𝟙 (of B)) 0 _ _ h a b
    rw [hc, hom_id, ContinuousMap.singularHomologyMap_id] at hnat
    refine ⟨(ContinuousMap.singularHomologyMap k _ ContinuousMap.snd
      (singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) 0 _ _ h a b), 0), ?_⟩
    rw [singularHomologySphereProdMap_apply, map_zero, add_zero,
      ← ContinuousMap.singularHomologyMap_comp]
    exact hnat
  · by_cases hp' : p = d + 1
    · -- `a` is a multiple of the generator
      subst hp'
      obtain rfl : q = n := by omega
      obtain ⟨r, rfl⟩ := exists_eq_smul_singularHomologyTopCatSphereGenerator k d a
      refine ⟨(0, r • b), ?_⟩
      rw [singularHomologySphereProdMap_apply, map_zero, zero_add, map_smul]
      exact (LinearMap.map_smul₂ _ r _ b).symm
    · -- the homology of the sphere vanishes in the other positive degrees
      obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      have hz := ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_topCatSphere_of_ne
        (C := ModuleCat.{w} k) (ModuleCat.of k k) (n := d + 1) (q := j) hp')
      rw [show a = 0 from @Subsingleton.elim _ hz a 0, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _

/-- **The splitting map is onto**: every class of `H_{d+1+n}(Sᵈ⁺¹ × B; k)` is
`(x₀, ·)_* a + γ × c` for some `a ∈ H_{d+1+n}(B; k)` and `c ∈ Hₙ(B; k)`. -/
theorem surjective_singularHomologySphereProdMap (x₀ : sphere.{w} (d + 1)) (n : ℕ) :
    Function.Surjective (singularHomologySphereProdMap k B x₀ n) := by
  have := flat_singularHomology_sphere k (d := d)
  -- the Künneth map followed by the unitor `k ⊗ k ≅ k` is an isomorphism
  let K := singularHomologyKunneth (sphere.{w} (d + 1)) (of B) (𝟙_ (ModuleCat.{w} k)) (𝟙_ _)
    (d + 1 + n) ≫ ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + n)).map
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (sphere.{w} (d + 1) ⊗ of B)
  have : IsIso (singularHomologyKunneth (sphere.{w} (d + 1)) (of B) (𝟙_ (ModuleCat.{w} k))
    (𝟙_ _) (d + 1 + n)) := isIso_singularHomologyKunneth_of_flat _ _ _ _ _
  have : Epi K := inferInstance
  -- the quotient by the image kills every cross product, hence the image of the Künneth map
  let Q : ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + n)).obj
      (𝟙_ (ModuleCat.{w} k))).obj (sphere.{w} (d + 1) ⊗ of B) ⟶
      ModuleCat.of k (_ ⧸ LinearMap.range (singularHomologySphereProdMap k B x₀ n)) :=
    ModuleCat.ofHom (LinearMap.range (singularHomologySphereProdMap k B x₀ n)).mkQ
  have hQ : K ≫ Q = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    simp only [K, Category.assoc]
    rw [ι_singularHomologyKunneth_assoc, Limits.comp_zero]
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    have hab :=
      singularHomologyCrossBilinear_mem_range_singularHomologySphereProdMap k x₀ n p q h a b
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      Q]
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((singularHomologyCrossBilinear_apply k _ _ p q _ h a b).symm ▸ hab)
  have hQ0 : Q = 0 := (cancel_epi K).1 (hQ.trans (Limits.comp_zero).symm)
  intro y
  rw [← LinearMap.mem_range, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  exact congrArg (fun φ ↦ φ.hom y) hQ0

/-- **The Künneth splitting for a sphere factor**: over any commutative ring `k` and for any space
`B`, `(a, c) ↦ (x₀, ·)_* a + γ × c` is a bijection
`H_{d+1+n}(B; k) × Hₙ(B; k) → H_{d+1+n}(Sᵈ⁺¹ × B; k)`. -/
theorem bijective_singularHomologySphereProdMap (x₀ : sphere.{w} (d + 1)) (n : ℕ) :
    Function.Bijective (singularHomologySphereProdMap k B x₀ n) := by
  refine ⟨fun x y hxy ↦ ?_, surjective_singularHomologySphereProdMap k B x₀ n⟩
  have h1 : x.1 = y.1 := by
    simpa only [singularHomologyMap_snd_singularHomologySphereProdMap] using congrArg
      (ContinuousMap.singularHomologyMap k (d + 1 + n)
        (ContinuousMap.snd : C(sphere.{w} (d + 1) × B, B))) hxy
  refine Prod.ext h1 (injective_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator
    k B (d := d) n ?_)
  rw [singularHomologySphereProdMap_apply, singularHomologySphereProdMap_apply, h1] at hxy
  exact add_left_cancel hxy

/-- **The Künneth splitting for a sphere factor**, as a linear equivalence
`H_{d+1+n}(B; k) × Hₙ(B; k) ≃ H_{d+1+n}(Sᵈ⁺¹ × B; k)`, `(a, c) ↦ (x₀, ·)_* a + γ × c`, where `γ`
is the standard generator of `H_{d+1}(Sᵈ⁺¹; k)`. Its inverse has first component the image under
the projection to `B` (`TopCat.fst_singularHomologySphereProdEquiv_symm_apply`). -/
def singularHomologySphereProdEquiv (x₀ : sphere.{w} (d + 1)) (n : ℕ) :
    (((singularChains k).obj (of B)).homology (d + 1 + n) ×
        ((singularChains k).obj (of B)).homology n) ≃ₗ[k]
      ((singularChains k).obj (of (sphere.{w} (d + 1) × B))).homology (d + 1 + n) :=
  LinearEquiv.ofBijective _ (bijective_singularHomologySphereProdMap k B x₀ n)

variable {B} in
/-- The splitting equivalence is the splitting map `TopCat.singularHomologySphereProdMap`. -/
@[simp]
theorem singularHomologySphereProdEquiv_apply (x₀ : sphere.{w} (d + 1)) {n : ℕ}
    (x : ((singularChains k).obj (of B)).homology (d + 1 + n) ×
      ((singularChains k).obj (of B)).homology n) :
    singularHomologySphereProdEquiv k B x₀ n x = singularHomologySphereProdMap k B x₀ n x := by
  rw [singularHomologySphereProdEquiv, LinearEquiv.ofBijective_apply]

variable {B} in
/-- The first component of the inverse of the splitting is the projection to `B`. -/
@[simp]
theorem fst_singularHomologySphereProdEquiv_symm_apply (x₀ : sphere.{w} (d + 1)) {n : ℕ}
    (y : ((singularChains k).obj (of (sphere.{w} (d + 1) × B))).homology (d + 1 + n)) :
    ((singularHomologySphereProdEquiv k B x₀ n).symm y).1 =
      ContinuousMap.singularHomologyMap k (d + 1 + n)
        (ContinuousMap.snd : C(sphere.{w} (d + 1) × B, B)) y := by
  conv_rhs => rw [← (singularHomologySphereProdEquiv k B x₀ n).apply_symm_apply y]
  rw [singularHomologySphereProdEquiv_apply, singularHomologyMap_snd_singularHomologySphereProdMap]

variable {B} in
/-- **The cross products with the generator of a sphere are the classes killed by the
projection**: a class of `H_{d+1+n}(Sᵈ⁺¹ × B; k)` is `γ × c` for some `c ∈ Hₙ(B; k)` exactly when
its image in `H_{d+1+n}(B; k)` vanishes. -/
theorem mem_range_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator_iff
    {n : ℕ} (y : ((singularChains k).obj (of (sphere.{w} (d + 1) × B))).homology (d + 1 + n)) :
    y ∈ LinearMap.range (singularHomologyCrossBilinear k (sphere.{w} (d + 1)) (of B) (d + 1) n
        (d + 1 + n) rfl (singularHomologyTopCatSphereGenerator k d)) ↔
      ContinuousMap.singularHomologyMap k (d + 1 + n)
        (ContinuousMap.snd : C(sphere.{w} (d + 1) × B, B)) y = 0 := by
  obtain ⟨x, rfl⟩ := surjective_singularHomologySphereProdMap k B (Classical.arbitrary _) n y
  rw [singularHomologyMap_snd_singularHomologySphereProdMap]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨x.2, ?_⟩⟩
  · have := congrArg (ContinuousMap.singularHomologyMap k (d + 1 + n)
      (ContinuousMap.snd : C(sphere.{w} (d + 1) × B, B))) hc
    rw [singularHomologyMap_snd_singularHomologySphereProdMap] at this
    exact this.symm.trans (singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero k
      (A := sphere.{w} (d + 1)) (B := B) (rfl : d + 1 + n = d + 1 + n) (by omega)
      (singularHomologyTopCatSphereGenerator k d) c)
  · rw [singularHomologySphereProdMap_apply, h, map_zero, zero_add]

end Splitting

end TopCat
