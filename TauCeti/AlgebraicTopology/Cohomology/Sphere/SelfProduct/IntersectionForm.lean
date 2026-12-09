/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological

/-!
# The intersection form of a product of two `2`-spheres

Let `M` and `N` be closed oriented surfaces homeomorphic to the `2`-sphere, such as the Riemann
sphere `OnePoint ℂ` with the orientation of its complex structure, and give `M × N` the product
orientation, `M` first (`TauCeti.HomologicalOrientation.prod`). This file computes the
intersection form of the four-manifold `M × N`
(`TauCeti.HomologicalOrientation.intersectionForm`) on the classes of the two rulings,

`A = [M × {q}]`, the image of the fundamental class of `M` under `x ↦ (x, q)`, and
`B = [{p} × N]`, the image of the fundamental class of `N` under `y ↦ (p, y)`:

* `A · A' = 0` for the classes `A`, `A'` of any two horizontal slices
  (`TauCeti.HomologicalOrientation.`
  `intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const`),
  and likewise `B · B' = 0`
  (`TauCeti.HomologicalOrientation.`
  `intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk`);
* `A · B = 1`
  (`TauCeti.HomologicalOrientation.`
  `intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk`);
* every class `y ∈ H₂(M × N; ℤ)` is `y = (B · y) A + (A · y) B`
  (`TauCeti.HomologicalOrientation.eq_intersectionForm_prod_smul_mapFundamentalClass_add_smul`),
  so `A` and `B` span `H₂(M × N; ℤ)` and the intersection form is the hyperbolic plane in them.

Two distinct leaves of one ruling are disjoint, and a leaf of one ruling meets a leaf of the other
transversally in one point; these are the homological counterparts of those two facts, the
intersection numbers with which Gromov's analysis of the pseudoholomorphic spheres in the two ruling
classes of `S² × S²` starts. The values hold for all orientations of `M` and `N` and all
homeomorphisms with the sphere: a homeomorphism `h` of a closed connected oriented manifold with
the standard sphere carries its fundamental class to the standard generator `γ` or to `-γ`
(`TauCeti.HomologicalOrientation.map_intFundamentalClass_eq_or_eq_neg`), and the two signs cancel in
`A · B`.

The proof transports the computation of the cup pairing of the product of two standard spheres
(`TauCeti.singularCohomologySphereSelfProdBasis`,
`TauCeti.toMatrix_singularCupPairing_sphereSelfProd`) along the homeomorphism `h₁ × h₂`. The
pullbacks `e₀`, `e₁` of the two factor classes form a basis of `H²(M × N; ℤ)`, so their
Poincaré duals `a₀`, `a₁` span `H₂(M × N; ℤ)`. Since the fundamental class of `M × N` is the cross
product `[M] × [N]` (`TauCeti.HomologicalOrientation.intFundamentalClass_prod`), the cup pairing
gives `aᵢ · aᵢ = 0` and `a₀ · a₁ = σ = ±1`. Evaluating `e₀` and `e₁` on `A` and `B` gives
`A = ±a₁` and `B = ±a₀`.

## Main results

* `TauCeti.HomologicalOrientation.map_intFundamentalClass_eq_or_eq_neg`: a homeomorphism onto the
  standard sphere carries the integral fundamental class to `± γ`.
* `TauCeti.HomologicalOrientation.`
  `intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const`,
  `TauCeti.HomologicalOrientation.`
  `intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk`:
  the classes of the leaves of each ruling have intersection number zero.
* `TauCeti.HomologicalOrientation.`
  `intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk`:
  the classes of two leaves of the two rulings have intersection number one.
* `TauCeti.HomologicalOrientation.eq_intersectionForm_prod_smul_mapFundamentalClass_add_smul`: the
  classes of the two rulings span `H₂(M × N; ℤ)`, with coordinates given by intersection numbers.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cohomology ring of `S² × S²`) and Section 3.3 (Poincaré duality).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the two rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), §9.4.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module

namespace TauCeti.HomologicalOrientation

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the Kronecker, cup and cap products use the first.
attribute [local instance 1100] ModuleCat.instLinear

/-! ### A homeomorphism with the standard sphere -/

section Sphere

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
  (o : HomologicalOrientation M E (d + 1)) (hn : finrank ℝ E = d + 1)

/-- **A homeomorphism with the standard sphere carries the fundamental class to `± γ`.** For a
compact oriented `(d + 1)`-manifold `M` and a homeomorphism `h` of `M` with the standard sphere
`Sᵈ⁺¹`, the image `h_*[M]_ℤ` of the integral fundamental class is the standard generator `γ` of
`H_{d+1}(Sᵈ⁺¹; ℤ)` or its negative. -/
theorem map_intFundamentalClass_eq_or_eq_neg (h : M ≃ₜ TopCat.sphere.{0} (d + 1)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hn) =
        singularHomologyTopCatSphereGenerator ℤ d ∨
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hn) =
        -singularHomologyTopCatSphereGenerator ℤ d := by
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  set H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)
  obtain ⟨x, hx⟩ := exists_eq_smul_singularHomologyTopCatSphereGenerator ℤ d
    ((H.map (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hn))
  -- `κ` evaluates the dual class `θ` of `γ`, with `κ γ = 1`.
  set κ := ConcreteCategory.hom ((TopCat.sphere.{0} (d + 1)).singularKronecker ℤ (d + 1)
    (singularCohomologyTopCatSphereGenerator ℤ d))
  have hκ : κ (singularHomologyTopCatSphereGenerator ℤ d) = 1 :=
    singularKronecker_singularCohomologyTopCatSphereGenerator ℤ d
  -- The composite `L : ℤ → ℤ`, `c ↦ ⟨θ, h_* (c [M])⟩`, is multiplication by `x`.
  set L := κ ∘ₗ (H.map (TopCat.ofHom h.toContinuousMap)).hom ∘ₗ
    (o.intFundamentalClassEquiv hn).toLinearMap
  have hL (c : ℤ) : L c = c * x := by
    have h1 : L 1 = x := by
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        intFundamentalClassEquiv_apply, one_smul]
      rw [hx, LinearMap.map_smul, hκ, smul_eq_mul, mul_one]
    rw [← h1, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  -- Some `c [M]` is `(h⁻¹)_* γ`, and `h_* (h⁻¹)_* γ = γ`, so `c x = 1`.
  obtain ⟨c, hc⟩ := (o.intFundamentalClassEquiv hn).surjective
    ((H.map (TopCat.ofHom h.symm.toContinuousMap)).hom (singularHomologyTopCatSphereGenerator ℤ d))
  have hid : (H.map (TopCat.ofHom h.toContinuousMap)).hom
      ((H.map (TopCat.ofHom h.symm.toContinuousMap)).hom
        (singularHomologyTopCatSphereGenerator ℤ d)) =
      singularHomologyTopCatSphereGenerator ℤ d := by
    have : TopCat.ofHom h.symm.toContinuousMap ≫ TopCat.ofHom h.toContinuousMap = 𝟙 _ := by
      ext y
      exact h.apply_symm_apply y
    rw [← ModuleCat.comp_apply, ← H.map_comp, this, H.map_id, ModuleCat.id_apply]
  have h2 : L c = 1 := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hc, hid, hκ]
  rw [hL] at h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  -- The scalar action in `hx` is that of the module structure of the homology object.
  · exact Or.inl (hx.trans (@one_smul ℤ _ _ (ModuleCat.isModule _).toMulAction _))
  · exact Or.inr (hx.trans (@neg_one_smul ℤ _ _ _ (ModuleCat.isModule _) _))

end Sphere

/-! ### The intersection form of a product of two spheres -/

section Product

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (E × F) (M × N)]
  (o₁ : HomologicalOrientation M E 2) (o₂ : HomologicalOrientation N F 2)
  (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
  (h₁ : M ≃ₜ TopCat.sphere.{0} 2) (h₂ : N ≃ₜ TopCat.sphere.{0} 2)

omit [ChartedSpace (E × F) (M × N)] in
/-- The map `h₁ × h₂` from `M × N` to the product of two standard spheres. -/
private abbrev sphereProdHom (h₁ : M ≃ₜ TopCat.sphere.{0} 2) (h₂ : N ≃ₜ TopCat.sphere.{0} 2) :
    TopCat.of (M × N) ⟶ TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2 :=
  TopCat.ofHom (h₁.toContinuousMap.prodMap h₂.toContinuousMap)

omit [ChartedSpace (E × F) (M × N)] in
/-- The pullback `eᵢ` along `h₁ × h₂` of the `i`-th factor class of the product of two standard
spheres. -/
private abbrev factorClass (h₁ : M ≃ₜ TopCat.sphere.{0} 2) (h₂ : N ≃ₜ TopCat.sphere.{0} 2)
    (i : Fin 2) :
    (TopCat.of (M × N)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 :=
  TopCat.singularCohomologyMap (sphereProdHom h₁ h₂) 2 (singularCohomologySphereSelfProdBasis ℤ 1 i)

/-- The value `⟨θ, h_*[P]_ℤ⟩ = ±1` of the dual class `θ` of the standard generator of
`H₂(S²; ℤ)` on the image of the fundamental class of a surface `P` under a homeomorphism `h` with
the standard sphere. -/
private abbrev generatorPairing {P E' : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' P]
    (o : HomologicalOrientation P E' 2) (hP : finrank ℝ E' = 2)
    (h : P ≃ₜ TopCat.sphere.{0} 2) : ℤ :=
  ((TopCat.sphere.{0} 2).singularKronecker ℤ 2 (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hP))

private theorem generatorPairing_mul_self {P E' : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' P] (o : HomologicalOrientation P E' 2) (hP : finrank ℝ E' = 2)
    (h : P ≃ₜ TopCat.sphere.{0} 2) :
    generatorPairing o hP h * generatorPairing o hP h = 1 := by
  have hθ : ((TopCat.sphere.{0} 2).singularKronecker ℤ 2
      (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
        (singularHomologyTopCatSphereGenerator ℤ 1) = 1 :=
    singularKronecker_singularCohomologyTopCatSphereGenerator ℤ 1
  rcases map_intFundamentalClass_eq_or_eq_neg o hP h with h' | h' <;>
  · simp only [generatorPairing]
    rw [h']
    simp [hθ]

/-- The Poincaré duals `a₀`, `a₁` of the factor classes span `H₂(M × N; ℤ)`. -/
private theorem exists_eq_zsmul_add_zsmul (y : secondHomology (M × N)) :
    ∃ c₀ c₁ : ℤ, y =
      c₀ • (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
        (factorClass h₁ h₂ 0) +
      c₁ • (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
        (factorClass h₁ h₂ 1) := by
  have hX : finrank ℝ (E × F) = 2 + 2 := by rw [finrank_prod, hE, hF]
  obtain ⟨e, rfl⟩ := ((prod hE o₁ o₂).secondPoincareDualEquiv hX rfl).surjective y
  set b := singularCohomologySphereSelfProdBasis ℤ 1
  -- `e` is pulled back along `h₁ × h₂` from the product of two standard spheres.
  let Ginv : TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2 ⟶ TopCat.of (M × N) :=
    TopCat.ofHom (h₁.symm.toContinuousMap.prodMap h₂.symm.toContinuousMap)
  set e' := TopCat.singularCohomologyMap Ginv 2 e
  have he : e = TopCat.singularCohomologyMap (sphereProdHom h₁ h₂) 2 e' := by
    have : sphereProdHom h₁ h₂ ≫ Ginv = 𝟙 _ := by
      ext ⟨x, y⟩
      · exact h₁.symm_apply_apply x
      · exact h₂.symm_apply_apply y
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, this,
      TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]
  refine ⟨b.repr e' 0, b.repr e' 1, ?_⟩
  rw [he]
  conv_lhs => rw [← b.sum_repr e']
  rw [Fin.sum_univ_two, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
    LinearEquiv.map_smul, LinearEquiv.map_smul]
  -- The scalar actions of the module structure of `secondHomology` and of `ℤ` agree.
  exact congrArg₂ (· + ·) (int_smul_eq_zsmul _ _ _) (int_smul_eq_zsmul _ _ _)

/-- The map `h₁ × h₂` carries the fundamental class `[M] × [N]` of `M × N` to the cross product
`h₁_*[M] × h₂_*[N]`. -/
private theorem map_intFundamentalClass_prod :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (sphereProdHom h₁ h₂)).hom
      ((prod hE o₁ o₂).intFundamentalClass (by rw [finrank_prod, hE, hF])) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 + 2)).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
        (TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2)
        (TopCat.singularHomologyCross (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)
          (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 2 2 (2 + 2) rfl
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom h₁.toContinuousMap)).hom (o₁.intFundamentalClass hE) ⊗ₜ
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom h₂.toContinuousMap)).hom (o₂.intFundamentalClass hF))) := by
  rw [intFundamentalClass_prod hE hF o₁ o₂]
  have h := TopCat.singularHomologyCrossBilinear_naturality ℤ (TopCat.ofHom h₁.toContinuousMap)
    (TopCat.ofHom h₂.toContinuousMap) 2 2 (2 + 2) rfl (o₁.intFundamentalClass hE)
    (o₂.intFundamentalClass hF)
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h
  exact h.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 2 2 (2 + 2) rfl _ _)

include hF in
private theorem intersectionForm_factorClass_self (i : Fin 2) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ i))
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ i)) = 0 := by
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality,
    TopCat.singularCupPairing_apply, singularCup_sphereSelfProd_basis_self]
  simp

include hF in
private theorem intersectionForm_factorClass_zero_one :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0))
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1)) =
      generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ := by
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality,
    map_intFundamentalClass_prod o₁ o₂ hE hF h₁ h₂]
  -- The coefficient modules `𝟙_ (ModuleCat ℤ)` and `ModuleCat.of ℤ ℤ` of the two evaluations agree
  -- by definition.
  exact singularCupPairing_sphereSelfProd_basis_zero_one_singularHomologyCross ℤ 1 _ _

include hF in
private theorem intersectionForm_factorClass_one_zero :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1))
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0)) =
      generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ := by
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality,
    TopCat.singularCupPairing_gradedComm _ ℤ rfl rfl,
    map_intFundamentalClass_prod o₁ o₂ hE hF h₁ h₂,
    show (-1 : ℤ) ^ (2 * 2) = 1 by norm_num, one_mul]
  -- The coefficient modules `𝟙_ (ModuleCat ℤ)` and `ModuleCat.of ℤ ℤ` of the two evaluations agree
  -- by definition.
  exact singularCupPairing_sphereSelfProd_basis_zero_one_singularHomologyCross ℤ 1 _ _

omit [ChartedSpace (E × F) (M × N)] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The Kronecker pairing of a factor class with the class of a map `f : P → M × N` from a closed
oriented surface. -/
private theorem kronecker_factorClass_mapFundamentalClass {P E' : Type} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [ChartedSpace E' P] (o : HomologicalOrientation P E' 2)
    (hP : finrank ℝ E' = 2) (f : C(P, M × N)) (i : Fin 2) :
    ((TopCat.of (M × N)).singularKronecker ℤ 2 (factorClass h₁ h₂ i)).hom
        ((uliftIntHomologyIso (TopCat.of (M × N)) 2).hom.hom (o.mapFundamentalClass hP f)) =
      ((TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).singularKronecker ℤ 2
          (singularCohomologySphereSelfProdBasis ℤ 1 i)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom f ≫ sphereProdHom h₁ h₂)).hom (o.intFundamentalClass hP)) := by
  have hf : (uliftIntHomologyIso (TopCat.of (M × N)) 2).hom.hom (o.mapFundamentalClass hP f) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hP) := by
    rw [uliftIntHomologyIso_hom]
    exact o.map_uliftIntIso_mapFundamentalClass hP f
  rw [hf, factorClass, TopCat.singularKronecker_naturality, Functor.map_comp]
  -- The coefficient modules `𝟙_ (ModuleCat ℤ)` and `ModuleCat.of ℤ ℤ` agree by definition.
  rfl

/-- The Kronecker pairing of the `i`-th factor class of the product of two standard spheres with
the image of a class under a map `g` is the pairing of `θ` with its image under the `i`-th
projection of `g`. -/
private theorem kronecker_sphereSelfProdBasis_map {P : TopCat.{0}}
    (g : P ⟶ TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj P) :
    ((TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).singularKronecker ℤ 2
          (singularCohomologySphereSelfProdBasis ℤ 1 0)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map g).hom x) =
      ((TopCat.sphere.{0} 2).singularKronecker ℤ 2
          (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (g ≫ SemiCartesianMonoidalCategory.fst _ _)).hom x) ∧
    ((TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).singularKronecker ℤ 2
          (singularCohomologySphereSelfProdBasis ℤ 1 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map g).hom x) =
      ((TopCat.sphere.{0} 2).singularKronecker ℤ 2
          (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (g ≫ SemiCartesianMonoidalCategory.snd _ _)).hom x) := by
  rw [singularCohomologySphereSelfProdBasis_zero, singularCohomologySphereSelfProdBasis_one,
    TopCat.singularKronecker_naturality, TopCat.singularKronecker_naturality, Functor.map_comp,
    Functor.map_comp]
  -- The coefficient modules `𝟙_ (ModuleCat ℤ)` and `ModuleCat.of ℤ ℤ` agree by definition.
  exact ⟨rfl, rfl⟩

include hF in
/-- Every class `y` of `H₂(M × N; ℤ)` has coordinates `σ (a₁ · y)` and `σ (a₀ · y)` in the
Poincaré duals `a₀`, `a₁` of the factor classes, where `σ = a₀ · a₁ = ±1`. -/
private theorem eq_factorClass_decomposition (y : secondHomology (M × N)) :
    y = (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
          (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
            ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
              (factorClass h₁ h₂ 1)) y) •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0) +
      (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
          (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
            ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
              (factorClass h₁ h₂ 0)) y) •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1) := by
  obtain ⟨c₀, c₁, hy⟩ := exists_eq_zsmul_add_zsmul o₁ o₂ hE hF h₁ h₂ y
  conv_rhs => rw [hy]
  simp only [map_add, map_zsmul, smul_eq_mul]
  rw [intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂ 0,
    intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂ 1,
    intersectionForm_factorClass_zero_one o₁ o₂ hE hF h₁ h₂,
    intersectionForm_factorClass_one_zero o₁ o₂ hE hF h₁ h₂]
  -- With `σ = a₀ · a₁` and `σ² = 1`, the coefficients are `c₀` and `c₁`.
  have hσ : generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
      (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂) = 1 := by
    rw [mul_mul_mul_comm, generatorPairing_mul_self, generatorPairing_mul_self, one_mul]
  rw [show ∀ a b : ℤ, a * (b * a + c₁ * 0) = b * (a * a) by intro a b; ring,
    show ∀ a : ℤ, a * (c₀ * 0 + c₁ * a) = c₁ * (a * a) by intro a; ring, hσ, mul_one, mul_one]
  exact hy

/-- The class `A = [M × {q}]` is `t₂ a₁`, for `t₂ = ⟨θ, h₂_*[N]⟩`. -/
private theorem mapFundamentalClass_prodMk_const_eq (q : N) :
    o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) =
      generatorPairing o₂ hF h₂ •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1) := by
  -- `A` pairs with `e₀` through `h₁`, and with `e₁` through the constant map at `h₂ q`.
  have h₀ := (kronecker_sphereSelfProdBasis_map (TopCat.ofHom
    ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) ≫ sphereProdHom h₁ h₂)
    (o₁.intFundamentalClass hE)).1
  have h₁' := (kronecker_sphereSelfProdBasis_map (TopCat.ofHom
    ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) ≫ sphereProdHom h₁ h₂)
    (o₁.intFundamentalClass hE)).2
  have hsnd : (TopCat.ofHom ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) ≫
      sphereProdHom h₁ h₂) ≫ SemiCartesianMonoidalCategory.snd _ _ =
      TopCat.ofHom (ContinuousMap.const M (h₂ q)) := rfl
  rw [hsnd, singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero] at h₁'
  conv_lhs => rw [eq_factorClass_decomposition o₁ o₂ hE hF h₁ h₂
    (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)))]
  rw [intersectionForm_secondPoincareDualEquiv_left, intersectionForm_secondPoincareDualEquiv_left,
    kronecker_factorClass_mapFundamentalClass, kronecker_factorClass_mapFundamentalClass, h₀, h₁']
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, mul_zero, zero_smul, zero_add]
  rw [mul_right_comm]
  -- The composite of `x ↦ (x, q)`, `h₁ × h₂` and the first projection is `h₁`.
  exact congrArg (· • _) ((congrArg (· * generatorPairing o₂ hF h₂)
    (generatorPairing_mul_self o₁ hE h₁)).trans (one_mul _))

/-- The class `B = [{p} × N]` is `t₁ a₀`, for `t₁ = ⟨θ, h₁_*[M]⟩`. -/
private theorem mapFundamentalClass_const_prodMk_eq (p : M) :
    o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) =
      generatorPairing o₁ hE h₁ •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0) := by
  -- `B` pairs with `e₀` through the constant map at `h₁ p`, and with `e₁` through `h₂`.
  have h₀ := (kronecker_sphereSelfProdBasis_map (TopCat.ofHom
    ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) ≫ sphereProdHom h₁ h₂)
    (o₂.intFundamentalClass hF)).1
  have h₁' := (kronecker_sphereSelfProdBasis_map (TopCat.ofHom
    ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) ≫ sphereProdHom h₁ h₂)
    (o₂.intFundamentalClass hF)).2
  have hfst : (TopCat.ofHom ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) ≫
      sphereProdHom h₁ h₂) ≫ SemiCartesianMonoidalCategory.fst _ _ =
      TopCat.ofHom (ContinuousMap.const N (h₁ p)) := rfl
  rw [hfst, singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero] at h₀
  conv_lhs => rw [eq_factorClass_decomposition o₁ o₂ hE hF h₁ h₂
    (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)))]
  rw [intersectionForm_secondPoincareDualEquiv_left, intersectionForm_secondPoincareDualEquiv_left,
    kronecker_factorClass_mapFundamentalClass, kronecker_factorClass_mapFundamentalClass, h₀, h₁']
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, mul_zero, zero_smul, add_zero]
  rw [mul_assoc]
  -- The composite of `y ↦ (p, y)`, `h₁ × h₂` and the second projection is `h₂`.
  exact congrArg (· • _) ((congrArg (generatorPairing o₁ hE h₁ * ·)
    (generatorPairing_mul_self o₂ hF h₂)).trans (mul_one _))

include h₁ h₂ in
/-- **Distinct horizontal slices of a product of two spheres do not intersect homologically.**
For closed oriented surfaces `M` and `N` homeomorphic to the `2`-sphere and the product
orientation of `M × N`, the classes `[M × {q}]` and `[M × {q'}]` of any two horizontal slices
have intersection number `0`. In particular `[M × {q}]` has square `0`. -/
theorem intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const (q q' : N) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)))
        (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q'))) =
      0 := by
  rw [mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q,
    mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q']
  simp only [map_zsmul, LinearMap.smul_apply,
    intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂, smul_zero]

include h₁ h₂ in
/-- **Distinct vertical slices of a product of two spheres do not intersect homologically.**
For closed oriented surfaces `M` and `N` homeomorphic to the `2`-sphere and the product
orientation of `M × N`, the classes `[{p} × N]` and `[{p'} × N]` of any two vertical slices have
intersection number `0`. In particular `[{p} × N]` has square `0`. -/
theorem intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk (p p' : M) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)))
        (o₂.mapFundamentalClass hF ((ContinuousMap.const N p').prodMk (ContinuousMap.id N))) =
      0 := by
  rw [mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p,
    mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p']
  simp only [map_zsmul, LinearMap.smul_apply,
    intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂, smul_zero]

include h₁ h₂ in
/-- **A horizontal and a vertical slice of a product of two spheres meet once.** For closed
oriented surfaces `M` and `N` homeomorphic to the `2`-sphere and the product orientation of
`M × N`, the classes `[M × {q}]` and `[{p} × N]` have intersection number `1`. -/
theorem intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk (q : N) (p : M) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)))
        (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N))) =
      1 := by
  rw [mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q,
    mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p]
  simp only [map_zsmul, LinearMap.smul_apply,
    intersectionForm_factorClass_one_zero o₁ o₂ hE hF h₁ h₂, smul_eq_mul]
  linear_combination (generatorPairing o₂ hF h₂ * generatorPairing o₂ hF h₂) *
      generatorPairing_mul_self o₁ hE h₁ + generatorPairing_mul_self o₂ hF h₂

include h₁ h₂ in
/-- **The slices of a product of two spheres span its second homology.** For closed oriented
surfaces `M` and `N` homeomorphic to the `2`-sphere and the product orientation of `M × N`, every
class `y ∈ H₂(M × N; ℤ)` is `y = (B · y) A + (A · y) B` for the classes `A = [M × {q}]` and
`B = [{p} × N]` of a horizontal and a vertical slice. -/
theorem eq_intersectionForm_prod_smul_mapFundamentalClass_add_smul (q : N) (p : M)
    (y : secondHomology (M × N)) :
    y = (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
          (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N))) y •
        o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) +
      (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
          (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q))) y •
        o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) := by
  rw [mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q,
    mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p]
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
  conv_lhs => rw [eq_factorClass_decomposition o₁ o₂ hE hF h₁ h₂ y]
  rw [add_comm]
  congr 2 <;> ring

end Product

end TauCeti.HomologicalOrientation
