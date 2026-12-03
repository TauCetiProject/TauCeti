/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# The local cross product of oriented local orientations

The local cross product (`TauCeti.localHomologyCross`) and the ordered product of orientations
(`Orientation.prod`, listing a basis of the first factor before one of the second) give two
products of local orientations. They differ by the Koszul sign of the dimensions.

* **Vector spaces.** For real normed spaces `E` and `F` of dimensions `m + 1` and `n + 1` and local
  orientations `z` of `E` and `z'` of `F` at the origin, the local cross product of `z` and `z'`,
  read in the local homology of `E × F` at the origin, is `(-1) ^ ((m + 1) (n + 1))` times their
  ordered product `TauCeti.LocalOrientation.prod`, the local orientation selected by the product
  of the orientations selecting `z` and `z'`
  (`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`). On the
  Euclidean models this is the cross product of the standard generators computed through cubes
  (`singularHomologyMap_euclideanULiftAppendEquiv_singularHomologyKunnethPair_stdULiftGenerator`);
  every other case is transported along continuous linear equivalences, under which the local
  cross product is natural (`TauCeti.localHomologyCross_comp_localHomologyMap`).
* **Oriented charts.** For charts `φ` of `M` at `x` and `ψ` of `N` at `y`, with values in real
  inner product spaces oriented by `ν` and `ν'`, the local cross product of the local orientations
  they select is `(-1) ^ ((m + 1) (n + 1))` times the local orientation selected by the product
  orientation of `ν` and `ν'` in the product chart
  (`TauCeti.localHomologyCross_localOrientationOfOrientedChart`). The two sides are compared
  after pulling back to the product of the chart sources and pushing forward along the centred
  charts, where the oriented-chart local orientations become the local orientations of the models
  (`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`).

The chart statement is the local input for comparing the homological orientation of a product of
smooth oriented manifolds with the product of their homological orientations.

## Main results

* `TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`: the local cross
  product of local orientations of vector spaces is the Koszul sign times their ordered product.
* `TauCeti.localHomologyCross_localOrientationOfOrientedChart`: the same comparison for the local
  orientations selected by oriented charts.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set TopPair

namespace TauCeti

section Model

/-- The origin of `E × F` lies in `{0} × {0}`. -/
theorem singleton_zero_subset_prod_singleton_zero (E F : Type*) [Zero E] [Zero F] :
    ({0} : Set (E × F)) ⊆ {0} ×ˢ {0} :=
  singleton_subset_iff.2 ⟨mem_singleton _, mem_singleton _⟩

/-- The product pair `(ℝᵃ⁺¹, ℝᵃ⁺¹ ∖ {0}) × (ℝᵇ⁺¹, ℝᵇ⁺¹ ∖ {0})`, restricted to the origin and
carried by the concatenation of coordinates, is the map of pairs given by the concatenation. -/
private theorem prodPairIso_hom_comp_euclideanULiftAppendEquiv (a b : ℕ) :
    (prodPairIso ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1)))))
        ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1)))))).hom ≫
      TopPair.ofSubsetMap (𝟙 (TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1))) ×
          EuclideanSpace ℝ (ULift.{0} (Fin (b + 1))))))
        (compl_subset_compl.2 (singleton_zero_subset_prod_singleton_zero _ _)) ≫
      (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1)).complZeroPairIso.hom =
      TopPair.ofSubsetMap (X := TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1)))) ⊗
            TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1)))))
          (TopCat.ofHom (X := ↑(TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1)))) ⊗
            TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1))))))
            (ContinuousMap.ofClass (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1))))
          (euclideanULiftAppendEquiv_mapsTo (a + 1) (b + 1)) :=
  TopPair.hom_ext_of_fst _ (by
    rw [ContinuousLinearEquiv.complZeroPairIso_hom]
    -- `erw`: the maps of pairs are typed on `TopCat.of` spaces and on the tensor product of
    -- `TopCat`, which agree only after unfolding `TopPair.ofSubset`.
    erw [Hom.fst_comp, Hom.fst_comp, prodPairIso_hom_fst, ofSubsetMap_fst, ofSubsetMap_fst,
      ofSubsetMap_fst]
    rfl)

/-- The cross product of the standard local orientations of `ℝᵃ⁺¹` and `ℝᵇ⁺¹` is
`(-1) ^ ((a + 1) (b + 1))` times their ordered product. -/
private theorem localHomologyCross_stdULiftOrientation (a b : ℕ) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_zero_subset_prod_singleton_zero (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1))))
          (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1))))) (a + 1 + (b + 1))
        (localHomologyCross {0} {0} (a + 1) (b + 1)
          (((stdULiftOrientation.{0} a).localOrientation
              (finrank_euclideanSpace_ulift_fin (a + 1))).val ⊗ₜ
            ((stdULiftOrientation.{0} b).localOrientation
              (finrank_euclideanSpace_ulift_fin (b + 1))).val)) =
      (-1 : ℤ) ^ ((a + 1) * (b + 1)) •
        (LocalOrientation.prod (finrank_euclideanSpace_ulift_fin (a + 1))
          (finrank_euclideanSpace_ulift_fin (b + 1)) rfl
          ((stdULiftOrientation.{0} a).localOrientation (finrank_euclideanSpace_ulift_fin (a + 1)))
          ((stdULiftOrientation.{0} b).localOrientation
            (finrank_euclideanSpace_ulift_fin (b + 1)))).val := by
  -- Compare both sides after the isomorphism `A` induced by the concatenation of coordinates,
  -- read with coefficients `ℤ`.
  apply (TopPair.singularHomologyMapIso (ModuleCat.of ℤ (ULift.{0} ℤ))
      (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1)).complZeroPairIso
      (a + 1 + (b + 1)) ≪≫ uliftIntSingularHomologyIso _ _).toLinearEquiv.injective
  simp only [Iso.toLinearEquiv_apply, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
    ConcreteCategory.comp_apply, map_zsmul]
  -- The right side: `A` carries the ordered product of the standard orientations to the
  -- standard orientation.
  have hR : TopPair.singularHomologyMap
      (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1)).complZeroPairIso.hom
      (ModuleCat.of ℤ (ULift.{0} ℤ))
        (a + 1 + (b + 1))
        (LocalOrientation.prod (finrank_euclideanSpace_ulift_fin (a + 1))
          (finrank_euclideanSpace_ulift_fin (b + 1)) rfl
          ((stdULiftOrientation.{0} a).localOrientation (finrank_euclideanSpace_ulift_fin (a + 1)))
          ((stdULiftOrientation.{0} b).localOrientation
            (finrank_euclideanSpace_ulift_fin (b + 1)))).val =
      ((stdULiftOrientation.{0} (a + 1 + b)).localOrientation
        (finrank_euclideanSpace_ulift_fin (a + 1 + b + 1))).val := by
    rw [LocalOrientation.prod_localOrientation, ← LocalOrientation.coe_map,
      ← Orientation.localOrientation_map, finCongr_refl, Orientation.reindex_refl,
      Equiv.refl_apply]
    exact congrArg (fun ω ↦ (Orientation.localOrientation ω _).val)
      (map_euclideanULiftAppendEquiv_prod_stdULiftOrientation a b)
  rw [hR]
  -- `erw`: the degree is `a + 1 + (b + 1)` here and `a + 1 + b + 1` in the lemma, equal by `rfl`.
  erw [Orientation.uliftIntSingularHomologyIso_hom_localOrientation (n := a + 1 + b)]
  -- The left side: read the cross product with coefficients `ℤ` as the Künneth class of the
  -- standard generators, and the restriction followed by `A` as the concatenation of coordinates.
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp_assoc,
    singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    localHomologyCross_comp_uliftIntSingularHomologyIso_hom_assoc]
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  rw [Orientation.uliftIntSingularHomologyIso_hom_localOrientation,
    Orientation.uliftIntSingularHomologyIso_hom_localOrientation, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp, prodPairIso_hom_comp_euclideanULiftAppendEquiv]
  have hc :=
    singularHomologyMap_euclideanULiftAppendEquiv_singularHomologyKunnethPair_stdULiftGenerator
      ℤ a b
  simp only [ConcreteCategory.comp_apply] at hc
  exact hc.trans (int_smul_eq_zsmul _ _ _)

end Model

section Linear

variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {m n : ℕ}

/-- The map of local homology at the origin induced by a continuous linear equivalence. -/
private theorem singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap (f : E ≃L[ℝ] E')
    (k : ℕ) :
    TopPair.singularHomologyMap f.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{0} ℤ)) k =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f.toHomeomorph.toContinuousMap
        (S := {0}) (T := {0}) (fun _ hx ↦ f.map_eq_zero_iff.1 hx) k := by
  rw [ContinuousLinearEquiv.complZeroPairIso_hom]
  exact (localHomologyMap_def _ _ _ _).symm

/-- Transporting the factors of a local cross product at the origin along continuous linear
equivalences `f` and `g` transports the cross product along `f × g`. -/
private theorem localHomologyRestriction_localHomologyCross_map (f : E ≃L[ℝ] E')
    (g : F ≃L[ℝ] F') {p q : ℕ} (z : LocalOrientation E 0 p) (z' : LocalOrientation F 0 q) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_zero_subset_prod_singleton_zero E' F')
        (p + q) (localHomologyCross {0} {0} p q
          ((z.map f.complZeroPairIso).val ⊗ₜ (z'.map g.complZeroPairIso).val)) =
      TopPair.singularHomologyMap (f.prodCongr g).complZeroPairIso.hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + q)
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_zero_subset_prod_singleton_zero E F)
          (p + q) (localHomologyCross {0} {0} p q (z.val ⊗ₜ z'.val))) := by
  have hfg : f.toHomeomorph.toContinuousMap.prodMap g.toHomeomorph.toContinuousMap ⁻¹'
      ({0} : Set (E' × F')) ⊆ {((0 : E), (0 : F))} := fun x hx ↦
    Prod.ext (f.map_eq_zero_iff.1 (congrArg Prod.fst (show _ = (0 : E' × F') from hx)))
      (g.map_eq_zero_iff.1 (congrArg Prod.snd (show _ = (0 : E' × F') from hx)))
  rw [LocalOrientation.coe_map, LocalOrientation.coe_map,
    singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  refine (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul
    f.toHomeomorph.toContinuousMap g.toHomeomorph.toContinuousMap _ _
    (singleton_zero_subset_prod_singleton_zero E' F') hfg z.val z'.val).trans ?_
  -- Both sides map along `f × g` from the local homology at the origin `(0, 0) = 0`.
  rfl

/-- Every local orientation of a vector space is the transport of one of the Euclidean model. -/
private theorem LocalOrientation.map_map_symm (L : E ≃L[ℝ] E') {d : ℕ}
    (z : LocalOrientation E 0 d) :
    (z.map L.complZeroPairIso).map L.symm.complZeroPairIso = z := by
  rw [← LocalOrientation.map_trans, ← ContinuousLinearEquiv.complZeroPairIso_trans,
    ContinuousLinearEquiv.self_trans_symm, ContinuousLinearEquiv.complZeroPairIso_refl,
    LocalOrientation.map_refl]

/-- **The local cross product of local orientations of vector spaces.** For real normed spaces `E`
and `F` of dimensions `m + 1` and `n + 1`, the local cross product of local orientations `z` of
`E` and `z'` of `F` at the origin, read in the local homology of `E × F` at the origin, is
`(-1) ^ ((m + 1) (n + 1))` times their ordered product `z × z'`
(`TauCeti.LocalOrientation.prod`), the local orientation selected by the product of the
orientations selecting `z` and `z'`. -/
theorem localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1) (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_zero_subset_prod_singleton_zero E F)
        (m + 1 + (n + 1)) (localHomologyCross {0} {0} (m + 1) (n + 1) (z.val ⊗ₜ z'.val)) =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) • (z.prod hE hF rfl z').val := by
  -- On the Euclidean models every local orientation is a sign times the standard one.
  have hmodel (z₀ : LocalOrientation (EuclideanSpace ℝ (ULift.{0} (Fin (m + 1)))) 0 (m + 1))
      (z₀' : LocalOrientation (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) 0 (n + 1)) :
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_zero_subset_prod_singleton_zero _ _)
          (m + 1 + (n + 1)) (localHomologyCross {0} {0} (m + 1) (n + 1) (z₀.val ⊗ₜ z₀'.val)) =
        (-1 : ℤ) ^ ((m + 1) * (n + 1)) •
          (z₀.prod (finrank_euclideanSpace_ulift_fin (m + 1))
            (finrank_euclideanSpace_ulift_fin (n + 1)) rfl z₀').val := by
    rcases LocalOrientation.eq_or_eq_neg
        (singularHomologyComplZeroIso (finrank_euclideanSpace_ulift_fin (m + 1))) z₀
        ((stdULiftOrientation.{0} m).localOrientation (finrank_euclideanSpace_ulift_fin (m + 1)))
      with rfl | rfl <;>
    rcases LocalOrientation.eq_or_eq_neg
        (singularHomologyComplZeroIso (finrank_euclideanSpace_ulift_fin (n + 1))) z₀'
        ((stdULiftOrientation.{0} n).localOrientation (finrank_euclideanSpace_ulift_fin (n + 1)))
      with rfl | rfl <;>
    simp only [LocalOrientation.prod_neg_left, LocalOrientation.prod_neg_right,
      LocalOrientation.coe_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, zsmul_neg,
      neg_neg, localHomologyCross_stdULiftOrientation]
  -- Transport `z` and `z'` from the Euclidean models.
  have := FiniteDimensional.of_finrank_eq_succ hE
  have := FiniteDimensional.of_finrank_eq_succ hF
  set L₁ := ContinuousLinearEquiv.ofFinrankEq
    (hE.trans (finrank_euclideanSpace_ulift_fin.{0} (m + 1)).symm)
  set L₂ := ContinuousLinearEquiv.ofFinrankEq
    (hF.trans (finrank_euclideanSpace_ulift_fin.{0} (n + 1)).symm)
  rw [← LocalOrientation.map_map_symm L₁ z, ← LocalOrientation.map_map_symm L₂ z',
    localHomologyRestriction_localHomologyCross_map, hmodel, map_zsmul,
    ← LocalOrientation.coe_map,
    ← LocalOrientation.prod_map_complZeroPairIso (finrank_euclideanSpace_ulift_fin (m + 1))
      (finrank_euclideanSpace_ulift_fin (n + 1)) hE hF]

end Linear


section Chart

variable {M N X Y Z : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {m n : ℕ}

/-- An open embedding induces an injective map of local homology at a point. -/
private theorem localHomologyMap_injective_of_isOpenEmbedding {P Q : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [T1Space Q] {j : C(P, Q)} (hj : Topology.IsOpenEmbedding j) {a : P}
    {b : Q} (hab : j a = b) (h : j ⁻¹' {b} ⊆ {a}) (k : ℕ) :
    Function.Injective (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j h k) := by
  subst hab
  have hinj := (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hj a k).toLinearEquiv.injective
  intro u v huv
  refine hinj ?_
  simp only [Iso.toLinearEquiv_apply, localHomologyIsoOfIsOpenEmbedding_hom]
  exact huv

/-- A chart `φ` on its source, centred at `x` and followed by a linear equivalence `L`: the map
`u ↦ L (φ u - φ x)`, through which
`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart` reads the local
orientation selected by an oriented chart. -/
private def centredChart {P V F : Type} [TopologicalSpace P] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : OpenPartialHomeomorph P V)
    (x : P) (L : V ≃L[ℝ] F) : C(φ.source, F) :=
  (ContinuousMap.ofClass (L : V →L[ℝ] F)).comp
    ((⟨fun z ↦ z - φ x, by fun_prop⟩ : C(V, V)).comp φ.sourceRestrict)

private theorem centredChart_preimage_zero {P V F : Type} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph P V) {x : P} (hx : x ∈ φ.source) (L : V ≃L[ℝ] F) :
    centredChart φ x L ⁻¹' {0} ⊆ {⟨x, hx⟩} := fun u hu ↦ Subtype.ext
  (φ.injOn u.property hx (sub_eq_zero.1 (L.injective (by simpa [centredChart] using hu))))

private theorem isOpenEmbedding_centredChart {P V F : Type} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph P V) (x : P) (L : V ≃L[ℝ] F) :
    Topology.IsOpenEmbedding (centredChart φ x L) :=
  L.toHomeomorph.isOpenEmbedding.comp
    ((Homeomorph.subRight (φ x)).isOpenEmbedding.comp φ.isOpenEmbedding_sourceRestrict)

/-- The local orientation of the source of an oriented chart corresponding to the one the chart
selects: the inclusion carries it to the chart local orientation, and the centred chart to the
local orientation of the model. -/
private theorem exists_localHomologyMap_eq_localOrientationOfOrientedChart {P V : Type}
    [TopologicalSpace P] [T1Space P] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
    (φ : OpenPartialHomeomorph P V) {x : P} (hx : x ∈ φ.source)
    (ν : Orientation ℝ V (Fin (k + 1))) (hV : finrank ℝ V = k + 1) :
    ∃ a, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.subtypeVal φ.source)
        (S := {⟨x, hx⟩}) (T := {x}) (fun u hu ↦ Subtype.ext (show (u : P) = x from hu)) (k + 1)
        a = (φ.localOrientationOfOrientedChart hx ν hV).val ∧
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (centredChart φ x (.refl ℝ V))
        (centredChart_preimage_zero φ hx _) (k + 1) a = (ν.localOrientation hV).val := by
  set a := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩ (k + 1)).symm
    (φ.localOrientationOfOrientedChart hx ν hV)).val
  have ha₁ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.subtypeVal φ.source)
      (S := {⟨x, hx⟩}) (T := {x}) (fun u hu ↦ Subtype.ext (show (u : P) = x from hu)) (k + 1) a =
      (φ.localOrientationOfOrientedChart hx ν hV).val :=
    φ.open_source.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm ⟨x, hx⟩
      (φ.localOrientationOfOrientedChart hx ν hV) (fun u hu ↦ Subtype.ext hu)
  have h : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (centredChart φ x (.refl ℝ V))
      (centredChart_preimage_zero φ hx _) (k + 1) a =
      ((ν.map _ (ContinuousLinearEquiv.refl ℝ V).toLinearEquiv).localOrientation hV).val :=
    φ.localHomologyMap_chart_localOrientationOfOrientedChart hx
      (ContinuousLinearEquiv.refl ℝ V) ν hV hV (centredChart_preimage_zero φ hx _)
  rw [show (ContinuousLinearEquiv.refl ℝ V).toLinearEquiv = LinearEquiv.refl ℝ V from rfl,
    _root_.Orientation.map_refl, Equiv.refl_apply] at h
  exact ⟨a, ha₁, h⟩

/-- **The product-chart side.** A class on the product of the chart sources whose image under the
product of the centred charts is `s` times the ordered product of the model local orientations is
carried by the inclusion to `s` times the local orientation of the product chart. -/
private theorem localHomologyMap_prodMap_subtypeVal_eq_smul (φ : OpenPartialHomeomorph M X)
    (ψ : OpenPartialHomeomorph N Y) {x : M} {y : N} (hx : x ∈ φ.source) (hy : y ∈ ψ.source)
    (ν : Orientation ℝ X (Fin (m + 1))) (ν' : Orientation ℝ Y (Fin (n + 1)))
    (hX : finrank ℝ X = m + 1) (hY : finrank ℝ Y = n + 1) (L : (X × Y) ≃L[ℝ] Z)
    (hZ : finrank ℝ Z = m + 1 + n + 1)
    (hxy : (x, y) ∈ ((φ.prod ψ).transHomeomorph L.toHomeomorph).source)
    (X₁ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({(⟨x, hx⟩, ⟨y, hy⟩)} : Set (φ.source × ψ.source)) (m + 1 + (n + 1))) (s : ℤ)
    (hG : (centredChart φ x (.refl ℝ X)).prodMap (centredChart ψ y (.refl ℝ Y)) ⁻¹' {0} ⊆
      {(⟨x, hx⟩, ⟨y, hy⟩)})
    (hJ : (ContinuousMap.subtypeVal φ.source).prodMap (ContinuousMap.subtypeVal ψ.source) ⁻¹'
      {(x, y)} ⊆ {(⟨x, hx⟩, ⟨y, hy⟩)})
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((centredChart φ x (.refl ℝ X)).prodMap (centredChart ψ y (.refl ℝ Y)))
        (S := {(⟨x, hx⟩, ⟨y, hy⟩)}) (T := {0}) hG (m + 1 + (n + 1)) X₁ =
      s • (LocalOrientation.prod hX hY rfl (ν.localOrientation hX) (ν'.localOrientation hY)).val) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.subtypeVal φ.source).prodMap (ContinuousMap.subtypeVal ψ.source))
        (S := {(⟨x, hx⟩, ⟨y, hy⟩)}) (T := {(x, y)}) hJ (m + 1 + (n + 1)) X₁ =
      s • (((φ.prod ψ).transHomeomorph L.toHomeomorph).localOrientationOfOrientedChart hxy
        ((ν.prod ν' hX hY).map _ L.toLinearEquiv) hZ).val := by
  set Φ := (φ.prod ψ).transHomeomorph L.toHomeomorph
  have hXY : finrank ℝ (X × Y) = m + 1 + n + 1 := by rw [finrank_prod, hX, hY]; omega
  -- The inclusion of the product of the sources into the source of the product chart.
  let w₀ : Φ.source := ⟨(x, y), hxy⟩
  let ι : C(φ.source × ψ.source, Φ.source) :=
    ⟨fun p ↦ ⟨(p.1.val, p.2.val), by
      simp only [Φ, OpenPartialHomeomorph.transHomeomorph_source,
        OpenPartialHomeomorph.prod_source]
      exact ⟨p.1.property, p.2.property⟩⟩, by fun_prop⟩
  have hjW : ContinuousMap.subtypeVal Φ.source ⁻¹' {(x, y)} ⊆ {w₀} := fun w hw ↦ Subtype.ext hw
  have hι : ι ⁻¹' {w₀} ⊆ {(⟨x, hx⟩, ⟨y, hy⟩)} := fun p hp ↦ by
    have h := congrArg Subtype.val (mem_singleton_iff.1 hp)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  -- The local orientation `c` of the source corresponding to that of the product chart, and its
  -- image under the centred product chart.
  set c := ((Φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv w₀
    (m + 1 + (n + 1))).symm (Φ.localOrientationOfOrientedChart hxy
      ((ν.prod ν' hX hY).map _ L.toLinearEquiv) hZ)).val
  have hc₁ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.subtypeVal Φ.source)
      hjW (m + 1 + (n + 1)) c =
      (Φ.localOrientationOfOrientedChart hxy ((ν.prod ν' hX hY).map _ L.toLinearEquiv) hZ).val :=
    Φ.open_source.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm _ _ hjW
  have hc₂ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (centredChart Φ (x, y) L.symm)
      (centredChart_preimage_zero Φ hxy L.symm) (m + 1 + (n + 1)) c =
      ((((ν.prod ν' hX hY).map _ L.toLinearEquiv).map _ L.symm.toLinearEquiv).localOrientation
        hXY).val :=
    Φ.localHomologyMap_chart_localOrientationOfOrientedChart hxy L.symm
      ((ν.prod ν' hX hY).map _ L.toLinearEquiv) hZ hXY (centredChart_preimage_zero Φ hxy L.symm)
  rw [← _root_.Orientation.map_trans, ← ContinuousLinearEquiv.trans_toLinearEquiv,
    ContinuousLinearEquiv.self_trans_symm,
    show (ContinuousLinearEquiv.refl ℝ (X × Y)).toLinearEquiv = LinearEquiv.refl ℝ (X × Y)
      from rfl, _root_.Orientation.map_refl, Equiv.refl_apply] at hc₂
  -- The centred product chart restricts to the product of the centred charts, so the
  -- comparison is detected after it, an open embedding.
  have hκι : (centredChart Φ (x, y) L.symm).comp ι =
      (centredChart φ x (.refl ℝ X)).prodMap (centredChart ψ y (.refl ℝ Y)) := by
    ext p <;> simp [ι, Φ, centredChart]
  have key : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ι hι (m + 1 + (n + 1)) X₁ = s • c := by
    refine localHomologyMap_injective_of_isOpenEmbedding
      (isOpenEmbedding_centredChart Φ (x, y) L.symm) (by simp [centredChart])
      (centredChart_preimage_zero Φ hxy L.symm) _ ?_
    rw [map_zsmul, hc₂, ← ConcreteCategory.comp_apply, localHomologyMap_comp,
      localHomologyMap_congr _ hκι, h, LocalOrientation.prod_localOrientation, finCongr_refl,
      Orientation.reindex_refl, Equiv.refl_apply]
  have h₁ := congrArg (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.subtypeVal Φ.source) hjW (m + 1 + (n + 1))) key
  rw [map_zsmul, hc₁] at h₁
  rw [← h₁, ← ConcreteCategory.comp_apply, localHomologyMap_comp]
  -- The inclusion of the source of the product chart after `ι` is the product of the inclusions.
  rfl

/-- **The local cross product of oriented-chart local orientations.** Let `φ` and `ψ` be charts of
`M` at `x` and of `N` at `y` with values in real inner product spaces `X` and `Y` of dimensions
`m + 1` and `n + 1`, oriented by `ν` and `ν'`. The local cross product of the local orientations
they select, read in the local homology of `M × N` at `(x, y)`, is `(-1) ^ ((m + 1) (n + 1))` times
the local orientation selected by the product orientation of `X × Y` in the product chart, read in
any real inner product space `Z` through a continuous linear equivalence `L`. -/
theorem localHomologyCross_localOrientationOfOrientedChart (φ : OpenPartialHomeomorph M X)
    (ψ : OpenPartialHomeomorph N Y) {x : M} {y : N} (hx : x ∈ φ.source) (hy : y ∈ ψ.source)
    (ν : Orientation ℝ X (Fin (m + 1))) (ν' : Orientation ℝ Y (Fin (n + 1)))
    (hX : finrank ℝ X = m + 1) (hY : finrank ℝ Y = n + 1) (L : (X × Y) ≃L[ℝ] Z)
    (hZ : finrank ℝ Z = m + 1 + n + 1)
    (hxy : (x, y) ∈ ((φ.prod ψ).transHomeomorph L.toHomeomorph).source :=
      by simp only [OpenPartialHomeomorph.transHomeomorph_source,
        OpenPartialHomeomorph.prod_source]; exact ⟨hx, hy⟩) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
        (m + 1 + (n + 1)) (localHomologyCross {x} {y} (m + 1) (n + 1)
          ((φ.localOrientationOfOrientedChart hx ν hX).val ⊗ₜ
            (ψ.localOrientationOfOrientedChart hy ν' hY).val)) =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) •
        (((φ.prod ψ).transHomeomorph L.toHomeomorph).localOrientationOfOrientedChart hxy
          ((ν.prod ν' hX hY).map _ L.toLinearEquiv) hZ).val := by
  -- The local orientations of the sources corresponding to the chart local orientations.
  obtain ⟨a, ha₁, ha₂⟩ := exists_localHomologyMap_eq_localOrientationOfOrientedChart φ hx ν hX
  obtain ⟨b, hb₁, hb₂⟩ := exists_localHomologyMap_eq_localOrientationOfOrientedChart ψ hy ν' hY
  have hJ : (ContinuousMap.subtypeVal φ.source).prodMap (ContinuousMap.subtypeVal ψ.source) ⁻¹'
      {(x, y)} ⊆ {(⟨x, hx⟩, ⟨y, hy⟩)} := fun p hp ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  have hG : (centredChart φ x (.refl ℝ X)).prodMap (centredChart ψ y (.refl ℝ Y)) ⁻¹' {0} ⊆
      {(⟨x, hx⟩, ⟨y, hy⟩)} := fun p hp ↦ Prod.ext
    (centredChart_preimage_zero φ hx _ (congrArg Prod.fst (mem_singleton_iff.1 hp)))
    (centredChart_preimage_zero ψ hy _ (congrArg Prod.snd (mem_singleton_iff.1 hp)))
  -- Both sides are images of the local cross product of `a` and `b`.
  rw [← ha₁, ← hb₁]
  refine (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul _ _ _ _
    singleton_prod_singleton.ge hJ a b).trans ?_
  refine localHomologyMap_prodMap_subtypeVal_eq_smul φ ψ hx hy ν ν' hX hY L hZ hxy _ _ hG hJ ?_
  rw [← localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod hX hY, ← ha₂, ← hb₂]
  exact (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul _ _ _ _
    (singleton_zero_subset_prod_singleton_zero X Y) hG a b).symm

end Chart

end TauCeti
