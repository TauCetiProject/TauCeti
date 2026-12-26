/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.FormalLifting.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.RingHom.Etale

/-!
# Multiplication on the dynamic big cell is formally étale

Let `λ` be a cocharacter of a formally smooth affine group `G = Spec H` over a commutative ring.
Multiplication `U_G(λ) × P_G(-λ) → G` is formally étale. No finiteness hypothesis is needed.

The proof is the infinitesimal lifting criterion. Lifts are unique because the factors of a product
are unique. For existence, let `I` be a square-zero ideal of `B` and let `g ∈ G(B)` reduce to a
product `u₀ p₀` modulo `I`. Both factors lift to `B`, since `U_G(λ)` and `P_G(-λ)` are formally
smooth, and this reduces the problem to a point `g` that is trivial modulo `I`. Such a point is
the counit plus a linear map `d : H → I`, and `d` is the sum of its weight components
`h ↦ d(hₙ)`, where `hₙ` is the `n`-th coefficient of universal conjugation. The components with
`n > 0` give a point of `U_G(λ)` and those with `n ≤ 0` a point of `P_G(-λ)`. Their product is
`g`, because the points that are trivial modulo `I` form the additive group of linear maps from
the cotangent space at the identity to `I`
(`TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom`). The components come from the same
isomorphism for `B[T; T⁻¹]`, applied to the conjugation family of `g`.

## Main declarations

* `BialgHom.formallyEtale_bigCellCoordinateMap`: multiplication `U_G(λ) × P_G(-λ) → G` is
  formally étale for a formally smooth affine group over any commutative ring.
* `BialgHom.formallyEtale_parabolicBigCellCoordinateMap`: under the same hypothesis,
  multiplication `P_G(-λ) × U_G(λ) → G` is formally étale.
* `BialgHom.formallyEtale_tripleBigCellCoordinateMap`: under the same hypothesis, multiplication
  `U_G(-λ) × Z_G(λ) × U_G(λ) → G` is formally étale.

## References

* B. Conrad, *Reductive group schemes*, Theorem 4.1.7 (4). There `G` is smooth and finitely
  presented, and multiplication is an open immersion.
-/

public section

open scoped TensorProduct
open WithConv

universe u

namespace BialgHom

open TauCeti TauCeti.Cocharacter

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

section Split

variable {B : Type u} [CommRing B] [Algebra R B] {I : Ideal B}

/-- The linear map on the cotangent space given by the conjugation family of `g`, which is trivial
modulo the extension of `I`. Its values are Laurent polynomials with coefficients in `I`. -/
private noncomputable def conjugateCotangentMap (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) :
    Bialgebra.CotangentSpace R H →ₗ[R] I.map (algebraMap B (LaurentPolynomial B)) :=
  have hconst : constPoint B g.val ∈
      HopfAlgebra.congruenceSubgroup R H (I.map (algebraMap B (LaurentPolynomial B))) := by
    rw [constPoint_apply, ← AlgHom.mapValue_apply]
    exact HopfAlgebra.congruenceSubgroup_le_comap_mapValue
      (IsScalarTower.toAlgHom R B (LaurentPolynomial B)) (I.le_comap_map (f := algebraMap B _))
      g.property
  have hconj : conjugate B l g.val ∈
      HopfAlgebra.congruenceSubgroup R H (I.map (algebraMap B (LaurentPolynomial B))) := by
    rw [conjugate_apply]
    exact (HopfAlgebra.congruenceSubgroup_normal _).conj_mem _ hconst _
  (HopfAlgebra.congruenceSubgroupEquivCotangentHom R H
    (by rw [← Ideal.map_mul, le_bot_iff.mp hI, Ideal.map_bot]) ⟨_, hconj⟩).toAdd

/-- On the class of `h`, the linear map of the conjugation family is its deviation from the counit
at `h`. -/
private theorem coe_conjugateCotangentMap_cotangentMap (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) (h : H) :
    (conjugateCotangentMap l hI g (Bialgebra.cotangentMap R H h) : LaurentPolynomial B) =
      (conjugate B l g.val).ofConv h -
        algebraMap R (LaurentPolynomial B) (Coalgebra.counit h) := by
  rw [conjugateCotangentMap]
  exact HopfAlgebra.coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap _ _ h

/-- The linear map of `conjugateCotangentMap` followed by the sum of the coefficients of a Laurent
polynomial with weights `w`. -/
private noncomputable def weightedCotangentMap (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) (w : ℤ → B) :
    Bialgebra.CotangentSpace R H →ₗ[R] I where
  toFun z := ⟨Finsupp.linearCombination B w (conjugateCotangentMap l hI g z).val.coeff, by
    -- A `B`-linear functional on `B[T; T⁻¹]` maps the extension of `I` into `I`.
    have hz : (conjugateCotangentMap l hI g z).val ∈
        I • (⊤ : Submodule B (LaurentPolynomial B)) := by
      rw [Ideal.smul_top_eq_restrictScalars_map]
      exact (conjugateCotangentMap l hI g z).property
    have := (Finsupp.linearCombination B w ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap).apply_mem_of_mem_smul_top hz
    rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AddMonoidAlgebra.coeffLinearEquiv_apply] at this⟩
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

/-- The part of `g` of weight `w`: the point whose linear map on the cotangent space is the one of
`g` with the component of degree `n` multiplied by `w n`. -/
private noncomputable def weightedPoint (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) (w : ℤ → B) :
    HopfAlgebra.congruenceSubgroup R H I :=
  (HopfAlgebra.congruenceSubgroupEquivCotangentHom R H hI).symm
    (.ofAdd (weightedCotangentMap l hI g w))

/-- The deviation of the part of weight `w` from the identity is the weighted sum of the
coefficients of the deviation of the conjugation family. -/
private theorem weightedPoint_apply_sub (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) (w : ℤ → B) (h : H) :
    (weightedPoint l hI g w).val.ofConv h - algebraMap R B (Coalgebra.counit h) =
      Finsupp.linearCombination B w ((conjugate B l g.val).ofConv h -
        algebraMap R (LaurentPolynomial B) (Coalgebra.counit h)).coeff := by
  -- The linear map of the part of weight `w` is `weightedCotangentMap`.
  rw [← HopfAlgebra.coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI, weightedPoint,
    MulEquiv.apply_symm_apply, toAdd_ofAdd]
  -- Evaluate it on the class of `h`.
  rw [weightedCotangentMap, LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk,
    coe_conjugateCotangentMap_cotangentMap]

/-- On a coefficient of weight `n`, the deviation of the part of weight `w` from the identity is
`w n` times the deviation of `g`. -/
private theorem weightedPoint_coeff_conjugationAlgHom_sub (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) (w : ℤ → B) (h : H) (n : ℤ) :
    (weightedPoint l hI g w).val.ofConv ((conjugationAlgHom l h).coeff n) -
        algebraMap R B (Coalgebra.counit ((conjugationAlgHom l h).coeff n)) =
      (g.val.ofConv ((conjugationAlgHom l h).coeff n) -
        algebraMap R B (Coalgebra.counit ((conjugationAlgHom l h).coeff n))) * w n := by
  -- The conjugation families of `g` and of the identity are monomials of degree `n` here.
  have hone := conjugate_ofConv_coeff_conjugationAlgHom l (1 : WithConv (H →ₐ[R] B)) h n
  rw [map_one, AlgHom.convOne_apply, AlgHom.convOne_apply] at hone
  rw [weightedPoint_apply_sub, conjugate_ofConv_coeff_conjugationAlgHom, hone, ← sub_mul,
    ← map_sub]
  -- The weighted sum of the coefficient of a monomial of degree `n` multiplies it by `w n`.
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

/-- A weight supported in positive degrees gives a point of the dynamic unipotent subgroup. -/
private theorem weightedPoint_mem_unipotent (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) {w : ℤ → B} (hw : ∀ n ≤ 0, w n = 0) :
    (weightedPoint l hI g w).val ∈ unipotent B l := by
  have hcoeff (h : H) (n : ℤ) (hn : n ≤ 0) :
      ((conjugate B l (weightedPoint l hI g w).val).ofConv h).coeff n =
        algebraMap R B (if n = 0 then Coalgebra.counit h else 0) := by
    have key := weightedPoint_coeff_conjugationAlgHom_sub l hI g w h n
    rwa [hw n hn, mul_zero, sub_eq_zero, counit_coeff_conjugationAlgHom, ← coeff_conjugate] at key
  refine mem_unipotent_iff.mpr
    ⟨mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_,
      limit_eq_one_iff_coeff_conjugate.mpr fun h ↦ ?_⟩
  · rw [hcoeff h n hn.le, ite_eq_right hn.ne, map_zero]
  · rw [hcoeff h 0 le_rfl, ite_eq_left rfl]

/-- A weight supported in nonpositive degrees gives a point of the opposite dynamic parabolic. -/
private theorem weightedPoint_mem_parabolic_oppositeCocharacter (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) {w : ℤ → B} (hw : ∀ n > 0, w n = 0) :
    (weightedPoint l hI g w).val ∈ parabolic B l.oppositeCocharacter := by
  refine mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_
  have key := weightedPoint_coeff_conjugationAlgHom_sub l hI g w h (-n)
  rw [hw _ (neg_pos.mpr hn), mul_zero, sub_eq_zero, counit_coeff_conjugationAlgHom,
    ite_eq_right (neg_ne_zero.mpr hn.ne), map_zero] at key
  rw [coeff_conjugate_oppositeCocharacter, coeff_conjugate, key]

/-- The parts of `g` for two weights with sum `1` multiply to `g`. -/
private theorem weightedPoint_mul_weightedPoint (hI : I * I ≤ ⊥)
    (g : HopfAlgebra.congruenceSubgroup R H I) {w w' : ℤ → B} (hw : w + w' = 1) :
    weightedPoint l hI g w * weightedPoint l hI g w' = g := by
  -- Compare the linear maps on the cotangent space, which add up.
  refine (HopfAlgebra.congruenceSubgroupEquivCotangentHom R H hI).injective <|
    Multiplicative.toAdd.injective <| LinearMap.ext fun z ↦ Subtype.ext ?_
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H z
  rw [map_mul, toAdd_mul, LinearMap.add_apply, Submodule.coe_add]
  simp only [HopfAlgebra.coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap,
    weightedPoint_apply_sub]
  have hsum (x : LaurentPolynomial B) : Finsupp.linearCombination B w x.coeff +
      Finsupp.linearCombination B w' x.coeff = laurentEval (R := B) (1 : Bˣ) x := by
    have h := LinearMap.congr_fun (map_add (Finsupp.bilinearCombination B B) w w') x.coeff
    rw [hw] at h
    simpa [LaurentPolynomial.laurentEval_one_eq_sum, Finsupp.linearCombination_apply] using h.symm
  -- At `T = 1` the conjugation family is `g`.
  have hg := congrArg (fun p : WithConv (H →ₐ[R] B) ↦ p.ofConv h)
    (mapValue_laurentEval_one_conjugate l g.val)
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply] at hg
  rw [hsum, map_sub, hg, IsScalarTower.algebraMap_apply R B (LaurentPolynomial B), AlgHom.commutes,
    Algebra.algebraMap_self_apply]

/-- A point that is trivial modulo a square-zero ideal is a product of a point of the dynamic
unipotent subgroup and a point of the opposite dynamic parabolic. -/
private theorem exists_mul_eq_of_mem_congruenceSubgroup (hI : I * I ≤ ⊥)
    {g : WithConv (H →ₐ[R] B)} (hg : g ∈ HopfAlgebra.congruenceSubgroup R H I) :
    ∃ u ∈ unipotent B l, ∃ p ∈ parabolic B l.oppositeCocharacter, u * p = g := by
  refine ⟨_, weightedPoint_mem_unipotent l hI ⟨g, hg⟩ (w := fun n ↦ if 0 < n then 1 else 0)
      fun n hn ↦ ite_eq_right hn.not_gt,
    _, weightedPoint_mem_parabolic_oppositeCocharacter l hI ⟨g, hg⟩
      (w := fun n ↦ if 0 < n then 0 else 1) fun n hn ↦ ite_eq_left hn,
    congrArg Subtype.val (weightedPoint_mul_weightedPoint l hI ⟨g, hg⟩ (funext fun n ↦ ?_))⟩
  rw [Pi.add_apply, Pi.one_apply]
  split_ifs <;> simp

/-- **Existence of lifts.** Let `I` be a square-zero ideal of `B`. A point of the group over `B`
whose reduction modulo `I` factors through the coordinate map of multiplication factors through
it. -/
private theorem exists_comp_bigCellCoordinateMap_eq_of_mk [Algebra.FormallySmooth R H]
    (hI : I ^ 2 = ⊥) {g : H →ₐ[R] B}
    (hg : ∃ f₀ : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) →ₐ[R] B ⧸ I,
      f₀.comp l.bigCellCoordinateMap = (Ideal.Quotient.mkₐ R I).comp g) :
    ∃ f : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) →ₐ[R] B,
      f.comp l.bigCellCoordinateMap = g := by
  obtain ⟨f₀, hf₀⟩ := hg
  -- Lift the two factors to points `u₁` and `p₁` over `B`.
  have : Algebra.FormallySmooth R ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) :=
    .comp R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) _
  obtain ⟨f₁, rfl⟩ := Algebra.FormallySmooth.comp_surjective R _ I hI f₀
  obtain ⟨u₁, hu₁, p₁, hp₁, hup₁⟩ := l.exists_comp_bigCellCoordinateMap_eq_iff.mp ⟨f₁, rfl⟩
  -- The difference of `g` and `u₁ * p₁` is trivial modulo `I`, so it is a product `u * p`.
  have hred : AlgHom.mapValue (Ideal.Quotient.mkₐ R I) (toConv g) =
      AlgHom.mapValue (Ideal.Quotient.mkₐ R I) (u₁ * p₁) := by
    simp only [hup₁, AlgHom.mapValue_apply, ← hf₀, AlgHom.comp_assoc]
  have hmem : u₁⁻¹ * toConv g * p₁⁻¹ ∈ HopfAlgebra.congruenceSubgroup R H I := by
    rw [HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_mul, hred,
      map_mul, map_inv, map_inv]
    group
  obtain ⟨u, hu, p, hp, hup⟩ :=
    l.exists_mul_eq_of_mem_congruenceSubgroup ((pow_two I).symm.trans hI).le hmem
  refine l.exists_comp_bigCellCoordinateMap_eq_iff.mpr
    ⟨u₁ * u, mul_mem hu₁ hu, p * p₁, mul_mem hp hp₁, ?_⟩
  rw [mul_assoc, ← mul_assoc u, hup]
  group

end Split

/-- **Multiplication `U_G(λ) × P_G(-λ) → G` is formally étale** for a cocharacter `λ` of a
formally smooth affine group over any commutative ring. -/
theorem formallyEtale_bigCellCoordinateMap [Algebra.FormallySmooth R H] :
    l.bigCellCoordinateMap.toRingHom.FormallyEtale := by
  refine l.bigCellCoordinateMap.formallyEtale_iff_existsUnique_lift_quotient.mpr
    fun B _ _ I hI g f₀ hf₀ ↦ ?_
  obtain ⟨f, hf⟩ := l.exists_comp_bigCellCoordinateMap_eq_of_mk hI ⟨f₀, hf₀⟩
  -- The factors of a product are unique over `B` and over `B ⧸ I`.
  refine ⟨f, ⟨hf, l.comp_bigCellCoordinateMap_injective (B ⧸ I) ?_⟩, fun f' hf' ↦
    l.comp_bigCellCoordinateMap_injective B (hf'.1.trans hf.symm)⟩
  exact (AlgHom.comp_assoc _ _ _).trans ((congrArg _ hf).trans hf₀.symm)

/-- **Multiplication `P_G(-λ) × U_G(λ) → G` is formally étale** for a cocharacter `λ` of a
formally smooth affine group over any commutative ring. -/
theorem formallyEtale_parabolicBigCellCoordinateMap [Algebra.FormallySmooth R H] :
    l.parabolicBigCellCoordinateMap.toRingHom.FormallyEtale := by
  -- The two orders of multiplication differ by inversion.
  have h : l.parabolicBigCellCoordinateMap.toRingHom =
      (l.bigCellInversionAlgEquiv : _ →+* _).comp (l.bigCellCoordinateMap.toRingHom.comp
        (HopfAlgebra.antipodeAlgEquiv (R := R) (A := H) : H →+* H)) := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
      HopfAlgebra.antipodeAlgEquiv_apply, bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode]
  rw [h]
  exact ((RingHom.Etale.of_bijective (AlgEquiv.bijective _)).formallyEtale.comp
    l.formallyEtale_bigCellCoordinateMap).comp
      (RingHom.Etale.of_bijective l.bigCellInversionAlgEquiv.bijective).formallyEtale

/-- **Multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G` is formally étale** for a cocharacter `λ` of a
formally smooth affine group over any commutative ring. -/
theorem formallyEtale_tripleBigCellCoordinateMap [Algebra.FormallySmooth R H] :
    @Algebra.FormallyEtale H l.TripleBigCellRing _ _
      l.tripleBigCellCoordinateMap.toRingHom.toAlgebra := by
  have h : l.tripleBigCellCoordinateMap.toRingHom =
      (l.tripleBigCellAlgEquiv : _ →+* l.TripleBigCellRing).comp
        l.parabolicBigCellCoordinateMap.toRingHom :=
    RingHom.ext fun x ↦ (l.tripleBigCellAlgEquiv_parabolicBigCellCoordinateMap x).symm
  rw [h]
  -- By definition, `RingHom.FormallyEtale` is formal étaleness of the algebra given by the map.
  exact l.formallyEtale_parabolicBigCellCoordinateMap.comp
    (RingHom.Etale.of_bijective l.tripleBigCellAlgEquiv.bijective).formallyEtale

end BialgHom
