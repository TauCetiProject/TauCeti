/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicExtension
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.GaloisSymbol
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup

/-!
# Change of field for `μₙ^{⊗h}` along an algebraic extension

Let `L/K` be an algebraic extension of fields, possibly infinite or inseparable, and `n ≠ 0`. This
file studies the kernel of the change of field `H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})`
(`TauCeti.kummerTensorBaseChange`).

The group `G_L` embeds in `G_K` as a closed subgroup, and `μₙ(Kˢ) = μₙ(Lˢ)`, so the change of field
is the restriction to this subgroup. A class that restricts to zero on a closed subgroup of a
profinite group restricts to zero on an open subgroup containing it, and an open subgroup of `G_K`
containing `G_L` contains `G_E` for a finite separable subextension `E` of `L/K`. So the kernel for
`L/K` is the union of the kernels for the finite separable subextensions, and over those
corestriction bounds it by the degree.

## Main results

* `TauCeti.kummerCoeffBaseChange_bijective`: `μₙ(Kˢ) → μₙ(Lˢ)` is bijective.
* `TauCeti.exists_finiteDimensional_kummerTensorBaseChange_eq_zero`: a class that vanishes over `L`
  vanishes over a finite separable subextension of `L/K`.
* `TauCeti.finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero`: a class that vanishes over a
  finite extension `L` of `K` is killed by `[L : K]`.
* `TauCeti.kummerTensorBaseChange_injective`: for `h ≥ 1` the change of field is injective when the
  finite subextensions of `L/K` have degree prime to `n`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.2, Proposition 8, for the
  cohomology of an inverse limit of profinite groups, and §2.4 for restriction and corestriction.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §5.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology DiagonalTensorPower IntermediateField Module

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n h q : ℕ}

local notation "μ⊗[" K ", " n ", " h "]" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)

/-- **An algebraic extension does not change the roots of unity of a separable closure**: for `L/K`
algebraic and `n ≠ 0`, every `K`-embedding `Kˢ → Lˢ` restricts to an isomorphism `μₙ(Kˢ) → μₙ(Lˢ)`.
No separability is needed, and `n` may be divisible by the characteristic. -/
theorem kummerCoeffBaseChange_bijective [Algebra.IsAlgebraic K L] [NeZero n]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Bijective (kummerCoeffBaseChange n τ) := by
  have hval (x : KummerCoeff K n) (y : KummerCoeff L n) : kummerCoeffBaseChange n τ x = y ↔
      τ ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
        ((y.toMul : (SeparableClosure L)ˣ) : SeparableClosure L) := by
    rw [← Additive.toMul.injective.eq_iff, Subtype.ext_iff, Units.ext_iff,
      toMul_kummerCoeffBaseChange, Units.coe_map, MonoidHom.coe_ofClass]
  refine ⟨fun x x' hx ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <| τ.injective <|
    ((hval x _).1 hx).trans ((hval x' _).1 rfl).symm, fun y ↦ ?_⟩
  -- a root of unity `y` of `Lˢ` is separable over `Kˢ`, over which `Lˢ` is purely inseparable
  let := (τ : SeparableClosure K →+* SeparableClosure L).toAlgebra
  have := isPurelyInseparable_separableClosure τ
  set y' := ((y.toMul : (SeparableClosure L)ˣ) : SeparableClosure L)
  have hy : y' ^ n = 1 := (mem_rootsOfUnity' n _).1 y.toMul.property
  have : NeZero (orderOf y') :=
    ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, hy⟩)).ne'⟩
  have hd : (orderOf y' : SeparableClosure K) ≠ 0 := fun h0 ↦
    (IsPrimitiveRoot.orderOf y').neZero'.out (by simpa using congrArg τ h0)
  obtain ⟨z, hz⟩ := IsPurelyInseparable.inseparable' (F := SeparableClosure K) y'
    ((Polynomial.X_pow_sub_one_separable_iff.2 hd).of_dvd
      (minpoly.dvd _ _ (by simp [pow_orderOf_eq_one])))
  have hz' : τ z = y' := hz
  exact ⟨.ofMul (rootsOfUnity.mkOfPowEq z (τ.injective <|
    (map_pow τ z n).trans <| (hz'.symm ▸ hy).trans (map_one τ).symm)),
    (hval _ y).2 (by simpa using hz')⟩

/-- If a class of `Hⁿ(G, X)` restricts to zero on a subgroup `V`, then its image under the map of a
compatible pair along `φ : H → G` vanishes when `φ` takes its values in `V`. -/
private theorem resMap_eq_zero_of_res_eq_zero {R : Type*} {G H : Type u} [Ring R]
    [TopologicalSpace R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep R G} {Y : TopRep R H} (φ : H →ₜ* G)
    (f : TopRep.res (φ : H →* G) X ⟶ Y) {V : Subgroup G} (hV : ∀ g, φ g ∈ V) {q : ℕ}
    {x : continuousCohomology q X} (hx : ContinuousCohomology.res V X q x = 0) :
    _root_.ContinuousCohomology.resMap φ f q x = 0 := by
  let φ' : H →ₜ* V :=
    { (φ : H →* G).codRestrict V hV with
      continuous_toFun := φ.continuous_toFun.subtype_mk _ }
  have hcomp := _root_.ContinuousCohomology.resMap_comp (ContinuousMonoidHom.subgroupSubtype V) φ'
    (𝟙 (TopRep.res (V.subtype : V →* G) X)) f q
  rw [ContinuousCohomology.res_def] at hx
  refine (ConcreteCategory.congr_hom ((ContinuousCohomology.map_congr_of_hom_apply
    (ContinuousMonoidHom.ext fun _ ↦ rfl) _ _ (fun _ ↦ rfl) q).trans hcomp) x).trans ?_
  rw [ConcreteCategory.comp_apply, hx, map_zero]

/-- If a class over `K` vanishes over the algebraic extension `L`, it restricts to zero on the image
of `G_L` in `G_K`: up to isomorphism, the change of field is the restriction to that image. -/
private theorem res_range_eq_zero_of_kummerTensorBaseChange_eq_zero [Algebra.IsAlgebraic K L]
    [NeZero n] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]}
    (hx : kummerTensorBaseChange K L n h q x = 0) :
    ContinuousCohomology.res (G := AbsoluteGaloisGroup K)
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range
      _ q x = 0 := by
  let φ := absoluteGaloisGroupMap τ
  let e : AbsoluteGaloisGroup L ≃* (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range :=
    MonoidHom.ofInjective (injective_absoluteGaloisGroupMap τ)
  have he : Continuous e := φ.continuous_toFun.subtype_mk _
  let ψ : (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range →ₜ* AbsoluteGaloisGroup L :=
    { (e.symm : (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range →* _) with
      continuous_toFun := he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }
  have hψ (k) : φ (ψ k) = k := congrArg Subtype.val (e.apply_symm_apply k)
  let c := AddEquiv.ofBijective _ (kummerCoeffBaseChange_bijective (n := n) τ)
  have hc (k : (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range) (y : KummerCoeff L n) :
      c.symm (ψ k • y) = (k : AbsoluteGaloisGroup K) • c.symm y := by
    rw [AddEquiv.symm_apply_eq, ← hψ k]
    exact (congrArg (ψ k • ·) (c.apply_symm_apply y).symm).trans
      (kummerCoeffBaseChange_smul n τ (ψ k) (c.symm y)).symm
  have hcomp := _root_.ContinuousCohomology.resMap_comp φ ψ
    (mapPair φ (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange_smul n τ) h)
    (ofDiscreteModulePair (R := ℤ)
      (H := (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range)
      (N := DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) _
      (DiagonalTensorPower.map (AbsoluteGaloisGroup L) (AbsoluteGaloisGroup K) h
        c.symm.toAddMonoidHom).toIntLinearMap
      (fun k t ↦ map_smul_of_equivariant (ψ := Subgroup.subtype _) (fun k y ↦ hc k y) k t)) q
  rw [kummerTensorBaseChange_eq_resMap n h q τ, DiagonalTensorPower.resMap_def] at hx
  rw [ContinuousCohomology.res_def]
  refine (ConcreteCategory.congr_hom ((ContinuousCohomology.map_congr_of_hom_apply
    (φ := ContinuousMonoidHom.subgroupSubtype _) (ψ := φ.comp ψ)
    (ContinuousMonoidHom.ext fun k ↦ (hψ k).symm) _ _
    (fun t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h ↦ ?_) q).trans
      hcomp) x).trans (by rw [ConcreteCategory.comp_apply, hx, map_zero])
  have hcoeff : (c.symm.toAddMonoidHom).comp (kummerCoeffBaseChange n τ) = .id _ :=
    AddMonoidHom.ext c.symm_apply_apply
  -- a composite of morphisms of topological representations evaluates as the composite of the
  -- underlying maps; `TopRep.comp_apply` does not match through `TopRep.res`
  change t = (ofDiscreteModulePair (R := ℤ) _ _ _).hom ((mapPair _ _ _ h).hom t)
  rw [mapPair_hom_apply]
  refine Eq.trans ?_ (ofDiscreteModulePair_hom_apply (R := ℤ) _ _ _ _).symm
  refine Eq.trans ?_ (DFunLike.congr_fun (DiagonalTensorPower.map_comp (G := AbsoluteGaloisGroup K)
    (H := AbsoluteGaloisGroup L) (J := AbsoluteGaloisGroup K) (h := h)
    c.symm.toAddMonoidHom (kummerCoeffBaseChange n τ)) t)
  rw [hcoeff, DiagonalTensorPower.map_id, AddMonoidHom.id_apply]

/-- **Vanishing at a finite stage**: if a class of `H^q(G_K, μₙ^{⊗h})` vanishes over the algebraic
extension `L` of `K`, it vanishes over a finite separable subextension of `L/K`. -/
theorem exists_finiteDimensional_kummerTensorBaseChange_eq_zero [Algebra.IsAlgebraic K L] [NeZero n]
    {x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]}
    (hx : kummerTensorBaseChange K L n h q x = 0) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      kummerTensorBaseChange K E n h q x = 0 := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  obtain ⟨V, hV, hxV⟩ := ContinuousCohomology.exists_openSubgroup_le_res_eq_zero
    (ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))
    (H := (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range)
    (isCompact_range (absoluteGaloisGroupMap τ).continuous_toFun).isClosed
    (res_range_eq_zero_of_kummerTensorBaseChange_eq_zero τ hx)
  obtain ⟨E, hE, hsep, τ', hτ'⟩ := exists_range_absoluteGaloisGroupMap_le_of_isOpen τ V.isOpen
    fun g ↦ hV ⟨g, rfl⟩
  refine ⟨E, hE, hsep, ?_⟩
  rw [kummerTensorBaseChange_eq_resMap n h q τ', DiagonalTensorPower.resMap_def]
  exact resMap_eq_zero_of_res_eq_zero _ _ hτ' hxV

/-- **The kernel of the change of field is killed by the degree**: if a class of
`H^q(G_K, μₙ^{⊗h})` vanishes over `L`, it is killed by `[L : K]`. The extension `L/K` need not be
separable, so there may be no corestriction from `L`. If `L/K` is infinite then `finrank K L = 0`
and the statement is vacuous. -/
theorem finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero [NeZero n]
    {x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]}
    (hx : kummerTensorBaseChange K L n h q x = 0) :
    finrank K L • x = 0 := by
  by_cases hfin : FiniteDimensional K L
  swap
  · rw [finrank_of_not_finite hfin, zero_smul]
  obtain ⟨E, _, _, hE⟩ := exists_finiteDimensional_kummerTensorBaseChange_eq_zero hx
  rw [← finrank_mul_finrank K E L, mul_comm, mul_smul,
    ← kummerTensorCor_kummerTensorBaseChange K n E IsSepClosed.lift, hE, map_zero, smul_zero]

/-- **Change of field is injective in degree prime to `n`**: if every finite subextension of the
algebraic extension `L/K` has degree prime to `n`, then
`H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})` is injective for `h ≥ 1` and every `q`. -/
theorem kummerTensorBaseChange_injective [Algebra.IsAlgebraic K L] [NeZero n] (hh : h ≠ 0) (q : ℕ)
    (hL : ∀ E : IntermediateField K L, FiniteDimensional K E → n.Coprime (finrank K E)) :
    Function.Injective (kummerTensorBaseChange K L n h q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨E, hE, -, hxE⟩ := exists_finiteDimensional_kummerTensorBaseChange_eq_zero hx
  exact (nsmul_kummerTensor_bijective_of_coprime hh q (hL E hE).symm).injective
    ((finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero hxE).trans (smul_zero _).symm)

end TauCeti
