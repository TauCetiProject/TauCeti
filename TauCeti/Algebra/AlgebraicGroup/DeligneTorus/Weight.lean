/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Tate
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Descent

/-!
# The weight cocharacter of the Deligne torus and the rational weight criterion

The weight `w : 𝔾ₘ → S`, `r ↦ r⁻¹` in `S(R) = (ℂ ⊗[ℝ] R)ˣ` (`TauCeti.DeligneTorus.weight`), is a
homomorphism of real algebraic groups. On coordinate rings it is a cocharacter
`TauCeti.DeligneTorus.weightCocharacter : S →ₐc[ℝ] ℝ[T;T⁻¹]`, recovered from its natural action
on points. A real representation `V` of `S` is therefore graded by the weight spaces `V_m` of `w`,
on which `w(r)` acts by `r ^ m` (`TauCeti.DeligneTorus.weightSpace`). With the homology sign
convention of `TauCeti.DeligneTorus.hodgeComponent`, `w(r)` acts on `V^{p,q}` by `r ^ (p + q)`, and
the complexification of `V_m` is the sum of the Hodge components `V^{p,q}` with `p + q = m`. The
Tate representation `ℝ(m)`, of Hodge type `(-m, -m)`, is pure of weight `-2 * m`.

For a homomorphism `h : S → GL_{n,ℝ}`, the composite `w_h = h ∘ w` is the weight cocharacter of
`h`. The **rational weight criterion**
(`TauCeti.DeligneTorus.exists_baseChangeCocharacter_eq_weightCocharacter_comp_iff`) says that
`w_h` is defined over `ℚ`, that is, it is the base change of a cocharacter of `GL_{n,ℚ}`, exactly
when the real weight decomposition of `ℝ ⊗[ℚ] ℚⁿ` is the base change of an internal grading of
`ℚⁿ`. Then `h` is a rational Hodge structure on `ℚⁿ` in the sense of Deligne, and the rational
grading acts by `t ^ m` on its `m`-th piece; the homomorphism `h` itself need not be defined over
`ℚ`. More generally, for a homomorphism `h : S → G_ℝ` into any affine group over `ℚ` whose weight
is defined over `ℚ`, the real weight decomposition of every rational representation of `G` is the
base change of a rational grading
(`TauCeti.DeligneTorus.weightSpace_realComodule_eq_baseChange`).

## Main definitions

* `TauCeti.DeligneTorus.weightCocharacter`: the weight `w : 𝔾ₘ → S` on coordinate rings.
* `TauCeti.DeligneTorus.weightSpace V m`: the `m`-weight space of a real representation `V` of
  `S`.

## Main results

* `TauCeti.DeligneTorus.pointsHom_weightCocharacter`: on points, `weightCocharacter` is the
  weight `w`.
* `TauCeti.DeligneTorus.isInternal_weightSpace`: a real representation of `S` is the internal
  direct sum of its weight spaces.
* `TauCeti.DeligneTorus.endOfPoint_weight_tmul_of_mem_weightSpace`: `w(r)` acts on `V_m` by
  `r ^ m`.
* `TauCeti.DeligneTorus.baseChange_weightSpace`: the complexification of `V_m` is the sum of the
  Hodge components `V^{p,q}` with `p + q = m`.
* `TauCeti.DeligneTorus.weightCocharacter_normGroupLike_zpow` and
  `TauCeti.DeligneTorus.weightSpace_tateComodule`: `Nm ∘ w` is `r ↦ r⁻²`, so `ℝ(m)` is pure of
  weight `-2 * m`.
* `TauCeti.DeligneTorus.weightSpace_realComodule_eq_baseChange`: if the weight of `h : S → G_ℝ`
  descends to a cocharacter `μ` of `G`, the real weight spaces of a rational representation are the
  base changes of the weight spaces of `μ`.
* `TauCeti.DeligneTorus.exists_baseChangeCocharacter_eq_weightCocharacter_comp_iff`: **the rational
  weight criterion.**
* `TauCeti.DeligneTorus.exists_baseChangeCocharacter_eq_weightCocharacter_comp_and_weightSpace_eq`:
  the cocharacter descended from a rational grading `W` has `W m` as its `m`-weight space.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Homomorphisms `S → GL(V)`*, p. 26.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat WithConv
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.DeligneTorus

/-! ### The weight cocharacter -/

universe w

/-- The weight `w : 𝔾ₘ → S` as a natural transformation of the functors of points. -/
private noncomputable def weightPointsMap :
    HopfAlgebra.pointsFunctor.{0, 0, w} (R := ℝ) (H := ℝ[T;T⁻¹]) ⟶
      HopfAlgebra.pointsFunctor.{0, 0, w} (R := ℝ) (H := S) where
  app A := GrpCat.ofHom ((weight A).comp
    (MultiplicativeGroup.pointsMulEquiv (R := ℝ) (A := A)).toMonoidHom)
  naturality A B φ := by
    ext f
    exact ((mapValue_weight φ.hom _).trans
      (congrArg (weight B) (MultiplicativeGroup.pointsMulEquiv_mapValue φ.hom f).symm)).symm

/-- The component of `weightPointsMap` at a value algebra `A` is the weight, read through
`𝔾ₘ(A) ≃ Aˣ`. -/
private theorem weightPointsMap_app_apply (A : CommAlgCat.{w} ℝ)
    (f : HopfAlgebra.points (R := ℝ) (H := ℝ[T;T⁻¹]) A) :
    weightPointsMap.app A f = weight A (MultiplicativeGroup.pointsMulEquiv f) :=
  (rfl)

/-- **The weight cocharacter of the Deligne torus**: the weight `w : 𝔾ₘ → S`, `r ↦ r⁻¹`, on
coordinate rings. It is characterized by `TauCeti.DeligneTorus.pointsHom_weightCocharacter`. -/
noncomputable def weightCocharacter : S →ₐc[ℝ] ℝ[T;T⁻¹] :=
  (homOfPointsMap (H := _root_.CommHopfAlgCat.of ℝ ℝ[T;T⁻¹])
    (K := _root_.CommHopfAlgCat.of ℝ S) weightPointsMap.{0}).hom

/-- **On points, the weight cocharacter is the weight**: the point of `S` it attaches to a unit
`r` of a real algebra `R` is `w(r)`. -/
@[simp]
theorem pointsHom_weightCocharacter {R : Type*} [CommRing R] [Algebra ℝ R] (r : Rˣ) :
    Cocharacter.pointsHom R weightCocharacter r = weight R r := by
  have h := mapPointsFunctor_homOfPointsMap_app (H := _root_.CommHopfAlgCat.of ℝ ℝ[T;T⁻¹])
    (K := _root_.CommHopfAlgCat.of ℝ S) weightPointsMap.{0} (CommAlgCat.of ℝ R)
    (toConv (laurentEval r))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, weightPointsMap_app_apply, ofConv_toConv,
    mapValue_weight] at h
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply]
  refine h.trans (congrArg (weight R) (Units.ext ?_))
  simp

/-! ### Weight spaces of representations of `S` -/

section WeightSpace

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V]

/-- **The `m`-weight space of a real representation `V` of `S`**: the subspace on which the weight
`w(r)` acts by `r ^ m` (`TauCeti.DeligneTorus.endOfPoint_weight_tmul_of_mem_weightSpace`). It is
the weight space of the restriction of `V` along the weight cocharacter. -/
noncomputable def weightSpace (m : ℤ) : Submodule ℝ V :=
  DiagonalizableGroup.weightSpace V
    (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).toBialgHom.comp
      weightCocharacter).toCoalgHom) (Multiplicative.ofAdd m)

/-- `weightSpace V m` is the `m`-weight space of `V` restricted along the weight cocharacter. -/
theorem weightSpace_def (m : ℤ) :
    weightSpace V m = DiagonalizableGroup.weightSpace V
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).toBialgHom.comp
        weightCocharacter).toCoalgHom) (Multiplicative.ofAdd m) :=
  (rfl)

/-- **A real representation of `S` is the internal direct sum of its weight spaces.** -/
theorem isInternal_weightSpace : DirectSum.IsInternal (weightSpace V) := by
  refine DirectSum.IsInternal.comp_equiv (A := DiagonalizableGroup.weightSpace V
    (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).toBialgHom.comp
      weightCocharacter).toCoalgHom)) ?_ Multiplicative.ofAdd
  -- The weight decomposition is stated with classical decidable equality on the characters.
  convert DiagonalizableGroup.isInternal_weightSpace V _

variable {V}

/-- **The weight `w(r)` acts on `V_m` by `r ^ m`.** For a unit `r` of a real algebra `R`, the
point `w(r)` of `S` sends `a ⊗ v`, for `v` in the `m`-weight space, to `a * r ^ m ⊗ v`. -/
theorem endOfPoint_weight_tmul_of_mem_weightSpace {R : Type*} [CommRing R] [Algebra ℝ R]
    (r : Rˣ) (a : R) {m : ℤ} {v : V} (hv : v ∈ weightSpace V m) :
    Comodule.endOfPoint V (weight R r).ofConv (a ⊗ₜ[ℝ] v) = (a * ((r ^ m : Rˣ) : R)) ⊗ₜ[ℝ] v := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ
  have hr : (weight R r).ofConv =
      ((laurentEval (R := ℝ) r).comp e.symm.toAlgEquiv.toAlgHom).comp
        (e.toBialgHom.comp weightCocharacter : S →ₐ[ℝ] MonoidAlgebra ℝ (Multiplicative ℤ)) := by
    rw [← pointsHom_weightCocharacter, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply,
      ofConv_toConv]
    refine AlgHom.ext fun s ↦ ?_
    simp [e]
  have ht : e.symm (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℝ)) =
      LaurentPolynomial.T m := e.symm_apply_eq.mpr
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv_single (R := ℝ) (A := ℝ) (M := ℤ) m 1).symm
  rw [hr, DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace V _ _ a hv]
  simp [ht, laurentEval_T]

/-- The weight cocharacter, complexified and read in `ℂ ⊗[ℝ] S ≅ ℂ[ℤ²]`, is the pushforward along
`(a, b) ↦ -(a + b)`: on points it is `r ↦ (r⁻¹, r⁻¹)` in `S(R) ≅ Rˣ × Rˣ`. -/
private theorem mapDomain_splittingBialgEquiv_one_tmul (s : S) :
    MonoidAlgebra.mapDomainBialgHom ℂ
        (AddMonoidHom.toMultiplicative (-(AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)))
        (splittingBialgEquiv (1 ⊗ₜ[ℝ] s)) =
      MonoidAlgebra.mapAlgHom (Multiplicative ℤ) (Algebra.ofId ℝ ℂ)
        (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ (weightCocharacter s)) := by
  let R := MonoidAlgebra ℂ (Multiplicative ℤ)
  let q : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (-(AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ))
  have hq (a b : ℤ) : q (.ofAdd (a, b)) = .ofAdd (-(a + b)) := rfl
  let r : Rˣ := (MonoidAlgebra.of ℂ (Multiplicative ℤ)).toHomUnits (.ofAdd 1)
  -- The right side is evaluation of the weight cocharacter at the unit `r = X`.
  have hT : AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ (LaurentPolynomial.T 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 :=
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_single 1 1
  have hψ : ((MonoidAlgebra.mapAlgHom (Multiplicative ℤ) (Algebra.ofId ℝ ℂ)).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).toAlgEquiv.toAlgHom : ℝ[T;T⁻¹] →ₐ[ℝ] R) =
        laurentEval r := by
    refine laurentEval_unique r _ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, BialgEquiv.coe_toAlgEquiv, hT,
      MonoidAlgebra.mapAlgHom_single, map_one, r, MonoidHom.coe_toHomUnits]
    exact (MonoidAlgebra.of_apply _ _ _).symm
  have hr : ((r⁻¹ : Rˣ) : R) = MonoidAlgebra.single (Multiplicative.ofAdd (-1)) 1 := by
    rw [← map_inv, MonoidHom.coe_toHomUnits, MonoidAlgebra.of_apply, ← ofAdd_neg]
  -- On points, both sides are the point `w(r) = (r⁻¹, r⁻¹)` of `S` with values in `ℂ[ℤ]`.
  have hpt : AlgHom.mapValue
      ((MonoidAlgebra.mapDomainBialgHom ℂ q : _ →ₐ[ℂ] R).restrictScalars ℝ) splittingPoint =
        weight R r := by
    apply (complexSplitting R).injective
    rw [complexSplitting_mapValue, complexSplitting_splittingPoint, complexSplitting_weight]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
      · rw [Units.coe_map, MonoidHom.coe_ofClass]
        dsimp only
        rw [MonoidHom.coe_toHomUnits, MonoidAlgebra.of_apply, BialgHom.coe_toAlgHom,
          MonoidAlgebra.mapDomainBialgHom_single, hq, hr]
        norm_num
  have h := congrArg (fun f : WithConv (S →ₐ[ℝ] R) ↦ f.ofConv s) hpt
  rw [← pointsHom_weightCocharacter, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply,
    ← hψ] at h
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    BialgEquiv.coe_toAlgEquiv] at h
  rw [splittingBialgEquiv_one_tmul]
  exact h

/-- **The complexified weight spaces are sums of Hodge components.** The complexification of the
`m`-weight space of a real representation `V` of `S` is the sum of its Hodge components `V^{p,q}`
with `p + q = m`. -/
theorem baseChange_weightSpace (m : ℤ) :
    (weightSpace V m).baseChange ℂ = ⨆ p : ℤ, hodgeComponent V p (m - p) := by
  let _ := Comodule.baseChange (R := ℝ) (H := S) (M := V) ℂ
  let q : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (-(AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ))
  let σ : ℂ ⊗[ℝ] S →ₗc[ℂ] MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)) :=
    (splittingBialgEquiv : ℂ ⊗[ℝ] S →ₐc[ℂ] MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  rw [weightSpace_def, ← DiagonalizableGroup.weightSpace_baseChange V
    (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).toBialgHom.comp
      weightCocharacter).toCoalgHom)
    ((MonoidAlgebra.mapDomainBialgHom ℂ q :
      MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)) →ₗc[ℂ] MonoidAlgebra ℂ (Multiplicative ℤ)).comp σ)
    mapDomain_splittingBialgEquiv_one_tmul,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup_le fun p ↦ ?_)
  · -- A character `(a, b)` with `-(a + b) = m` is the Hodge type `(-a, m + a)`.
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ ab : ℤ × ℤ, Multiplicative.ofAdd ab = x := ⟨x.toAdd, rfl⟩
    have hab : b = -(m - -a) := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, q] at hx
      have := congrArg Multiplicative.toAdd hx
      simp at this
      omega
    refine le_iSup_of_le (-a) (le_of_eq ?_)
    rw [hodgeComponent_def, neg_neg, hab]
  · refine le_iSup₂_of_le (Multiplicative.ofAdd (-p, -(m - p))) ?_ (le_of_eq ?_)
    · simp [q]
    · rw [hodgeComponent_def]

end WeightSpace

/-! ### The Tate representations -/

/-- **The weight cocharacter pairs with the norm character to `t ↦ t⁻²`**: `Nm ∘ w` is
`r ↦ r⁻²`, so the weight cocharacter sends `Nm ^ m` to `T ^ (-2 * m)`. -/
@[simp]
theorem weightCocharacter_normGroupLike_zpow (m : ℤ) :
    weightCocharacter ((normGroupLike ^ m : GroupLike ℝ S) : S) =
      LaurentPolynomial.T (-2 * m) := by
  let u := LaurentPolynomial.genericUnit ℝ
  have hid : laurentEval (R := ℝ) u = AlgHom.id ℝ ℝ[T;T⁻¹] :=
    (laurentEval_unique u _ (by simp [u, LaurentPolynomial.genericUnit_val])).symm
  have h := congrArg (fun f : WithConv (S →ₐ[ℝ] ℝ[T;T⁻¹]) ↦
    f.ofConv ((normGroupLike ^ m : GroupLike ℝ S) : S)) (pointsHom_weightCocharacter u)
  simp only [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    AlgHom.comp_apply, hid, AlgHom.id_apply, apply_normGroupLike_zpow, norm_weight] at h
  rw [BialgHom.coe_toAlgHom] at h
  rw [h, ← zpow_natCast, ← zpow_neg_one, ← zpow_mul, ← zpow_mul,
    LaurentPolynomial.genericUnit_zpow_val]
  congr 1
  ring

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- **The Tate representation `ℝ(m)` is pure of weight `-2 * m`**: it is all of its
`(-2 * m)`-weight space. In particular `ℝ(1)`, of Hodge type `(-1, -1)`, has weight `-2`. -/
theorem weightSpace_tateComodule (m : ℤ) :
    letI := tateComodule V m
    weightSpace V (-2 * m) = ⊤ := by
  let _ := tateComodule V m
  refine eq_top_iff.mpr fun v _ ↦ ?_
  rw [weightSpace_def, DiagonalizableGroup.mem_weightSpace, tateComodule_coact_apply,
    TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  exact (congrArg (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ)
    (weightCocharacter_normGroupLike_zpow m)).trans
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv_single (-2 * m) 1)

/-! ### The rational weight criterion -/

section RationalWeight

variable {H : _root_.CommHopfAlgCat.{0} ℚ} (M : Type*) [AddCommGroup M] [Module ℚ M]
  [Comodule ℚ H M]

/-- The weight spaces of the real representation of `S` defined by `h` are the weight spaces of
`ℝ ⊗[ℚ] M` restricted along the weight cocharacter `w_h = h ∘ w` of `h`. -/
theorem weightSpace_realComodule (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S)
    (m : ℤ) :
    letI := realComodule M h
    letI := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
    weightSpace (ℝ ⊗[ℚ] M) m = DiagonalizableGroup.weightSpace (ℝ ⊗[ℚ] M)
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).toBialgHom.comp
        (weightCocharacter.comp h.hom)).toCoalgHom) (Multiplicative.ofAdd m) := by
  let _ := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
  ext v
  -- The coaction of the real representation is the base-changed coaction pushed along `h`.
  have hcoact : Comodule.coact (self := realComodule M h) v =
      TensorProduct.map LinearMap.id h.hom.toCoalgHom.toLinearMap
        (Comodule.coact (C := ℝ ⊗[ℚ] H) v) := by
    rw [realComodule_def]
    exact Comodule.corestrict_coact_apply (M := ℝ ⊗[ℚ] M) h.hom.toCoalgHom v
  let _ := realComodule M h
  rw [weightSpace_def, DiagonalizableGroup.mem_weightSpace, DiagonalizableGroup.mem_weightSpace,
    hcoact, TensorProduct.map_map, LinearMap.id_comp]
  -- The linear map underlying a composite of bialgebra morphisms is the composite of their
  -- linear maps; there is no rewrite lemma at the `toCoalgHom.toLinearMap` level used here.
  rfl

/-- **Real weight spaces of a representation with rational weight.** Let `h : S → G_ℝ` be a
homomorphism into the real extension of an affine group `G` over `ℚ`, whose weight `w_h = h ∘ w`
is the base change of a cocharacter `μ` of `G`. Then for every rational representation `M` of
`G`, the `m`-weight space of the real representation `ℝ ⊗[ℚ] M` of `S` is the base change of the
`m`-weight space of `M` for `μ`, on which `μ(t)` acts by `t ^ m`. -/
theorem weightSpace_realComodule_eq_baseChange
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) {μ : H →ₐc[ℚ] ℚ[T;T⁻¹]}
    (hμ : μ.baseChangeCocharacter ℝ = weightCocharacter.comp h.hom) (m : ℤ) :
    letI := realComodule M h
    weightSpace (ℝ ⊗[ℚ] M) m = (DiagonalizableGroup.weightSpace M
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℚ ℚ ℤ).toBialgHom.comp μ).toCoalgHom)
      (Multiplicative.ofAdd m)).baseChange ℝ := by
  rw [weightSpace_realComodule, ← hμ, BialgHom.weightSpace_baseChangeCocharacter]

attribute [local instance] GeneralLinear.standardComodule

/-- **The rational weight criterion.** Let `h : S → GL_{n,ℝ}` be a homomorphism from the Deligne
torus. Its weight `w_h = h ∘ w` is the base change of a cocharacter of `GL_{n,ℚ}` exactly when the
weight decomposition of the real representation `ℝ ⊗[ℚ] ℚⁿ` of `S` defined by `h` is the base
change of an internal grading `W` of `ℚⁿ`.

The descended cocharacter acts on `W m` by `t ↦ t ^ m`
(`TauCeti.DeligneTorus.exists_baseChangeCocharacter_eq_weightCocharacter_comp_and_weightSpace_eq`).
Only the weight is required to descend: `h` itself need not be defined over `ℚ`. -/
theorem exists_baseChangeCocharacter_eq_weightCocharacter_comp_iff {n : ℕ}
    (h : baseChange (K := ℝ) (GeneralLinear.coordinateHopfAlgebra ℚ n) ⟶
      _root_.CommHopfAlgCat.of ℝ S) :
    (∃ μ : GeneralLinear.coordinateHopfAlgebra ℚ n →ₐc[ℚ] ℚ[T;T⁻¹],
        μ.baseChangeCocharacter ℝ = weightCocharacter.comp h.hom) ↔
      ∃ W : ℤ → Submodule ℚ (Fin n → ℚ), DirectSum.IsInternal W ∧ ∀ m,
        letI := realComodule (Fin n → ℚ) h
        (W m).baseChange ℝ = weightSpace (ℝ ⊗[ℚ] (Fin n → ℚ)) m := by
  simp only [weightSpace_realComodule]
  exact GeneralLinear.exists_baseChangeCocharacter_eq_iff _

/-- **The cocharacter descended from a rational grading.** Let `h : S → GL_{n,ℝ}` be a
homomorphism from the Deligne torus whose real weight decomposition of `ℝ ⊗[ℚ] ℚⁿ` is the base
change of an internal grading `W` of `ℚⁿ`. Then the weight `w_h = h ∘ w` is the base change of a
cocharacter `μ` of `GL_{n,ℚ}` whose `m`-weight space is `W m`, so that `μ(t)` acts on `W m` by
`t ^ m`. -/
theorem exists_baseChangeCocharacter_eq_weightCocharacter_comp_and_weightSpace_eq {n : ℕ}
    (h : baseChange (K := ℝ) (GeneralLinear.coordinateHopfAlgebra ℚ n) ⟶
      _root_.CommHopfAlgCat.of ℝ S)
    {W : ℤ → Submodule ℚ (Fin n → ℚ)} (hW : DirectSum.IsInternal W)
    (hWh : ∀ m,
      letI := realComodule (Fin n → ℚ) h
      (W m).baseChange ℝ = weightSpace (ℝ ⊗[ℚ] (Fin n → ℚ)) m) :
    ∃ μ : GeneralLinear.coordinateHopfAlgebra ℚ n →ₐc[ℚ] ℚ[T;T⁻¹],
      μ.baseChangeCocharacter ℝ = weightCocharacter.comp h.hom ∧ ∀ m,
        DiagonalizableGroup.weightSpace (Fin n → ℚ)
          (((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℚ ℚ ℤ).toBialgHom.comp μ).toCoalgHom)
          (Multiplicative.ofAdd m) = W m := by
  simp only [weightSpace_realComodule] at hWh
  exact GeneralLinear.exists_baseChangeCocharacter_eq_and_weightSpace_eq _ hW hWh

end RationalWeight

end TauCeti.DeligneTorus
