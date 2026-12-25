/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Subcomodule

/-!
# Graded pieces of the cocharacter filtration

For a cocharacter `l`, write `F^a V` for the sum of the weight spaces of weights at least `a`.
Projection onto weight `a` induces a short exact sequence of representations of the dynamic
parabolic `P(l)`

`0 → F^(a+1) V → F^a V → Vₐ → 0`.

The dynamic Levi `Z(l)` acts on `Vₐ` and the parabolic acts through the limit `P(l) → Z(l)`.
For an input of weight `i`, the weight-`a` component of the coaction is given by the
degree-`a - i` coefficient of the conjugation family
(`BialgHom.map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace`).
Negative coefficients vanish on the parabolic. Thus on `F^a V` only the constant
coefficient contributes, applied to the coaction of the weight-`a` projection
(`BialgHom.map_cocharacterWeightProj_coact_of_mem_weightFiltration`).

The inclusion `BialgHom.weightFiltrationIncl` from `F^b V` to `F^a V` is injective for
any `a ≤ b`. The map `BialgHom.weightFiltrationProj` is surjective. Exactness at the
middle term for `b = a + 1` is `BialgHom.exact_weightFiltrationIncl_weightFiltrationProj`.
These maps use the inherited coactions of `TauCeti.Subcomodule.instComodule` and the
inclusion `TauCeti.Subcomodule.inclusion`. Both require flatness of the coordinate algebra.
We assume this for the parabolic, as holds over a field. Flatness for the Levi follows by
`BialgHom.flat_levi_of_flat_parabolic`. The weight summands and filtration steps split as
modules, so their inclusions remain injective under tensor products even without flatness.
The flatness hypothesis here allows us to use the library's induced coactions directly.
There is no finiteness assumption on `V`.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(i)–(iii),
  pp. 550–551, for the reductive group case.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

section Inclusion

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
  [Module.Flat R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l))]

/-- For `a ≤ b`, the parabolic-equivariant inclusion of `F^b V` into `F^a V`. -/
noncomputable def weightFiltrationIncl {a b : ℤ} (h : a ≤ b) :
    Comodule.Hom R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l))
      (l.parabolicWeightFiltration V b) (l.parabolicWeightFiltration V a) :=
  letI := Comodule.Corestrict (M := V)
    (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
  Subcomodule.inclusion (N := l.parabolicWeightFiltration V b)
    (P := l.parabolicWeightFiltration V a) (by
      rw [← Subcomodule.toSubmodule_le_toSubmodule, parabolicWeightFiltration_toSubmodule,
        parabolicWeightFiltration_toSubmodule]
      exact l.weightFiltration_antitone V h)

/-- The inclusion between filtration steps preserves the underlying vector. -/
@[simp↓]
theorem coe_weightFiltrationIncl {a b : ℤ} (h : a ≤ b) (v : l.parabolicWeightFiltration V b) :
    (l.weightFiltrationIncl V h v : V) = v := by
  rw [weightFiltrationIncl, @Subcomodule.inclusion_apply, Submodule.coe_inclusion]

/-- The inclusion of nested filtration steps is injective. -/
theorem weightFiltrationIncl_injective {a b : ℤ} (h : a ≤ b) :
    Function.Injective (l.weightFiltrationIncl V h) := by
  rw [weightFiltrationIncl, ← @Comodule.Hom.coe_toLinearMap,
    @Subcomodule.inclusion_toLinearMap]
  exact Submodule.inclusion_injective _

end Inclusion

section Graded

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)
  (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

-- The underlying submodules have the same carriers as the two subcomodules.
private noncomputable def weightFiltrationProjLinear (a : ℤ) :
    ↥(l.parabolicWeightFiltration V a) →ₗ[R] ↥(l.leviWeightSpace V a) :=
  letI := Comodule.Corestrict (M := V)
    (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
  letI := Comodule.Corestrict (M := V)
    (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
  (l.cocharacterWeightProj V a).restrict
    (p := (l.parabolicWeightFiltration V a).toSubmodule)
    (q := (l.leviWeightSpace V a).toSubmodule) fun v _ ↦
      Subcomodule.mem_toSubmodule.mpr (l.mem_leviWeightSpace.mpr (l.cocharacterWeightProj_mem a v))

private theorem coe_weightFiltrationProjLinear (a : ℤ) (v : l.parabolicWeightFiltration V a) :
    (l.weightFiltrationProjLinear V a v : V) = l.cocharacterWeightProj V a v := by
  rw [weightFiltrationProjLinear]
  exact LinearMap.coe_restrict_apply _ v

variable [Module.Flat R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l))]

private theorem weightFiltrationProjLinear_map_coact (a : ℤ) :
    letI := Comodule.Corestrict (M := ↥(l.leviWeightSpace V a))
      l.parabolicLimitToLeviCoordinateMap.hom.toCoalgHom
    let P := CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l)
    TensorProduct.map (l.weightFiltrationProjLinear V a) LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := P) (M := ↥(l.parabolicWeightFiltration V a)) =
      Comodule.coact (R := R) (C := P) (M := ↥(l.leviWeightSpace V a)) ∘ₗ
        l.weightFiltrationProjLinear V a := by
  let q := (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
  let r := (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
  let j := l.parabolicLimitToLeviCoordinateMap.hom.toCoalgHom
  let _ := Comodule.Corestrict (M := V) q
  let _ := Comodule.Corestrict (M := V) r
  let F := l.parabolicWeightFiltration V a
  let W := l.leviWeightSpace V a
  let p := l.cocharacterWeightProj V a
  have hf : SMulMemClass.subtype W ∘ₗ l.weightFiltrationProjLinear V a =
      p ∘ₗ SMulMemClass.subtype F := by
    ext v
    simp only [LinearMap.comp_apply, SMulMemClass.subtype_apply]
    exact l.coe_weightFiltrationProjLinear V a v
  have hq : ∀ h ∈ parabolicDefiningHopfIdeal l, q.toLinearMap h = 0 := by
    simp only [q, CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]
    exact fun h ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff (.of R H) _ h).mpr
  have hj : j.toLinearMap ∘ₗ r.toLinearMap = q.toLinearMap ∘ₗ conjugationCoeff l 0 := by
    ext h
    simp only [j, r, q, LinearMap.comp_apply, conjugationCoeff_apply, CoalgHom.coe_toLinearMap,
      BialgHom.coe_toCoalgHom]
    exact l.parabolicLimitToLeviCoordinateMap_mk h
  ext v
  -- Compare both coactions in V ⊗ O(P), where we can use the coefficient formula.
  apply Module.Flat.rTensor_preserves_injective_linearMap (SMulMemClass.subtype W)
    (SMulMemClass.subtype_injective W)
  simp only [LinearMap.comp_apply]
  calc
    _ = TensorProduct.map p q.toLinearMap (Comodule.coact (v : V)) := by
      rw [LinearMap.rTensor_map, hf, ← LinearMap.map_rTensor]
      simp only [Subcomodule.subtype_rTensor_coact, Comodule.corestrict_coact_apply q,
        TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    _ = (q.toLinearMap ∘ₗ conjugationCoeff l 0).lTensor V (Comodule.coact (p v)) :=
      l.map_cocharacterWeightProj_coact_of_mem_weightFiltration hq
        (l.mem_parabolicWeightFiltration.mp v.property)
    _ = _ := by
      -- On the target we restrict to the Levi via r, then inflate via j.
      rw [Comodule.corestrict_coact_apply j, ← LinearMap.lTensor_def,
        ← LinearMap.lTensor_rTensor_comm]
      simp only [Subcomodule.subtype_rTensor_coact, Comodule.corestrict_coact_apply r,
        ← LinearMap.lTensor_def, ← hj, LinearMap.lTensor_comp_apply]
      rw [l.coe_weightFiltrationProjLinear V a v]

/-- The projection to weight `a` is a morphism of representations of the dynamic parabolic
when the target is inflated along the limit morphism to the dynamic Levi. -/
noncomputable def weightFiltrationProj (a : ℤ) :
    letI := Comodule.Corestrict (M := ↥(l.leviWeightSpace V a))
      l.parabolicLimitToLeviCoordinateMap.hom.toCoalgHom
    Comodule.Hom R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l))
      (l.parabolicWeightFiltration V a) (l.leviWeightSpace V a) :=
  letI := Comodule.Corestrict (M := ↥(l.leviWeightSpace V a))
    l.parabolicLimitToLeviCoordinateMap.hom.toCoalgHom
  ⟨l.weightFiltrationProjLinear V a, l.weightFiltrationProjLinear_map_coact V a⟩

/-- The underlying vector of the parabolic projection is its weight-`a` component. -/
@[simp↓]
theorem coe_weightFiltrationProj (a : ℤ) (v : l.parabolicWeightFiltration V a) :
    (l.weightFiltrationProj V a v : V) = l.cocharacterWeightProj V a v := by
  rw [weightFiltrationProj, @Comodule.Hom.coe_mk, coe_weightFiltrationProjLinear]

/-- The projection from `F^a V` onto the weight-`a` space is surjective. -/
theorem weightFiltrationProj_surjective (a : ℤ) :
    Function.Surjective (l.weightFiltrationProj V a) := by
  intro w
  have hw := l.mem_leviWeightSpace.mp w.property
  refine ⟨⟨w, l.mem_parabolicWeightFiltration.mpr
    (l.cocharacterWeightSpace_le_weightFiltration V le_rfl hw)⟩, ?_⟩
  rw [Subtype.ext_iff, coe_weightFiltrationProj]
  exact l.cocharacterWeightProj_of_mem hw

/-- The kernel of the parabolic-equivariant projection `F^a V → Vₐ` is the image of
`F^(a+1) V`. Together with injectivity of the inclusion and surjectivity of the projection,
this gives a short exact sequence. -/
theorem exact_weightFiltrationIncl_weightFiltrationProj (a : ℤ) :
    Function.Exact (l.weightFiltrationIncl V (Int.le_add_one (le_refl a)))
      (l.weightFiltrationProj V a) := by
  intro v
  rw [Subtype.ext_iff, coe_weightFiltrationProj, ZeroMemClass.coe_zero]
  rw [l.cocharacterWeightProj_eq_zero_iff_of_mem_weightFiltration
    (l.mem_parabolicWeightFiltration.mp v.property)]
  constructor
  · intro hv
    refine ⟨⟨v, l.mem_parabolicWeightFiltration.mpr hv⟩, ?_⟩
    rw [Subtype.ext_iff, coe_weightFiltrationIncl]
  · rintro ⟨w, rfl⟩
    rw [coe_weightFiltrationIncl]
    exact l.mem_parabolicWeightFiltration.mp w.property

end Graded

end BialgHom
