/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution

/-!
# Computing `Ext` linearly by a complex of topological modules

Let `0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` be a resolution of an object `F` of an `R`-linear abelian category, and
let `P` be an object such that `Extᵏ⁺¹(P, Kʲ) = 0` for all `j` and `k`. Let `L` be a complex of
topological `R`-modules with `R`-linear equivalences `Lⁿ ≃ Hom(P, Kⁿ)` that commute with the
differentials. Then `Extⁿ(P, F)` is `R`-linearly equivalent to the homology of `L` in degree `n`.

This is the `R`-linear form of `CochainComplex.extAddEquivHomologyOfResolution`, for complexes such
as continuous cochains, whose homology is formed in the category `TopModuleCat R`. This category is
not abelian, so its homology is treated by the lemmas on `TopModuleCat R` and not by those on
abelian groups.

## Main definitions

* `CochainComplex.extLinearEquivHomologyOfResolution`: the equivalence `Extⁿ(P, F) ≃ₗ[R] Hⁿ(L)`,
  under the hypotheses above.

## Main results

All of them hold under the hypotheses above.

* `CochainComplex.extLinearEquivHomologyOfResolution_extMk`: the equivalence sends the class of a
  cocycle `P ⟶ Kⁿ` to the homology class of the corresponding cycle of `L`.
* `CochainComplex.extLinearEquivHomologyOfResolution_comp_mk₀`: the equivalence is natural in
  morphisms of resolutions with compatible morphisms of complexes of topological modules.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.1.2A.
* The Stacks Project, Derived Categories, Lemma 13.15.6 (tag 05T8) and Lemma 13.16.7 (tag 015E).
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {F : C} {K : CochainComplex C ℕ} (ι : F ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1))
  {P : C} (hP : ∀ j k, Subsingleton (Ext.{w} P (K.X j) (k + 1)))
  {R : Type*} [Ring R] [TopologicalSpace R] [Linear R C]
  (L : CochainComplex (TopModuleCat.{t} R) ℕ) (e : ∀ n, L.X n ≃ₗ[R] (P ⟶ K.X n))
  (he : ∀ n (x : L.X n), e n x ≫ K.d n (n + 1) = e (n + 1) ((L.d n (n + 1)).hom x))

omit [HasExt.{w} C] in
include he in
private lemma equiv_iCycles_comp_d (n : ℕ) (z : L.cycles n) :
    e n (L.iCycles n z) ≫ K.d n (n + 1) = 0 := by
  rw [he, HomologicalComplex.d_iCycles_apply, map_zero]

/-- The class in `Extⁿ(P, F)` of a cycle of `L`. -/
private noncomputable def topCyclesToExt (n : ℕ) : L.cycles n →ₗ[R] Ext.{w} P F n where
  toFun z := K.extMk ι hι hι' hK (e n (L.iCycles n z)) (equiv_iCycles_comp_d L e he n z)
  map_add' _ _ := by
    simp only [map_add]
    exact K.extMk_add _ _ _ _ _ _ _ _
  map_smul' _ _ := by
    simp only [map_smul, RingHom.id_apply]
    exact K.extMk_smul _ _ _ _ _ _ _

private lemma topCyclesToExt_eq_extMk {n : ℕ} (z : L.cycles n) (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) (hz : e n (L.iCycles n z) = f) :
    topCyclesToExt ι hι hι' hK L e he n z = K.extMk ι hι hι' hK f hf := by
  subst hz
  rfl

include hP in
private lemma topCyclesToExt_eq_zero_iff (n : ℕ) (z : L.cycles n) :
    topCyclesToExt ι hι hι' hK L e he n z = 0 ↔ L.homologyπ n z = 0 := by
  rw [topCyclesToExt_eq_extMk ι hι hι' hK L e he z _ (equiv_iCycles_comp_d L e he n z) rfl]
  cases n with
  | zero =>
    refine (K.extMk_zero_eq_zero_iff _ _ _ _ _ _).trans ?_
    refine (map_eq_zero_iff (e 0) (e 0).injective).trans ?_
    refine (map_eq_zero_iff (L.iCycles 0).hom (L.iCycles_injective 0)).trans ?_
    exact (map_eq_zero_iff (L.homologyπ 0).hom
      (L.homologyπ_injective_of_d_eq_zero (m := 0) (by simp) (L.shape _ _ (by simp)))).symm
  | succ n =>
    refine (K.extMk_succ_eq_zero_iff _ _ _ _ hP _ _).trans (Iff.trans ?_
      (L.homologyπ_eq_zero_iff _ (CochainComplex.prev_nat_succ n)).symm)
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨x, rfl⟩ := (e n).surjective g
      exact ⟨x, L.iCycles_injective _ ((L.iCycles_toCycles_apply _ _).trans
        ((e (n + 1)).injective ((he n x).symm.trans hg)))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e n x, (he n x).trans (congrArg (e (n + 1)) (L.iCycles_toCycles_apply _ _).symm)⟩

include hP in
private lemma topCyclesToExt_surjective (n : ℕ) :
    Function.Surjective (topCyclesToExt ι hι hι' hK L e he n) := by
  intro α
  obtain ⟨f, hf, rfl⟩ := K.extMk_surjective ι hι hι' hK hP α
  obtain ⟨x, rfl⟩ := (e n).surjective f
  have hx : (L.d n (n + 1)).hom x = 0 :=
    (map_eq_zero_iff (e (n + 1)) (e (n + 1)).injective).1 ((he n x).symm.trans hf)
  exact ⟨L.cyclesMkOfEq x (n + 1) (by simp) hx, topCyclesToExt_eq_extMk ι hι hι' hK L e he _ _ hf
    (congrArg (e n) (L.iCycles_cyclesMkOfEq x _ _ hx))⟩

/-- **`Ext` from an acyclic resolution, linearly, by a complex of topological modules.** Let
`0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` be a resolution of `F` with `Extᵏ⁺¹(P, Kʲ) = 0` for all `j` and `k`, and let
`L` be a complex of topological `R`-modules with `R`-linear equivalences `e n : Lⁿ ≃ Hom(P, Kⁿ)`
that commute with the differentials. Then `Extⁿ(P, F)` is the homology of `L` in degree `n`. The
class of a cocycle `e n x` corresponds to the homology class of the cycle `x`
(`CochainComplex.extLinearEquivHomologyOfResolution_extMk`). -/
noncomputable def extLinearEquivHomologyOfResolution (n : ℕ) :
    Ext.{w} P F n ≃ₗ[R] L.homology n :=
  (LinearEquiv.ofBijective
    (L.descHomologyₗ (topCyclesToExt ι hι hι' hK L e he n)
      fun z ↦ (topCyclesToExt_eq_zero_iff ι hι hι' hK hP L e he n z).2)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
      obtain ⟨z, rfl⟩ := L.homologyπ_surjective n x
      exact (topCyclesToExt_eq_zero_iff ι hι hι' hK hP L e he n z).1
        ((L.descHomologyₗ_π _ _ z).symm.trans hx),
    fun α ↦ by
      obtain ⟨z, rfl⟩ := topCyclesToExt_surjective ι hι hι' hK hP L e he n α
      exact ⟨_, L.descHomologyₗ_π _ _ z⟩⟩).symm

/-- `CochainComplex.extLinearEquivHomologyOfResolution` sends the class `CochainComplex.extMk` of a
cocycle `f : P ⟶ Kⁿ` to the homology class of the cycle of `L` that corresponds to `f`. -/
lemma extLinearEquivHomologyOfResolution_extMk {n : ℕ} (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) (z : L.cycles n) (hz : e n (L.iCycles n z) = f) :
    extLinearEquivHomologyOfResolution ι hι hι' hK hP L e he n (K.extMk ι hι hι' hK f hf) =
      L.homologyπ n z := by
  apply (extLinearEquivHomologyOfResolution ι hι hι' hK hP L e he n).symm.injective
  rw [LinearEquiv.symm_apply_apply, ← topCyclesToExt_eq_extMk ι hι hι' hK L e he z f hf hz]
  exact (L.descHomologyₗ_π _ _ z).symm

variable {F' : C} {K' : CochainComplex C ℕ} (ι' : F' ⟶ K'.X 0) [Mono ι']
  (hι₁ : ι' ≫ K'.d 0 1 = 0) (hι₁' : (ShortComplex.mk ι' (K'.d 0 1) hι₁).Exact)
  (hK' : ∀ j, K'.ExactAt (j + 1)) {φ : F ⟶ F'} {ψ : K ⟶ K'} (hψ : ι ≫ ψ.f 0 = φ ≫ ι')
  (hP' : ∀ j k, Subsingleton (Ext.{w} P (K'.X j) (k + 1)))
  (L' : CochainComplex (TopModuleCat.{t} R) ℕ) (e' : ∀ n, L'.X n ≃ₗ[R] (P ⟶ K'.X n))
  (he' : ∀ n (x : L'.X n), e' n x ≫ K'.d n (n + 1) = e' (n + 1) ((L'.d n (n + 1)).hom x))
  (θ : L ⟶ L') (hθ : ∀ n (x : L.X n), e n x ≫ ψ.f n = e' n ((θ.f n).hom x))

include hψ hθ in
/-- **Naturality in morphisms of resolutions**: let `ψ : K ⟶ K'` be a chain map that lifts
`φ : F ⟶ F'`, and `θ : L ⟶ L'` a morphism of complexes of topological modules that corresponds to
composition with `ψ`. Then `CochainComplex.extLinearEquivHomologyOfResolution` carries the
pushforward along `φ` on `Extⁿ(P, -)` to the map induced by `θ` in homology. -/
theorem extLinearEquivHomologyOfResolution_comp_mk₀ (n : ℕ) (x : Ext.{w} P F n) :
    extLinearEquivHomologyOfResolution ι' hι₁ hι₁' hK' hP' L' e' he' n
        (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (HomologicalComplex.homologyMap θ n).hom
        (extLinearEquivHomologyOfResolution ι hι hι' hK hP L e he n x) := by
  obtain ⟨z, rfl⟩ := topCyclesToExt_surjective ι hι hι' hK hP L e he n x
  have hz : e' n (L'.iCycles n (HomologicalComplex.cyclesMap θ n z)) =
      e n (L.iCycles n z) ≫ ψ.f n :=
    (congrArg (e' n) (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i θ n) z)).trans
      (hθ n _).symm
  rw [topCyclesToExt_eq_extMk ι hι hι' hK L e he z _ (equiv_iCycles_comp_d L e he n z) rfl,
    K.extMk_comp_mk₀ ι hι hι' hK ι' hι₁ hι₁' hK' hψ,
    extLinearEquivHomologyOfResolution_extMk ι' hι₁ hι₁' hK' hP' L' e' he' _ _ _ hz,
    extLinearEquivHomologyOfResolution_extMk ι hι hι' hK hP L e he _ _ z rfl]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality θ n) z).symm

end CochainComplex
