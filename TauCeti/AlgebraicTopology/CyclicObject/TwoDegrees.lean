/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Double
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.AlgebraicTopology.DoldKan.Degenerate
import Mathlib.AlgebraicTopology.SimplicialObject.DeltaZeroIter

/-!
# Cyclic modules with nondegenerate chains in two consecutive degrees

Let `X` be a cyclic object of a preadditive category with `Xₙ₋₁ = 0`. The two copies of `Xₙ` in the
mixed cone of `X`, in the degrees `n` and `n + 1`, form the two-term mixed complex
`1 - T : Xₙ ⟶ Xₙ`, where `T` is the signed cyclic operator, with `B` the norm `N`. The comparison of
the mixed cone with the mixed complex of `X` sends it to the mixed complex of `X`, by the identity
of `Xₙ` in degree `n` and by `(1 - T) s` in degree `n + 1`, where `s` is the extra degeneracy.

Suppose that `X` is a cyclic module, that all its chains above
degree `n + 1` are degenerate, and that `Xₙ₊₁` is the direct sum of `s Xₙ` and of the degenerate
chains. Then this morphism is a quasi-isomorphism: since `T s` takes degenerate values, its
composite with the quotient map onto the normalized chains is an isomorphism.

## Main definitions

* `TauCeti.PrecyclicObject.cyclicOperatorDouble`: the two-term mixed complex `1 - T : Xₙ ⟶ Xₙ`.
* `TauCeti.PrecyclicObject.doubleToMixedCone`, `TauCeti.CyclicObject.doubleToMixedComplex`: its
  morphisms to the mixed cone and to the mixed complex of `X`.

## Main results

* `TauCeti.CyclicObject.quasiIso_doubleToMixedComplex`: the criterion above.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.1.
-/

public section

open CategoryTheory Limits HomologicalComplex Simplicial
open ComplexShape (embeddingDownNatDownInt_f)

namespace TauCeti

universe v u

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace PrecyclicObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] (X : PrecyclicObject C)
  (n : ℕ)

/-- The two-term mixed complex `1 - T : Xₙ ⟶ Xₙ` of a precyclic object `X`, in the degrees `n + 1`
and `n`, with `B` given by the norm `N`. -/
noncomputable abbrev cyclicOperatorDouble : MixedComplex C :=
  .double n (1 - X.cyclicOperator n).asHom (X.cyclicNorm n).asHom
    (by rw [← End.mul_asHom, cyclicNorm_mul_one_sub_cyclicOperator, End.zero_asHom])
    (by rw [← End.mul_asHom, one_sub_cyclicOperator_mul_cyclicNorm, End.zero_asHom])

variable [HasBinaryBiproducts C]

/-- If `Xₙ₋₁ = 0`, then the two copies of `Xₙ` in the mixed cone of `X` form the two-term mixed
complex `cyclicOperatorDouble`. -/
noncomputable def doubleToMixedCone (h : ∀ m, m + 1 = n → IsZero (X.obj m)) :
    X.cyclicOperatorDouble n ⟶ X.mixedCone :=
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  MixedComplex.doubleDesc _ _ (X.inHochschild n) (X.inBar n)
    (by
      obtain _ | m := n
      · exact X.inBar_zero_d
      · refine (X.inBar_succ_d m).trans ?_
        rw [(h m rfl).eq_of_tgt (X.barBoundary m) 0, zero_comp, sub_zero])
    (X.inHochschild_B n)
    (fun k hk ↦ by
      obtain ⟨m, rfl⟩ | hk' := (le_or_gt 0 k).imp_left Int.eq_ofNat_of_zero_le
      · obtain rfl : m + 1 = n := by omega
        refine (X.inHochschild_d m).trans ?_
        rw [(h m rfl).eq_of_tgt (X.hochschildBoundary m) 0, zero_comp]
      · exact (X.isZero_mixedCone_X hk').eq_of_tgt _ _)
    (X.inBar_B n _)

/-- In degree `n`, the morphism `doubleToMixedCone` is the inclusion of the first copy of `Xₙ`. -/
@[simp]
lemma doubleToMixedCone_hom_f (h : ∀ m, m + 1 = n → IsZero (X.obj m)) :
    (X.doubleToMixedCone n h).hom.f n =
      (MixedComplex.doubleXIso ..).hom ≫ X.inHochschild n :=
  MixedComplex.doubleDesc_hom_f ..

/-- In degree `n + 1`, the morphism `doubleToMixedCone` is the inclusion of the second copy of
`Xₙ`. -/
@[simp]
lemma doubleToMixedCone_hom_f_succ (h : ∀ m, m + 1 = n → IsZero (X.obj m)) :
    (X.doubleToMixedCone n h).hom.f (n + 1) =
      (MixedComplex.doubleXSuccIso ..).hom ≫ X.inBar n :=
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  MixedComplex.doubleDesc_hom_f_succ ..

end PrecyclicObject

namespace CyclicObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (X : CyclicObject C) (n : ℕ)

/-- If `Xₙ₋₁ = 0`, the morphism from the two-term mixed complex `1 - T : Xₙ ⟶ Xₙ` with `B = N` to
the mixed complex of `X`, given by the identity of `Xₙ` in degree `n` and by `(1 - T) s` in degree
`n + 1`. -/
noncomputable def doubleToMixedComplex (h : ∀ m, m + 1 = n → IsZero (X.toPrecyclic.obj m)) :
    X.toPrecyclic.cyclicOperatorDouble n ⟶ X.mixedComplex :=
  X.toPrecyclic.doubleToMixedCone n h ≫ X.mixedConeComparison

/-- In degree `n`, the morphism `doubleToMixedComplex` is the identity of `Xₙ`. -/
@[simp]
lemma doubleToMixedComplex_hom_f (h : ∀ m, m + 1 = n → IsZero (X.toPrecyclic.obj m)) :
    (X.doubleToMixedComplex n h).hom.f n = (MixedComplex.doubleXIso ..).hom ≫
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  rw [doubleToMixedComplex, MixedComplex.comp_hom, comp_f,
    PrecyclicObject.doubleToMixedCone_hom_f, Category.assoc, inHochschild_mixedConeComparison]

/-- In degree `n + 1`, the morphism `doubleToMixedComplex` is `(1 - T) s`. -/
@[simp]
lemma doubleToMixedComplex_hom_f_succ (h : ∀ m, m + 1 = n → IsZero (X.toPrecyclic.obj m)) :
    (X.doubleToMixedComplex n h).hom.f (n + 1) = (MixedComplex.doubleXSuccIso ..).hom ≫
      X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f (n + 1))).inv := by
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  rw [doubleToMixedComplex, MixedComplex.comp_hom, comp_f,
    PrecyclicObject.doubleToMixedCone_hom_f_succ, Category.assoc, inBar_mixedConeComparison]

section ModuleCat

variable {R : Type*} [Ring R] (X : CyclicObject (ModuleCat.{v} R)) (n : ℕ)

/-- The signed cyclic operator sends the values of the extra degeneracy to degenerate chains. -/
lemma cyclicOperator_extraDegeneracy_mem_degenerateChains (x : X.toSimplicial _⦋n⦌) :
    (X.toPrecyclic.cyclicOperator (n + 1)).asHom (X.extraDegeneracy n x) ∈
      X.toSimplicial.degenerateChains (n + 1) := by
  have h : (X.extraDegeneracy n ≫ (X.toPrecyclic.cyclicOperator (n + 1)).asHom) x =
      (-1 : ℤ) ^ (n + 1) • X.toSimplicial.σ 0 ((X.t n).asHom x) := by
    rw [PrecyclicObject.cyclicOperator_asHom, Preadditive.comp_zsmul]
    -- The multiples of a morphism of modules are those of its underlying linear map by definition.
    exact congr((-1 : ℤ) ^ (n + 1) • $(ConcreteCategory.congr_hom (X.extraDegeneracy_comp_t n) x))
  rw [← ModuleCat.comp_apply, h]
  exact zsmul_mem (X.toSimplicial.σ_mem_degenerateChains _ _) _

/-- The extra degeneracy is injective. -/
lemma extraDegeneracy_injective : Function.Injective (X.extraDegeneracy n) :=
  Function.LeftInverse.injective (g := X.toSimplicial.δ 0) fun x ↦
    ConcreteCategory.congr_hom (X.extraDegeneracy_comp_δ_zero n) x

/-- The quotient map from the Hochschild complex of a cyclic module onto its normalized complex. -/
private noncomputable def normalization :
    X.toPrecyclic.hochschildComplex ⟶ X.toSimplicial.normalizedQuotientComplex :=
  X.hochschildComplexIso.hom ≫ X.toSimplicial.normalizedQuotientComplexπ

private lemma normalization_f_apply (x : X.toSimplicial _⦋n⦌) :
    (X.normalization).f n x = X.toSimplicial.normalizedQuotientComplexπ.f n x := by
  simp [normalization]

private lemma normalization_f_apply_eq_zero_iff (x : X.toSimplicial _⦋n⦌) :
    (X.normalization).f n x = 0 ↔ x ∈ X.toSimplicial.degenerateChains n := by
  rw [normalization_f_apply, SimplicialObject.normalizedQuotientComplexπ_f_eq_zero_iff]

private lemma normalization_f_surjective : Function.Surjective ((X.normalization).f n) := fun y ↦
  let ⟨x, hx⟩ := X.toSimplicial.normalizedQuotientComplexπ_f_surjective n y
  ⟨x, (X.normalization_f_apply n x).trans hx⟩

variable {n}

private lemma isIso_normalization_f (h : ∀ m, m + 1 = n → IsZero (X.toPrecyclic.obj m)) :
    IsIso ((X.normalization).f n) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, X.normalization_f_surjective n⟩
  refine (injective_iff_map_eq_zero ((X.normalization).f n).hom).2 fun x hx ↦ ?_
  rw [← Submodule.mem_bot R, ← X.toSimplicial.degenerateChains_eq_bot_of_isZero h]
  exact (X.normalization_f_apply_eq_zero_iff n x).1 hx

private lemma isIso_extraDegeneracy_comp_normalization_f
    (hs : IsCompl (LinearMap.range (X.extraDegeneracy n).hom)
      (X.toSimplicial.degenerateChains (n + 1))) :
    IsIso (X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫
      (X.normalization).f (n + 1)) := by
  have hT (x) : (X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫
      (X.normalization).f (n + 1)) x = (X.normalization).f (n + 1) (X.extraDegeneracy n x) := by
    have hx := (X.normalization_f_apply_eq_zero_iff _ _).2
      (X.cyclicOperator_extraDegeneracy_mem_degenerateChains n x)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, End.sub_asHom, End.one_asHom]
    -- The identity and the difference of morphisms of modules are those of linear maps by
    -- definition.
    exact (map_sub ((X.normalization).f (n + 1)).hom _ _).trans (by rw [hx]; exact sub_zero _)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero (ModuleCat.Hom.hom _)).2 fun x hx ↦ ?_
    have hx' := (X.normalization_f_apply_eq_zero_iff _ _).1 ((hT x).symm.trans hx)
    refine X.extraDegeneracy_injective n ?_
    rw [map_zero]
    exact Submodule.disjoint_def.1 hs.disjoint _ ⟨x, rfl⟩ hx'
  · obtain ⟨z, rfl⟩ := X.normalization_f_surjective (n + 1) y
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1
      (hs.sup_eq_top ▸ Submodule.mem_top (x := z))
    exact ⟨x, (hT x).trans
      (by rw [map_add, (X.normalization_f_apply_eq_zero_iff _ w).2 hw, add_zero])⟩

private lemma isZero_extend_normalizedQuotientComplex_X {i : ℤ}
    (h : ∀ m : ℕ, m = i → X.toSimplicial.degenerateChains m = ⊤) :
    IsZero ((X.toSimplicial.normalizedQuotientComplex.extend e).X i) := by
  obtain ⟨m, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · refine IsZero.of_iso ?_ (extendXIso _ e (embeddingDownNatDownInt_f m))
    refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := X.normalization_f_surjective m y
    exact (X.normalization_f_apply_eq_zero_iff m x).2 (h m rfl ▸ Submodule.mem_top)
  · exact isZero_extend_embeddingDownNatDownInt_X _ hi

variable (n) in
/-- **Two consecutive degrees.** Let `X` be a cyclic module with `Xₙ₋₁ = 0`, so that `X` vanishes in
all the degrees less than `n`, and such that every chain of degree at least `n + 2` is degenerate.
If moreover `Xₙ₊₁` is the direct sum of the image of the extra degeneracy of `Xₙ` and of the
degenerate chains, then the mixed complex of `X` is quasi-isomorphic to the two-term mixed complex
`1 - T : Xₙ ⟶ Xₙ` with `B = N`. -/
theorem quasiIso_doubleToMixedComplex (h : ∀ m, m + 1 = n → IsZero (X.toPrecyclic.obj m))
    (hs : IsCompl (LinearMap.range (X.extraDegeneracy n).hom)
      (X.toSimplicial.degenerateChains (n + 1)))
    (hd : ∀ m, n + 2 ≤ m → X.toSimplicial.degenerateChains m = ⊤) :
    MixedComplex.quasiIso _ (X.doubleToMixedComplex n h) := by
  have h₀ : IsIso ((X.normalization).f n) := X.isIso_normalization_f h
  have h₁ := X.isIso_extraDegeneracy_comp_normalization_f hs
  have hπ : QuasiIso (extendMap X.normalization e) := by
    rw [quasiIso_extendMap_iff, normalization]
    infer_instance
  -- The composite with the quotient map onto the normalized complex is an isomorphism.
  have (i : ℤ) : IsIso (((X.doubleToMixedComplex n h).hom ≫
      extendMap X.normalization e).f i) := by
    by_cases hi : i = n
    · subst i
      rw [comp_f, doubleToMixedComplex_hom_f, extendMap_f _ e (embeddingDownNatDownInt_f n),
        Category.assoc, Iso.inv_hom_id_assoc]
      infer_instance
    by_cases hi' : i = n + 1
    · subst i
      -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
      have hE : (extendMap X.normalization e).f ((n : ℤ) + 1) = _ :=
        extendMap_f _ e (embeddingDownNatDownInt_f (n + 1))
      rw [comp_f, doubleToMixedComplex_hom_f_succ, hE]
      have := IsIso.comp_isIso' h₁ (Iso.isIso_inv
        (extendXIso X.toSimplicial.normalizedQuotientComplex e (embeddingDownNatDownInt_f (n + 1))))
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at this ⊢
      infer_instance
    refine (MixedComplex.isZero_double_complex_X _ _ _ _ _ hi hi').isIso
      (X.isZero_extend_normalizedQuotientComplex_X fun m hm ↦ ?_) _
    obtain hm' | hm' := lt_or_ge m n
    · have : Subsingleton (X.toSimplicial _⦋m⦌) := ModuleCat.subsingleton_of_isZero
        (IsZero.of_mono (X.toSimplicial.σ₀Iter (n - 1 - m) (m := n - 1) (by omega))
          (h (n - 1) (by omega)))
      exact Submodule.eq_top_iff'.2 fun x ↦ Subsingleton.elim 0 x ▸ zero_mem _
    · exact hd m (by omega)
  have := Hom.isIso_of_components ((X.doubleToMixedComplex n h).hom ≫
    extendMap X.normalization e)
  exact (MixedComplex.mem_quasiIso_iff _).2
    (quasiIso_of_comp_right _ (extendMap X.normalization e))

end ModuleCat

end CyclicObject

end TauCeti
