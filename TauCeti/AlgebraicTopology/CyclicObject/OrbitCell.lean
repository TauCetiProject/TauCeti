/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Algebra.Ring.GeomSum
public import TauCeti.Algebra.Ring.Parity
public import TauCeti.AlgebraicTopology.CyclicObject.Pointed
public import TauCeti.AlgebraicTopology.CyclicObject.TwoDegrees
public import TauCeti.LinearAlgebra.CyclicVector
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.LinearAlgebra.End.CyclicNorm

/-!
# Cyclic pointed sets with one orbit of cells

Let `X` be a cyclic pointed set which is trivial below degree `n`, whose simplices of degree `n`
other than the basepoint form a single orbit of the cyclic operator `t`, and whose only other
nondegenerate simplices are the values in degree `n + 1` of the extra degeneracy on this orbit. If
the orbit has `s` elements, then `n + 1 = s i` for some `i`.

Let `y` be an element of the orbit and `ε = (-1)ⁿˢ`. The signed cyclic operator `T = (-1)ⁿ t` on the
reduced free `k`-module on `Xₙ` satisfies `Tˢ y = ε y`, and the vectors `y, T y, …, Tˢ⁻¹ y` form a
basis. Hence the mixed complex of the reduced free cyclic `k`-module on `X` is quasi-isomorphic to
the two-term mixed complex `1 - ε : k ⟶ k`, in the degrees `n + 1` and `n`, with
`B = 1 + ε + ⋯ + ε ^ (i - 1)`.

## Main definitions

* `TauCeti.CyclicObject.orbitCellHom`: the morphism from the two-term mixed complex given by `y`
  and by `∑_{j < s} Tʲ y`.

## Main results

* `TauCeti.CyclicObject.isCyclicVector_reducedFreeMk`: the generator of `y` is a cyclic vector of
  `T`.
* `TauCeti.CyclicObject.quasiIso_orbitCellHom`: the morphism `orbitCellHom` is a quasi-isomorphism.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3. The theorem isolates the
  properties of the cyclic sets `B(ω)` which determine their homology.
-/

public section

open CategoryTheory Simplicial ModuleCat

namespace TauCeti

universe u

namespace CyclicObject

section Ring

variable (k : Type u) [Ring k] (X : CyclicObject Pointed.{u}) {n : ℕ}

/-- If every simplex of degree `n + 1` is degenerate or a value of the extra degeneracy, and only
the basepoint is both, then the reduced chains of degree `n + 1` are the direct sum of the image of
the extra degeneracy and of the degenerate chains. -/
lemma isCompl_range_extraDegeneracy_degenerateChains
    (hs : ∀ z, (∃ y, (X.extraDegeneracy n).toFun y = z) ∨ ∃ i y, (X.toSimplicial.σ i).toFun y = z)
    (hs' : ∀ y i y', (X.extraDegeneracy n).toFun y = (X.toSimplicial.σ i).toFun y' →
      y = (X.toSimplicial _⦋n⦌).point) :
    IsCompl (LinearMap.range ((X.map (reducedFree k)).extraDegeneracy n).hom)
      ((X.map (reducedFree k)).toSimplicial.degenerateChains (n + 1)) := by
  have hr : LinearMap.range ((X.map (reducedFree k)).extraDegeneracy n).hom =
      Submodule.span k (M := (reducedFree k).obj (X.toSimplicial _⦋n + 1⦌))
        (reducedFreeMk '' Set.range (X.extraDegeneracy n).toFun) := by
    rw [map_extraDegeneracy]
    -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
    exact range_reducedFree_map k (X.extraDegeneracy n)
  have hd : (X.map (reducedFree k)).toSimplicial.degenerateChains (n + 1) =
      Submodule.span k (M := (reducedFree k).obj (X.toSimplicial _⦋n + 1⦌))
        (reducedFreeMk '' ⋃ i, Set.range (X.toSimplicial.σ i).toFun) :=
    -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
    SimplicialObject.degenerateChains_comp_reducedFree k X.toSimplicial n
  rw [hr, hd]
  refine ⟨disjoint_span_reducedFreeMk_image k ?_, codisjoint_iff.2 ?_⟩
  · rintro _ ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨i, y', h⟩ := Set.mem_iUnion.1 hy
    rw [hs' y i y' h.symm]
    exact (X.extraDegeneracy n).map_point
  · have : Set.range (X.extraDegeneracy n).toFun ∪ ⋃ i, Set.range (X.toSimplicial.σ i).toFun =
        Set.univ := Set.eq_univ_of_forall fun z ↦ (hs z).imp id Set.mem_iUnion.2
    -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
    refine (Submodule.span_union _ _).symm.trans ?_
    rw [← Set.image_union, this, Set.image_univ]
    exact span_range_reducedFreeMk k _

end Ring

section CommRing

variable (k : Type u) [CommRing k] {X : CyclicObject Pointed.{u}} {n : ℕ}

/-- If the simplices of degree `n` other than the basepoint form a single orbit of the cyclic
operator, then the generator of each of them is a cyclic vector of the signed cyclic operator. -/
lemma isCyclicVector_reducedFreeMk {y : X.toSimplicial _⦋n⦌}
    (hy : y ≠ (X.toSimplicial _⦋n⦌).point)
    (h : ∀ z, z ≠ (X.toSimplicial _⦋n⦌).point → ∃ j, (X.t n).asHom.toFun^[j] y = z) :
    IsCyclicVector k (X.reducedCyclicOperator k n).toAddMonoidHom
      (Function.minimalPeriod (X.t n).asHom.toFun y)
      (reducedFreeMk y : (reducedFree k).obj (X.toSimplicial _⦋n⦌)) := by
  have htn := congrFun (X.iterate_t_toFun_eq_id n)
  let σ : Equiv.Perm (X.toSimplicial _⦋n⦌) :=
    { toFun := (X.t n).asHom.toFun
      invFun := (X.t n).asHom.toFun^[n]
      left_inv z := (Function.iterate_succ_apply _ n z).symm.trans (htn z)
      right_inv z := (Function.iterate_succ_apply' _ n z).symm.trans (htn z) }
  have hσ (z) : σ.SameCycle y z ↔ z ≠ (X.toSimplicial _⦋n⦌).point := by
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro hz rfl
      exact hy (hz.eq_of_right (X.t n).asHom.map_point)
    · obtain ⟨j, hj⟩ := h z hz
      exact ⟨j, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hj⟩
  have hper : 0 < Function.minimalPeriod σ y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts n.succ_pos (htn y))
  let b := (reducedFreeBasis (R := k) (X := X.toSimplicial _⦋n⦌)).reindex
    ((σ.cycleIterateEquiv y hper).trans (Equiv.subtypeEquivRight hσ)).symm
  refine .of_basis (b.isUnitSMul (w := fun j ↦ (-1 : k) ^ (n * j)) fun j ↦
    (isUnit_one.neg).pow _) fun j ↦ ?_
  rw [Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
    reducedFreeBasis_apply, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    Equiv.Perm.cycleIterateEquiv_apply_val]
  have h := reducedCyclicOperator_pow_mk k (j : ℕ) y
  rw [pow_apply_eq_iterate] at h
  -- As an element of `AddMonoid.End`, the underlying additive map of the operator has the same
  -- underlying function by definition.
  exact h.symm.trans (congrFun (AddMonoid.End.coe_pow _
    (X.reducedCyclicOperator k n).toAddMonoidHom j) _).symm

private lemma reducedCyclicOperator_pow_mk_of_iterate_eq {y : X.toSimplicial _⦋n⦌} {s : ℕ}
    (hy : (X.t n).asHom.toFun^[s] y = y) :
    (X.reducedCyclicOperator k n ^ s) (reducedFreeMk y) = (-1 : k) ^ (n * s) • reducedFreeMk y := by
  rw [reducedCyclicOperator_pow_mk, hy]

private lemma isZero_map_reducedFree_obj {m : ℕ} [Subsingleton (X.toSimplicial _⦋m⦌)] :
    Limits.IsZero ((X.map (reducedFree k)).toPrecyclic.obj m) :=
  -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
  isZero_reducedFree_obj k (X.toSimplicial _⦋m⦌)

/-- Let `X` be a cyclic pointed set which is trivial in degree `n - 1`, and let `y` be a simplex of
degree `n` with `tˢ y = y`, where `n + 1 = s i`. The generator of `y` and the sum
`∑_{j < s} Tʲ y` define a morphism to the mixed complex of the reduced free cyclic `k`-module on `X`
from the two-term mixed complex `1 - ε : k ⟶ k` with `B = 1 + ε + ⋯ + ε ^ (i - 1)`, where
`ε = (-1)ⁿˢ`. -/
noncomputable def orbitCellHom (h : ∀ m, m + 1 = n → Subsingleton (X.toSimplicial _⦋m⦌))
    {y : X.toSimplicial _⦋n⦌} {s i : ℕ} (hi : n + 1 = s * i)
    (hy : (X.t n).asHom.toFun^[s] y = y) :
    MixedComplex.scalarDouble n
        (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi)) ⟶
      (X.map (reducedFree k)).mixedComplex :=
  MixedComplex.doubleMap n _ _ _ _
    (ofHom (LinearMap.toSpanSingleton k _ (reducedFreeMk y)))
    (ofHom (LinearMap.toSpanSingleton k _
      (∑ j ∈ Finset.range s, (X.reducedCyclicOperator k n ^ j) (reducedFreeMk y))))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      have h : (1 - X.reducedCyclicOperator k n) (∑ j ∈ Finset.range s,
          (X.reducedCyclicOperator k n ^ j) (reducedFreeMk y)) =
            (1 - (-1 : k) ^ (n * s)) • reducedFreeMk y := by
        rw [Module.End.one_sub_apply_sum_pow_apply,
          reducedCyclicOperator_pow_mk_of_iterate_eq k hy, sub_smul, one_smul]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearMap.toSpanSingleton_apply, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
      -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
      exact (LinearMap.congr_fun
        ((X.map (reducedFree k)).toPrecyclic.one_sub_cyclicOperator_asHom_hom n) _).trans
        ((congrArg _ (one_smul k _)).trans h))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      have h := Module.End.sum_range_mul_pow_apply
        (reducedCyclicOperator_pow_mk_of_iterate_eq k hy) i
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearMap.toSpanSingleton_apply, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
      -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
      exact ((LinearMap.congr_fun ((X.map (reducedFree k)).toPrecyclic.cyclicNorm_asHom_hom n)
        _).trans (LinearMap.sum_apply _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ ↦ congrArg _ (one_smul k _)).trans (hi ▸ h))) ≫
  (X.map (reducedFree k)).doubleToMixedComplex n fun m hm ↦
    have := h m hm
    isZero_map_reducedFree_obj k

section OrbitCellHom

variable (h : ∀ m, m + 1 = n → Subsingleton (X.toSimplicial _⦋m⦌)) {y : X.toSimplicial _⦋n⦌}
  {s i : ℕ} (hi : n + 1 = s * i) (hy : (X.t n).asHom.toFun^[s] y = y)

private lemma comp_inv_comp_hom_comp {C : Type*} [Category* C] {A B D E F : C} (a : A ⟶ B)
    (φ : B ⟶ D) (e : E ≅ D) (f : D ⟶ F) : (a ≫ φ ≫ e.inv) ≫ e.hom ≫ f = a ≫ φ ≫ f := by
  simp

/-- In degree `n`, the morphism `orbitCellHom` sends `1` to the generator of `y`. -/
@[simp]
lemma orbitCellHom_hom_f :
    (orbitCellHom k h hi hy).hom.f n = (MixedComplex.doubleXIso ..).hom ≫
      ofHom (LinearMap.toSpanSingleton k _ (reducedFreeMk y)) ≫
        ((X.map (reducedFree k)).toPrecyclic.hochschildComplex.extendXIso _
          (ComplexShape.embeddingDownNatDownInt_f n)).inv := by
  -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
  exact (congrArg₂ (CategoryStruct.comp (obj := ModuleCat.{u} k)) (MixedComplex.doubleMap_hom_f ..)
    (doubleToMixedComplex_hom_f ..)).trans (comp_inv_comp_hom_comp ..)

/-- In degree `n + 1`, the morphism `orbitCellHom` sends `1` to the value of `(1 - T) σ` at
`∑_{j < s} Tʲ y`, where `σ` is the extra degeneracy. -/
@[simp]
lemma orbitCellHom_hom_f_succ :
    (orbitCellHom k h hi hy).hom.f (n + 1) = (MixedComplex.doubleXSuccIso ..).hom ≫
      ofHom (LinearMap.toSpanSingleton k _
        (∑ j ∈ Finset.range s, (X.reducedCyclicOperator k n ^ j) (reducedFreeMk y))) ≫
        (X.map (reducedFree k)).extraDegeneracy n ≫
          (1 - (X.map (reducedFree k)).toPrecyclic.cyclicOperator (n + 1)).asHom ≫
            ((X.map (reducedFree k)).toPrecyclic.hochschildComplex.extendXIso _
              (ComplexShape.embeddingDownNatDownInt_f (n + 1))).inv := by
  -- The terms of `X.map (reducedFree k)` are the reduced free modules, and the casts
  -- `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree, by definition.
  exact (congrArg₂ (CategoryStruct.comp (obj := ModuleCat.{u} k))
    (MixedComplex.doubleMap_hom_f_succ ..) (doubleToMixedComplex_hom_f_succ ..)).trans
      (comp_inv_comp_hom_comp ..)

end OrbitCellHom

/-- **One orbit of cells.** Let `X` be a cyclic pointed set which is trivial in the degrees less
than `n`, whose simplices of degree `n` other than the basepoint form a single orbit of the cyclic
operator, whose simplices of degree `n + 1` are degenerate or values of the extra degeneracy, with
only the basepoint being both, and whose simplices of degree at least `n + 2` are degenerate. If the
orbit of `y` has cardinality `s` and `n + 1 = s i`, then the mixed complex of the reduced free
cyclic `k`-module on `X` is quasi-isomorphic to the two-term mixed complex `1 - ε : k ⟶ k` in the
degrees `n + 1` and `n`, with `B = 1 + ε + ⋯ + ε ^ (i - 1)`, where `ε = (-1)ⁿˢ`. -/
theorem quasiIso_orbitCellHom (h : ∀ m, m + 1 = n → Subsingleton (X.toSimplicial _⦋m⦌))
    {y : X.toSimplicial _⦋n⦌} (hy : y ≠ (X.toSimplicial _⦋n⦌).point)
    (horb : ∀ z, z ≠ (X.toSimplicial _⦋n⦌).point → ∃ j, (X.t n).asHom.toFun^[j] y = z)
    (hs : ∀ z, (∃ y, (X.extraDegeneracy n).toFun y = z) ∨ ∃ i y, (X.toSimplicial.σ i).toFun y = z)
    (hs' : ∀ y i y', (X.extraDegeneracy n).toFun y = (X.toSimplicial.σ i).toFun y' →
      y = (X.toSimplicial _⦋n⦌).point)
    (hd : ∀ m, n < m → ∀ z, ∃ i y, (X.toSimplicial.σ (n := m) i).toFun y = z)
    {s i : ℕ} (hys : Function.minimalPeriod (X.t n).asHom.toFun y = s) (hi : n + 1 = s * i) :
    MixedComplex.quasiIso _ (orbitCellHom k h hi
      (hys ▸ Function.iterate_minimalPeriod)) := by
  subst hys
  have hc := isCyclicVector_reducedFreeMk k hy horb
  have hε := reducedCyclicOperator_pow_mk_of_iterate_eq k
    (Function.iterate_minimalPeriod (f := (X.t n).asHom.toFun) (x := y))
  have hp : Function.minimalPeriod (X.t n).asHom.toFun y ≠ 0 := by
    rintro hp
    simp [hp] at hi
  -- The operator `1 - T` below acts on a reduced free module, which agrees with the term of
  -- `X.map (reducedFree k)` only by definition, so this formula for it does not apply by rewriting.
  have hT := (X.map (reducedFree k)).toPrecyclic.one_sub_cyclicOperator_asHom_hom n
  have hr := congrArg LinearMap.range hT
  have hk := congrArg LinearMap.ker hT
  refine (MixedComplex.quasiIso _).comp_mem _ _ (MixedComplex.quasiIso_doubleMap _ _ _ _ _ _ _ _
    (fun x hx ↦ ?_) (fun z ↦ ?_) (fun x _ hx ↦ ?_) fun z hz ↦ ?_)
    (quasiIso_doubleToMixedComplex _ n (fun m hm ↦ have := h m hm; isZero_map_reducedFree_obj k)
      (X.isCompl_range_extraDegeneracy_degenerateChains k hs hs') fun m hm ↦ ?_)
  · simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply] at hx
    obtain ⟨c, rfl⟩ := (hc.smul_mem_range_one_sub_iff hp hε).1 (hr.le hx)
    exact ⟨c, by simp only [ModuleCat.hom_ofHom, LinearMap.lsmul_apply, smul_eq_mul]⟩
  · obtain ⟨a, ha⟩ := hc.exists_sub_smul_mem_range_one_sub z
    refine ⟨a, ?_⟩
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
    exact hr.ge ha
  · simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply] at hx
    exact (hc.smul_sum_pow_apply_eq_zero_iff hp).1 hx
  · obtain ⟨a, ha, haz⟩ := (hc.mem_ker_one_sub_iff hε).1 (hk.le hz)
    refine ⟨a, ?_, ?_⟩
    · simpa only [ModuleCat.hom_ofHom, LinearMap.lsmul_apply, smul_eq_mul] using ha
    · simpa only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply] using haz
  · obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
    exact SimplicialObject.degenerateChains_comp_reducedFree_eq_top k X.toSimplicial
      (hd m (by omega))

end CommRing

end CyclicObject

end TauCeti
