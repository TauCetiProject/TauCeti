/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Component
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Hyperplane
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Examples: the component formula for numerical intersection numbers

* The double point `Spec k[ε]` has empty intersection number `2`, twice that of its reduction. The
  component formula then says that its local ring has length `2`; without multiplicities the formula
  would give `1`.
* The union of a line and a closed point in the projective plane has `𝒪(1)`-degree `1`: the
  zero-dimensional component does not count.
* The union of two distinct lines in the projective plane has `𝒪(1)`-degree `2 = 1 + 1`.
* The conic `V₊(vw)`, for any two nonzero linear forms, has `𝒪(1)`-degree `2`. For `v = w` this is
  the double line, whose reduction has degree `1`.
-/

public section

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry LineBundleClass TauCeti.SymmetricAlgebra
open TopologicalSpace
open Scheme.IdealSheafData (vanishingIdeal)
open scoped DualNumber

universe u

namespace TauCeti.Examples.ComponentFormula

section DoublePoint

variable (k : Type u) [Field k]

/-- The double point has empty intersection number `2`. -/
theorem eulerIntersectionNumber_dualNumber (a : Empty → LineBundleClass (Spec (.of k[ε]))) :
    eulerIntersectionNumber k a = 2 := by
  have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
  have h : Module.finrank k k[ε] = 2 :=
    (Module.finrank_prod (R := k) (M := k) (M' := k)).trans (by simp)
  rw [eulerIntersectionNumber_of_isEmpty]
  exact (Scheme.Modules.lengthEulerChar_trivial_spec k (.of k[ε])).trans (by
    rw [Module.length_eq_finrank, ENat.toNat_natCast]
    exact_mod_cast h)

/-- The empty intersection number of the double point is twice that of its reduction, the closed
point. The factor `2` is the length of the local ring in the component formula. -/
example (a : Empty → LineBundleClass (Spec (.of k[ε]))) (x : Spec (.of k[ε])) :
    eulerIntersectionNumber k a = 2 * eulerIntersectionNumber k fun j ↦
      pullback (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι (a j) := by
  have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
  have : IsArtinianRing k[ε] :=
    have : IsScalarTower k k[ε] k[ε] := ⟨Algebra.smul_mul_assoc⟩
    IsArtinianRing.of_finite k k[ε]
  -- The closed point is the image of the closed immersion `Spec k ⟶ Spec k[ε]`, `ε ↦ 0`.
  let f : k[ε] →ₐ[k] k := TrivSqZeroExt.fstHom k k k
  let i : Spec (.of k) ⟶ Spec (.of k[ε]) := Spec.map (CommRingCat.ofHom f.toRingHom)
  have : IsClosedImmersion i := .spec_of_surjective _ fun c ↦ ⟨TrivSqZeroExt.inl c, rfl⟩
  have : i.IsOver (Spec (.of k)) := ⟨by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext c
    exact f.commutes c⟩
  have hx : i (genericPoint (Spec (.of k))) = x :=
    Subsingleton.elim (α := PrimeSpectrum k[ε]) _ _
  subst hx
  rw [i.eulerIntersectionNumber_pullback_vanishingIdeal k a, eulerIntersectionNumber_dualNumber,
    eulerIntersectionNumber_of_isEmpty]
  have h := Scheme.Modules.lengthEulerChar_trivial_spec k (.of k)
  rw [show Module.length k (CommRingCat.of k) = 1 from Module.length_eq_one k k] at h
  exact (congrArg (2 * ·) h).symm

end DoublePoint

section Plane

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

local notation "𝒮" => homogeneousSubmodule k V

/-- A plane curve whose ideal sheaf has the class of `𝒪(-d)` has `𝒪(1)`-degree `d`. -/
theorem eulerIntersectionNumber_planeCurve (hV : Module.finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) :
    eulerIntersectionNumber k (fun _ : Unit ↦ pullback I.subschemeι
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) = d := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : IsNoetherian I.subscheme := isNoetherian_of_finiteType (I.subscheme ↘ Spec (.of k))
  have : I.subscheme.IsSeparated :=
    Scheme.IsSeparated.of_isSeparated (I.subscheme ↘ Spec (.of k))
  rw [eulerIntersectionNumber_eq_eulerDegree k (hI.topologicalKrullDim_subscheme_le (d := 1)
    (topologicalKrullDim_proj_le_of_finrank_eq_succ (n := 2) hV))]
  simpa using eulerDegree_pullback_zpow_twistingSheaf_one_projectivePlane hV hI hd 1

/-- The ideal sheaf of a line has the class of `𝒪(-1)`, written as a power of `𝒪(1)`. -/
theorem mk_toInvertibleSheaf_hyperplaneIdeal_eq_zpow {v : V} (hv : v ≠ 0) :
    LineBundleClass.mk (isEffectiveCartier_hyperplaneIdeal k hv).toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-1 : ℤ) := by
  rw [mk_toInvertibleSheaf_hyperplaneIdeal hv, lineBundleClass_twistingSheaf_eq_zpow k V (-1)]

/-- A line in the plane has `𝒪(1)`-degree `1`. -/
theorem eulerIntersectionNumber_line (hV : Module.finrank k V = 3) {v : V} (hv : v ≠ 0) :
    eulerIntersectionNumber k (fun _ : Unit ↦ pullback (hyperplaneIdeal k v).subschemeι
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) = 1 :=
  eulerIntersectionNumber_planeCurve hV (isEffectiveCartier_hyperplaneIdeal k hv)
    (mk_toInvertibleSheaf_hyperplaneIdeal_eq_zpow hv)

/-- The conic `V₊(vw)` has `𝒪(1)`-degree `2`, also when it is a double line. -/
example (hV : Module.finrank k V = 3) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    eulerIntersectionNumber k (fun _ : Unit ↦
      pullback (hyperplaneIdeal k v * hyperplaneIdeal k w).subschemeι
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) = 2 := by
  refine eulerIntersectionNumber_planeCurve hV (isEffectiveCartier_mul
    (isEffectiveCartier_hyperplaneIdeal k hv) (isEffectiveCartier_hyperplaneIdeal k hw)) ?_
  rw [mk_toInvertibleSheaf_mul (isEffectiveCartier_hyperplaneIdeal k hv)
      (isEffectiveCartier_hyperplaneIdeal k hw), mk_toInvertibleSheaf_hyperplaneIdeal_eq_zpow hv,
    mk_toInvertibleSheaf_hyperplaneIdeal_eq_zpow hw, ← zpow_add]
  norm_num

/-- A line in the plane is integral, and it is the closure of a point `η` of dimension one. The
`𝒪(1)`-degree of this closure is `1`. -/
theorem exists_support_hyperplaneIdeal_eq_closure (hV : Module.finrank k V = 3) {v : V}
    (hv : v ≠ 0) :
    ∃ η : Proj 𝒮, ((hyperplaneIdeal k v).support : Set (Proj 𝒮)) = closure {η} ∧
      topologicalKrullDim (closure {η}) = 1 ∧ (∀ w : V, LinearIndependent k ![w, v] →
        η ∉ (hyperplaneIdeal k w).support) ∧
      eulerIntersectionNumber k (fun _ : Unit ↦ pullback
        (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι
          (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) = 1 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have hspan : k ∙ v ≠ ⊤ := fun h ↦ by
    have := finrank_span_singleton (K := k) hv
    rw [h, finrank_top] at this
    omega
  let I := hyperplaneIdeal k v
  have : IsIntegral I.subscheme := isIntegral_subscheme_hyperplaneIdeal k hv hspan
  have hdeg := eulerIntersectionNumber_line hV hv
  have hsupp := I.support_eq_closure_subschemeι_genericPoint
  refine ⟨I.subschemeι (genericPoint I.subscheme), hsupp, ?_, fun w hw hmem ↦ ?_, ?_⟩
  · have hdim : topologicalKrullDim (closure {I.subschemeι (genericPoint I.subscheme)}) =
        topologicalKrullDim I.subscheme := by
      rw [← hsupp, ← I.range_subschemeι]
      exact (I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
        |>.topologicalKrullDim_eq).symm
    rw [hdim]
    refine le_antisymm ((isEffectiveCartier_hyperplaneIdeal k hv).topologicalKrullDim_subscheme_le
      (d := 1) (topologicalKrullDim_proj_le_of_finrank_eq_succ (n := 2) hV)) ?_
    -- In dimension zero the degree of every line bundle would vanish.
    by_contra! h
    rw [eulerIntersectionNumber_eq_zero_of_lt k (by simpa using h)] at hdeg
    exact zero_ne_one hdeg
  · -- A line different from `V₊(v)` restricts to a Cartier divisor on it, which does not contain
    -- the generic point.
    have hC := isEffectiveCartier_comap_subschemeι_hyperplaneIdeal k hw
    have htop := hC.stalkIdeal_eq_top_of_coheight_eq_zero (x := genericPoint I.subscheme)
      (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint)
    refine (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top _ _).mp ?_ htop
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap]
    exact hmem
  · rw [I.subschemeι.eulerIntersectionNumber_pullback_vanishingIdeal k fun _ : Unit ↦ _, hdeg]

/-- **A line and a point.** The union of a line and a closed point of the plane, with its reduced
structure, has `𝒪(1)`-degree `1`, whether or not the point lies on the line. The component formula
does not count components of dimension zero. -/
example (hV : Module.finrank k V = 3) {v : V} (hv : v ≠ 0) {x : Proj 𝒮} (hx : IsClosed {x}) :
    eulerIntersectionNumber k (fun _ : Unit ↦
      pullback (vanishingIdeal ((hyperplaneIdeal k v).support ⊔ ⟨{x}, hx⟩)).subschemeι
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) = 1 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  obtain ⟨η, hη, hdim, -, hdeg⟩ := exists_support_hyperplaneIdeal_eq_closure hV hv
  have hx0 : topologicalKrullDim ({x} : Set (Proj 𝒮)) = 0 :=
    topologicalKrullDim_eq_zero_of_subsingleton
  rw [eulerIntersectionNumber_pullback_vanishingIdeal_eq_finsum k _ ?_ fun _ : Unit ↦ _]
  · have hset : {ξ ∈ (((hyperplaneIdeal k v).support ⊔ ⟨{x}, hx⟩ : Closeds (Proj 𝒮)) :
        Set (Proj 𝒮)) | topologicalKrullDim (closure {ξ}) = Fintype.card Unit} = {η} := by
      ext ξ
      simp only [Closeds.coe_sup, hη, Closeds.coe_mk, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_singleton_iff, Fintype.card_unit, Nat.cast_one]
      constructor
      · rintro ⟨h | rfl, hξ⟩
        · exact ((specializes_iff_mem_closure.mpr h).eq_of_le_topologicalKrullDim_closure
            (n := 1) hdim.le (Eq.ge hξ)).symm
        · rw [hx.closure_eq, hx0] at hξ
          exact absurd hξ zero_ne_one
      · rintro rfl
        exact ⟨.inl (subset_closure rfl), hdim⟩
    rw [hset, finsum_mem_singleton, hdeg]
  · refine (IsClosed.topologicalKrullDim_union (Closeds.isClosed _) hx).trans_le ?_
    rw [hη, hdim, hx0, Fintype.card_unit, Nat.cast_one, sup_of_le_left zero_le_one]

/-- **Two lines.** The union of two distinct lines of the plane, with its reduced structure, has
`𝒪(1)`-degree `2 = 1 + 1`. -/
example (hV : Module.finrank k V = 3) {v w : V} (h : LinearIndependent k ![v, w]) :
    eulerIntersectionNumber k (fun _ : Unit ↦ pullback (vanishingIdeal
      ((hyperplaneIdeal k v).support ⊔ (hyperplaneIdeal k w).support)).subschemeι
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) = 2 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have hv : v ≠ 0 := h.ne_zero 0
  have hw : w ≠ 0 := h.ne_zero 1
  obtain ⟨η, hη, hdim, -, hdeg⟩ := exists_support_hyperplaneIdeal_eq_closure hV hv
  obtain ⟨η', hη', hdim', hmem, hdeg'⟩ :=
    exists_support_hyperplaneIdeal_eq_closure hV hw
  have hne : η ≠ η' := by
    rintro rfl
    refine hmem v h ?_
    rw [← SetLike.mem_coe]
    exact hη ▸ subset_closure rfl
  rw [eulerIntersectionNumber_pullback_vanishingIdeal_eq_finsum k _ ?_ fun _ : Unit ↦ _]
  · have hset : {ξ ∈ (((hyperplaneIdeal k v).support ⊔ (hyperplaneIdeal k w).support :
        Closeds (Proj 𝒮)) : Set (Proj 𝒮)) | topologicalKrullDim (closure {ξ}) =
          Fintype.card Unit} = {η, η'} := by
      rw [Closeds.coe_sup, hη, hη']
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fintype.card_unit, Nat.cast_one]
      constructor
      · rintro ⟨h | h, hξ⟩
        · exact .inl ((specializes_iff_mem_closure.mpr h).eq_of_le_topologicalKrullDim_closure
            (n := 1) hdim.le (Eq.ge hξ)).symm
        · exact .inr ((specializes_iff_mem_closure.mpr h).eq_of_le_topologicalKrullDim_closure
            (n := 1) hdim'.le (Eq.ge hξ)).symm
      · rintro (rfl | rfl)
        · exact ⟨.inl (subset_closure rfl), hdim⟩
        · exact ⟨.inr (subset_closure rfl), hdim'⟩
    rw [hset, finsum_mem_pair hne, hdeg, hdeg', one_add_one_eq_two]
  · refine (IsClosed.topologicalKrullDim_union (Closeds.isClosed _)
      (Closeds.isClosed _)).trans_le ?_
    rw [hη, hη', hdim, hdim', sup_idem, Fintype.card_unit, Nat.cast_one]

end Plane

end TauCeti.Examples.ComponentFormula
