/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.MultiplicativeType
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap

/-!
# Maximal tori and Levi decompositions

Let `P = N ⋊ M` be a Levi decomposition of a closed subgroup of an affine group `G` of finite type
over a field. This file proves that a maximal torus of `M` is a maximal torus of `P`. Over an
algebraically closed field it follows that `M` contains a maximal torus of `G` as soon as `P` does,
for instance if `P` is parabolic.

For the first statement, let `T` be a maximal torus of `M` and let `S` be a torus of `P` containing
`T`. The image of `S` under the projection `p : P → M` is a torus containing `T`, hence it is `T`.
So for a point `s` of `S` the point `s p(s)⁻¹` lies in `S`, and it lies in the kernel `N` of `p`. As
a torus meets a unipotent group trivially, `s = p(s)` lies in `T`. The argument is applied to the
universal point of `S`, and it needs no assumption on the field. The second statement follows, since
the maximal tori of `P` are conjugate under `P(k)`.

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.isMaximalTorus_map_mkQuotient`: a maximal torus of `M` is a
  maximal torus of `P`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.exists_isMaximalTorus_ge_right`: if `P` contains a maximal
  torus of `G`, then so does `M`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11.3 and 11.22.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P N M : HopfIdeal k G}

/-- Let `P = N ⋊ M` be a Levi decomposition with projection `p : P → M`, and let `J` cut out a
closed subgroup `S` of `P` of multiplicative type with `p(S) ⊆ S`. Then `p` is the identity on `S`:
for a point `s` of `S` the point `s p(s)⁻¹` lies in `S` and in `N`, and these meet trivially. -/
private theorem IsLeviDecomposition.mkQuotient_projection_eq (h : P.IsLeviDecomposition N M)
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient G P)}
    (hJ : multiplicativeTypeCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.quotient G P) J))
    (hJp : ∀ x ∈ J, (h.coinvariantsIso.inv ≫ CommHopfAlgCat.coinvariantsι
      h.isNormal_map_mkQuotient).hom ((CommHopfAlgCat.quotientMapOfLe G.obj h.le_right).hom x) ∈ J)
    (x : FiniteTypeCommHopfAlgCat.quotient G P) :
    (CommHopfAlgCat.mkQuotient (FiniteTypeCommHopfAlgCat.quotient G P).obj J).hom
        ((h.coinvariantsIso.inv ≫ CommHopfAlgCat.coinvariantsι h.isNormal_map_mkQuotient).hom
          ((CommHopfAlgCat.quotientMapOfLe G.obj h.le_right).hom x)) =
      (CommHopfAlgCat.mkQuotient (FiniteTypeCommHopfAlgCat.quotient G P).obj J).hom x := by
  let N' := N.map (CommHopfAlgCat.mkQuotient G.obj P).hom
  let ι := CommHopfAlgCat.coinvariantsι h.isNormal_map_mkQuotient
  let q := CommHopfAlgCat.quotientMapOfLe G.obj h.le_right
  let r := h.coinvariantsIso.inv ≫ ι
  have hιq : ι ≫ q ≫ r = ι := by simp [r, q, ι]
  -- The universal point `j` of `S` and its projection `p(j)` differ by a point of `N`.
  let j := CommHopfAlgCat.mkQuotient (FiniteTypeCommHopfAlgCat.quotient G P).obj J
  have hjN := (CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff ι
    (x := toConv j.hom.toAlgHom) (y := toConv ((q ≫ r) ≫ j).hom.toAlgHom)).mpr
      (CommHopfAlgCat.mapDomain_eq_of_comp_eq ι (by rw [← Category.assoc, hιq]))
  rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at hjN
  -- Both are points of `S`.
  have hjJ := mul_mem
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ J (.of k _) (toConv j.hom.toAlgHom)).mpr
      fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hx)
    (inv_mem ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ J (.of k _)
      (toConv ((q ≫ r) ≫ j).hom.toAlgHom)).mpr
        fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr (hJp x hx)))
  have hN' : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G P).obj N') :=
    (unipotentCommHopfAlgProperty k).prop_of_iso
      ((CommHopfAlgCat.mkQuotient G.obj P).quotientIsoQuotientQuotient rfl h.le_left)
      ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp h.smoothUnipotent).2
  have hj := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ _
    (FiniteTypeCommHopfAlgCat.sup_eq_augmentation_of_multiplicativeType_of_unipotent
      (G := FiniteTypeCommHopfAlgCat.quotient G P) hJ hN' ▸
      (CommHopfAlgCat.quotientPointsSubgroup_sup _ J N' _).ge ⟨hjJ, hjN⟩)
  exact (congr(($(mul_inv_eq_one.mp hj)).ofConv x)).symm

/-- **A maximal torus of the reductive part of a Levi decomposition `P = N ⋊ M` is a maximal torus
of `P`**, over any field. Here `T` is a closed subgroup of `G` contained in `M`, and its images in
the coordinate algebras of `M` and of `P` define it as a subgroup of these. -/
theorem IsLeviDecomposition.isMaximalTorus_map_mkQuotient (h : P.IsLeviDecomposition N M)
    {T : HopfIdeal k G} (hMT : M ≤ T)
    (hT : IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient G M).obj
      (T.map (CommHopfAlgCat.mkQuotient G.obj M).hom)) :
    IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient G P).obj
      (T.map (CommHopfAlgCat.mkQuotient G.obj P).hom) := by
  let N' := N.map (CommHopfAlgCat.mkQuotient G.obj P).hom
  let hN' : N'.IsNormal := h.isNormal_map_mkQuotient
  let ι := CommHopfAlgCat.coinvariantsι hN'
  let q := CommHopfAlgCat.quotientMapOfLe G.obj h.le_right
  -- The coordinate map of the projection of `P` to `M`.
  let r := h.coinvariantsIso.inv ≫ ι
  have hrq : r ≫ q = 𝟙 _ := by simp [r, q, ι]
  have hqT (x) (hx : x ∈ T.map (CommHopfAlgCat.mkQuotient G.obj P).hom) :
      q.hom x ∈ T.map (CommHopfAlgCat.mkQuotient G.obj M).hom := by
    refine mem_comap.mp ((map_le_iff
      (J := (T.map (CommHopfAlgCat.mkQuotient G.obj M).hom).comap q.hom)).mpr
        (fun y hy ↦ ?_) hx)
    rw [mem_comap, ← CommHopfAlgCat.comp_apply, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
    exact mem_map_of_mem _ hy
  refine (isMaximalTorus_iff _ _ _).mpr ⟨?_, fun J hJ hJT ↦ ?_⟩
  · refine (torusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
      (((CommHopfAlgCat.mkQuotient G.obj M).quotientIsoQuotientQuotient rfl hMT).symm ≪≫
        (CommHopfAlgCat.mkQuotient G.obj P).quotientIsoQuotientQuotient rfl
          (h.le_right.trans hMT))) hT.torus
  -- The image in `M` of the larger torus `J` is a torus containing `T`.
  have hTJ : T.map (CommHopfAlgCat.mkQuotient G.obj M).hom ≤ J.comap r.hom := by
    refine ((isMaximalTorus_iff _ _ _).mp hT).2 _ ?_ fun x hx ↦ ?_
    · rw [← CommHopfAlgCat.ker_comp_mkQuotient]
      exact hJ.of_injective
        (ObjectProperty.homMk (CommHopfAlgCat.imageι (r ≫ CommHopfAlgCat.mkQuotient _ J)))
        (CommHopfAlgCat.imageι_injective _)
    · have h1 := hqT _ (hJT (mem_comap.mp hx))
      rwa [← CommHopfAlgCat.comp_apply, hrq] at h1
  -- So `J` contains its projection to `M`, hence `J` lies in `M` and in `T`.
  have hjT (x) (hx : x ∈ T.map (CommHopfAlgCat.mkQuotient G.obj P).hom) : r.hom (q.hom x) ∈ J :=
    mem_comap.mp (hTJ (hqT x hx))
  refine fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mp ?_
  rw [← h.mkQuotient_projection_eq hJ.multiplicativeType (fun y hy ↦ hjT y (hJT hy)) x]
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr (hjT x hx)

/-- **The reductive part of a Levi decomposition contains a maximal torus of the ambient group if
the decomposed subgroup does.** Let `P = N ⋊ M` be a Levi decomposition of a closed subgroup of an
affine group of finite type over an algebraically closed field. If `P` contains a maximal torus `S`
of the group, then `M` contains a maximal torus `T` of the group. -/
theorem IsLeviDecomposition.exists_isMaximalTorus_ge_right [IsAlgClosed k]
    (h : P.IsLeviDecomposition N M) {S : HopfIdeal k G}
    (hS : IsMaximalTorus k G.obj S) (hPS : P ≤ S) :
    ∃ T : HopfIdeal k G, M ≤ T ∧ IsMaximalTorus k G.obj T := by
  obtain ⟨T₀, hT₀⟩ := exists_isMaximalTorus (FiniteTypeCommHopfAlgCat.quotient G M)
  have hs := CommHopfAlgCat.mkQuotient_surjective G.obj M
  have hMT : M ≤ T₀.comapOfSurjective _ hs := fun x hx ↦ by
    rw [mem_comapOfSurjective, (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hx]
    exact zero_mem T₀
  refine ⟨T₀.comapOfSurjective _ hs, hMT, ?_⟩
  have hT := h.isMaximalTorus_map_mkQuotient hMT (by rwa [map_comapOfSurjective])
  obtain ⟨g, -, hg⟩ := exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hPS
    (h.le_right.trans hMT) ((hS.map_of_le hPS).exists_conjugate_eq hT)
  exact hg ▸ hS.conjugate g

end TauCeti.HopfIdeal
