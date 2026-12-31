/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RootCurve
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertBound
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Stembridge

/-!
# Curves through points of the loop Grassmannian over the same field

Let `G` be a connected affine group of finite type over a field `k`, with a split maximal torus `T`
and a system of root groups for a root datum `P` on the character lattice of `T`. Let `λ` and `μ` be
different dominant coweights with `λ ≤ μ`. This file shows that every point `g t^λ` of `Gr_G`, for a
positive loop `g` over `k`, lies on a curve over `k` in `Gr_{≤μ}` which is generically in a larger
orbit. In detail, there are a dominant coweight `ν` with `λ < ν ≤ μ` and a monomorphism
`f : 𝔸¹ ⟶ Gr_G` over `k` with `f 0 = g t^λ`, whose values all lie in `Gr_{≤ν}`, and such that `f a`
lies in the orbit of `t^ν` exactly when `a` is a unit. So the inverse image of this orbit is the
complement `𝔾ₘ` of the origin. No extension of the field `k` is needed. If `k` is finite, then all
points of the orbit of `t^λ` over `k` are of the form `g t^λ`, and the result holds for them.

By Stembridge's lemma there is a positive root `β` with `λ + β^∨` dominant and `λ + β^∨ ≤ μ`. The
curve is `a ↦ g t^λ x_{-β}(t⁻¹ a)`, a translate of an affine root curve.

The corresponding result for `GL_n` in terms of lattices is
`TauCeti.AffineGrassmannian.exists_curve_of_mem_schubertCellLatticeSubfunctor`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_mem_schubertSubfunctor`: the affine root
  curves with exponent at most the string length lie in `Gr_{≤μ}`.
* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_mem_positiveLoopOrbit_sub_iff` and
  `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_mem_positiveLoopOrbit_self_iff`: the
  inverse images of the two orbits which an affine root curve meets, if it starts and ends at
  dominant coweights.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_curve_positiveLoopPerm_loopPoint`: the curve through
  `g t^λ`.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_curve_of_mem_positiveLoopOrbit`: over a finite field,
  the curve through a point of the orbit of `t^λ`.

## References

* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Proposition 5.2.3 and Lemma 5.2.5. Their result covers more general groups. This file
  follows the argument in the case of a split maximal torus.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.1 (the affine root curves).
-/

public section

open CategoryTheory Opposite WithConv RootPairing TauCeti.Cocharacter TauCeti.FunctorOfPoints
  TauCeti.HopfAlgebra
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

section CommRing

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {D : T.RootGroups P} {b : P.Base} {μ y : Y} {i : ι} {j : ℤ}

/-- **The affine root curves are bounded.** Let `y` lie in the saturated set of the coweight `μ`,
and let `j` be at most the string length of `y` in the direction `α_i`. Then all points of the curve
`a ↦ t^y x_i(t⁻ʲ a)` lie in `Gr_{≤μ}`. -/
theorem affineRootCurve_app_mem_schubertSubfunctor (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i) {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (a : A.unop.unop) :
    (D.affineRootCurve y i j).app A (ULift.up a) ∈ (T.schubertSubfunctor b μ).obj A := by
  refine mem_schubertSubfunctor_iff.mpr fun K _ _ f ↦ ?_
  rw [← NatTrans.naturality_apply]
  exact exists_affineRootCurve_app_mem_positiveLoopOrbit hy hj
    ((eq_or_ne (f.hom a) 0).imp_right (·.isUnit))

variable (D) in
/-- The affine root curves with exponent at most the string length are curves in `Gr_{≤μ}`. This is
`affineRootCurve_app_mem_schubertSubfunctor` for the whole curve. -/
theorem range_affineRootCurve_le_schubertSubfunctor (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i) :
    Subfunctor.range (D.affineRootCurve y i j) ≤ T.schubertSubfunctor b μ := by
  rintro A _ ⟨⟨a⟩, rfl⟩
  exact affineRootCurve_app_mem_schubertSubfunctor hy hj a

/-- If `a` is not a unit, then the image of `a` in some field over `A` is zero. So a subfunctor
which contains the point of the affine root curve with parameter `a` contains `t^y` over this
field. -/
private theorem exists_field_constPt_mem_of_not_isUnit {A : CommAlgCat.{u} k} {a : A}
    (ha : ¬ IsUnit a) {F : Subfunctor (loopGrassmannian k H).obj}
    (h : (D.affineRootCurve y i j).app (op (op A)) (ULift.up a) ∈ F.obj (op (op A))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      constPt (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) (.of k K) ∈
        F.obj (op (op (.of k K))) := by
  obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits ha
  let q : A ⟶ .of k (A ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  refine ⟨A ⧸ m, Ideal.Quotient.field m, inferInstance, ?_⟩
  have hq := F.map q.op.op h
  rw [Set.mem_preimage, ← NatTrans.naturality_apply] at hq
  have h0 : (Ideal.Quotient.mkₐ k m) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ham
  rw [← D.affineRootCurve_app_zero y i j, ← h0]
  exact hq

end CommRing

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {D : T.RootGroups P} {b : P.Base} {y : Y} {i : ι} {j : ℤ}

include D in
/-- The orbits of `t^y` and `t^(y - j α_i^∨)` have no common point over a nonzero algebra, if
`0 < j` and both coweights are dominant. -/
private theorem false_of_mem_positiveLoopOrbit_of_mem_positiveLoopOrbit_sub
    (hy : y ∈ dominantChamber P.flip b.flip)
    (hy' : y - j • P.coroot i ∈ dominantChamber P.flip b.flip) (h0 : 0 < j)
    {A : CommAlgCat.{u} k} [Nontrivial A] {z : (loopGrassmannian k H).obj.obj (op (op A))}
    (hz : z ∈ (positiveLoopOrbit (loopPoint k (T.cocharacter P y))).obj (op (op A)))
    (hz' : z ∈ (positiveLoopOrbit (loopPoint k (T.cocharacter P (y - j • P.coroot i)))).obj
      (op (op A))) : False := by
  have h := D.eq_of_mem_positiveLoopOrbit_loopPoint_cocharacter hy hy' hz hz'
  -- The pairing of `j α_i^∨ = 0` with `α_i` is `2 j`.
  simpa [h0.ne'] using congrArg (P.toLinearMap (P.root i)) (sub_eq_self.mp h.symm)

/-- **The generic part of an affine root curve.** Let `y` and `y - j α_i^∨` be dominant coweights,
where `0 < j` and `⟨α_i, y⟩ ≤ j`. Then the point with parameter `a` of the curve
`a ↦ t^y x_i(t⁻ʲ a)` lies in the orbit of `t^(y - j α_i^∨)` exactly when `a` is a unit. -/
theorem affineRootCurve_app_mem_positiveLoopOrbit_sub_iff
    (hy : y ∈ dominantChamber P.flip b.flip)
    (hy' : y - j • P.coroot i ∈ dominantChamber P.flip b.flip)
    (h0 : 0 < j) (hj : P.toLinearMap (P.root i) y ≤ j) {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {a : A.unop.unop} :
    (D.affineRootCurve y i j).app A (ULift.up a) ∈
      (positiveLoopOrbit (loopPoint k (T.cocharacter P (y - j • P.coroot i)))).obj A ↔
        IsUnit a := by
  refine ⟨fun h ↦ ?_, affineRootCurve_app_mem_positiveLoopOrbit_sub h0.le hj⟩
  by_contra ha
  -- Otherwise `t^y` lies in both orbits over some field.
  obtain ⟨K, _, _, hK⟩ := exists_field_constPt_mem_of_not_isUnit ha h
  exact D.false_of_mem_positiveLoopOrbit_of_mem_positiveLoopOrbit_sub hy hy' h0
    (constPt_loopGrassmannianClass_mem_positiveLoopOrbit _ _) hK

/-- **The special part of an affine root curve.** Let `y` and `y - j α_i^∨` be dominant coweights,
where `0 < j` and `⟨α_i, y⟩ ≤ j`. Over a reduced algebra, the point with parameter `a` of the curve
`a ↦ t^y x_i(t⁻ʲ a)` lies in the orbit of `t^y` exactly when `a = 0`. -/
theorem affineRootCurve_app_mem_positiveLoopOrbit_self_iff
    (hy : y ∈ dominantChamber P.flip b.flip)
    (hy' : y - j • P.coroot i ∈ dominantChamber P.flip b.flip)
    (h0 : 0 < j) (hj : P.toLinearMap (P.root i) y ≤ j) {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    [IsReduced A.unop.unop] {a : A.unop.unop} :
    (D.affineRootCurve y i j).app A (ULift.up a) ∈
      (positiveLoopOrbit (loopPoint k (T.cocharacter P y))).obj A ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine (nilpotent_iff_mem_prime.mpr fun p hp ↦ ?_).eq_zero
    by_contra ha
    -- Otherwise `a` is a unit in the residue field of `p`, and the point lies in both orbits there.
    let q : A.unop.unop ⟶ .of k p.ResidueField :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.unop.unop p.ResidueField)
    have hq := (positiveLoopOrbit (loopPoint k (T.cocharacter P y))).map q.op.op h
    rw [Set.mem_preimage, ← NatTrans.naturality_apply] at hq
    have hu : IsUnit (algebraMap A.unop.unop p.ResidueField a) := by simpa using ha
    exact D.false_of_mem_positiveLoopOrbit_of_mem_positiveLoopOrbit_sub hy hy' h0 hq
      ((affineRootCurve_app_mem_positiveLoopOrbit_sub_iff hy hy' h0 hj).mpr hu)
  · rintro rfl
    exact (D.affineRootCurve_app_zero y i j A.unop.unop).symm ▸
      constPt_loopGrassmannianClass_mem_positiveLoopOrbit _ _

/-- **Curves over the same field into a larger orbit.** Let `G` be a connected affine group of
finite type over a field `k` with a split maximal torus and root groups, let `λ` and `μ` be
different dominant coweights with `λ ≤ μ`, and let `g` be a positive loop over `k`. Then there are a
dominant coweight `ν ≠ λ` with `λ ≤ ν ≤ μ` and a monomorphism `f` from the affine line to `Gr_G`
over `k` such that `f 0 = g t^λ`, all values of `f` lie in `Gr_{≤ν}`, and `f a` lies in the orbit of
`t^ν` exactly when `a` is a unit. So the inverse image of this orbit is the complement of the
origin. -/
theorem exists_curve_positiveLoopPerm_loopPoint (D : T.RootGroups P) {lam μ : Y}
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hμ : μ ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ) (hne : lam ≠ μ) (g : WithConv (H →ₐ[k] k⟦X⟧)) :
    ∃ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip lam ν ∧ lam ≠ ν ∧
      P.flip.rootLE b.flip ν μ ∧
      ∃ f : (unopUnop (CommAlgCat.{u} k) ⋙ forget (CommAlgCat.{u} k)) ⋙ uliftFunctor.{u + 1} ⟶
          (loopGrassmannian k H).obj, Mono f ∧
        f.app (op (op (.of k k))) (ULift.up (0 : k)) = positiveLoopPerm k H (op (op (.of k k))) g
          (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ∧
        (∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (a : A.unop.unop),
          f.app A (ULift.up a) ∈ (T.schubertSubfunctor b ν).obj A) ∧
        ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (a : A.unop.unop),
          f.app A (ULift.up a) ∈
            (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj A ↔ IsUnit a := by
  have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.flip.isReduced
  have : P.flip.flip.IsReduced := b.isReduced
  -- The values of a dominant coweight on the simple roots are natural numbers.
  have hnat {y : Y} (hy : y ∈ dominantChamber P.flip b.flip) :
      ∀ i ∈ b.flip.support, ∃ n : ℕ, P.flip.coroot' i y = n := fun i hi ↦
    Int.eq_ofNat_of_zero_le ((mem_dominantChamber _ _ _).mp hy i hi)
  obtain ⟨i, hi, hν, hνμ⟩ := P.flip.stembridge_step b.flip hlam hμ hne
    ((P.flip.rootLE_iff_sub_mem_posRootCone b.flip).mp hle)
  have hipos : i ∈ posRoots P.flip b.flip := (mem_posRoots _ _ _).mpr hi
  -- The curve in the direction of the negative root `-α_i`, with exponent `1`.
  have hsub : lam - (1 : ℤ) • P.coroot (P.reflectionPerm i i) = lam + P.flip.root i := by simp
  have hneg : P.toLinearMap (P.root (P.reflectionPerm i i)) lam ≤ 1 := by
    have : P.flip.coroot' (P.reflectionPerm i i) lam ≤ 0 :=
      coroot'_nonpos_of_mem_negRoots P.flip b.flip hlam <|
        (reflectionPerm_self_mem_negRoots_iff_mem_posRoots P.flip b.flip i).mpr hipos
    exact this.trans zero_le_one
  have hlamν : P.flip.rootLE b.flip lam (lam + P.flip.root i) := by
    rw [rootLE_iff_sub_mem_posRootCone, add_sub_cancel_left]
    exact root_mem_posRootCone_of_mem_posRoots _ _ hipos
  have hstring : (1 : ℤ) ≤ P.flip.saturatedStringLength b.flip (lam + P.flip.root i) lam
      (P.reflectionPerm i i) := by
    refine Nat.one_le_cast.mpr (le_saturatedStringLength ?_)
    simpa using self_mem_saturatedSet (hnat hν)
  have hmem := (mem_saturatedSet_iff_rootLE (hnat hlam)).mpr hlamν
  rw [← hsub] at hν hνμ hlamν hstring hmem
  refine ⟨_, hν, hlamν, by simpa using P.flip.ne_zero i,
    (P.flip.rootLE_iff_sub_mem_posRootCone b.flip).mpr hνμ,
    D.affineRootCurve lam (P.reflectionPerm i i) 1 ≫ (positiveLoopAut k H g).asIso.hom,
    ?_, ?_, fun A a ↦ ?_, fun A a ↦ ?_⟩
  · have := mono_affineRootCurve (D := D) (y := lam) (i := P.reflectionPerm i i) one_pos
    infer_instance
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, D.affineRootCurve_app_zero,
      positiveLoopAut_hom_app_apply, constPt_self]
    simp [-AlgHom.mapValue_apply]
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, positiveLoopAut_hom_app_apply,
      positiveLoopPerm_mem_schubertSubfunctor_iff]
    exact affineRootCurve_app_mem_schubertSubfunctor hmem hstring a
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, positiveLoopAut_hom_app_apply,
      positiveLoopPerm_mem_positiveLoopOrbit_iff]
    exact affineRootCurve_app_mem_positiveLoopOrbit_sub_iff hlam hν one_pos hneg

/-- **Curves through the rational points of an orbit over a finite field.** Let `G` be a connected
affine group of finite type over a finite field `k` with a split maximal torus and root groups, and
let `λ` and `μ` be different dominant coweights with `λ ≤ μ`. Then for every point `z` over `k` of
the orbit of `t^λ` there are a dominant coweight `ν ≠ λ` with `λ ≤ ν ≤ μ` and a monomorphism `f`
from the affine line to `Gr_G` over `k` such that `f 0 = z`, all values of `f` lie in `Gr_{≤ν}`, and
`f a` lies in the orbit of `t^ν` exactly when `a` is a unit. -/
theorem exists_curve_of_mem_positiveLoopOrbit [Finite k] (D : T.RootGroups P) {lam μ : Y}
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hμ : μ ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ) (hne : lam ≠ μ)
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    (hz : z ∈ (positiveLoopOrbit (loopPoint k (T.cocharacter P lam))).obj (op (op (.of k k)))) :
    ∃ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip lam ν ∧ lam ≠ ν ∧
      P.flip.rootLE b.flip ν μ ∧
      ∃ f : (unopUnop (CommAlgCat.{u} k) ⋙ forget (CommAlgCat.{u} k)) ⋙ uliftFunctor.{u + 1} ⟶
          (loopGrassmannian k H).obj, Mono f ∧
        f.app (op (op (.of k k))) (ULift.up (0 : k)) = z ∧
        (∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (a : A.unop.unop),
          f.app A (ULift.up a) ∈ (T.schubertSubfunctor b ν).obj A) ∧
        ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (a : A.unop.unop),
          f.app A (ULift.up a) ∈
            (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj A ↔ IsUnit a := by
  have := D.algebraSmooth
  obtain ⟨g, rfl⟩ := (mem_positiveLoopOrbit_loopPoint_obj_baseRing_iff _).mp hz
  exact D.exists_curve_positiveLoopPerm_loopPoint hlam hμ hle hne g

end Field

end TauCeti.SplitMaximalTorus.RootGroups
