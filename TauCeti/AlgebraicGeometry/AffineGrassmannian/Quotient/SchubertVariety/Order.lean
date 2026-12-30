/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RootCurve
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Basic
import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Stembridge

/-!
# The closure order of affine Schubert varieties

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `k`,
let `P` be a root datum on the character lattice of `T` with a base `b`, and let `x_i : 𝔾ₐ → G` be a
system of root groups. For a coweight `μ` let `S_μ` be the affine Schubert variety of `μ`, the
closure `TauCeti.HopfAlgebra.positiveLoopOrbitClosure` of the orbit of `t^μ` under the positive loop
group in the loop Grassmannian. This file proves that `S_λ ⊆ S_μ` for coweights `λ ≤ μ` with `λ`
dominant, and that `S_μ` contains the affine root curves which are bounded by `μ`.

The input is the affine root curve `a ↦ t^y x_i(t⁻ʲ a)` for `0 ≤ j` and `⟨α_i, y⟩ ≤ j`. Its points
with unit parameter lie in the orbit of `t^(y - j α_i^∨)`, and its value at `0` is `t^y`. A closed
subfunctor which contains the points with unit parameter contains the whole curve, so `t^y` lies in
the closure of the orbit of `t^(y - j α_i^∨)`. The same holds for the translates of the curve by
positive loops, so the closure contains the orbit of `t^y`. For `j = 1` and a negative root this
shows `S_λ ⊆ S_(λ + β^∨)` for a dominant `λ` and a positive coroot `β^∨`. By Stembridge's lemma,
dominant coweights `λ ≤ μ` are connected by such steps through dominant coweights.

Here `λ ≤ μ` means that `μ - λ` is a sum of simple coroots. The coweight `μ` need not be
dominant, because `S_μ` depends only on the Weyl orbit of `μ`, and `μ` lies below its dominant
conjugate. The converse, that `S_λ ⊆ S_μ` implies `λ ≤ μ` for dominant coweights, is not proved
here.

## Main results

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `range_affineRootCurve_le_positiveLoopOrbitClosure_sub`: the affine root curve lies in the closure
  of the orbit of `t^(y - j α_i^∨)`, for `0 ≤ j` and `⟨α_i, y⟩ ≤ j`.
* `positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE`: `S_λ ⊆ S_μ` for `λ` dominant and
  `λ ≤ μ`.
* `positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_mem_saturatedSet`: `S_y ⊆ S_μ` for `y`
  in the saturated set of `μ`.
* `range_affineRootCurve_le_positiveLoopOrbitClosure`: the affine root curve through `t^y` with
  exponent `j` lies in `S_μ`, for `y` in the saturated set of `μ` and `j` at most the string length
  of `y` in the direction `α_i`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Proposition 4.2.2.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), §2.1.
* M. Rapoport, *A positivity property of the Satake isomorphism*, Manuscripta Math. 101 (2000),
  153–166, Lemma 2.3.
-/

public section

open CategoryTheory Opposite RootPairing TauCeti.Cocharacter TauCeti.FunctorOfPoints
  TauCeti.HopfAlgebra
open scoped LaurentPolynomial LaurentSeries Polynomial PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {y : Y} {i : ι} {j : ℤ}

/-- **The affine root curve lies in the closure of the orbit of its generic points.** If `0 ≤ j` and
`⟨α_i, y⟩ ≤ j`, then the curve `a ↦ t^y x_i(t⁻ʲ a)` lies in the closure of the orbit of
`t^(y - j α_i^∨)`, the orbit which contains its points with unit parameter. -/
theorem range_affineRootCurve_le_positiveLoopOrbitClosure_sub (h0 : 0 ≤ j)
    (hj : P.toLinearMap (P.root i) y ≤ j) :
    Subfunctor.range (D.affineRootCurve y i j) ≤
      positiveLoopOrbitClosure (loopPoint k (T.cocharacter P (y - j • P.coroot i))) :=
  (isClosedSubfunctor_positiveLoopOrbitClosure _).range_le_of_forall_isUnit _ fun A _ ha ↦
    positiveLoopOrbit_le_positiveLoopOrbitClosure _ A
      (affineRootCurve_app_mem_positiveLoopOrbit_sub h0 hj ha)

include D

variable (y) in
/-- The closure of the orbit of `t^y` depends only on the Weyl orbit of `y`. -/
theorem positiveLoopOrbitClosure_loopPoint_cocharacter_weylGroup_smul (w : P.flip.weylGroup) :
    positiveLoopOrbitClosure (loopPoint k (T.cocharacter P (w • y))) =
      positiveLoopOrbitClosure (loopPoint k (T.cocharacter P y)) := by
  rw [positiveLoopOrbitClosure_def, positiveLoopOrbitClosure_def,
    D.positiveLoopOrbit_loopPoint_cocharacter_weylGroup_smul]

/-- **An elementary degeneration.** If `0 ≤ j` and `⟨α_i, y⟩ ≤ j`, then the closure of the orbit of
`t^y` lies in the closure of the orbit of `t^(y - j α_i^∨)`. -/
theorem positiveLoopOrbitClosure_loopPoint_cocharacter_le_sub (h0 : 0 ≤ j)
    (hj : P.toLinearMap (P.root i) y ≤ j) :
    positiveLoopOrbitClosure (loopPoint k (T.cocharacter P y)) ≤
      positiveLoopOrbitClosure (loopPoint k (T.cocharacter P (y - j • P.coroot i))) := by
  refine (positiveLoopOrbitClosure_le_iff_forall_positiveLoopPerm_mem
    (isClosedSubfunctor_positiveLoopOrbitClosure _)).mpr fun A g ↦ ?_
  -- Translate the curve by the positive loop `g` and specialize its parameter `X` to `0`.
  let R := A.unop.unop
  let c (B : CommAlgCat.{u} k) (b : B) : (loopGrassmannian k H).obj.obj (op (op B)) :=
    (D.affineRootCurve y i j).app (op (op B)) (ULift.up b)
  have hc {B C : CommAlgCat.{u} k} (f : B ⟶ C) (b : B) :
      (loopGrassmannian k H).obj.map f.op.op (c B b) = c C (f.hom b) :=
    (NatTrans.naturality_apply (D.affineRootCurve y i j) f.op.op _).symm
  let g' : WithConv (H →ₐ[k] R[X]⟦X⟧) :=
    AlgHom.mapValue (PowerSeries.mapAlgHom (IsScalarTower.toAlgHom k R R[X])) g
  let Z := positiveLoopOrbitClosure (loopPoint k (T.cocharacter P (y - j • P.coroot i)))
  have hX : positiveLoopPerm k H (op (op (.of k R[X]))) g' (c (.of k R[X]) .X) ∈ Z.obj _ :=
    (isClosedSubfunctor_positiveLoopOrbitClosure _).mem_of_map_mem (B := .of k R[T;T⁻¹])
      (CommAlgCat.ofHom (Polynomial.toLaurentAlg.restrictScalars k)) Polynomial.toLaurent_injective
      (by
        rw [loopGrassmannian_map_positiveLoopPerm, hc]
        exact positiveLoopOrbit_le_positiveLoopOrbitClosure _ _
          ((positiveLoopPerm_mem_positiveLoopOrbit_iff _).mpr
            (affineRootCurve_app_mem_positiveLoopOrbit_sub h0 hj
              (by simpa using LaurentPolynomial.isUnit_T 1))))
  have h := Z.map (CommAlgCat.ofHom (Y := A.unop.unop)
    ((Polynomial.aeval (R := R) (A := R) 0).restrictScalars k)).op.op hX
  have hg : (PowerSeries.mapAlgHom ((Polynomial.aeval (0 : R)).restrictScalars k)).comp
      (PowerSeries.mapAlgHom (IsScalarTower.toAlgHom k R R[X])) = .id k _ := by
    rw [← PowerSeries.mapAlgHom_comp, ← PowerSeries.mapAlgHom_id]
    exact congrArg _ (AlgHom.ext fun r ↦ by simp)
  rw [Set.mem_preimage, loopGrassmannian_map_positiveLoopPerm, hc] at h
  simp only [g', c, Quiver.Hom.unop_op, CommAlgCat.hom_ofHom, AlgHom.mapValue_mapValue, hg,
    AlgHom.mapValue_id, MonoidHom.id_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_X] at h
  rw [D.affineRootCurve_app_zero] at h
  exact h

variable [Finite ι] {b : P.Base} {lam μ : Y}

/-- **The closure order of affine Schubert varieties.** Let `lam` be a dominant coweight and `μ`
a coweight such that `μ - lam` is a sum of simple coroots. Then the affine Schubert variety of `lam`
lies in that of `μ`: the closure of the orbit of `t^μ` contains the orbit of `t^lam` and its
closure. -/
theorem positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE
    (hlam : lam ∈ dominantChamber P.flip b.flip) (h : P.flip.rootLE b.flip lam μ) :
    positiveLoopOrbitClosure (loopPoint k (T.cocharacter P lam)) ≤
      positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) := by
  have := b.flip.isReduced
  have : P.flip.flip.IsReduced := b.isReduced
  -- Replace `μ` by its dominant Weyl conjugate, which lies above `μ`.
  obtain ⟨w, hw : w • μ = _⟩ := P.flip.dominantRepresentative_mem_orbit b.flip μ
  rw [← D.positiveLoopOrbitClosure_loopPoint_cocharacter_weylGroup_smul μ w, hw]
  refine P.flip.rootLE_dominant_induction b.flip
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip μ) le_rfl
    (fun lam i hlam hi _ _ ih ↦ ?_) hlam <| P.flip.rootLE_trans b.flip h <|
      P.flip.rootLE_dominantRepresentative b.flip
        (P.flip.flip.mem_coweightLattice.mpr fun _ ↦ ⟨_, rfl⟩)
  -- Use the curve through `t^lam` in the direction of the negative root `-α_i`, with exponent `1`.
  have hneg : P.toLinearMap (P.root (P.reflectionPerm i i)) lam ≤ 1 :=
    (coroot'_nonpos_of_mem_negRoots P.flip b.flip hlam <|
      (reflectionPerm_self_mem_negRoots_iff_mem_posRoots P.flip b.flip i).mpr
        ((mem_posRoots _ _ _).mpr hi)).trans zero_le_one
  refine le_trans ?_ ih
  simpa using D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_sub zero_le_one hneg

/-- Let `y` lie in the saturated set of the coweight `μ`, that is, all Weyl conjugates of `y` are
below `μ`. Then the closure of the orbit of `t^y` lies in the affine Schubert variety of `μ`. -/
theorem positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_mem_saturatedSet
    (hy : y ∈ P.flip.saturatedSet b.flip μ) :
    positiveLoopOrbitClosure (loopPoint k (T.cocharacter P y)) ≤
      positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) := by
  obtain ⟨w, hw⟩ := exists_weylGroup_smul_mem_dominantChamber_of_mem_saturatedSet hy
  rw [← D.positiveLoopOrbitClosure_loopPoint_cocharacter_weylGroup_smul y w]
  exact D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hw
    (rootLE_of_mem_saturatedSet ((weylGroup_smul_mem_saturatedSet_iff w).mpr hy))

/-- **The affine Schubert variety contains the affine root curves bounded by `μ`.** Let `y` lie
in the saturated set of the coweight `μ`, and let `j` be at most the string length of `y` in the
direction `α_i`. Then the curve `a ↦ t^y x_i(t⁻ʲ a)` lies in the closure of the orbit of `t^μ`. -/
theorem range_affineRootCurve_le_positiveLoopOrbitClosure
    (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i) :
    Subfunctor.range (D.affineRootCurve y i j) ≤
      positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) := by
  obtain h | h := le_total j (max 0 (P.toLinearMap (P.root i) y))
  · -- The curve lies in the orbit of `t^y`.
    rintro A _ ⟨a, rfl⟩
    exact D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_mem_saturatedSet hy A
      (positiveLoopOrbit_le_positiveLoopOrbitClosure _ A
        (affineRootCurve_app_mem_positiveLoopOrbit_self h a.down))
  · obtain ⟨h0, h⟩ := max_le_iff.mp h
    lift j to ℕ using h0
    refine (D.range_affineRootCurve_le_positiveLoopOrbitClosure_sub j.cast_nonneg h).trans
      (D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_mem_saturatedSet (b := b) ?_)
    simpa using (sub_nsmul_root_mem_saturatedSet_iff hy).mpr (mod_cast hj)

end TauCeti.SplitMaximalTorus.RootGroups
