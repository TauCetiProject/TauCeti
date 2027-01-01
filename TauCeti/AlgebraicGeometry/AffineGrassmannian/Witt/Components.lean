/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Degree
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.LoopGroup
import TauCeti.Algebra.Category.CommAlgCat.Perfect.AffineLine
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DieudonneDeterminant
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Units

/-!
# The connected components of the Witt vector loop group, Grassmannian and flag variety of `GL_n`

Let `p` be a prime and `k` a commutative ring. This file determines the connected components of
three functors on perfect `k`-algebras `S` of characteristic `p`: the loop group
`S ↦ GL_n(W(S)[1/p])`, the Witt vector affine Grassmannian and the Witt vector affine flag variety
of `GL_n`, for `n ≥ 1`. In each case they are indexed by `ℤ`. The component of a loop `h` is the
order of `det h`, that of a lattice is its degree, and that of a flag `(Λ_i)_i` is the degree of
`Λ_i`, for a fixed index `i`.

These statements are about functors, and make no use of representability. That `ℤ` is the set of
connected components of `F` means two things. Every natural map from `F` to locally constant
functions with values in a set `T` is a unique function `ℤ → T` of the degree, and on the part of
`F` of a fixed degree it is constant. The base `k` enters only through the hypothesis that the locus
`p = 0` in `Spec k` is connected, which holds for instance for a field of characteristic `p`, and
for `ℤ`.

The general criterion is `TauCeti.FunctorOfPoints.Perfect.existsUnique_app_eq_map`. It has two
requirements. Every constant function has to be the degree of a point, which holds since every
locally constant function is (`TauCeti.AffineGrassmannian.wittLoopDegreeHom_app_surjective`,
`TauCeti.AffineGrassmannian.perfectAlgebraWittDegreeHom_app_surjective`,
`TauCeti.AffineGrassmannian.wittFlagsDegreeHom_app_surjective`). And two points of the same degree
over a perfect field `K` have to be joined by finitely many families over connected bases.
The points of the affine Grassmannian and the flag variety over `K` come from loops, so only loops
have to be joined (`TauCeti.AffineGrassmannian.linked_wittLoopGL_of_wittOrd_det_eq`). If
`ord (det h) = ord (det h')`, then `h⁻¹ h'` is a product of elementary matrices `1 + c Eᵢⱼ` over the
field `W(K)[1/p]` and a diagonal matrix with one entry `w ∈ W(K)ˣ` and all others `1`. The families
`1 + [t] c Eᵢⱼ` over the affine line, and `1 + [t] (w - 1)` over the open subset of the affine line
where it is a unit, join these to the identity.

## Main definitions

* `TauCeti.AffineGrassmannian.wittLoopDegreeHom`: the degree of a loop.
* `TauCeti.AffineGrassmannian.wittFlagsDegreeHom`: the degree of a flag.

## Main results

* `TauCeti.AffineGrassmannian.linked_wittLoopGL_of_wittOrd_det_eq`: loops over a perfect field whose
  determinants have the same order are linked.
* `TauCeti.AffineGrassmannian.existsUnique_wittLoopGL_app_eq_map`,
  `TauCeti.AffineGrassmannian.existsUnique_perfectAlgebraWittLatticeFunctor_app_eq_map` and
  `TauCeti.AffineGrassmannian.existsUnique_wittFlags_app_eq_map`: the components are indexed by `ℤ`.
* `TauCeti.AffineGrassmannian.existsUnique_levelSubfunctor_wittLoopDegreeHom_app_eq_const`,
  `TauCeti.AffineGrassmannian.existsUnique_perfectAlgebraWittDegreeSubfunctor_app_eq_const` and
  `TauCeti.AffineGrassmannian.existsUnique_levelSubfunctor_wittFlagsDegreeHom_app_eq_const`: the
  parts of a fixed degree are connected.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), §1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017).
-/

public section

open CategoryTheory hiding IsConnected
open Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect
open TauCeti.ProjectiveLattice

universe w u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ}

local notation "𝕎" => WittVector p

section Linked

variable {K : Type w} [Field K] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- A retraction `φ` of the structure map `i : K → S` induces a retraction of
`W(K)[1/p] → W(S)[1/p]`. -/
private theorem map_map_eq_of_comp_eq_id {S : PerfectFpAlgCat.{w} p k}
    {i : (⟨.of k K, hK⟩ : PerfectFpAlgCat.{w} p k) ⟶ S} {φ : S ⟶ ⟨.of k K, hK⟩} (h : i ≫ φ = 𝟙 _)
    (x : Localization.Away (p : 𝕎 K)) :
    Localization.awayNatCastMap p (WittVector.map (φ.hom.hom : S.obj →+* K))
      (Localization.awayNatCastMap p (WittVector.map (i.hom.hom : K →+* S.obj)) x) = x := by
  have hi : (φ.hom.hom : S.obj →+* K).comp (i.hom.hom : K →+* S.obj) = RingHom.id K :=
    RingHom.ext fun x ↦ congr($(h).hom.hom x)
  rw [← RingHom.comp_apply, ← Localization.awayNatCastMap_comp, ← WittVector.map_comp, hi,
    WittVector.map_id, Localization.awayNatCastMap_id, RingHom.id_apply]

/-- **Loops joined by a family of matrices.** Let `v` be a family of matrices over `W(K)[1/p]`
indexed by the points of the affine line, with `v 0 = 1` and `v 1 = g`, which is algebraic over the
locus where a polynomial `f` does not vanish: for every `S` over `K` and `t : S` such that `f(t)` is
a unit there is a matrix `u ∈ GL_n(W(S)[1/p])` which specializes to `v (φ t)` under every retraction
`φ : S → K`. If `f` does not vanish at `0` and `1`, then `h` is linked to `h g`. -/
private theorem linked_mul_of_family {f : Polynomial K} (hf₀ : IsUnit (f.eval 0))
    (hf₁ : IsUnit (f.eval 1))
    {v : K → Matrix (Fin n) (Fin n) (Localization.Away (p : 𝕎 K))}
    (hv : ∀ (S : PerfectFpAlgCat.{w} p k) [Nontrivial S.obj]
      (i : (⟨.of k K, hK⟩ : PerfectFpAlgCat.{w} p k) ⟶ S) (t : S.obj),
      IsUnit (f.eval₂ (i.hom.hom : K →+* S.obj) t) →
      ∃ u : GL (Fin n) (Localization.Away (p : 𝕎 S.obj)), ∀ φ : S ⟶ ⟨.of k K, hK⟩,
        i ≫ φ = 𝟙 _ → u.val.map (Localization.awayNatCastMap p
          (WittVector.map (φ.hom.hom : S.obj →+* K))) = v (φ.hom.hom t))
    (h : GL (Fin n) (Localization.Away (p : 𝕎 K))) {g : GL (Fin n) (Localization.Away (p : 𝕎 K))}
    (hv₀ : v 0 = 1) (hv₁ : v 1 = g.val) :
    Linked (wittLoopGL.{w} p k n ⋙ forget GrpCat) (A := ⟨.of k K, hK⟩) h (h * g) := by
  have : IsDomain (CommAlgCat.of k K) := inferInstanceAs (IsDomain K)
  obtain ⟨S, _, i, t, φ, ψ, hφ, hψ, hφt, hψt, ht⟩ :=
    PerfectFpAlgCat.exists_isDomain_hom_apply_eq (K := ⟨.of k K, hK⟩) hf₀ hf₁
  obtain ⟨u, hu⟩ := hv S i t ht
  let z : GL (Fin n) (Localization.Away (p : 𝕎 S.obj)) := GeneralLinearGroup.map
    (Localization.awayNatCastMap p (WittVector.map (i.hom.hom : K →+* S.obj))) h * u
  have key (χ : S ⟶ ⟨.of k K, hK⟩) (hχ : i ≫ χ = 𝟙 _)
      {g : GL (Fin n) (Localization.Away (p : 𝕎 K))} (hg : v (χ.hom.hom t) = g.val) :
      (wittLoopGL p k n ⋙ forget GrpCat).map χ z = h * g := by
    rw [wittLoopGL_map_apply, map_mul]
    congr 1
    · ext a b
      rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, map_map_eq_of_comp_eq_id hχ]
    · refine Units.ext ?_
      rw [GeneralLinearGroup.val_map_apply, hu χ hχ, hg]
  have h₀ := key φ hφ (g := 1) ((congrArg v hφt).trans hv₀)
  rw [mul_one] at h₀
  rw [← key ψ hψ ((congrArg v hψt).trans hv₁), ← h₀]
  exact Linked.map_map (F := wittLoopGL.{w} p k n ⋙ forget GrpCat) z φ ψ

/-- Multiplication by an elementary matrix `1 + c Eᵢⱼ` links loops, by the family
`1 + [t] c Eᵢⱼ`. -/
private theorem linked_mul_transvectionUnit {i j : Fin n} (hij : i ≠ j)
    (c : Localization.Away (p : 𝕎 K)) (h : GL (Fin n) (Localization.Away (p : 𝕎 K))) :
    Linked (wittLoopGL.{w} p k n ⋙ forget GrpCat) (A := ⟨.of k K, hK⟩) h
      (h * transvectionUnit hij c) :=
  linked_mul_of_family (f := 1) (by simp) (by simp)
    (v := fun s ↦ (transvectionUnit hij
      (algebraMap (𝕎 K) _ (WittVector.teichmuller p s) * c)).val)
    (fun S _ ι t _ ↦ ⟨transvectionUnit hij (algebraMap (𝕎 S.obj) _ (WittVector.teichmuller p t) *
      Localization.awayNatCastMap p (WittVector.map (ι.hom.hom : K →+* S.obj)) c),
      fun φ hφ ↦ by
        rw [← GeneralLinearGroup.val_map_apply, map_transvectionUnit, map_mul,
          map_map_eq_of_comp_eq_id hφ, Localization.awayNatCastMap_algebraMap,
          WittVector.map_teichmuller, RingHom.coe_coe]⟩) h (by simp) (by simp)

/-- Multiplication by a diagonal matrix with one entry `w ∈ W(K)ˣ` and all others `1` links loops,
by the family with the entry `1 + [t] (w - 1)`. This is a unit where the polynomial `1 + X (w₀ - 1)`
does not vanish, for the zeroth Witt coordinate `w₀` of `w`. -/
private theorem linked_mul_diagonal (j : Fin n) {w : 𝕎 K} (hw : IsUnit w)
    {d : (Localization.Away (p : 𝕎 K))ˣ} (hd : algebraMap (𝕎 K) _ w = d.val)
    (h : GL (Fin n) (Localization.Away (p : 𝕎 K))) :
    Linked (wittLoopGL.{w} p k n ⋙ forget GrpCat) (A := ⟨.of k K, hK⟩) h
      (h * GeneralLinearGroup.diagonal (Pi.mulSingle j d)) := by
  have : CharP K p := hK.charP_of_nontrivial
  have hw' : IsUnit (w.coeff 0) := WittVector.isUnit_iff_isUnit_coeff_zero.1 hw
  refine linked_mul_of_family (f := 1 + Polynomial.X * Polynomial.C (w.coeff 0 - 1)) (by simp)
    (by simpa using hw') (v := fun s ↦ Matrix.diagonal (Pi.mulSingle j
      (algebraMap (𝕎 K) _ (1 + WittVector.teichmuller p s * (w - 1)))))
    (fun S _ ι t ht ↦ ?_) h (by simp) ?_
  · have : CharP S.obj p := S.property.charP_of_nontrivial
    have hx : IsUnit (1 + WittVector.teichmuller p t *
        WittVector.map (ι.hom.hom : K →+* S.obj) (w - 1)) := by
      rw [WittVector.isUnit_iff_isUnit_coeff_zero]
      simpa [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.sub_coeff_zero]
        using ht
    refine ⟨GeneralLinearGroup.diagonal (Pi.mulSingle j
      (hx.map (algebraMap (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)))).unit), fun φ hφ ↦ ?_⟩
    have hφt : Localization.awayNatCastMap p (WittVector.map (φ.hom.hom : S.obj →+* K))
        (algebraMap (𝕎 S.obj) _ (1 + WittVector.teichmuller p t *
          WittVector.map (ι.hom.hom : K →+* S.obj) (w - 1))) =
        algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))
          (1 + WittVector.teichmuller p (φ.hom.hom t) * (w - 1)) := by
      have hw₁ := map_map_eq_of_comp_eq_id hφ
        (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) (w - 1))
      rw [Localization.awayNatCastMap_algebraMap, Localization.awayNatCastMap_algebraMap] at hw₁
      simp only [Localization.awayNatCastMap_algebraMap, map_add, map_mul, map_one,
        WittVector.map_teichmuller, RingHom.coe_coe, hw₁]
    rw [GeneralLinearGroup.coe_diagonal_apply,
      ← Pi.mulSingle_op (fun _ ↦ Units.val) (fun _ ↦ Units.val_one),
      Matrix.map_diagonal_mulSingle (map_zero _) (map_one _), IsUnit.unit_spec, hφt]
  · rw [GeneralLinearGroup.coe_diagonal_apply,
      ← Pi.mulSingle_op (fun _ ↦ Units.val) (fun _ ↦ Units.val_one), ← hd]
    simp

/-- **Loops over a perfect field whose determinants have the same order are linked.** If
`ord (det h) = ord (det h')`, then `h` and `h'` are joined by finitely many families of loops over
algebras with connected spectrum. -/
theorem linked_wittLoopGL_of_wittOrd_det_eq
    {h h' : GL (Fin n) (Localization.Away (p : 𝕎 K))}
    (H : wittOrd (A := reducedFpAlgebraOfPerfect ⟨.of k K, hK⟩) h.det =
      wittOrd (A := reducedFpAlgebraOfPerfect ⟨.of k K, hK⟩) h'.det) :
    Linked (wittLoopGL.{w} p k n ⋙ forget GrpCat) (A := ⟨.of k K, hK⟩) h h' := by
  have : PerfectRing K p := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  cases isEmpty_or_nonempty (Fin n) with
  | inl _ => rw [Subsingleton.elim h h']
  | inr hn =>
  obtain ⟨j⟩ := hn
  -- By Gaussian elimination over the field `W(K)[1/p]`, the loop `h⁻¹ h'` is the product of some
  -- elementary matrices and a diagonal matrix with one entry `d` and all others `1`. By the
  -- hypothesis on the determinants, `d` comes from `W(K)ˣ`.
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  -- The matrices by which one can multiply without leaving the class of `h`, for all `h`, form a
  -- group `U`.
  let U : Subgroup (GL (Fin n) (Localization.Away (p : 𝕎 K))) :=
    { carrier := {g | ∀ h : GL (Fin n) (Localization.Away (p : 𝕎 K)),
        Linked (wittLoopGL.{w} p k n ⋙ forget GrpCat) (A := ⟨.of k K, hK⟩) h (h * g)}
      one_mem' h := by rw [mul_one]
      mul_mem' {a b} ha hb h := (ha h).trans (by rw [← mul_assoc]; exact hb (h * a))
      inv_mem' {a} ha h := by simpa using (ha (h * a⁻¹)).symm }
  have hU : elementarySubgroup (Fin n) (Localization.Away (p : 𝕎 K)) ≤ U :=
    elementarySubgroup_le_iff.2 fun _ _ hij c ↦ linked_mul_transvectionUnit hij c
  obtain ⟨e, he, d, hd⟩ := exists_mem_elementarySubgroup_eq_mul_diagGL_mulSingle j (h⁻¹ * h')
  have hdet : d = h.det⁻¹ * h'.det := by
    have h1 := MonoidHom.mem_ker.1 (elementarySubgroup_le_ker_det he)
    simpa [h1] using (congrArg GeneralLinearGroup.det hd).symm
  have hker : d ∈ (wittOrd (A := reducedFpAlgebraOfPerfect ⟨.of k K, hK⟩)).ker := by
    rw [hdet, MonoidHom.mem_ker, map_mul, map_inv, H, inv_mul_cancel]
  rw [ker_wittOrd] at hker
  obtain ⟨w, hw⟩ := hker
  have := U.mul_mem (hU he) (linked_mul_diagonal j w.isUnit congr(($hw).val)) h
  rwa [← hd, mul_inv_cancel_left] at this

end Linked

/-! ### The degree of a loop and of a flag -/

section Degree

variable {S : PerfectFpAlgCat.{w} p k}

variable (p k n) in
/-- **The degree of a loop**, as a natural map from the loop group of `GL_n` to locally constant
integer valued functions: the degree of the lattice `h W(S)ⁿ`, which is the order of the determinant
of `h` (`TauCeti.AffineGrassmannian.wittLoopDegreeHom_app_apply`). -/
noncomputable def wittLoopDegreeHom :
    wittLoopGL.{w} p k n ⋙ forget GrpCat ⟶ locallyConstantFunctor p k ℤ :=
  wittLoopToLattice p k n ≫ perfectAlgebraWittDegreeHom p n k

variable (p k n) in
/-- The degree of a loop is the composition of the projection to the affine Grassmannian with the
degree map. -/
theorem wittLoopDegreeHom_def :
    wittLoopDegreeHom.{w} p k n = wittLoopToLattice p k n ≫ perfectAlgebraWittDegreeHom p n k :=
  (rfl)

/-- The degree of a loop is the order of its determinant. -/
@[simp↓]
theorem wittLoopDegreeHom_app_apply (h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    (wittLoopDegreeHom p k n).app S h =
      (wittOrd (A := reducedFpAlgebraOfPerfect S) h.det).toAdd := by
  rw [wittLoopDegreeHom_def, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg ((perfectAlgebraWittDegreeHom p n k).app S)
    (wittLoopToLattice_app_apply h)).trans ((perfectAlgebraWittDegreeHom_app_apply _).trans ?_)
  exact (wittDegree_GL_smul_eq_wittOrd_det_add (A := reducedFpAlgebraOfPerfect S) h _).trans
    (by rw [wittDegree_standard, add_zero])

variable (p k n) in
/-- **The degree of a flag**, as a natural map from the affine flag variety of `GL_n` to locally
constant integer valued functions: the degree of the `i`-th lattice of the chain. For two indices
`i` these functions differ by a constant
(`TauCeti.AffineGrassmannian.wittDegree_wittFlags_eq_add_const`). -/
noncomputable def wittFlagsDegreeHom (i : Fin n) :
    (wittFlags.{w} p k n).toFunctor ⟶ locallyConstantFunctor p k ℤ :=
  (wittFlags p k n).ι ≫ FunctorToTypes.pi.π _ i ≫ perfectAlgebraWittDegreeHom p n k

variable (p k n) in
/-- The degree of a flag for the index `i` is the composition of the `i`-th projection to the affine
Grassmannian with the degree map. -/
theorem wittFlagsDegreeHom_def (i : Fin n) :
    wittFlagsDegreeHom.{w} p k n i =
      (wittFlags p k n).ι ≫ FunctorToTypes.pi.π _ i ≫ perfectAlgebraWittDegreeHom p n k :=
  (rfl)

/-- The degree of a flag for the index `i` is the degree of its `i`-th lattice. -/
@[simp↓]
theorem wittFlagsDegreeHom_app_apply (i : Fin n) (Λ : (wittFlags p k n).toFunctor.obj S) :
    (wittFlagsDegreeHom p k n i).app S Λ =
      wittDegree (A := reducedFpAlgebraOfPerfect S) (Λ.val i) := by
  rw [wittFlagsDegreeHom_def, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  -- The inclusion `(wittFlags p k n).ι` and the `i`-th projection send `Λ` to `Λ.val i` by
  -- definition.
  exact perfectAlgebraWittDegreeHom_app_apply (Λ.val i)

/-- The degree for the index `i` of the translate by `h` of the standard chain is the order of the
determinant of `h` plus the number `n - 1 - i` of indices after `i`. -/
theorem wittFlagsDegreeHom_app_wittLoopToFlags (i : Fin n)
    (h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    (wittFlagsDegreeHom p k n i).app S ((wittLoopToFlags p k n).app S h) =
      (wittOrd (A := reducedFpAlgebraOfPerfect S) h.det).toAdd +
        LocallyConstant.const _ (i.rev : ℤ) := by
  refine (wittFlagsDegreeHom_app_apply _ _).trans ?_
  rw [coe_wittLoopToFlags_app_apply]
  exact (wittDegree_GL_smul_eq_wittOrd_det_add (A := reducedFpAlgebraOfPerfect S) h _).trans
    (congrArg _ (wittDegree_standardChain i _))

/-- The degrees of a flag for two indices `i` and `j` differ by the constant `j - i`. -/
theorem wittDegree_wittFlags_eq_add_const (i j : Fin n) (Λ : (wittFlags p k n).toFunctor.obj S) :
    wittDegree (A := reducedFpAlgebraOfPerfect S) (Λ.val i) =
      wittDegree (A := reducedFpAlgebraOfPerfect S) (Λ.val j) +
        LocallyConstant.const _ (j - i : ℤ) :=
  wittDegree_eq_iff.mpr fun K _ _ _ φ ↦ by
    obtain ⟨g, hg⟩ := isStandardChain_iff.1 (mem_wittFlags.1 Λ.property φ)
    have hK := isReducedFpAlgebra_of_charP (p := p) (A := K)
    -- Over `K`, the degree of the `l`-th lattice is a constant independent of `l` plus `n - 1 - l`.
    have hdeg (l : Fin n) := LocallyConstant.congr_fun
      ((wittDegree_eq_const_degree hK _).symm.trans <|
        (wittDegree_GL_smul_eq_wittOrd_det_add (A := ⟨CommRingCat.of K, hK⟩) g _).trans
          (congrArg _ (wittDegree_standardChain l
            (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))))) ⊥
    simp only [hg, add_apply, LocallyConstant.coe_const, Function.const_apply, Fin.val_rev] at hdeg
    rw [add_apply, wittDegree_comap_bot, hdeg, hdeg, LocallyConstant.coe_const,
      Function.const_apply]
    omega

end Degree

/-! ### Points of the same degree are linked -/

section Field

variable {K : PerfectFpAlgCat.{w} p k}

/-- Two loops of the same degree over a perfect field are linked. -/
theorem linked_of_wittLoopDegreeHom_eq (hK : IsField K.obj)
    {h h' : (wittLoopGL.{w} p k n ⋙ forget GrpCat).obj K}
    (H : (wittLoopDegreeHom p k n).app K h = (wittLoopDegreeHom p k n).app K h') :
    Linked (wittLoopGL.{w} p k n ⋙ forget GrpCat) h h' := by
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  refine linked_wittLoopGL_of_wittOrd_det_eq (Multiplicative.toAdd.injective ?_)
  exact (wittLoopDegreeHom_app_apply _).symm.trans (H.trans (wittLoopDegreeHom_app_apply _))

/-- Two lattices of the same degree over a perfect field are linked in the affine Grassmannian. -/
theorem linked_of_perfectAlgebraWittDegreeHom_eq (hK : IsField K.obj)
    {Λ Λ' : (perfectAlgebraWittLatticeFunctor p n k).obj K}
    (H : (perfectAlgebraWittDegreeHom p n k).app K Λ =
      (perfectAlgebraWittDegreeHom p n k).app K Λ') :
    Linked (perfectAlgebraWittLatticeFunctor p n k) Λ Λ' := by
  have : IsLocalRing K.obj := let := hK.toField; inferInstance
  obtain ⟨h, rfl⟩ := wittLoopToLattice_app_surjective Λ
  obtain ⟨h', rfl⟩ := wittLoopToLattice_app_surjective Λ'
  refine (linked_of_wittLoopDegreeHom_eq hK ?_).app (wittLoopToLattice p k n)
  rwa [wittLoopDegreeHom_def, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]

/-- Two flags of the same degree over a perfect field are linked in the affine flag variety. -/
theorem linked_of_wittFlagsDegreeHom_eq (hK : IsField K.obj) (i : Fin n)
    {Λ Λ' : (wittFlags p k n).toFunctor.obj K}
    (H : (wittFlagsDegreeHom p k n i).app K Λ = (wittFlagsDegreeHom p k n i).app K Λ') :
    Linked (wittFlags p k n).toFunctor Λ Λ' := by
  obtain ⟨h, rfl⟩ := wittLoopToFlags_app_surjective hK Λ
  obtain ⟨h', rfl⟩ := wittLoopToFlags_app_surjective hK Λ'
  have H' := add_right_cancel (G := LocallyConstant (PrimeSpectrum K.obj) ℤ) <|
    (wittFlagsDegreeHom_app_wittLoopToFlags i h).symm.trans <|
      H.trans (wittFlagsDegreeHom_app_wittLoopToFlags i h')
  refine (linked_of_wittLoopDegreeHom_eq hK ?_).app (wittLoopToFlags p k n)
  exact (wittLoopDegreeHom_app_apply _).trans (H'.trans (wittLoopDegreeHom_app_apply _).symm)

end Field

/-! ### Every degree occurs -/

section Surjective

variable (S : PerfectFpAlgCat.{w} p k)

/-- Every locally constant integer valued function is the degree of a loop. -/
theorem wittLoopDegreeHom_app_surjective [NeZero n] :
    Function.Surjective ((wittLoopDegreeHom p k n).app S) := fun a ↦
  let ⟨h, hh⟩ := exists_wittOrd_det_eq (A := reducedFpAlgebraOfPerfect S) n a
  ⟨h, (wittLoopDegreeHom_app_apply h).trans hh⟩

/-- Every locally constant integer valued function is the degree of a flag. -/
theorem wittFlagsDegreeHom_app_surjective (i : Fin n) :
    Function.Surjective ((wittFlagsDegreeHom p k n i).app S) :=
  fun a : LocallyConstant (PrimeSpectrum S.obj) ℤ ↦
  have := Fin.neZero i
  let ⟨h, hh⟩ := exists_wittOrd_det_eq (A := reducedFpAlgebraOfPerfect S) n
    (a - LocallyConstant.const _ (i.rev : ℤ))
  ⟨(wittLoopToFlags p k n).app S h, (wittFlagsDegreeHom_app_wittLoopToFlags i h).trans <|
    (congrArg (· + LocallyConstant.const _ (i.rev : ℤ)) hh).trans (sub_add_cancel _ _)⟩

end Surjective

/-! ### The connected components -/

section Components

variable {T : Type u}

/-- **The connected components of the loop group of `GL_n` are indexed by `ℤ`, through the order of
the determinant.** If `n ≥ 1` and the locus `p = 0` in `Spec k` is connected, every natural map from
the loop group to locally constant functions with values in a set `T` is a unique function of the
degree. -/
theorem existsUnique_wittLoopGL_app_eq_map [NeZero n]
    (hk : IsConnected (PrimeSpectrum.zeroLocus {(p : k)}))
    (g : wittLoopGL p k n ⋙ forget GrpCat ⟶ locallyConstantFunctor p k T) :
    ∃! c : ℤ → T, ∀ (S : PerfectFpAlgCat.{u} p k) (h : (wittLoopGL p k n ⋙ forget GrpCat).obj S),
      g.app S h = LocallyConstant.map c ((wittLoopDegreeHom p k n).app S h) :=
  existsUnique_app_eq_map hk (fun S _ ↦ wittLoopDegreeHom_app_surjective S _)
    (fun _ hK _ _ ↦ linked_of_wittLoopDegreeHom_eq hK) g

/-- **The loops of degree `d` form a connected functor.** If `n ≥ 1` and the locus `p = 0` in
`Spec k` is connected, every natural map from it to locally constant functions is constant, with a
unique value. -/
theorem existsUnique_levelSubfunctor_wittLoopDegreeHom_app_eq_const [NeZero n]
    (hk : IsConnected (PrimeSpectrum.zeroLocus {(p : k)})) (d : ℤ)
    (g : (levelSubfunctor (wittLoopDegreeHom p k n) d).toFunctor ⟶ locallyConstantFunctor p k T) :
    ∃! t : T, ∀ (S : PerfectFpAlgCat.{u} p k)
      (h : (levelSubfunctor (wittLoopDegreeHom p k n) d).toFunctor.obj S),
      g.app S h = LocallyConstant.const _ t :=
  existsUnique_levelSubfunctor_app_eq_const hk (fun S ↦ wittLoopDegreeHom_app_surjective S _)
    (fun _ hK _ _ h h' ↦ linked_of_wittLoopDegreeHom_eq hK (h.trans h'.symm)) g

/-- **The connected components of the Witt vector affine Grassmannian of `GL_n` are indexed by `ℤ`,
through the degree.** If `n ≥ 1` and the locus `p = 0` in `Spec k` is connected, every natural map
from the affine Grassmannian to locally constant functions with values in a set `T` is a unique
function of the degree. -/
theorem existsUnique_perfectAlgebraWittLatticeFunctor_app_eq_map [NeZero n]
    (hk : IsConnected (PrimeSpectrum.zeroLocus {(p : k)}))
    (g : perfectAlgebraWittLatticeFunctor p n k ⟶ locallyConstantFunctor p k T) :
    ∃! c : ℤ → T, ∀ (S : PerfectFpAlgCat.{u} p k)
      (Λ : (perfectAlgebraWittLatticeFunctor p n k).obj S),
      g.app S Λ = LocallyConstant.map c ((perfectAlgebraWittDegreeHom p n k).app S Λ) :=
  existsUnique_app_eq_map hk (fun S _ ↦ perfectAlgebraWittDegreeHom_app_surjective S _)
    (fun _ hK _ _ ↦ linked_of_perfectAlgebraWittDegreeHom_eq hK) g

/-- **The degree `d` part of the Witt vector affine Grassmannian of `GL_n` is connected.** If
`n ≥ 1` and the locus `p = 0` in `Spec k` is connected, every natural map from it to locally
constant functions is constant, with a unique value. -/
theorem existsUnique_perfectAlgebraWittDegreeSubfunctor_app_eq_const [NeZero n]
    (hk : IsConnected (PrimeSpectrum.zeroLocus {(p : k)})) (d : ℤ)
    (g : (perfectAlgebraWittDegreeSubfunctor p n k d).toFunctor ⟶ locallyConstantFunctor p k T) :
    ∃! t : T, ∀ (S : PerfectFpAlgCat.{u} p k)
      (Λ : (perfectAlgebraWittDegreeSubfunctor p n k d).toFunctor.obj S),
      g.app S Λ = LocallyConstant.const _ t := by
  revert g
  rw [← levelSubfunctor_perfectAlgebraWittDegreeHom]
  exact existsUnique_levelSubfunctor_app_eq_const hk
    (fun S ↦ perfectAlgebraWittDegreeHom_app_surjective S _)
    (fun _ hK _ _ h h' ↦ linked_of_perfectAlgebraWittDegreeHom_eq hK (h.trans h'.symm))

/-- **The connected components of the Witt vector affine flag variety of `GL_n` are indexed by `ℤ`,
through the degree.** If the locus `p = 0` in `Spec k` is connected, every natural map from the
affine flag variety to locally constant functions with values in a set `T` is a unique function of
the degree of the `i`-th lattice. -/
theorem existsUnique_wittFlags_app_eq_map (i : Fin n)
    (hk : IsConnected (PrimeSpectrum.zeroLocus {(p : k)}))
    (g : (wittFlags p k n).toFunctor ⟶ locallyConstantFunctor p k T) :
    ∃! c : ℤ → T, ∀ (S : PerfectFpAlgCat.{u} p k) (Λ : (wittFlags p k n).toFunctor.obj S),
      g.app S Λ = LocallyConstant.map c ((wittFlagsDegreeHom p k n i).app S Λ) :=
  existsUnique_app_eq_map hk (fun S _ ↦ wittFlagsDegreeHom_app_surjective S i _)
    (fun _ hK _ _ ↦ linked_of_wittFlagsDegreeHom_eq hK i) g

/-- **The flags of degree `d` form a connected functor.** If the locus `p = 0` in `Spec k` is
connected, every natural map from it to locally constant functions is constant, with a unique
value. -/
theorem existsUnique_levelSubfunctor_wittFlagsDegreeHom_app_eq_const (i : Fin n)
    (hk : IsConnected (PrimeSpectrum.zeroLocus {(p : k)})) (d : ℤ)
    (g : (levelSubfunctor (wittFlagsDegreeHom p k n i) d).toFunctor ⟶
      locallyConstantFunctor p k T) :
    ∃! t : T, ∀ (S : PerfectFpAlgCat.{u} p k)
      (Λ : (levelSubfunctor (wittFlagsDegreeHom p k n i) d).toFunctor.obj S),
      g.app S Λ = LocallyConstant.const _ t :=
  existsUnique_levelSubfunctor_app_eq_const hk (fun S ↦ wittFlagsDegreeHom_app_surjective S i _)
    (fun _ hK _ _ h h' ↦ linked_of_wittFlagsDegreeHom_eq hK i (h.trans h'.symm)) g

end Components

end TauCeti.AffineGrassmannian
